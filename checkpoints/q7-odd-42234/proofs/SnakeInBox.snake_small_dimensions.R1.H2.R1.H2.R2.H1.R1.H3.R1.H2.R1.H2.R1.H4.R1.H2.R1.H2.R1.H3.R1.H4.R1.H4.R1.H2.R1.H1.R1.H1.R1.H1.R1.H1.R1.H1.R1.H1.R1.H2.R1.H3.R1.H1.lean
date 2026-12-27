import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2470377 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140203773452495) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 3211631) (lf 1335331) (lf 1335331)) (node (lf 67623924883483) (lf 136355548954736) (lf 67623924883483) (lf 67623924883483)) (lf 990910679573217476)) (node (node (lf 385041) (lf 69826438225983) (lf 385041) (lf 385041)) (node (lf 3825541157) (lf 15301910628) (lf 3825541157) (lf 3825541157)) (lf 17114325167) (lf 121510733455565)) (node (node (lf 7822230218758660702340) (lf 3244303) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819226791) (lf 15033171985) (lf 12819226791) (lf 12819226791)) (lf 1630279) (lf 193520556703776)) (node (node (lf 102815008776339) (lf 3277117) (lf 102815008776339) (lf 102815008776339)) (node (lf 31339772698647) (lf 131953610063926) (lf 31339772698647) (lf 31339772698647)) (lf 6375989319) (lf 7584129097))) (node (node (node (lf 1335443) (lf 141303419347121) (lf 1335443) (lf 1335443)) (node (lf 29139809902627) (lf 3449251) (lf 29139809902627) (lf 29139809902627)) (lf 855787295844221082) (lf 122610110881943)) (node (node (lf 1695919) (lf 140203706269886) (lf 1695919) (lf 1695919)) (node (lf 25841543503907) (lf 11274616839) (lf 25841543503907) (lf 25841543503907)) (lf 17248542905) (lf 9298154428528259072156)) (node (node (lf 100615985504407) (lf 3490073) (lf 100615985504407) (lf 100615985504407)) (node (lf 16174686381) (lf 100065759117336) (lf 16174686381) (lf 16174686381)) (lf 44535120453701) (lf 9445746397716005191888)) (node (node (lf 10537361557) (lf 3424585) (lf 10537361557) (lf 10537361557)) (node (lf 855785096552530086) (lf 14362001480) (lf 855785096552530086) (lf 855785096552530086)) (lf 62128917192783) (lf 15839346858))) (node (node (node (lf 581639) (lf 1720498) (lf 581639) (lf 581639)) (node (lf 125906229469349) (lf 3473791) (lf 125906229469349) (lf 125906229469349)) (lf 12685107357) (lf 123709622493337)) (node (node (lf 10134659219) (lf 141303956250849) (lf 10134659219) (lf 10134659219)) (node (lf 4094009381) (lf 15033171975) (lf 4094009381) (lf 4094009381)) (lf 1597507) (lf 69825364451359)) (node (node (lf 10330428900450345598996) (lf 3227941) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12148170899) (lf 11274879016) (lf 12148170899) (lf 12148170899)) (lf 14698520779) (lf 59930162520101)) (node (node (lf 4228112411) (lf 3490133) (lf 4228112411) (lf 4228112411)) (node (lf 11511308765289750265880) (lf 138552693194836) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 5704933443) (lf 15906676909))) (node (node (node (lf 630789) (lf 208915598884972) (lf 630789) (lf 630789)) (node (lf 100616656707747) (lf 12080685108) (lf 100616656707747) (lf 100616656707747)) (lf 34638576148527) (lf 122610379350171)) (node (node (lf 46732801155093) (lf 3416479) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719403) (lf 11274616849) (lf 3288719403) (lf 3288719403)) (lf 55531042021443) (lf 140202699612367)) (node (node (lf 7969822190145161576596) (lf 3506485) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11363446580124630417428) (lf 119858847760436) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 15906480331) (lf 15973802182)) (node (node (lf 1318945) (lf 3408225) (lf 1318945) (lf 1318945)) (node (lf 136901614280857) (lf 139652607492186) (lf 136901614280857) (lf 136901614280857)) (lf 14698569875) (lf 69826438291503)))) (node (node (node (node (lf 286727) (lf 7584211053) (lf 286727) (lf 286727)) (node (lf 2886000675) (lf 3408241) (lf 2886000675) (lf 2886000675)) (node (lf 94905178124557991190806554) (lf 139654620758136) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 990910679573102740)) (node (node (lf 647175) (lf 14093884496544365527102) (lf 647175) (lf 647175)) (node (lf 97318121824421) (lf 16107217008) (lf 97318121824421) (lf 97318121824421)) (lf 140200551866551) (lf 139103053766813)) (node (node (lf 47830433718291) (lf 3178773) (lf 47830433718291) (lf 47830433718291)) (node (lf 1450033) (lf 15435874321) (lf 1450033) (lf 1450033)) (lf 56630687883331) (lf 123710025212065)) (node (node (lf 837756402579759250) (lf 3309887) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11437260579666835947558) (lf 12482838586) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14027448519) (lf 6778593321))) (node (node (node (lf 1089541) (lf 1085498367919390896) (lf 1089541) (lf 1089541)) (node (lf 55528357437477) (lf 3219847) (lf 55528357437477) (lf 55528357437477)) (lf 1548349) (lf 999917878962176198)) (node (node (lf 270353) (lf 141304358969585) (lf 270353) (lf 270353)) (node (lf 1342097980676988962) (lf 12214255623) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 17248526521) (lf 53332690034767)) (node (node (lf 118208171532435) (lf 3244315) (lf 118208171532435) (lf 118208171532435)) (node (lf 3691421747) (lf 117657945423896) (lf 3691421747) (lf 3691421747)) (lf 4899528713) (lf 9445746397715736690848)) (node (node (lf 12684894365) (lf 3244363) (lf 12684894365) (lf 12684894365)) (node (lf 855784546461073558) (lf 15435874376) (lf 855784546461073558) (lf 855784546461073558)) (lf 101553310987325458780586000) (lf 62129722662957))) (node (node (node (lf 1630343) (lf 17181909208) (lf 1630343) (lf 1630343)) (node (lf 8412526040113556504708) (lf 1105925) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139100906021045) (lf 1008925627905638552)) (node (node (lf 10403111059) (lf 9482770506747171700960) (lf 10403111059) (lf 10403111059)) (node (lf 11879686315) (lf 15435874311) (lf 11879686315) (lf 11879686315)) (lf 5033746499) (lf 123710025195735)) (node (node (lf 88520954929301) (lf 3309863) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550824099) (lf 123156577386536) (lf 12550824099) (lf 12550824099)) (lf 14698504387) (lf 130307497435301)) (node (node (lf 6375858207) (lf 3424599) (lf 6375858207) (lf 6375858207)) (node (lf 136901614297269) (lf 125358687682646) (lf 136901614297269) (lf 136901614297269)) (lf 5839151123) (lf 132507057823949))) (node (node (node (lf 9887797121271134814212) (lf 1711436586065690684) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127005875314855) (lf 12483338298) (lf 127005875314855) (lf 127005875314855)) (lf 69823216705567) (lf 122610245066955)) (node (node (lf 86321931657363) (lf 3547567) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243499) (lf 12214255633) (lf 4228243499) (lf 4228243499)) (lf 97926090784102505085681668) (lf 9371954918371161194702)) (node (node (lf 1269787) (lf 3424567) (lf 1269787) (lf 1269787)) (node (lf 101716973740197) (lf 131953475846196) (lf 101716973740197) (lf 101716973740197)) (lf 14832738501) (lf 130857387475110)) (node (node (lf 10625473221738958618640) (lf 3514795) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 136901614182553) (lf 136354475212896) (lf 136901614182553) (lf 136901614182553)) (lf 186922681647124) (lf 16175194319)))) (node (node (node (node (lf 548899) (lf 13577312605488510795824) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 3391859) (lf 11208532131) (lf 11208532131)) (lf 103916399648939) (lf 1540282755446358086)) (node (node (lf 1302673) (lf 141304358887615) (lf 1302673) (lf 1302673)) (node (lf 97318121808009) (lf 16912523388) (lf 97318121808009) (lf 97318121808009)) (lf 140200551833759) (lf 139103322218701)) (node (node (lf 47832446984211) (lf 3162391) (lf 47832446984211) (lf 47832446984211)) (node (lf 11216124826914795126800) (lf 16643981329) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 118211393151171) (lf 123710025113761)) (node (node (lf 2214830107) (lf 3195205) (lf 2214830107) (lf 2214830107)) (node (lf 11437260579116744491030) (lf 123157785346106) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14966972619) (lf 8120770601))) (node (node (node (lf 565253) (lf 1007715) (lf 565253) (lf 565253)) (node (lf 95119098552483) (lf 3441021) (lf 95119098552483) (lf 95119098552483)) (lf 68723570860077) (lf 999917328870719638)) (node (node (lf 1319057) (lf 17249067249) (lf 1319057) (lf 1319057)) (node (lf 12550774955) (lf 589831) (lf 12550774955) (lf 12550774955)) (lf 12416589985) (lf 69825498701911)) (node (node (lf 7895918115861830975622) (lf 3211553) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3959873587) (lf 126454038577176) (lf 3959873587) (lf 3959873587)) (lf 12101424440460528091144) (lf 6778806307)) (node (node (lf 14832607389) (lf 3211601) (lf 14832607389) (lf 14832607389)) (node (lf 66524279136309) (lf 17046683720) (lf 66524279136309) (lf 66524279136309)) (lf 132506252353743) (lf 68726792429613))) (node (node (node (lf 79791760605864921497911300) (lf 140754200232120) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 30239724216359) (lf 1187845) (lf 30239724216359) (lf 30239724216359)) (lf 12685058205) (lf 1794139)) (node (node (lf 14161240211) (lf 3219847) (lf 14161240211) (lf 14161240211)) (node (lf 11879686309) (lf 16643981319) (lf 11879686309) (lf 11879686309)) (lf 13624713411) (lf 123710025162959)) (node (node (lf 119307280507017) (lf 3260715) (lf 119307280507017) (lf 119307280507017)) (node (lf 33538930286643) (lf 136350717116456) (lf 33538930286643) (lf 33538930286643)) (lf 5167996997) (lf 129757741613220)) (node (node (lf 14966595743) (lf 3359067) (lf 14966595743) (lf 14966595743)) (node (lf 101717107875993) (lf 138552827412566) (lf 101717107875993) (lf 101717107875993)) (lf 14430150867) (lf 139104127590605))) (node (node (node (lf 1286277) (lf 139104127525053) (lf 1286277) (lf 1286277)) (node (lf 127005875364007) (lf 14228168788) (lf 127005875364007) (lf 127005875364007)) (lf 11732696719070564040734) (lf 999920078253867162)) (node (node (lf 117108525670547) (lf 3178765) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449600047) (lf 589841) (lf 7449600047) (lf 7449600047)) (lf 125907840311491) (lf 9371954918370892693662)) (node (node (lf 10404224882845128286226) (lf 3178809) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103915996881045) (lf 102266795671606) (lf 103915996881045) (lf 103915996881045)) (lf 1695823) (lf 6913040425)) (node (node (lf 10805829785) (lf 3391845) (lf 10805829785) (lf 10805829785)) (node (lf 34638710399019) (lf 131956697071716) (lf 34638710399019) (lf 34638710399019)) (lf 121510599237843) (lf 132507192058031)))) (node (node (node (node (lf 1597573) (lf 141303419363537) (lf 1597573) (lf 1597573)) (node (lf 12013854883) (lf 3252619) (lf 12013854883) (lf 12013854883)) (lf 105015911276699) (lf 1540282755446259734)) (node (node (lf 1433735) (lf 140754603065534) (lf 1433735) (lf 1433735)) (node (lf 828755251310133384) (lf 1187847) (lf 828755251310133384) (lf 828755251310133384)) (lf 12819341473) (lf 9298167940976811344076)) (node (node (lf 84023517546408279781031942) (lf 3293463) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132503030849705) (lf 17046683665) (lf 132503030849705) (lf 132503030849705)) (lf 963883583311200390) (lf 123709890961569)) (node (node (lf 4093911069) (lf 3227975) (lf 4093911069) (lf 4093911069)) (node (lf 105015642841255) (lf 136351925076026) (lf 105015642841255) (lf 105015642841255)) (lf 16040845519) (lf 16040681643))) (node (node (node (lf 1613957) (lf 811059) (lf 1613957) (lf 1613957)) (node (lf 125905692565667) (lf 3359103) (lf 125905692565667) (lf 125905692565667)) (lf 11658617006051033448476) (lf 136904298930391)) (node (node (lf 1812111379) (lf 17249050873) (lf 1812111379) (lf 1812111379)) (node (lf 837765199746654370) (lf 14362001415) (lf 837765199746654370) (lf 837765199746654370)) (lf 1153025970829459616) (lf 52232909938767)) (node (node (lf 1253401) (lf 3359011) (lf 1253401) (lf 1253401)) (node (lf 3959840787) (lf 139648178307096) (lf 3959840787) (lf 3959840787)) (lf 120410416455883) (lf 1876069)) (node (node (lf 2214846487) (lf 3375445) (lf 2214846487) (lf 2214846487)) (node (lf 31339638497305) (lf 125358553464916) (lf 31339638497305) (lf 31339638497305)) (lf 1080987069898670224) (lf 16175177933))) (node (node (node (lf 368657) (lf 8523833435) (lf 368657) (lf 368657)) (node (lf 88858040197222780681601030) (lf 10201636888) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 139100905971885) (lf 12765696388194831515674)) (node (node (lf 46730922074131) (lf 3285391) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906218149) (lf 17046683655) (lf 15906218149) (lf 15906218149)) (lf 945866985711370435) (lf 140202833862815)) (node (node (lf 119307280490633) (lf 3309873) (lf 119307280490633) (lf 119307280490633)) (node (lf 33538661720085) (lf 102266661453876) (lf 33538661720085) (lf 33538661720085)) (lf 7315497029) (lf 61029808365639)) (node (node (lf 12819095703) (lf 3539291) (lf 12819095703) (lf 12819095703)) (node (lf 12416622745) (lf 126458467762266) (lf 12416622745) (lf 12416622745)) (lf 14698602707) (lf 69826572574823))) (node (node (node (lf 1679517) (lf 1153060608667254972) (lf 1679517) (lf 1679517)) (node (lf 1384489) (lf 14630821978) (lf 1384489) (lf 1384489)) (lf 17114325179) (lf 123709890978005)) (node (node (lf 117110136316053) (lf 3293453) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040468655) (lf 14362001425) (lf 16040468655) (lf 16040468655)) (lf 1026932878448541828) (lf 193520556818512)) (node (node (lf 120407194837147) (lf 3440955) (lf 120407194837147) (lf 120407194837147)) (node (lf 846776247694688404) (lf 119858981978166) (lf 846776247694688404) (lf 846776247694688404)) (lf 7449747535) (lf 8121016393)) (node (node (lf 123705863938201) (lf 3457383) (lf 123705863938201) (lf 123705863938201)) (node (lf 34638576115739) (lf 131956831289446) (lf 34638576115739) (lf 34638576115739)) (lf 121510599237829) (lf 16040911055))))) (node (node (node (node (node (lf 286725) (lf 140203773452463) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 3285391) (lf 2617548835) (lf 2617548835)) (node (lf 94905178124558541550665770) (lf 138554572243056) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 990910679573217428)) (node (node (lf 647185) (lf 1720444884832075870) (lf 647185) (lf 647185)) (node (lf 2751766537) (lf 15435874309) (lf 2751766537) (lf 2751766537)) (lf 17114325151) (lf 139103053766869)) (node (node (lf 7822230220957683957892) (lf 3260687) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452263) (lf 15033573472) (lf 16040452263) (lf 16040452263)) (lf 47833655337027) (lf 123710025212121)) (node (node (lf 120407194820755) (lf 3309885) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638307680279) (lf 136351656640566) (lf 34638307680279) (lf 34638307680279)) (lf 7449731143) (lf 7584129065))) (node (node (node (lf 1597587) (lf 132507057660081) (lf 1597587) (lf 1597587)) (node (lf 29140078338083) (lf 3473785) (lf 29140078338083) (lf 29140078338083)) (lf 855787295844155546) (lf 119311441649815)) (node (node (lf 927837191354318982) (lf 141304359002361) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 32438747504683) (lf 11275395112) (lf 32438747504683) (lf 32438747504683)) (lf 12819243169) (lf 9298167940976408625308)) (node (node (lf 118208171548823) (lf 3522841) (lf 118208171548823) (lf 118208171548823)) (node (lf 16174686377) (lf 102264782405656) (lf 16174686377) (lf 16174686377)) (lf 4899528773) (lf 8302034753247350751392)) (node (node (lf 12684861595) (lf 3457353) (lf 12684861595) (lf 12684861595)) (node (lf 855785096552530070) (lf 14630469704) (lf 855785096552530070) (lf 855785096552530070)) (lf 53331750395977) (lf 15973564586))) (node (node (node (lf 1122439) (lf 2039929) (lf 1122439) (lf 1122439)) (node (lf 125906229502117) (lf 3506559) (lf 125906229502117) (lf 125906229502117)) (lf 16980091067) (lf 136903762026649)) (node (node (lf 10403094675) (lf 17249018097) (lf 10403094675) (lf 10403094675)) (node (lf 7315234853) (lf 15033491552) (lf 7315234853) (lf 7315234853)) (lf 4765294659) (lf 69825364418639)) (node (node (lf 10330428896601853558792) (lf 3211559) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12550856883) (lf 116559507521576) (lf 12550856883) (lf 12550856883)) (lf 120410416439491) (lf 55531981545509)) (node (node (lf 6375596059) (lf 3539285) (lf 6375596059) (lf 6375596059)) (node (lf 12416639157) (lf 139652204838996) (lf 12416639157) (lf 12416639157)) (lf 5704933395) (lf 16980484301))) (node (node (node (lf 368669) (lf 1711436586065690684) (lf 368669) (lf 368669)) (node (lf 127004935774371) (lf 12214255621) (lf 127004935774371) (lf 127004935774371)) (lf 34638576148511) (lf 121510733439179)) (node (node (lf 46732801187861) (lf 3449251) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228259887) (lf 11275477032) (lf 4228259887) (lf 4228259887)) (lf 46734412161093) (lf 140202699612319)) (node (node (lf 7969822186296669536392) (lf 3522869) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11363464594523139899412) (lf 123157382692916) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14027432133) (lf 15973802150)) (node (node (lf 53328528793629) (lf 3440993) (lf 53328528793629) (lf 53328528793629)) (node (lf 12416524441) (lf 125359358771296) (lf 12416524441) (lf 12416524441)) (lf 8043744303020015894674) (lf 13503521126143398363182)))) (node (node (node (node (lf 548871) (lf 62129856946257) (lf 548871) (lf 548871)) (node (lf 6644097059) (lf 3457393) (lf 6644097059) (lf 6644097059)) (node (lf 105016045559987) (lf 139654889193596) (lf 105016045559987) (lf 105016045559987)) (lf 1761367)) (node (node (lf 385055) (lf 1720444884026638398) (lf 385055) (lf 385055)) (node (lf 101716168335525) (lf 16643981317) (lf 101716168335525) (lf 101716168335525)) (lf 140200551866543) (lf 123709890928845)) (node (node (lf 30238650343447) (lf 3195157) (lf 30238650343447) (lf 30238650343447)) (node (lf 62125695688749) (lf 15436226662) (lf 62125695688749) (lf 62125695688749)) (lf 56630687948871) (lf 123710025179345)) (node (node (lf 981871590655615122) (lf 3350935) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11437260579666835947542) (lf 116560715481146) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14966989007) (lf 8121098313))) (node (node (node (lf 73733) (lf 9445818464107209818288) (lf 73733) (lf 73733)) (node (lf 55528894308389) (lf 3375485) (lf 55528894308389) (lf 55528894308389)) (lf 33539064504365) (lf 999917878962176150)) (node (node (lf 401425) (lf 141304358969569) (lf 401425) (lf 401425)) (node (lf 102816082665643) (lf 12214919222) (lf 102816082665643) (lf 102816082665643)) (lf 12685025441) (lf 69825498701915)) (node (node (lf 118209782145171) (lf 3277083) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959857203) (lf 119856968712216) (lf 3959857203) (lf 3959857203)) (lf 5436416069) (lf 9445746396616225063072)) (node (node (lf 14832378013) (lf 3260747) (lf 14832378013) (lf 14832378013)) (node (lf 1515577) (lf 16107044936) (lf 1515577) (lf 1515577)) (lf 101553901283135817486237712) (lf 68727060930637))) (node (node (node (lf 1122313) (lf 17181909176) (lf 1122313) (lf 1122313)) (node (lf 8412526040113757855876) (lf 1089543) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139100906021037) (lf 1117012018962530456)) (node (node (lf 12013723795) (lf 3162371) (lf 12013723795) (lf 12013723795)) (node (lf 11611234469) (lf 15436144742) (lf 11611234469) (lf 11611234469)) (lf 6644359235) (lf 123710025195727)) (node (node (lf 84122774184073) (lf 3408169) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550824083) (lf 125355600674856) (lf 12550824083) (lf 12550824083)) (lf 981897982156300482) (lf 15839568068)) (node (node (lf 10805829787) (lf 3473751) (lf 10805829787) (lf 10805829787)) (node (lf 12416639145) (lf 126458199326806) (lf 12416639145) (lf 12416639145)) (lf 6107586627) (lf 132507057823917))) (node (node (node (lf 1286289) (lf 208915598770236) (lf 1286289) (lf 1286289)) (node (lf 100617059360931) (lf 589829) (lf 100617059360931) (lf 100617059360931)) (lf 69823216672815) (lf 122610245066907)) (node (node (lf 99516071190675) (lf 3383707) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468971) (lf 12215001142) (lf 7449468971) (lf 7449468971)) (lf 97926681079912863791333380) (lf 8265145767599913156766)) (node (node (lf 50031738724379) (lf 3473719) (lf 50031738724379) (lf 50031738724379)) (node (lf 99517816152213) (lf 136351522422836) (lf 99517816152213) (lf 99517816152213)) (lf 15906480325) (lf 7584145509)) (node (node (lf 10625756950164884652048) (lf 3195235) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 9150418326558640242840) (lf 138553498501216) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 1531270608053633044) (lf 16175194287)))) (node (node (node (node (lf 9518817198302440767492) (lf 141303419363565) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476967587) (lf 3424627) (lf 11476967587) (lf 11476967587)) (lf 103916399648923) (lf 12617996332616565440534)) (node (node (lf 1433745) (lf 141304358756543) (lf 1433745) (lf 1433745)) (node (lf 6789194545579406164104) (lf 17046683653) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9371806279240076607646) (lf 139103322218653)) (node (node (lf 47832447049751) (lf 3211543) (lf 47832447049751) (lf 47832447049751)) (node (lf 11216124826914660876304) (lf 16644186232) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 127007486173379) (lf 141302345490593)) (node (node (lf 1946378261) (lf 3227973) (lf 1946378261) (lf 1946378261)) (node (lf 101717107957927) (lf 125356808634426) (lf 101717107957927) (lf 101717107957927)) (lf 16040714443) (lf 16040960203))) (node (node (node (lf 1122437) (lf 1007699) (lf 1122437) (lf 1122437)) (node (lf 99517145063587) (lf 3473789) (lf 99517145063587) (lf 99517145063587)) (lf 68723570860061) (lf 123709622509781)) (node (node (lf 1450129) (lf 17249067233) (lf 1450129) (lf 1450129)) (node (lf 11745452195) (lf 1105992) (lf 11745452195) (lf 11745452195)) (lf 17248493745) (lf 53332690001951)) (node (node (lf 7896026202252887867526) (lf 3244321) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3691405347) (lf 131951596797976) (lf 3691405347) (lf 3691405347)) (lf 1663051) (lf 6913024067)) (node (node (lf 8117414157133615939732) (lf 3260753) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 31339772715033) (lf 117661971955796) (lf 31339772715033) (lf 31339772715033)) (lf 132506252353741) (lf 13429734148748914294828))) (node (node (node (lf 684626317392527492) (lf 8523849851) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 56628540153895) (lf 1089553) (lf 56628540153895) (lf 56628540153895)) (lf 16980091061) (lf 12765696389844703002698)) (node (node (lf 7748434236364146507923) (lf 3227907) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685025453) (lf 16644104312) (lf 12685025453) (lf 12685025453)) (lf 14161584323) (lf 140202833862871)) (node (node (lf 119309428007063) (lf 3309867) (lf 119309428007063) (lf 119309428007063)) (node (lf 33538661834773) (lf 138549740404776) (lf 33538661834773) (lf 33538661834773)) (lf 7315497035) (lf 129757741613220)) (node (node (lf 10671579287) (lf 3391835) (lf 10671579287) (lf 10671579287)) (node (lf 136901614297257) (lf 139652339056726) (lf 136901614297257) (lf 136901614297257)) (lf 14698586323) (lf 139104127590573))) (node (node (node (lf 1417349) (lf 140754468831452) (lf 1417349) (lf 1417349)) (node (lf 6715398561535624495238) (lf 14362001413) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 12819325111) (lf 999920078253801626)) (node (node (lf 117110136283283) (lf 3195149) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702699) (lf 1187912) (lf 11879702699) (lf 11879702699)) (lf 125908377182403) (lf 9371950412022486253726)) (node (node (lf 10404368998033204142098) (lf 3227961) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 846777897163571364) (lf 12214403126) (lf 846777897163571364) (lf 846777897163571364)) (lf 5436465227) (lf 8121098343)) (node (node (lf 123705863954585) (lf 3424613) (lf 123705863954585) (lf 123705863954585)) (node (lf 34638710399003) (lf 136354743648356) (lf 34638710399003) (lf 34638710399003)) (lf 119311307530437) (lf 140203907735759)))) (node (node (node (node (lf 1204359) (lf 141303419363505) (lf 1204359) (lf 1204359)) (node (lf 12013887651) (lf 3375481) (lf 12013887651) (lf 12013887651)) (lf 105015911211163) (lf 12617996332616565440534)) (node (node (lf 1695879) (lf 140754602934462) (lf 1695879) (lf 1695879)) (node (lf 828759099802173576) (lf 1187975) (lf 828759099802173576) (lf 828759099802173576)) (lf 17248542909) (lf 8265136760400524181660)) (node (node (lf 87421443301523) (lf 3375385) (lf 87421443301523) (lf 87421443301523)) (node (lf 16174686383) (lf 17046839422) (lf 16174686383) (lf 16174686383)) (lf 1035941177349128326) (lf 123709890896033)) (node (node (lf 4093878293) (lf 3342663) (lf 4093878293) (lf 4093878293)) (node (lf 105015642841239) (lf 138550948364346) (lf 105015642841239) (lf 105015642841239)) (lf 8781650092566125297862) (lf 15973843146))) (node (node (node (lf 73735) (lf 679987) (lf 73735) (lf 73735)) (node (lf 125906229436579) (lf 3383707) (lf 125906229436579) (lf 125906229436579)) (lf 11658900734477227884572) (lf 123709622509721)) (node (node (lf 3422724115) (lf 141304224686305) (lf 3422724115) (lf 3422724115)) (node (lf 1417261) (lf 14362402902) (lf 1417261) (lf 1417261)) (lf 1153025970829394080) (lf 69825364451415)) (node (node (lf 18143619768341) (lf 3457315) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282405043) (lf 98967321215016) (lf 12282405043) (lf 12282405043)) (lf 13893214411) (lf 6778806341)) (node (node (lf 4228128799) (lf 3391829) (lf 4228128799) (lf 4228128799)) (node (lf 66524279119913) (lf 126458065109076) (lf 66524279119913) (lf 66524279119913)) (lf 1728595) (lf 16175177901))) (node (node (node (lf 630801) (lf 8523833403) (lf 630801) (lf 630801)) (node (lf 88859811084653856798556166) (lf 11274616837) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 139100905971869) (lf 104576584825607806998102042)) (node (node (lf 46732801122323) (lf 3293443) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906349229) (lf 17046757502) (lf 15906349229) (lf 15906349229)) (lf 1613893) (lf 122610245099727)) (node (node (lf 119307817394313) (lf 3375413) (lf 119307817394313) (lf 119307817394313)) (node (lf 93089501971846011145191444) (lf 12080185396) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 14027432139) (lf 61029808136231)) (node (node (lf 14966579351) (lf 3318163) (lf 14966579351) (lf 14966579351)) (node (lf 16711622837) (lf 131956025983066) (lf 16711622837) (lf 16711622837)) (lf 14430134467) (lf 69826572574799))) (node (node (node (lf 1679533) (lf 139104060407996) (lf 1679533) (lf 1679533)) (node (lf 22542605918217) (lf 15033171973) (lf 22542605918217) (lf 22542605918217)) (lf 12819292335) (lf 123709890977997)) (node (node (lf 117110136348821) (lf 3326221) (lf 117110136348821) (lf 117110136348821)) (node (lf 11745452199) (lf 14362484822) (lf 11745452199) (lf 11745452199)) (lf 1026937276495052932) (lf 193520556818464)) (node (node (lf 102814874558611) (lf 3506491) (lf 102814874558611) (lf 102814874558611)) (node (lf 846777897163456660) (lf 123157516910646) (lf 846777897163456660) (lf 846777897163456660)) (lf 5302214727) (lf 8121016361)) (node (node (lf 15100813469) (lf 3195245) (lf 15100813469) (lf 15100813469)) (node (lf 34638576050203) (lf 136354877866086) (lf 34638576050203) (lf 34638576050203)) (lf 121510599237781) (lf 16040911023))))) (node (node (node (node (node (lf 548869) (lf 9372026984762097385646) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 3309935) (lf 2885984291) (lf 2885984291)) (node (lf 94905178124558541550665754) (lf 139654083887216) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 972894631594852500)) (node (node (lf 253959) (lf 1720444884832075838) (lf 253959) (lf 253959)) (node (lf 3825606697) (lf 15436128358) (lf 3825606697) (lf 3825606697)) (lf 105015911309487) (lf 121510733455517)) (node (node (lf 1237015) (lf 3293455) (lf 1237015) (lf 1237015)) (node (lf 16040583343) (lf 15301640209) (lf 16040583343) (lf 16040583343)) (lf 47834058006599) (lf 123710025212113)) (node (node (lf 120409073901723) (lf 3162431) (lf 120409073901723) (lf 120409073901723)) (node (lf 30239992635415) (lf 138550679928886) (lf 30239992635415) (lf 30239992635415)) (lf 7449862223) (lf 8121000009))) (node (node (node (lf 1597603) (lf 1153054011731837136) (lf 1597603) (lf 1597603)) (node (lf 55528894275619) (lf 3506553) (lf 55528894275619) (lf 55528894275619)) (lf 846779546229620890) (lf 122609976631447)) (node (node (lf 1187857) (lf 141304359002353) (lf 1187857) (lf 1187857)) (node (lf 32438613270563) (lf 12080021511) (lf 32438613270563) (lf 32438613270563)) (lf 17248542897) (lf 1826911)) (node (node (lf 118209782161559) (lf 3162395) (lf 118209782161559) (lf 118209782161559)) (node (lf 8855234388183685070992) (lf 10201137176) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 40136939708425) (lf 9445746397716005191840)) (node (node (lf 14832345243) (lf 3162443) (lf 14832345243) (lf 14832345243)) (node (lf 828762948696850582) (lf 15033172040) (lf 828762948696850582) (lf 828762948696850582)) (lf 62128917192781) (lf 1941613))) (node (node (node (lf 1237127) (lf 25233924152) (lf 1237127) (lf 1237127)) (node (lf 6641602578041397330052) (lf 3539327) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 103916399665325) (lf 136904298930329)) (node (node (lf 12013707411) (lf 17249018081) (lf 12013707411) (lf 12013707411)) (node (lf 7315365933) (lf 15301640199) (lf 7315365933) (lf 7315365933)) (lf 5033730115) (lf 69825364418591)) (node (node (lf 10330428900450345598984) (lf 3227943) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12282388643) (lf 117659019165736) (lf 12282388643) (lf 12282388643)) (lf 13893198019) (lf 6778560549)) (node (node (lf 4228112407) (lf 3359063) (lf 4228112407) (lf 4228112407)) (node (lf 101717107974313) (lf 119861129461846) (lf 101717107974313) (lf 101717107974313)) (lf 6107619411) (lf 16980484269))) (node (node (node (lf 630813) (lf 208915598884924) (lf 630813) (lf 630813)) (node (lf 100617059377319) (lf 12214902838) (lf 100617059377319) (lf 100617059377319)) (lf 69823216705591) (lf 121510733439131)) (node (node (lf 83417800140907063963435012) (lf 3482023) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449485359) (lf 12080021521) (lf 7449485359) (lf 7449485359)) (lf 55531042054213) (lf 140202699579599)) (node (node (lf 7969822190145161576584) (lf 3359031) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11363464596172608667668) (lf 125356405981236) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14832771277) (lf 130857387475110)) (node (node (lf 53328528793625) (lf 3473761) (lf 53328528793625) (lf 53328528793625)) (node (lf 16711622825) (lf 126458870415456) (lf 16711622825) (lf 16711622825)) (lf 1744981) (lf 16175194343)))) (node (node (node (node (lf 286739) (lf 7584211025) (lf 286739) (lf 286739)) (node (lf 6644129827) (lf 3482023) (lf 6644129827) (lf 6644129827)) (lf 105016045559979) (lf 52232641470487)) (node (node (lf 647199) (lf 14093884496544365527102) (lf 647199) (lf 647199)) (node (lf 92919941079177) (lf 16644087928) (lf 92919941079177) (lf 92919941079177)) (lf 140200551866527) (lf 139103322218709)) (node (node (lf 47830836387863) (lf 3227925) (lf 47830836387863) (lf 47830836387863)) (node (lf 62125695672361) (lf 16107044881) (lf 62125695672361) (lf 62125695672361)) (lf 98531217785703672605851654) (lf 141302345490649)) (node (node (lf 981886983952621714) (lf 3547567) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11437233557518980268054) (lf 117660227125306) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 16040730831) (lf 8121098281))) (node (node (node (lf 172037) (lf 1153054011731607728) (lf 172037) (lf 172037)) (node (lf 55528894341157) (lf 3391869) (lf 55528894341157) (lf 55528894341157)) (lf 33539064504349) (lf 972895731106496662)) (node (node (lf 663569) (lf 17249067257) (lf 663569) (lf 663569)) (node (lf 11745468587) (lf 12482723847) (lf 11745468587) (lf 11745468587)) (lf 17248526513) (lf 53332690034719)) (node (node (lf 118209782210711) (lf 3440925) (lf 118209782210711) (lf 118209782210711)) (node (lf 3557187619) (lf 123155503644696) (lf 3557187619) (lf 3557187619)) (lf 44535120437257) (lf 6913040483)) (node (node (lf 12684861589) (lf 3342667) (lf 12684861589) (lf 12684861589)) (node (lf 31339772813353) (lf 16643981384) (lf 31339772813353) (lf 31339772813353)) (lf 101553901350691461298487312) (lf 68727060930605))) (node (node (node (lf 40134926082057) (lf 140754200232120) (lf 40134926082057) (lf 40134926082057)) (node (lf 1368103) (lf 1106053) (lf 1368103) (lf 1368103)) (lf 139100906021021) (lf 1117015867454570648)) (node (node (lf 14161207443) (lf 3187075) (lf 14161207443) (lf 14161207443)) (node (lf 12684992683) (lf 16107044871) (lf 12684992683) (lf 12684992683)) (lf 6644392003) (lf 140202833862875)) (node (node (lf 101715094462613) (lf 3457321) (lf 101715094462613) (lf 101715094462613)) (node (lf 6863008549520194945170) (lf 126455112319016) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1679437) (lf 15839568036)) (node (node (lf 10805829783) (lf 3490135) (lf 10805829783) (lf 10805829783)) (node (lf 12416639129) (lf 131955757547606) (lf 12416639129) (lf 12416639129)) (lf 6107586579) (lf 139104396091597))) (node (node (node (lf 1417361) (lf 141304224653533) (lf 1417361) (lf 1417361)) (node (lf 127005338427555) (lf 1089608) (lf 127005338427555) (lf 127005338427555)) (lf 69823216672799) (lf 120410684874907)) (node (node (lf 117108257235091) (lf 3178761) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243495) (lf 12482723857) (lf 4228243495) (lf 4228243495)) (lf 97926681115943859833552900) (lf 9371954918371161194654)) (node (node (lf 50031738740763) (lf 3506487) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916265447589) (lf 138550545711156) (lf 103916265447589) (lf 103916265447589)) (lf 15906611405) (lf 8121016421)) (node (node (lf 10805829789) (lf 3228003) (lf 10805829789) (lf 10805829789)) (node (lf 1531963) (lf 139653010145376) (lf 1531963) (lf 1531963)) (lf 1531270608053633044) (lf 140203907735783)))) (node (node (node (node (lf 1204357) (lf 132507192107217) (lf 1204357) (lf 1204357)) (node (lf 12013838499) (lf 3506547) (lf 12013838499) (lf 12013838499)) (lf 103916399583387) (lf 1540282755446358038)) (node (node (lf 1695889) (lf 140203773386943) (lf 1695889) (lf 1695889)) (node (lf 828759099802173604) (lf 17046741118) (lf 828759099802173604) (lf 828759099802173604)) (lf 12819341497) (lf 139103053717709)) (node (node (lf 84022336846697872777953286) (lf 3227927) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879702701) (lf 16912449553) (lf 11879702701) (lf 11879702701)) (lf 127008023044291) (lf 123709890961617)) (node (node (lf 4093878299) (lf 3342661) (lf 4093878299) (lf 4093878299)) (node (lf 105015777091751) (lf 126456320278586) (lf 105015777091751) (lf 105015777091751)) (lf 14966972615) (lf 16040960171))) (node (node (node (lf 1220741) (lf 1007667) (lf 1220741) (lf 1220741)) (node (lf 125905424130211) (lf 3506557) (lf 125905424130211) (lf 125905424130211)) (lf 68723570810925) (lf 136903762043093)) (node (node (lf 1712273) (lf 141304224751857) (lf 1712273) (lf 1712273)) (node (lf 12550791339) (lf 14227767303) (lf 12550791339) (lf 12550791339)) (lf 855787295642878112) (lf 69825498701903)) (node (node (lf 7896026205551489900678) (lf 3277089) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3691405331) (lf 136349643374616) (lf 3691405331) (lf 3691405331)) (lf 1486230763086635074) (lf 6913024035)) (node (node (lf 1302559) (lf 3342673) (lf 1302559) (lf 1302559)) (node (lf 66524279136297) (lf 119860995244116) (lf 66524279136297) (lf 66524279136297)) (lf 1008921229322190992) (lf 16175177957))) (node (node (node (lf 756683911430455428) (lf 8389615707) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 56628540137507) (lf 1187973) (lf 56628540137507) (lf 56628540137507)) (lf 16980091053) (lf 12765696389844703002650)) (node (node (lf 1220629) (lf 3252619) (lf 1220629) (lf 1220629)) (node (lf 15906250925) (lf 16912449543) (lf 15906250925) (lf 15906250925)) (lf 13624729795) (lf 123710025162911)) (node (node (lf 88520954912905) (lf 3457325) (lf 88520954912905) (lf 88520954912905)) (node (lf 33538930286613) (lf 139649252048936) (lf 33538930286613) (lf 33538930286613)) (lf 5436448837) (lf 1892455)) (node (node (lf 12819095707) (lf 3440987) (lf 12819095707) (lf 12819095707)) (node (lf 136901614297241) (lf 123159932829786) (lf 136901614297241) (lf 136901614297241)) (lf 14295916739) (lf 9298240007367613317292))) (node (node (node (lf 1679493) (lf 140754468831420) (lf 1679493) (lf 1679493)) (node (lf 8486285992611741450374) (lf 14362386518) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12819325103) (lf 990912328639266970)) (node (node (lf 99516339658901) (lf 3244301) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702695) (lf 14227767313) (lf 11879702695) (lf 11879702695)) (lf 125908377247941) (lf 1843297)) (node (node (lf 87421711769747) (lf 3359035) (lf 87421711769747) (lf 87421711769747)) (node (lf 846777897163571348) (lf 116560447045686) (lf 846777897163571348) (lf 846777897163571348)) (lf 5436465223) (lf 7584145481)) (node (node (lf 15100813471) (lf 3408231) (lf 15100813471) (lf 15100813471)) (node (lf 33539064487963) (lf 138553766936676) (lf 33539064487963) (lf 33539064487963)) (lf 121510330785989) (lf 140203907735727)))) (node (node (node (node (lf 1335431) (lf 132507191877809) (lf 1335431) (lf 1335431)) (node (lf 801734203301724323) (lf 3408249) (lf 801734203301724323) (lf 801734203301724323)) (lf 102816351084699) (lf 119311441748167)) (node (node (lf 1433759) (lf 1153061708313116862) (lf 1433759) (lf 1433759)) (node (lf 828759099802157192) (lf 10200743943) (lf 828759099802157192) (lf 828759099802157192)) (lf 12819308721) (lf 9298167940976811344028)) (node (node (lf 100615582834835) (lf 3408153) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879686313) (lf 92369177608216) (lf 11879686313) (lf 11879686313)) (lf 1035945575865442438) (lf 141302345474209)) (node (node (lf 10478020867438799962132) (lf 3375433) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 100617327796375) (lf 139650460008506) (lf 100617327796375) (lf 100617327796375)) (lf 1712209) (lf 15973843114))) (node (node (node (lf 188423) (lf 1666398938913718322) (lf 188423) (lf 188423)) (node (lf 99517413531813) (lf 3408255) (lf 99517413531813) (lf 99517413531813)) (lf 12685107381) (lf 136903762043033)) (node (node (lf 1812127763) (lf 17249050865) (lf 1812127763) (lf 1812127763)) (node (lf 3020251173) (lf 14630469639) (lf 3020251173) (lf 3020251173)) (lf 1153025970560958624) (lf 52232909938719)) (node (node (lf 31338296188951) (lf 3178789) (lf 31338296188951) (lf 31338296188951)) (node (lf 12550840499) (lf 100066832859176) (lf 12550840499) (lf 12550840499)) (lf 120410282221763) (lf 6778806309)) (node (node (lf 6375612447) (lf 3424597) (lf 6375612447) (lf 6375612447)) (node (lf 66524279119897) (lf 131955623329876) (lf 66524279119897) (lf 66524279119897)) (lf 5839167571) (lf 16980484325))) (node (node (node (lf 237573) (lf 8255135803) (lf 237573) (lf 237573)) (node (lf 88859811120682653817520134) (lf 11275378728) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 9298010295745849426076) (lf 122610379350227)) (node (node (lf 29139004497941) (lf 3326211) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488486564) (lf 10200743953) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 46734143692867) (lf 140202699612375)) (node (node (lf 6789122479188201341064) (lf 3391797) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363464596172608782372) (lf 116560312827956) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 13758980293) (lf 13208364209366475784230)) (node (node (lf 14966841503) (lf 3342687) (lf 14966841503) (lf 14966841503)) (node (lf 101716973658265) (lf 136354072559706) (lf 101716973658265) (lf 101716973658265)) (lf 14430134419) (lf 69826572574767))) (node (node (node (lf 918828892453732484) (lf 1153060608667254972) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 2751782949) (lf 15033475168) (lf 2751782949) (lf 2751782949)) (lf 12819292319) (lf 139103322218715)) (node (node (lf 6641530511650192507012) (lf 3162383) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226795) (lf 14630469649) (lf 12819226795) (lf 12819226795)) (lf 8412670172895966150788) (lf 1585320401457250336)) (node (node (lf 120407060603027) (lf 3522875) (lf 120407060603027) (lf 120407060603027)) (node (lf 1499191) (lf 125356540198966) (lf 1499191) (lf 1499191)) (lf 6375989323) (lf 6912811049)) (node (node (lf 15100813465) (lf 3309933) (lf 15100813465) (lf 15100813465)) (node (lf 67624193450011) (lf 138553901154406) (lf 67624193450011) (lf 67624193450011)) (lf 119311307415701) (lf 17114718415))))) (node (node (node (node (node (lf 155655) (lf 1974385) (lf 155655) (lf 155655)) (node (lf 6644080675) (lf 3342703) (lf 6644080675) (lf 6644080675)) (node (lf 94905178115550791936065562) (lf 138555109113976) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 990909030104334484)) (node (node (lf 385031) (lf 1720444884831944766) (lf 385031) (lf 385031)) (node (lf 89462576903014139050622984) (lf 16107044869) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 105015911309471) (lf 139103053766861)) (node (node (lf 30238247673875) (lf 3326223) (lf 30238247673875) (lf 30238247673875)) (node (lf 8781505959783715651750) (lf 15302008932) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630687899719) (lf 141302345490653)) (node (node (lf 120409073868947) (lf 3277119) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638307581975) (lf 139650191573046) (lf 34638307581975) (lf 34638307581975)) (lf 14027448523) (lf 8120999977))) (node (node (node (lf 873787397950718084) (lf 1153054011731837104) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29140078370853) (lf 3187075) (lf 29140078370853) (lf 29140078370853)) (lf 855786745484361882) (lf 122609976533143)) (node (node (lf 139273) (lf 17249067261) (lf 139273) (lf 139273)) (node (lf 10994520702001000833058) (lf 12080701492) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12685090993) (lf 53332690034775)) (node (node (lf 100615985488019) (lf 3195163) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466419) (lf 116558433779736) (lf 1466419) (lf 1466419)) (lf 5436416071) (lf 9445746397716005126304)) (node (node (lf 10805813397) (lf 3195211) (lf 10805813397) (lf 10805813397)) (node (lf 855785096552431766) (lf 15301640264) (lf 855785096552431766) (lf 855785096552431766)) (lf 62128917192777) (lf 68727060930661))) (node (node (node (lf 1368199) (lf 141303956054201) (lf 1368199) (lf 1368199)) (node (lf 8412490009117514285188) (lf 57349) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 103916399665309) (lf 1117015867454570708)) (node (node (lf 14161191059) (lf 17248952545) (lf 14161191059) (lf 14161191059)) (node (lf 90673421238059478307651620) (lf 15301927012) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 6644342851) (lf 105784551419033653416149022)) (node (node (lf 10330428900450345582600) (lf 3260711) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12282388627) (lf 119858042454056) (lf 12282388627) (lf 12282388627)) (lf 14698537163) (lf 13134568224772871192612)) (node (node (lf 6375596055) (lf 3408215) (lf 6375596055) (lf 6375596055)) (node (lf 101717107974297) (lf 123159664394326) (lf 101717107974297) (lf 101717107974297)) (lf 5839151171) (lf 139104396091621))) (node (node (node (lf 630829) (lf 1711436586065690684) (lf 630829) (lf 630829)) (node (lf 127005338443943) (lf 12482723845) (lf 127005338443943) (lf 127005338443943)) (lf 69823216705583) (lf 121510733373595)) (node (node (lf 83418980732527781374738436) (lf 3514795) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3154468903) (lf 12080783412) (lf 3154468903) (lf 3154468903)) (lf 55531042086981) (lf 140202699579551)) (node (node (lf 7969822190145161560200) (lf 3408183) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103916265447603) (lf 126455917625396) (lf 103916265447603) (lf 103916265447603)) (lf 15906513101) (lf 15503769766)) (node (node (lf 53328528777241) (lf 3490145) (lf 53328528777241) (lf 53328528777241)) (node (lf 16711622809) (lf 131956428636256) (lf 16711622809) (lf 16711622809)) (lf 186922681647172) (lf 17114734831)))) (node (node (node (node (lf 548883) (lf 7584210993) (lf 548883) (lf 548883)) (node (lf 87650737709102135901454371) (lf 3359091) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 105016045559963) (lf 47834326425623)) (node (node (lf 9961593105864873607174) (lf 141304358887647) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 97318121824393) (lf 16912449541) (lf 97318121824393) (lf 97318121824393)) (lf 140200551833775) (lf 123709890928797)) (node (node (lf 47832447000599) (lf 3277077) (lf 47832447000599) (lf 47832447000599)) (node (lf 11215841098488869093392) (lf 16107315312) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 98531217821735768159698950) (lf 123710025179297)) (node (node (lf 1286173) (lf 3178821) (lf 1286173) (lf 1286173)) (node (lf 11437260579666835849238) (lf 119859250413626) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 13893198023) (lf 7583899689))) (node (node (node (lf 303109) (lf 1153054011597390000) (lf 303109) (lf 303109)) (node (lf 88255274378863047984037892) (lf 3416479) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723570860085) (lf 999917878962077846)) (node (node (lf 1187977) (lf 141304358904033) (lf 1187977) (lf 1187977)) (node (lf 11611234467) (lf 12483354682) (lf 11611234467) (lf 11611234467)) (lf 17248526497) (lf 53332690001999)) (node (node (lf 6715326495144419672198) (lf 3178785) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3557187603) (lf 125354526933016) (lf 3557187603) (lf 3557187603)) (lf 4899512329) (lf 6778806339)) (node (node (lf 14832345237) (lf 3178833) (lf 14832345237) (lf 14832345237)) (node (lf 31339772813337) (lf 16912449608) (lf 31339772813337) (lf 31339772813337)) (lf 132505178595533) (lf 68726792429645))) (node (node (node (lf 79791760533807327459983364) (lf 16711876792) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 30239321546787) (lf 139269) (lf 30239321546787) (lf 30239321546787)) (lf 12685058221) (lf 1117015867454554264)) (node (node (lf 12013756563) (lf 3195139) (lf 12013756563) (lf 12013756563)) (node (lf 15906218155) (lf 16107233392) (lf 15906218155) (lf 15906218155)) (lf 13356277955) (lf 123710025195679)) (node (node (lf 119307817394327) (lf 3195179) (lf 119307817394327) (lf 119307817394327)) (node (lf 1482805) (lf 131952670539816) (lf 1482805) (lf 1482805)) (lf 5436448843) (lf 15369535652)) (node (node (lf 12819112095) (lf 3539287) (lf 12819112095) (lf 12819112095)) (node (lf 16711622839) (lf 136353804124246) (lf 16711622839) (lf 16711622839)) (lf 102157552558725185994768402) (lf 139104396091565))) (node (node (node (lf 1679505) (lf 141304224522429) (lf 1679505) (lf 1679505)) (node (lf 127005875298467) (lf 14227767301) (lf 127005875298467) (lf 127005875298467)) (lf 11732412989545260630046) (lf 999920078253867210)) (node (node (lf 99516339626131) (lf 3227913) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468967) (lf 12483436602) (lf 7449468967) (lf 7449468967)) (lf 117111747289283) (lf 9371954918371161129118)) (node (node (lf 50031738707987) (lf 3522871) (lf 50031738707987) (lf 50031738707987)) (node (lf 101716973625493) (lf 139650057355316) (lf 101716973625493) (lf 101716973625493)) (lf 8707854109071898132676) (lf 6913040457)) (node (node (lf 123705863954589) (lf 3342691) (lf 123705863954589) (lf 123705863954589)) (node (lf 34638710399027) (lf 126459138850916) (lf 34638710399027) (lf 34638710399027)) (lf 186922681532436) (lf 132507192058063)))) (node (node (node (node (lf 1335429) (lf 132507192107185) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 3539315) (lf 11476983971) (lf 11476983971)) (lf 105015911276715) (lf 1540278906820018198)) (node (node (lf 1302663) (lf 140754603065566) (lf 1302663) (lf 1302663)) (node (lf 792726454291169416) (lf 139271) (lf 792726454291169416) (lf 792726454291169416)) (lf 12819341489) (lf 139103053717661)) (node (node (lf 84023517438318590189256710) (lf 3277079) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879702697) (lf 16912621692) (lf 11879702697) (lf 11879702697)) (lf 127008023109831) (lf 141302345474265)) (node (node (lf 2214830101) (lf 3162439) (lf 2214830101) (lf 2214830101)) (node (lf 101717107859607) (lf 131953878499386) (lf 101717107859607) (lf 101717107859607)) (lf 16040714439) (lf 15906463915))) (node (node (node (lf 1351813) (lf 811091) (lf 1351813) (lf 1351813)) (node (lf 99517413499043) (lf 3539325) (lf 99517413499043) (lf 99517413499043)) (lf 68723570810909) (lf 119311441764505)) (node (node (lf 1543675923) (lf 141304224751841) (lf 1543675923) (lf 1543675923)) (node (lf 12550758563) (lf 14228185172) (lf 12550758563) (lf 12550758563)) (lf 1153025970829459632) (lf 69825498701855)) (node (node (lf 7896026205551422750854) (lf 3293473) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959840803) (lf 138548666662936) (lf 3959840803) (lf 3959840803)) (lf 113813212455107) (lf 13060754226330580041762)) (node (node (lf 2214846491) (lf 3277139) (lf 2214846491) (lf 2214846491)) (node (lf 66524279136281) (lf 123159530176596) (lf 66524279136281) (lf 66524279136281)) (lf 1080978823360118928) (lf 16980517101))) (node (node (node (lf 237585) (lf 8389615675) (lf 237585) (lf 237585)) (node (lf 56628540203047) (lf 10200743941) (lf 56628540203047) (lf 56628540203047)) (lf 16980091037) (lf 12765696389844702937114)) (node (node (lf 29138736029715) (lf 3260675) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992677) (lf 16912539772) (lf 12684992677) (lf 12684992677)) (lf 14161600707) (lf 140202833862863)) (node (node (lf 119307817394325) (lf 3178801) (lf 119307817394325) (lf 119307817394325)) (node (lf 31339638464533) (lf 100067638165556) (lf 31339638464533) (lf 31339638464533)) (lf 7315529805) (lf 7449927751)) (node (node (lf 14966579355) (lf 3490139) (lf 14966579355) (lf 14966579355)) (node (lf 12416622761) (lf 125358956118106) (lf 12416622761) (lf 12416622761)) (lf 14295916691) (lf 1957999))) (node (node (node (lf 1417373) (lf 140754468700348) (lf 1417373) (lf 1417373)) (node (lf 8486322024707295297670) (lf 14630469637) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12819325087) (lf 999919527894007962)) (node (node (lf 117108525703317) (lf 3260685) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819243183) (lf 14228267092) (lf 12819243183) (lf 12819243183)) (lf 954875284410613892) (lf 53332689952801)) (node (node (lf 102815008792731) (lf 3391803) (lf 102815008792731) (lf 102815008792731)) (node (lf 828761849185206420) (lf 117659958689846) (lf 828761849185206420) (lf 828761849185206420)) (lf 6376005711) (lf 7584145449)) (node (node (lf 10805813401) (lf 3424615) (lf 10805813401) (lf 10805813401)) (node (lf 33539064422427) (lf 139653278580836) (lf 33539064422427) (lf 33539064422427)) (lf 121510330785941) (lf 17114718439)))) (node (node (node (node (lf 1597575) (lf 141303419347153) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 3424633) (lf 1351717) (lf 1351717)) (lf 855787295844221098) (lf 122610110881991)) (node (node (lf 1695903) (lf 1153061708313116862) (lf 1695903) (lf 1695903)) (node (lf 1400875) (lf 10201653272) (lf 1400875) (lf 1400875)) (lf 12819308705) (lf 9298167940976811278492)) (node (node (lf 118207768879251) (lf 3424537) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030833321) (lf 98966247473176) (lf 132503030833321) (lf 132503030833321)) (lf 8486466157489704943750) (lf 123709622460577)) (node (node (lf 10805813403) (lf 3408201) (lf 10805813403) (lf 10805813403)) (node (lf 105015642742935) (lf 14227767368) (lf 105015642742935) (lf 105015642742935)) (lf 53331750412361) (lf 130857723052202))) (node (node (node (lf 319495) (lf 1728691) (lf 319495) (lf 319495)) (node (lf 125905692598437) (lf 3441023) (lf 125905692598437) (lf 125905692598437)) (lf 12685107373) (lf 136904298930389)) (node (node (lf 5570224147) (lf 17249050849) (lf 5570224147) (lf 5570224147)) (node (lf 7315234859) (lf 14630838362) (lf 7315234859) (lf 7315234859)) (lf 1153024871049330848) (lf 69825364451407)) (node (node (lf 10330320810210796666888) (lf 3195173) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12148170915) (lf 102265856147496) (lf 12148170915) (lf 12148170915)) (lf 13758980291) (lf 59930162520133)) (node (node (lf 2080595991) (lf 3473749) (lf 2080595991) (lf 2080595991)) (node (lf 66524279021593) (lf 136353669906516) (lf 66524279021593) (lf 66524279021593)) (lf 6107603027) (lf 15906676941))) (node (node (node (lf 368645) (lf 2072701) (lf 368645) (lf 368645)) (node (lf 96218610196643) (lf 12080021509) (lf 96218610196643) (lf 96218610196643)) (lf 1564735) (lf 122610379350219)) (node (node (lf 46731190542357) (lf 3350935) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 10201735192) (lf 1433647) (lf 1433647)) (lf 46734412128323) (lf 122610245099679)) (node (node (lf 7969714099905612644488) (lf 3424565) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11363464596172608782356) (lf 117659824472116) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14832738507) (lf 131407143297191)) (node (node (lf 8191210140627843104918) (lf 3375457) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136901614280873) (lf 138553095848026) (lf 136901614280873) (lf 136901614280873)) (lf 14698569923) (lf 69826438291535))) (node (node (node (lf 253969) (lf 2089087) (lf 253969) (lf 253969)) (node (lf 3288670245) (lf 15301640197) (lf 3288670245) (lf 3288670245)) (lf 17114325175) (lf 123709890977949)) (node (node (lf 7822122132367603810436) (lf 3211535) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452267) (lf 14630920282) (lf 16040452267) (lf 16040452267)) (lf 1026937276964839556) (lf 1585320401457250336)) (node (node (lf 120409073885339) (lf 3178813) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638441930775) (lf 126456051843126) (lf 34638441930775) (lf 34638441930775)) (lf 7449731147) (lf 8121098341)) (node (node (lf 8264866511433774596240) (lf 3342701) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 32439015923739) (lf 139653412798566) (lf 32439015923739) (lf 32439015923739)) (lf 121510330671253) (lf 17114718383))))))
set_option maxRecDepth 524288 in
private def p2470377 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x9341298a8314d61e3c5438ce38fca1d8a670c3f71095337e65e8cdd99a2297a66dc17110ba05ca66cc8eb12e9335e2b88cd699ab0d0c66a83a899af294452483cf074e11f423d80a299ab29445248487090a028a669c8a710e533461958401805e00b41b043fb879e21321fbc3db06c2297a1adc7bd10e90a9e153877d14d50a9e0df82e7054e10041fb83ff07f60d6a667c9c9144228fa1adca83049a04f4017802d19922a2c535878f150e1d8c3eb87ed1526221451c88eb12b60d6c52f8ccd87b6332e461884a99931e445354cc79202266650c8998998b023c66288fe8d73171435c850b0c213316468894f0551330e2df85ea99831fb44164c8d991a257265fc453097d254649588d912a20aa265ec33b07920e9265dc8c1109132e62298874854f017c02e8003000205c4153892b196f280c4a84cb5865610bc1ae4cb38ad201f2658c7ab0f5a01a2657c0f30c0532562af8c94995b174431a862a99571d3c3a6856b0f9601f2654c74f0e9a15ac27b4c9d8b2e3272653c8030b2e028a652c2b70f45328e1828ca18fde028a64fc7e50f45327618280a2993722a444b4c998a920adc0134c9787520e841ea8130992b15844394c93907e104c3384c918fe6323e4528896991b28bc50e4c8b8226044412b4c77965a03845b149f9941a27e263ac0d50bd1313e6278c7517d9316e065884098a3123437388a0989f31dc5f58c5b189e0ad415b82b116062b0c53e885918a22f542a485470a82316401380a300fa061c1a58689191131d623c8c4f18b631dc5f5879918e931de62d8c4f056a0adc1588b03158629f4429885517da2f542a485470a82316401380a300fa31dc0c3834b091a06c42104c89884207743384c7798b6313c15a82b716062b0c53e885310aa2fb45ea854918da009c631c1870ce1316e62782b7158629f46318c5b107e31645ea885917da31dc23c8420990f043c1c54c8589ca179a641c253071132065968c7f821e31f60708c7b8c2a17a463ccc67138931de53e8ac3189e0adc62d8c5917aa21545f58c7710b22fb420d8c7498ef29f45618c4f056e316c62c8bd510aa2fac42c8bed18c631da638c56d0f35316e6278c5b18df10744204c5b98f2313c6318c5b0cee2f5442c8bed10aa2fac6378c7110da11e444e4c7198c6316c33b8bd510b22fb442a8c7117d531e66278c6318b619dc5ea885917da21545f58c778f2a31c6453887498df31bc43d87951141316e6318c4f056a0adc1588c5b17aa216442a8bed17d631cc6388c77112621da63bcc4f05620adc15a8c5b17aa21545f58c6310b22fb46398c75914e2262639c795111e21d2638c79b10da2264637c4171081316e5818ac314fa19d46368bed10a62fac62d868900f9318e62782b5056e2c0c5618a7d082a318c5f6844317d621545ea8c590cee31b637186e1014531ae470895d06bd31a606d85e898cf23ac4dc4c6591d627143084c41802608b46204c63989e105415b82b116062b0c53e885310b22fac5ea844d00fa316e343867518b317842ef802698a71a1c03e4c4f989e2c0c5618a7d18a62fb46318c4d0f463164212842306920d2c62d802698b32b0c5818c5317da318c62687a30f3a313c53e8c5f18b22fac42a8bd50a8e028c2458c57084d318e6298bed189e2c0c5618a7d091a108c213883f06920d2c0138c590f42317c5f5885517aa1b8c33b4c5f889a30ea62ccb0314fa152429f8bd510aa2fac226844b00f9314e6278b03158629f4429885917d62f54629854918a2109462bc3490696009a628c85317d611346284c538f4230ec2268689084a20fc33a4c4f96062b0c53e8c4f0346314c0c28c55189a2fb44298c5117d630ec3d04c558f3a1e8c16d856100f9314e62a8c4f989e061c1a58bd5083e216423c8bec989f2c0c5618a7d18a606140bf8c4f004e0d2420f8c570f3a1e8c61d854717d6028c4298c5898a7317c0c581a517aa21545f58c5317d221ec3db87bd18c32f9c3bf8be298bf2f5442a8beb10b22fb46298be914fa2c0c0bb8c3b0f3a1f9c3fb8c5d97ce1dcc5f24c5394fa2b0c62f83490832009c6278bd518ba216442a81d717da314c5f54c4f96062b0c53e818502fe311c2a48c3b0f462fac4298c4e98bf29f45618b03083e075462b879d0f46158462d802718ba05fc2a3807d01460b64180821c98bb2f540c5885910aa06945f68beb114621da62dcb03158615242a28bd50146216462cc48b17d9315e0ea8b03158629f418280a30ffa164c5f687a110a621645f58bd502fe30ea62acbd510aa110c5f54c539146226a628cb0314fa214c42c8beb17aa112c2a0807c989f2fb4626c7ff0ffa028a625c8ff189301a446888f29197232c0094c478a921e82622c0e31887004c620c0691196289c4784c3f944e232a61eca3b12c930ee3e287c300f930e62a386e10cdd30de19e843d084130d62328884986713945d24c318a86136212bc25504ae30be009808f119e28a447f4c2d91a230ae47f808e98532184613c8e314613096268879a9847176c2ee80269843098c3b34c1f824a18b260ec2690ecd306e2798604983320fc2ea85d701f2009c1198376982f09043a74c1596ce1dcc5b44c1397761dcc5de4c1198222fcc5fd876b180130466088bef0ee62fc2608c76d0efe2fe2607c189002a01f2606c035018606840c4809100f9) (ReplayFast.packedGroup 6 0x297c1b0896111ce27046618d469ac722b46afc3e5109535764938a291225353e407845f027a06fc082805d005e00b40008a471516353c53181191a4a244c52f88d1124e05c41fc8d189a9f2a2c1c18cf3151600bc0168d4f1a35355e3f688989a9f2a2c22f81e102d2357422f81691abe0f5c6ab84b908a6353a6b0c69510e5357654984651ab9357e1f98d5d986e299a6adca5114921b740ef8c4d114135665178a2c9aaf229c6a7c845151e353650e88e1145a21926a5c6391a672314424489f99de256a407ca73113e2a2c001813d037e041402e8001148e34cc53181191222244c48a88cd11a223544978957124e24040b8880f02e535261e98d4c928f35246a7480f80be0174527802f005a00ac4a38a5b1a962a0c0f58d5515261aac6ab8a5f06560d844ad895d11d6238451c894b111a0a1c40782e50621355e6aa8a9314a22924527802f005600a45238cbd1a4a09c4137847d1846028c2b88517011e18b431a8a6f198626e44dd88eb11c228e44a5888d05ca0a1a6aac3cf115a11fc1d183a7107e09c412e4d4b94b604e402f8a4f005e00b401587551a9e2a4c6a58a7b0d56355452f832b06c2256c4ae88eb11c228e44a5888d050e1f643f083109aab0f3c5248029067632f4692830104ea0084108837306ee114424d80ff1aa718d44264d4b805e00b431c8d5114be0cac1b0895b11d628e46a588489aa30f244274d4f83c229241e788ad08fe0e8c1d384bd068a0bd413a494787a6251c5418d4d84d20e9467685151839251e02e8a4f005e00b45238d49152607ac3558d4d14be0cac1b0895b11d628e444687df128d35365288a49149e00a45238cbd1a4a0994130847d1846028c2b8808f0fc2223451c88eb1372330c5378cad0c6a16543164cc3806200b46614d4b918222143ec8a869a930f4c68f4d4794de351631a88489a6734e452f8d3314b60f6c42588c314d61e3c5434d438c6a213a6a0c8ad1a7f0f6c4254d3d8ba218b2699cd3914be00c401683df19fa34cc4258635152629bc46188b9150e2a3c2f789b9137a23ac4718a391462221469dc80910c134e6017802d06520d8469bc3891a6b30f44ad4d3387be347e456884a9a3b11e461b489f800604f40df810500ba0004523889f14c60464489891511a22354493890102e2347c68e8a829a631aac4434d2f8d4a18aa68ecd1d19e5349619d83c3074534761348d0d14be0cac017802d04d2347268fcd1f1a431dec52d4d1f83c20f2c4a18a9308fe1dcc5438323116212f244fc89f19e7332452d4cd58dbe18c24a1ca4f148e211450d88eb1472221c4428585128d227e44f832706520cc452f8a6707ae10f41b9824114fe1e14535489f87121ae66968964854f0c8c25f425d94a2292412e86e50dce028a12eca51149218c428b875f0146120c44f42598fae1d8a001c13d037e041412682a704ba043c53180030d7209646798a8a84b320d45318a5b049a347a001ca6314b6093402e80030002291c22f82ed04b2250c468892702e20fe41f983a707a62a2c0178d0d14be251668b835c8d7304140df813d054e09740878a630c16296c12681e1027200bc0168cd515160f4c65e83a7074a297c19383431096299c4a283650d72256c54188eb0ec628e43eb8891110a2a4a66ac105037e04f4153825d021e298c52d8d25064e093402e8a4f0002291c68683a914be0cac533817119aa122449385711526234447f8845011e286c1778d209a4b04f4153825d021e3492696c8eb1a57286c4224d2594c6296c12681051a3f00bc0168d1d9a1a346a67fc7e7112d33c62a48676928b29440148429085e2a3c45c884d10ea21dc25f856d063a01f434986970c911ae602e8a4f005e00b40018001148e0d944ad88eb12ea271420182e704b2250c4a288d111aa249c48081730d72023a4a3c7e1011d23a6474896284bb0a9c52d824d027a06fc082805d000600045238cff14c6046448989171a1a234446c8a5f124e251c0b8817304b20974195885d05ce347c5458cf119a133fe53982a714b604f40b48105070a3474545824d1a4a33fc5414d2987ca349e191829a99ff04e45248a510052014c0f083e505360c5c67f4d2587ca212c4618a870eea29aa68eca5b049a3474541876314d61e2c3f28a869a4734544dd4d2191d628e44424d1f849a3476017802d0ee61db45438a7f064633e468dca5f1a330d8468bc95d1a2b2384689ca1d1089344622a807c9a1f33dc4224d0d86760f141d24d0b8bd6342647389c099eb22b445c8cf49a0f0d84682c9c11a0727a44b04d01945e26ea67fca511492213c4258767094a145c30f81df014533f61ef884e99f7216c5494cf987ae090414a4cf7943633be51d8a3899bf1b743184cd792a205ca153c24d027a04141538cd7021e298c6778a8b19e6337a67aca9310a62a3a679c3cf074a212c1a188b914ce215c5474cdf849a337c5338343079e0e9266fccdf19e3256c4758975197a297c19583cf074e117c4258403117210bc5474cef849a1e343bd8a8719c62a0a676ca49005233ae1a38345004d339650c894499af0a9c126813d037e041402e8a4f0002291c6648a8b19ca298c08c8cbd1226245452f88d111aa249c480817102e60cac668885d12b623ac4ba8cd7011e0bb4201842f151e33a645c8ce7879e212a66bca63049a332466b8a8a99cb)) (q (ReplayFast.packedGroup 6 0x22246a4cd491a1b0efc1de8a5b14be34346e0c2691b3e2a0a6dfc6e51b7b200444b4dbb8a6229aa6cfc77914d53526016802b1b3d222602e81bf0002291c1c2837d0232244c468892702e605c45398003020a2a2c444845f07e6326452f8d6507560ee452d8d491506212c46288ad118629ec5498a870d561f6437d8db9910636de67789de9acb00bc016802b028e0d9446acd9512392226545805d037e0004523838506fa046448988d1124e05cc0b8891511aa24045398003020a35941d58889109536d62b985349b670c040514db18bde169c4de87011b5f238c4f14889949e291c46288ad118629ec5498a870d561bec4ef88eb147222246d6c7db0fba023a633cc6714713596018802d0056051c48e891f11c2238c4ae89bb13c6334452f8c991aca0fbc31a8dab8bde29ba6b2c47f118a2a4c53d86ab0df50fbe1e4884c870b29cc00181bf005a00ac531838506fe0e0c6b283ee9b5324844738a251089369e2bc88829b370f6c4264d65805a00ac6b28d9f15153656517895c9acb0174527802d0056000452388c5115a29ec549846b08ca05c449388d111fe023c35a8d65147223ac48d8146870b000c016802b1b3636541c0838507df051c48e892111c2239c4ae8a2519c20fba6a3c4531a8d3386017802d19c13696364862a87ef00bc01683f7109936566cd800302d204146ca83ab076e212c5454d95805a00ac0a3891b11d625941c483290662297c5338d951a3a2a4a6d1c7cf00f9366e00181bf005a00ac6cd8381028e246c49088eb11ce28e45128da314f6369454988ad07dd369602e8a4f0002291c44388850d6a1aac1778d929b4723141f74d9b80060414016802b1b362a4c4568da195160edc6cfc845028e28946cec9e91241366e018802d1b2a0ecc1d783b714b6297c54588c51172230c53d8a8f150e366c53785ef137226ec4de88eb11c2238c51c89e114622214380880b10c1366e31a8cfc9b2b00c4016802b028e246c48e892111d623844738965147226ec5128d949b33238c50f4925944e24926cbc8870b0a22126cac88707122114352883b151617ac6568a6e9b27023c0b988ff07fb28a449343ef908a2a2a001c1bf02d2041409e800307fa043c53183ef18db31b423f84731526362e42d8a6698db29445248d8b151e215442b885314ee299c5498343084e35fc44d83a905f631b26c5ca511492336c533885b10ba2a4c53b88a71132226c3ff8c6c99b70d0c6c54ca380ba000466d43ef94c607846518a7b07de117c23f8a930d62363c54583cf19d22a3c4438a3911d6256c4258d67879e11cc53388c309362a1c0178cb514be0cec65e83731b26359c52d4d9384d20904541876b14fd36466c0895a9b1f1ac46c343ef94c600bc01683ef15160f3c64c83a314be0c9c1a18a671afa2a3c21783611b1b257c4718a3110c936162a486749afb22e442543ef94c600bc016802b108a287451188e111ca25744a683ef1a4a297c1b28429097212ec1e583091af10fbe5318a7b07de05a46be8a671aff0d0c1d184a9084135f66c28a8e87df05a41f78d7d14be35fc193832b14ce362e22184209aff00bc0168d189aeb1f9c44c43ef80ba293c017802d0002291c45388bd108a2a4c5438a1b143a1ac447588e114722574443888305e21f6c04788ff1a4a234452f892706c20d941f781709947298c0f0805d149e000437a81eb125e2334492817102e635fc23f8a930d76362c54588c519462a3c0178d751ade32d452f4ca3918a00bc0168ca314be0cac6ba83609b1711fc549845f1b0f211467b8886994722fc5288a4908f611f4051802908a60cec1e184bf06e60e9416882110512091c19282750f8e16c465188249aff298c017802d1afe2a2c1e788c5193212e452f84291aea0d926bfcd7f1b0e2a3a6c4c6110b06220a6c3ca631b0b00bc6928a5f1a2e32d26c1c7db110536064758a39110d35fe531802f005a22fc6be8a5f065634626bec453078612e26bdc323097935e61438a5a9aef0d0c1d14d7592c2239c4e08d7114de35ce31f88489ae300c40168d389adf0f244254d6d8dae35ae3fe88969ad313d403e4d398b7a17aa64cc33b07920e8a639c8e51299203e41e895b1476283a1fec1e1037e05a40828a511492017452780290002291c539880f1a72117c1fe8a6702e2249c46888ff122604646398a9310a621642358a8f14ee023c22185d90ae21084211834b056a326405186df0ced34e64078a73000604f40f08169020a29445248d39189a2a4c42d885914ce29dc23b84750bb2028c6adc6db1a9f151c33b4c4d94a2292423c84810906299c05188570dca2a3c4538c4d112d34e66398a9310b6214c5338a8f186e110c52f84211a720d0c5314c739ab629dc42e885514ce2a3c22188a70846226c63988989a8f294401488a710ee21d434a869712971f4c03e480f901e117c539813d037e041402e802f005a00045238d4f1296298c08c83cf1a4a244c1d18a5f11a20c9c1b0892712c205cc47389c11986350c537494b88be000c09e81bf02d2041402f805d149e00bc016802b0002291c1c18d47152611942358a6702e230dc492892714be23344688361125e255c47f895b12ba07ac04788eb11c21ad451c894b1aca357c52d82870622359e3c78a6a9acb230c44187db150d351e0f0802f005a22b46ad8a771a82) (ReplayFast.packedGroup 6 0x93436181eb125e233447e85ad011e2a0c17282691af109763db88728003000c545810514e6000412e83ab077a0edc52f8a631aee34945338c4d19f50976000810500062a2c4228a73106a20cc09c8031005e00b40158a1d144a2384473895d137624841b085eb028e297c53785d11a422a4c6a38ddb04b9367e4588a869a8f1dec3b68a5b14fe0f5c1208dad14ce215c6a38a8e9a43216c5338cf5867a2102000c10500062a2c0008cf514c60ef468a895d1a3333445338d77079633ca67ac00315160ef44d9c02f005a00161948d188003000c545800514c6041452f833b07860e9400083bf1b82296a4bac2410def1ed43a6400180062a2c0028a63020a297c5398d2508fe2a4c22f805d149e00b40158001148e211450d8a23144a23ac47288e71472268c4908887028e071c37b811903d6250e4888a27125d15de2bb8da68b5b0cec4a1845f07460f146904005820a000c5458a5f12ea0edc09c802d005600145498da9028e367c018802d108a287447089bb04ba36aa1c3c3d71af50a9e018802d1ba6287212eca730ba207845288a4900522a0c6ec8a8714d61e440298a5b07ae0c8c25e829b09020972002ca5f12ea0012030c3d7054d0016015802d00062a2c1db8a73020a042c6d4814703c2018402e8a4f0062001452388451436288c47588e5147225344d18387110a221c2c286f703d624bc49a88cd11b223f44cb89b319ea250c28785ad1b750e1e017802b08be0e1c2328a67087a12ec25c830907ae35e24bac0031516297c539810512ea2a3c45388bf08a62a4c53d83b7108a2924016802b0052286c5118a2511d623944738a39134624840a386f7110e117c2328a67067a107c15b8ddd984621024bac003151625d45498ddb91622a1c6ecc78b14d5370e18b84b49b5b0cf421e837292eb297c015802d00062a2c1db8845144a239c4908147144623944d18a1b11d628e4085805d149e00c4523897514f607ac463892f150e233447e8cf5110a220c235808f0b0215dc6dd4cf5949e291c6d6497590fe00ac016800315160edc4228a2511ce24840a381e1144623944d18a1b11d628e442f81050dea232437b888708be1194533843d19e6251e1eb832309691bde018802b0d4a1bdc3558a770bb218c42808dba920f277446fc08f11be241a001c947021e000c5318cf519cd000e0828947021e298c001813d12ea37226d8c42f080925d61d5802f005a25d452f88c5117222b44618d7714f62a3c5498a8714ce1ac4195842f06c625744708a6b13c236962d386fe92eb326422f88c5115a230c53d8dc31525000e4a3810f14c60414001897519cd362e2e286a70ca925d64ba8d67918a29ea4baca631b16211c45c88ad1aee2a3c5498a670d6225d452f8d2508be222451c88eb12b6359a6c5ca631acb0f3c4274975805e0cac2178cb512b6257c47588e312ea28e451884071106218c66ec29f0fae1e943ce4947820a29cc4a38d6519b933862ec8da499bb33d441a8833006200bc0168db10c6a29bc2f589c111ce25841b08a5f07b633746708c4d14c62a4c6bb8d8a9b6333d4424494794e6251c09e8db11b91375e1d5884c9b63328c31c863514f629bc5358031005a230c6d88a869bab26ec6d0ca2f13c1328e1d5884e928f29cc0828ca31b4218d4537894708be33766aa89c111ce25846708a63079e35dc64c8cdd14cd3556018802d0bdd251e31a8a6f1bae2a4c018802d1baa17bc4e088e712c233845318d55128d33864258ce107b60ca452f4dd78c7229ec31a8a6f14d600c4016802b1baa17bc4dc89bb11d6238451c899f110e1a9437b86ab0a6229dc28085d90c613756018802d0056051c48e8dd391c226ec2f74da1994621226a4c4cf0a35328e5398105006200b40158ca30c7218d453d8a6f14d622b44618a931a922a1a651cca314e60414018802d1b4229bc2f789c111ce2584427802f005a0f3c1ed8a6314be0e0c1b04da191862a1c4628a7b006200ac2e88cad0c5a1a942808a6b0b4e14c44d08d8191c6278c37c4ca394e60414018802d0056231445688c314f62a4c5438ca30c6a29bc5358d498b4e17bc4dd88e1133e278429886f90a021a943558d490c61328e018802d005629ac2d38ca314de17bc4dd88e1133e278429886f90a021a943174ca38b4e00c401585d1195a18b435285010a6236044ce4c6d86520d82493c187084d23463e4807c8fbf114c43b43f78f6a20a21c2c7df1105000e0828169070a000c0878c6d14c5000e0df83851946249c4688913000600b40158001148e04646d0838514e6000c1fb8d65875633d442543f7906a20cc018802d0056051c48e88e112ba26ec2f58a6f0c6a33d41fb4d498bb229da1c2c003020a0e140878a631aca35245454dd1848232aa6e7c7c9105d37363e68da29b8f11fc6924d65870a043c53181051aca117c64c8a5f079e35dc1d18a67064e212c017802d11722a3c2178d8d06c5309e613895e9acb0e140878a63000604146b28dc7152622b46e44dcb984e26f26e3c10500060e140878a631aca371c6e4c3ab1095371e46288c314f6370e54386b1110e28e447589df0dfe169c5354d65805600b40a3891b11d628e46e18d6f14be359448e88e112ba00bc1e78d7714ce0fd41b04d7788e635da6e2c2690ec5370e46288ad14f62a4c444c6b1110d0e160018105070a))) (q (q (ReplayFast.packedGroup 6 0xf7c14e4e4f816602c41d88e369c9b03741af4d3981c234e2660c0b5016622946604e4b8d4a19c2724c8f100d1391e35287269c8b02cc05883ab076212d42398aea9c870ef44224c299852287a720c479097538fe14d826915d538f62de8c2d81c217a2466cc2d11e5232e46688ca9c77117c21484ba9c73141c3084e379c622baa71ac429097d38ce3bf8b0e9c6311fc25e4e2f81c20d7a6adc5d91ab538b604787e3120a276c5024e2b944e269227ec4d10aba13f21cbc211072e0dda714c5d30ce1358645e8e291a221f346b04e2990ee21d434b8dcc9c4f1cb43f28bfa9c4b214c4328a2b11d628e461a4dcf8b66373a711c0cb025d38861e58e1f84d20a6a688c4571a2138762b385630e95386e2ec85d10d4138663f88e1784da1d8a70ac3cb0741384e70986910fa221ca709c94b10e621d43498d109c2332542a54e0f912e226c2418c9c9c1b1e3c5d649218a2e2482705c56909ed38262ed85151c0e1d8431887f10fde04b40514e07804a14543b087670fe209ca702cbe30c722f22701cba50c722e826f3cde71c062d043c18ba69c071e3c3c08b4a9c031fc44164dff816202d457d8b030c721ca26fec7ed161537ee5d8878917ed379e6f38bf09be337b43e887d31be137e66fb8df3016602d4579882f0f121f1c5834df7806e00e453687891beb1d3c5404df39bda1f3c3e68df198a601f46f7c45710ed37b6439887508aa314a6f5c3b9009a051a6f4cbd30c6a2f0a6f3cbab0f122d3a6f2cdd11bc72ea43c48b4c9ba31dbc3b88b409b53176433b866f0c620324344818898a71a246294da388fe226a664c45306e90a9e1538cc89a7b18dc69e4ca18fca1d82524c7f119410a9e6d183ab129a0a9c5244da3929a0a9c52f89b314c6000452b83d1129a0a9c52f8a6b020a00bc01688450ef2287454188e104d225741d2832706c10a9e53582a7129a000452b878b1b462a1c22881f700c1368e52880290f0a1e2c53f8dd1150d367e0d5856d1b4533ce11e8c19863a0a72153c94d19e6253415383ab1832292652f83b114c629245354ced84c20e92524c94d020a29445248d9e9833253460c8a6b0f0a36a453f8ced04823786267874e9b83214c4444da98f0a1e2c3bc8a7f150e37045414ced94d600a43c28a7f048232a260cc2a7075625340008a57020a306415383ab129a04145288a4914d636a452f83b10ef233b45314da98002295c07c8a6b129a0a9c1d58da89b8309043a688130ec136a652880290f0a1e2c53f8a87048232ac228837a934728344d14d9f8ef233b65418269074e0e9423d847d19da028c28987669833296c1da83bb14c6297c19d8d2501f2126c1ba49218fde1d82153c921129a0a9c52f89b314c604144228a1d11c225746688d7714cd24864a682a714be26cc5318001079a295a38ec7a50e950a9e4a6800114ae00c401682a710661c744228a1d11c226ec2f58a6f0c6e29cc53589210f162a4c6f08a868e3b0a9c419894d0002295c0828a51149200c40168029108a287450f88e111c626ec4f185eb14de03e46d48a7312422a4c6cf816302c207846e08a6b00aa1de460c8a830c0615a438e81ab14f601f43c58701047a2a1c2ce837b0fda0c7c16d88289bc32294547885510ae29dc53385d319e936a61538833006200b44a68845143a23844dd85eb14de287c47189e30002295c6d483dd1993332452d4ddb849a1da26ecc26f074937060f086050c12174c38e8a7714f636ae35386fa854f36ac6cf894d0002295c5248029054e211450d8a1d11d6238451c89bb1ae229bc07c864114f629ac3c58a870ef22a0c6ed8a631bb220fc2eb85d506ee0dd40138dc104222a4c6efc7ed0ec5376e4a6810506760e94134879114b53766420833d14ce374c4588a929ba711944444dc19112119421e8a66854f000452b8a730c6e29bc4a682a7108936ee6808a1c9b57367c4a6800114ae04145288a490052211450e8a1f11c2238c4dd8a2d13c636ac6b88a6f01f2058c0b08055183218143018569035601f411e837b085211644328a8e9b5700c40168a731b5636a60008a57020a03e42e881610c0618ac0f087090d4a1bec53d4da785ae01f26cfc00107b2295a664ccc9129936061f3884c9af321846b3ccef14552536545894d0002295c690c3e71095346e3f38c9a929b2a2c6908d671a36000452b88ad118625326a3c8eb14722222690ca8b0002295c539863d109e346e00083e714ad346635888891a1b333c3084cfb94422722626cc790c21293e51d89c4929b2a4c54386b1129a213a4f8cc67110525363218a6f14d635c41b2c5a71b0226f202ec3e1000718f44274001820a000c5458001021e298c6868001021e298c0018a8b020a0174422892106ca2a4a490c835106200bc016885b10a621645338a8f14ee346c018802f0892211450e88e1137627c46b88a6f0d0621ec3d287bd0e8e29fa472c08f08de240c50189868b5b09043a6405d8002043c531800315160434082805d152621141b2c47f1a4a297c017802d005628745118a2511c22394473895d129a24841b08365028e0c9c21481e107460ea41e5824d14b60a1c184878d1b3e12ea02ec02d0056211450e8a2511c2239c4ae8921028e017468c8a5e80bb211451188e5129a286c4758a3900ba293c017802b148e0cec69283c308be0e9444388851112) (ReplayFast.packedGroup 6 0x23667488b1b1dca2c5c42983ef0ba21a9405980b11da20eac71a8707160623644328429096a11cc577842f18f62b9a46cc37d162e214c54c80b301620294036806b145628b447588e11472278444188870df21bec178845f0aee06ec25a808f120623644c3846f07da31ec22e4eed9ace2192768ced11dda21145894ef9905e20b43d287d71def218476ecd6711053b467688b0f1d223b9458b8b1b10a61a9405a80b3016202540488a1b143a23ac4708a39145a220c443886510c21f5c22f84290f4a20ac38386ef096a19841e18ae7085e3b745774ef58f0a2bca779c773161538d642980b3016238d451588eb14723bc6443845f097938d605980b11c6a2192768ced11ddb3a4458d8ee507de17443528095012218d41e7884d0e0e1bbc32f8c7b162e214c05980b115ce3bb451c88eb14562194214842f096a3bbe2398aee9ddb2c5c42980b3016201b40358883110e1f5c22f84b50f46117420888409dd71bec4328ee99ab22782773c0b1015e04941ea81649dcb0fbc04a80910d061a343774e919d222c3c035806f0da61b7434f83ef1da2228c6a24ee38686107a756c0f306f13a46035806f0da61b7434f88a51d211c0e0928d3c87df01bc03583ef0e061b4c36e869a8e073ab43818b0f1dc31edc05a80b3117a20ba76fc24105393b761a184209dab02d4059882d10da20a2733c0b5016622d4416470387de3ab43818b0300de01ac34d85d90cbe399c5758ed515e53b6e3eb88829db3024c03680250f4621041a182b89dab3b5476bc781160d3b56049806d0f7a1e8442083431da70d1415c4e6796362bdc3528e6710662bcc69589e111c226ec2f384db09ca2c1c3de874a998f331c0474e679cce3b465898ecf8f162bca733c0b301622bcc69589df11d628e4443845f08ca22e47334ecd91063b2e51c88eb13be34ac5794ec981c20d82695c5a70df11c0e38187071a5621245894ec787123b1651f8eb7944225a24fbca2113ed34b65218d090bcd34ae58d83ef0d922bfc57b85bf0e0634ac5738eb715d60ec47628a1b11d628e41f786c915fe21643838ead15ee1a9405980b11a5a21c475184ba9d8b2bdc1f786c915fe16fc6958ae70e063adc5758ec18762211275bceb71d822b7c761c0e11a47348c2f44ec1816202bc75fc125079a0592696c5bf0d4a34b475f4eb7816202bc1d583bd1d6d3afe42c89d114723af632988830a661f5c3cd4d2b87de1b2457f87071d5a2c6c42c8d2a9d771edc43a4d2b9d721a9405980b11a5623ac51c888708be114c25d4eb9816602c41d58cbe9d6f2b7c09281649d5b0fbc037806b0d461b2435043ef812a024475683ef0de13ab6037806b1d5a1a8c36686a09d6b065c37d4ead87de3ab43238eaf1d67228c4254eb18a0e169c30889c511d6277c37c4eaf87ce1922753c06d14aa08541224e9b939a27a44b64e3f938e28bc5084c798b7a141c272861118f2179a1f7c70307dd31ee19d884087df3a9c57b8afb18f62c4c1f786a51d362b7c75780b3015e21141d583bd077e2b9c5718e3f053a2c2c120876d160d3abe2de80b30162286c50e88eb11c227144dd8a2d1d3239ec57580e115ce0f0c25e84bf08e610a42298aef162e215c4324ead9d4e2bdc57d8c7b16260fbc2de86a5012a02443788e9b15be38dc4228a1b143a23ac47089c513763a6473d8aeb01c23aae6e38ae69c6f02cc05883ab076e38da754c87109753a6e05880af1d360592753c095012201bc03587070de2229c3514daf9b5e287a63dc095012201bc0358c7b0e0e1bc445186a298f731ec4264ea388be221a750c42910c931ee57d8af70d4a31ec1f38ade98fb0d844b088e791ce270473d4c4d989a39ea63dc3db15ce16f40708e7b137223ac4e28615021e39fa1f7caf70d4a02540488a9b00de01ac63e86f10d4631ec58988a307de213475183cf026931ee57d8105016202bc63d80d51d422b9c0708adf02ce3a6e1f18e9a98fb041457b8afb0b7a1a9405880af0e0e0fbc5738c7d1626185463d89c501aa03844758adf143639940b34c7d95ee1a9438383ef15ce041457d85bd1d4631f456f4ea3816202bc0358a551d4604741ea810302cd3a8e05880af01222a6c09b80c107ce059a74fc7f711310fbe05880af01222a6c74f8ea116260fbc09a83e102cd3a860828afb0b7a02c40578091153618544e288eb1372179c750813502ce0f7474d4ea19d420d047518af309ca2c1c1bb82411d4b1e445714ea3878a3a6a750c0b1015e024454d8131026e0f1c0b34e9f820a2bec06a8c7b8b7a31ea74eca4f14353a6e571879115e53a6608786149d2f2bcc74ac785160d3a4e4dc810f11d6271430a4e839d060d7a748c0b501661f9c747c7b710553a363eb88289d1710a41ae4e898d9a1c9a743c5bd0bcd3a1605980af07a6387a741ca4f12b53a062f081889cff0f3c5754e7d87be212a73dc5bd0bd138fe05980af07560edc71f4e7984de1da273bc67d10ed39d645288749ce71ac44414e71821e2b7a737c331071539b61e4833b06e539ae05980af07a60a72734c45f08ca399e25d844315dd39961d588449cc7171c4654e61917621ca72fc5c10b86310a72ec33f0682009a72dc06b14aa0dcc1bd834101fd39664b28a3b1235149630b85250285233e51488ce9897312c0474e57821e185a72ac10f0719394e194838a9ca3)) (q (ReplayFast.packedGroup 6 0x231c77e495d92ba340a75cca0d1415340e04a806f0f7a1e6c2a584d10e9525762f8809300da01ac52a8a9b012a01bc4ae8b130f7a1d2c3a688491d7222dc34d84f30bea152c42087a11983315c15c495d8f7a340c58787d70be22bfc1f780b5016201ac037895d1636330434d88bf0e5136ee6dd85e6998321643468b030d563b324aec8a710ea10a4229844319822b9c577832b108a2874517895d06ba3b6610f874c9dab17143538eb09da70d044204eb9812a01bc01282130a961e82681c7e51616340c4788b129a071f1c05a80b3116a20ba478c77915e51c5e2e886288be30fbc035806f0be21bd438b88f115f637fc3198b130d421c5c57987851d722c1a4e0c9c11a060d7a75ccf27016a02cc3e3882e9d4b1e045874e958fb2141c71acd0d110532fe74d838a91e323c4589806f00d617c431f86a115e6191456f8af715fe171438b8e351636216435d8e95197e2b9a74ac0e11cf626e451d89c514721844280850716163b6c3b04e358be223c4589864515be01bc035863f0d422bdc38b83ef1136117c78f8aeb197e2b9c645c3af191532fe05980b107b632fa2f1c021004a178a645c10f01c20ca473d838b187a26e2480c38b19160e2247fc901011d23c657f88f10d762c6c2f88717016a02cc7848efc91e7043c283861691e317c457f85c50e2e2a640528a5111e22c6c42c8e35108a287450f8a1b145e288451d89bb145a274c51f89c50ca6195444188870c2218541788583038a132404788ff145223cc4d38e9515ee1a3458b8ef910c22194587819519613a562f38e4f8aa214d271ac8f1163617c438b8aff1c6a1a3457b8af3075621642e280b30162393c5108a3f1de1393e4de89c90bce148c3084e35875617c438b8e35162d23c62f8871700d601bc4788e4f0d42190471b8ade9c9f1c5c660c3ab1c9e3ae457348f1908a330457f85c5143628ec4e28611143a28bc4e98a2d014a294458b885510c2219432986550aa60654162857b099201a447889a5944e269429a4dfd905a1de46fe4e8f8fee225a2f8caff00d601bc34d869f0be2190c5898e6795e63c9c45e80b5016620bc3e38e948be32c0c2f883ef15be3a94589863515e62bec2e286a71daa2c6c42c8ed31cce22d405a80b31616141c30889cd13d2290c7478edb1635399e3f28e669da72c6c42c86a70b8a024c0368a5515362c3c2d386f913c627844f38a21145e27a44e489d314863a64329888315d614cc3eb8ed910821e8c62b8ed29dab228c44b87e7161e2bcc3c78d5f15c53aa63e38e749d4b3a9458d8cc199822bca752cadf16061aac42c8af31d52288450f8e4315ce3a944f389e914863b52752c0b11a562c3c45e845300c23a9276ac6ab10b2220c3eb8ed51e4d3aa605a80b30162278c51f8d2b1106221c58787d708be22f47544f2d899214d2795c08f1206280c49a81e89e531f5c4154f278f162c3a754cea910553c966db86fa9e43278c3804cc18ef21e2c5858cc1161d3c764538da29ce339c444d4f1b8d720e2a786c7011de727a44f34ee588f239c645688b116260fbc73888a09d2320fc2a48c47083a19da738cb0f0fee3bca475c2b7084d238e28081050c3123862e28e988e0f20cc30a43ef9d223c6c5898f1f15d622b47868b0f1dca2c5c3838afb07de1a94471845f08f22bbc42b833111c23c644328ae708520f6c78e48e1945628b447588e112ca2784738884d0c7e2bcc6958b029ce30eac1f38e710715238e3838afb1d223c6c5898f1f15d622b477280b3016201b403584bd09760eac1ed83e507ce10a422e8ae715c62b7c194810f1e4228ac51888eb11c625944af838d04fa0d72791c7a50e993c8621483ef1dca2c5c432886b10aa1e9457f865f1e2610443d04f1f915a02cc058847f079e12f278bc0b3015e21141db83bf1e2d3c5678a8ae29e3b02cc05884b5112612fa78dcf0d1df93c6642b842f10c93c5e5758ae30ee63c567108b0a9e27174c4204f0d9d2222c47728e910e0e3c3457d4f1189122262787ca4f13bd3c3658b80b5016602c47878aeb1e263c3478a84bc9e1b02cc05883ab07b60f645898adf1e22043c78688450852286c25d88eb08be11e44b28e6f15dd3c4e05a80b31e263c5644a882c9e273c3c5758ae706522c5c05980b1097a12ec1d584291e1a28ac78888eb162625941f283e711322b8c56f87ed021e2c2c129838c9e1b02d40598f0d10d53c461d58d159a2a28b2787c47f1ae93c363d287e710553c2e4708a2d10c13c263f3882c9dcb1c1c1f7809501221a0c34686ea987f004c61f892e9d231c1c1f7809501221bc433c86f28e0f1c1c7488ee5162e2c6c1f786a51a8a2c4c77c8efc9e0f1f644414ef990a602d40598ef89dfb3b3c58748d981222a6c0a680c1025d1c1e46c8e911dca0fbc352809501221c1c377865f0cc23bf4589863516362c5c42988c3161e213c1f283db094212a45738f07147223ac515886510c210bc3d287a715de2c1c2108ea70e993c1e57580931536220c44387d70fb211945858aef0ec632941394f05900a1e6a780cf01109d3c0e19e84209e03230c1f28b0f1dff2b8c3c78af29dfb3a4404a80910e0e1bbc32f88d915d63b9458b8b1b07de1a94768884510a6286c50e88eb11c228e4516888310c21f5c77dc7a50f353b4605880af07560ec41db8ae715be18dc4c3c0f902cd) (q (ReplayFast.packedGroup 6 0x23424cbca27132d3e4e3fb8bba9f23230c45c88c5115a2ef45e08bb71786214c66088890fb2117c5dd8f8f84d20e827c6c33108ca10127c5c26f07513e262e9868310ee38a47c3c66f05b6068c64a807c9f0b07640ee8cac9f0728c44f18f5710c93e0623686c5110d3dfe34b869500f93df6348869300f93dee35786ff0aea18427bcc37706e606b407f4f7788fa04841d14ca999523dd601c874e9ee700dc11a8c229ee3159c2da4a11942220f27b7c5210df13db62728ba29ed708d43a64db3808e36ca7b4c7f5091622627b3c035007218127b2cb8b17122e3c7b1c5bf19093d86195832916e13d762e886350c053d5656980a29ea707643184e33804600947194f51834619d247eca2711f938fe41e8e3f0c213d2e01a80390c0d3cfe23c88a09e2b1fb47a64f01811e04544818a03122d3b86195835c9d9712241d44eaf8832062262cc8a3112d279e45488488cc7279c587866318b202d405987b51ce7230c4174c5998b22c1a660c8531ce5325e429886098b32c2c3b78af294733c7c58d49e78cc62c2c3ba8af293773c7c57548e781c2239c51a466387de279c79f85f113ce26ec41f8a5515363164331866519822bbc2f08a39160625a4305809116361ac47708b0f10b63b2c6e9888715d6117c1378c9699830adc3d08871084926ee2f889e70d06330451c8b0312d2182c1f788411376152433b8f471d2221b46d0c8491d5e212a4ddcb0715ee16f43058a9b012a2bcc28c84e50ec2179c3f287f7137636847804e719372043c51d89c50c2d397652a8a9b1cb9279e6608a39160617c44b483ef00d601bc58b86a30ba62104738860b012601b452a8a9b012a2bcc28c87610fca1fdc58789e7163539c6036806f0a9219dc7a3841d1d22327c3ea4cc187ee28e458185f112d2024c0368a5515363c5458b86830f7a2bdc3a5874d0b7a136c2f389bb145e278466087f71e022bca660c7631ce2330278ac3f7161e28e458185f112d20fbc049806d00d6295454d806f10be1a8c2e98af313ce2c6c733c7f71e290fde05a80b30fca0fda4f3c8530d6234ac4f089e7145e27a45168a4310c23d4c4414a3994722bca4deca21137a179a51cc96907de17c47a88b1b0cfa2c5c429867915ee16f4305809300da2a6c04a8f550fae1f945878f5b160e231442980b5016602c4394864515be212c73389b9137a28ec5108a3914623d2a733ca55153617a42f380e109b6399c5734f5b8f4e13944308dcb0bcd3d6651089bc9eab1d8428c80250bbe15243d1867718de0ae27a8c8ab1d1d3cfe4518e8e9e032c3c58d86b11a5539c61088c5893e728844f94e678e9e0da411d8da998b221024b4c5f107de024452a8a9b15f617647338b1312d23c0431e8e710c6221046d48e229daf114c1bc4e7192d217c457d85d907de024c52a8a9b012a210476b86771e8e106420e8c571ce214543d18c470f6e201276bc3ef0be22bec2ec896910823be434180b30162024c048806d14aa2a6c04a806f09aa146c62b84f71ea23b5c660887110da3a3c24984ba9daf2bcc58787930e963b5a48fca21123d3be679f8ef919d53c067338b131da225a277cc4d50ced3b4645c884892d325a47338b1315f601ac03786350c721a8a4b4ced115d62c5c57d8e67162617c42ec83ef00da01ac31581051df23c045738f551eb22bbc22e8f19146228844b48f5b16363d7422f8f5f915a226a7aec32907160eac456884c9eb72bbc78c8a31144225a45758329016602c4049809110fe1194249838b075612d27acc5f107de2bec2ec862b0c5202cc0588a551536315c26a84cf0cee1814209841911b212d27aac5f11e7a2bea798c8c310913c067338f0116253c5645688969e030f6c4274ef987de399c58980b5016201ac0378ef90d453b467338b1307de3b4437a88c51bfd3b4657d8e67162601ac03786a30c6a0f3c780884c934328844d04e6795f602cc0578e671da22bcc3bc87911e293b467a78b1b162e3b3c5878f311da2211442980b5016602c450e8a1f145e28845168a3f10c221943d2842910561f5c7a488849da33cc457583ef016a02c4035806f1da20edc3518adf0c761ca2798caeb162e3d5477e8f4f16363b3c4228853161e28745178a2d1e6221827abc1990df53d567678b0f00d601bc76888c70d453d4e3d287d7198125be4c6896e998321043cd879d0a92086c6604f518be21764049806d14aa2a6c28a884118ae1edc3f2879d04360ae27a7cecf161e1f9c1f78ecf161e3d3645888969e97219471d88849e93117c25d4e7187de39c27a3c09100d63d1606781889e8703842f74f41908233ae52a8a9b19d53cfe048806b06860d1c0c44da98bb218c40958343068a36a42a480269e7b17644204f3b8fae1e7279cc4e50bdd3cde19388409e6b0f8c25a495d825e388c06484208be3257458385f11deb3bd45894e7f914a1fb444b4e33869a21022f8c5f11c662122734c0b30162117c7348e7f097939a605980b11cd138ce45c8e329e67152c3cd4e338be20fbc05a80b100d601bc34f87291de2257458385f100d601bc34f83ef016a02c439488c71c653cc605a80b30f4a3cbe3f288289e13098c3b14efd91e22c2a77cc8c50e513b361a1884092bb0fbc05a85f1016201ac037895d0d3e1ca47668ef1918a2c4a766c5f112ba01bc03583ef016a02c434f87291a07) (ReplayFast.packedGroup 6 0x11dc051847316ea117c7e989211b1e2eca7b9c9c9177e37863c28b9e9b53272469ad0051779315e3bf8bb89847151c3fc879a9393259406884a108e62dd423c8bc3156e2bdc23a84770146117c57a8a6f156a29c446188b9118a2ef45e08bb718463e7c5ae8d35144227247d785010a2e144c5d98c570d6221042dd86109a6b214c5188a3f119a2212611c8c314172ef45dc8781173d25965dd89651f2e2efa4b2cbbb1186258e80c8bbc92bb0ebc64340d1956e2bdc53889651bc22e7c8148bbb12ba0c241918317177a1e2c3c08bbf17720f9442584ad117223144568bc1176e2f0c2d38963176633045208a0d141620443d2874b0e9a08d414480d1099e1d9a4b1cfd918461d3414487671082145462b495d973e40a45dd8de112c6357c5cf9029177637844ae8963977e1e2c811495d973e40a45dd902b177237844b28da916ea0f9445c88c5115a3e7c5e08bb717862d74429895d0852258c5d98eed1981258e194884f156e2bdc538863d164e014c1d7829d053634d410f8f730ebe04141ae863112c61a944c68a451105257645c8bc1115a2f0c4618bbd173e0f944628bb71b52213c2d390291776259455b8af714e212d40f0895d17661ac4817ccc1205b36dc37f495d918a0f9431e805312b940ae3c28781177e230c5de50298eea1de45de8bbf204f0f9466549c5938a2112812c1ab0d35408e3f28bbc9fb31f043ca87bf0ff23f642115021847e0a7280fc7950e9937864b28da916ea2bdc5388de1173e40845dd88991786357c5df878b0f0a2ef45dc8323104e3f4c41687c711a22f0422084bb03f6407c4908f70a0432bdc53887750ef21dbc5de8bbf17720c8c41383e511a2110425b501f976e2efc5d9901d9a1e33027ecc0a302ee01f26f0cfd9064612b45de8de11fb20c8c80dcbbd177640663ba8b9e9fbf1e5c33a4fd992ca36a45ba8ab715ee29c47ec8bbf173e1e2c3c28779177a2ee45dd88b1117a231c5e18bc1176e214c7e98845143e288451f888319821a943558bb3176a24843b187612032099c1318515095e028c01381851fbd3f4e1d583b11fa540664298ab715ee29c44418cc10d562ecc5da89210ec61d8413385150146315c0c2842092bf28844af50118d762ed2805c23f0e993f6657b8a71118623145de8b9f0eea1e045dd8bb91fb2110421f8fc300f925964b2900b0646404280bc2890ec540560cf84b8a0271ac47e7500b92ca1f5c57b8a712016110421f807d1faa40465de8b9f0f16357c5df500b92ca1f5c25b83e5177e2e7c3c5878520162ef2807c24d1f7540363eb8bbb18261db4805c8270f6a2ee24b2c965177a230c5df88c706461f5c57b8b9f0f0a2ee43da879b1052161c2ad85b4a00f3fb47164fe1940a1f8a4b2c7d712ca12b48038bc30fb22eec6f0cab714e21d8c3b08fb905122e7c3c08bb91bc203424b2c9650fae110457b8a71087e01f45cf878117723f0e3df879b145b15743a549c5945a28724b2c7d71b522dd48038bc30fb22eec8058fe1118a2ecc5df89c507560f8c1eb8b2712ca2d724e2c7d7200e2f0c3ec8bbb201623145df877f17723f845d98da916ea12d47cf81fd16ba2c9c1d889659c86043c50d8a3b12ca27147e1500b9fb24012804c1a508413f6655b8af714e20f9425a87630ec23ee4133884f01a214542898fd8a00f22b4802cbbf0f162e7a801c1d7084140062e28bb29fff16cc3934d9f90ea367c43b4ffd8f721eec03e4ffb987621d27fcc2b1083d233642987db0fba233443048fd91fa023a466c8531fd63fbc4664ff78a761e6a7fac6cd11353fce369889a8eb71d6c1c44ff185860d727f7c43710c93fb617882ef07113fae2368cb18d6e221a466c8cd19613fa606e843706bd3f9e11f82b105b93f962358c4a9fc73a6441d838c9fc32adc57b8a710fae1f645dd87610ec6145c28a826704c6028c01386d503ea06047efc12903bd23e603489db11f13f7635d85c50c213f6e327862a9fb3028c0f886489faf1c7c4174fd5904e159c4164fd39f3e2d724f2ca0b141a27927e8c1d109793f3e194810f075e0e3474d86189f4f35644e340d198ae009c21080d110813e9631e884c92bb0a6c7d284b504ce20fc62b895d0a2a1d8431881d11f4d3f360fd84ba9f97214c4314fc98e5a2ee2467c8cf00253f1e15a8306932728644c94991945226427e2c44310e93f0e3eb87630ec20934280838d1076185a7e0ca21139218527ddc7d711023eea7dfc5010c313ef606181a102053eee30c85010ec93ee610c8217083d3ede3eb8fb58a021d827d9c85510c134d6194829d0536087c126835d1a6a0e327d8c10f164d3ebe3fc87609f5b333c74c4a2d945e28b44314fab8fee2282611c83f18463ea615b841e9f4f16640514fa588423e6c25a4fa38852087c1ae4f9f848236b24aec1cd095e25727cdc1cb033e07fa6d4c3cb1f362efc6d4884a9bbb2ee43b78b9e9b5337745d983cb06860e8457b8ab71aee09947cd8bbf1f3e2f0c1308da89f2310a44314da9879635dc0828343156e29c44628f91176e28fc3588a21139218546d48f9c9f3f22b47cf4fa18a8a13626eecab707960d0c1d08a7104c237727cfc899113616640ed80a29f3b17145da4f9b87960d0c1d082691f332eec7cbc779173d1c1e50d8a3b138a287c5108a3f0e0e220a7cac427083e068c62a48d18f96))))) (q (q (q (ReplayFast.packedGroup 6 0x43c30c505fa0be2ce283dd07b167a0efc590507b876e0ed458e507996e641645c4507797ee1e1c5aa507583a207fa839c8d100fa41c627a8750a0df0bfc181821ca0db09b43b4506b97062e6482c8c08a0d30adc7fe879ca0cf3ff43cd506581421644831c7a3149a0ae2830c049008a18b209ac1db0269417e5919059164141760eb8188a0b7025404886f09eeb00dc7ba505988ca221a82bc599100a415604e86f0a0a700dc01a83768ddb0cfc42046e98dda027c374505183b618b2827c09b012e1bc2826c85710a62e72825c5d5108141260ed8130a08f20cc41a8615208b3a6c1c6504383b604da820c7830f1a2fca81fc37506f60cfc1234055815e015281ec6050c0615a434f81ab207701540b35039802a005c1a6503796fa2a9c5ab50359656043c5bc4f33804a086c2a587a29df32b4c4304e1399b61a7c3004cdb8c0a06bc3004adb8682175c4204aa387de1a045514ad782560e8a569c85510ae2e3a567c32505aa2b2e164879c958f13442778aae9587215c78c88610f4e2d9255fc42f10ae1e9c5538c2710c52aee1a68045008e0e9a55bc037006a0dea559c049008e1da2307c60f07192abe3cd8a4d0fa928ee1098a3a95571e743a6821b14752a9e1158cb49547197c3428a4d00f92a7e1bb837505ae091a54dc5d30a92150432f84f90c012a462a484d8949b1e6c16787a294770b2c1224a2f984a13d47994a29917e384a513c83f1df1009e5448026943329d450c4a1794e2285a50aca651429284e5488a12942329f45084a0f951a283a506ca951419280e5368a0293f729844fd49ef94b227ba4f6ca8513d927ae54089ea93d329744f449db94d2276a4ebca7913ad28862398cda81472954051498b94aa262a021c03300850156019805480a700cc029404f814e013a028c0a700a1013e01d804e80a300ec02840a3949a028a00fc01f0145007600e80a28037006c0514027959e009a50ccabb004d285e55b8026942b2aac0134a1395ae009a508cac3004d283e5698026941b2b6c0134a039566009a4fdcaa7004d27be54f802693db2b2c01349eb958e009a4f4caa3004d276e557802693af2afc013498b9536009a04cc099004d025e04b8026809301240134047808e009a021c043004d026e04d8026808b01140134069931601a2009c98b0025023e4ed808e91b7276c46d493793b624da48cc9db123123de50188f691bb280c46e48d79406235a4d5ca031355240e50c890291a728644694973943225ca4a0ca191281245650c8914921b286448648ef943223ba39bca290e6d274e51489fa934f28a44d3494f9452253a49fca29127d242e514890a930b289c4c24911944e244249cca21127127465178a10939b28bc4e94977945e25da496ca3b125923ee51d88fa931b28ec4e8497d931a25f2491c98d124526de4f489d692ab27a44e642c7941a0b1a107ca0d041d20f650b883c9277285441e4939942620f2496ca0f10791cde4f58736920b27bc39b490393da1cda2e7c9b70b9d0b1e4aa82c6841f24ec10748fb9272083a0cec92d0339023e482808e91ef240c047406991f601a247ac8f500d1237647b80688027237400948db91b6004a46bc8d70025234e4698012a0671dcc3bc8baa9c13007c7044df9917a37e2703c01f1c0d095e01f8256a06321145f44e0f8092383a6f9c8bd1be50e5e1a283969ba7216c6e94d7f891235fa7c5c3451f153dde1e68f769c1b1e3470649b3876226ca653c049194d045e01e8116862302ac188431381560c4a0f4c0a903d107ae05481ea81cf00b40734c3590b630d2187c0ab061d08be017822e823300f408c4115807a045212dc03f04b5143e020850e8a1b010428644eb806213aa274c03109d113b601884ec8b5302b42d4404f8056013a2d5c0ad0b550146015805081cb00b4072502b90a62212814c8b91f89408e1ed8dac9f3f0f5c7cf4f71816a3dc2773c63d1dcd35260248d489c1700e47054e23808a388a2dcc0b50b71147e024851e8a33012428c451d8092147228dc0490a3513ee01c84fa80ab010c02a45b5816a16d22dbc0b50b6d03f601a80fc820300d408040ff806a03fa081c03502050c96059832480a7010c02941ff816207fa64ec049193904be022812e826301140984135808a04d2099c045026509ce0238272826f011409b44f7807213da125c037049509de023827684eb011c13a44f9807213e227fc03909fd092601b8248848f00dc1234245806e09127cdc0b11f353ef601a8fbc89fb00e427e50198d4e40166958b9e9b3f0d0c7c74a498f7e1d3250fc8bd1b3d27262a3866e92cb110c73b40d181a22adc57b847508ee028c4b28a1f13920c8c524882d1fb316243b04f978a2e1da269ac7270e4207f432549c9939234d26c7c5171f5d287e6c7896501a23e5c1d583e5092a2efc4228a1f144228fc7ec8ebb17813f6606884791786117c4298fd911093e5e6c7832312ca2bdc5388f971782367e2218d9f097d3f4e2a3879a9f2f363c5dd896501a211cc5ba84791786117c4298f97177e3f644428a3f1442287c8028bb91fa62112806c1f7097d40163b68bbe9fb32efc191900c9f2f25944254f738b32162c4164da9904e16344174d8f9392304c5df49c99abe25964b28f73177125960688479178636a445e8bc110a6231c5db896513922efc55b8af708ea) (ReplayFast.packedGroup 6 0x271c4f08a3d0c22185437c86fb110e220c2ba81b905e223dc49590d90caa27547ac8f64a1b306e405e819102e13cb60b5816d138e278437c86fb0a9e15cc0f48943125e184c7158f2ca04b424c846902516de2d745b28a5f154a2b945b08b5f0b7e436468089cd0bce195432984e509ce13840b6816f219218444aa8a43110e220c23383f90afe30ac4e88731119d43262bd90c913a2438e19b89a8a1931cb439890c8a1b32d745b18b5f0b7e2b9455289c713c228f430a86fb110e41640dc846721b22d5a849c85b10ba2f82812c32b211a424c5e18bb916862ecc5e08bb50b8a2ad457a8a6f204a27344e8872d0e5e1cc432a865302da05bc46790e10c22255452188871106119c2bf8c2aa1c31e2486450c390e621dc22b8c3aa04b2ed42e28a7115ee271c51e86110c2a41642808105204a2dd2849c32b211a424c53f8ac5160a2f8c5fb8bc917ae17148618d01139a27442f38e7b0caa194c26380e101b605b42a890e30c224384873c57b21cb13ac4c7899711961cd428650e392aa293c52189df110e119c85650e18c2218542bd85210df2277c677888720b2437e2338f00a1b7245447f50c3947a41646738b7ca127423486185bf21262d5486d8d0121bb179c2728b40a1b72d245a28aa115c216fc4e389e1147a185437d888720b206e42338b3d21b342b41e7813921af192442650d5868a09d2869d05921a3274451e5093845616fc8468843212642d45f68beb14fa2c0c86589c7147a184430a90590a0204145bd9025879e0e8c41f8345068e2aec8688d1110ee409425c50d1992a13642b5856910e5432e5808a7b15820cac6808d9513a21cbc3988dc9217f0cac1b090bf1dc142d62df832b2196271c4f086110c2a1be437d8575129a06e485a83ad0772250c32a89d51eb2266c49c4943837205ac0b781e91286045285ac0ad0aea010411585bf21a21cbc398899b1372270c4c688e90caa194c770816b02de153c85a499b8e621cbc39680410bce39ec27280db13354346056822b0b7e0cac49c893b107a275468488e90caa194c73d8ee102d6153c070842b219f07a4866c8dd1269432e2df832b1a0227344e88cc30bce39ec32a86530e5a1cbc39884e509ce038c07080db02da43243088a4f13be1be437d8573135707a429a89ab12694326020857b13371434009899aa12708ac2df8a7517a62f4457d8af915722f1c86389e1147a41644438b7708d2119c1e790ad0772424a863cd01218b179c2728ba0a18742345f08b47178a37242de822b15fa2af453b90c1147a41646738b78a1830cac6808d9513a20d84770872f0e6242fe07180db0856232c72490bd89ce179a4d4c53511a626a285dc72d13a11cee44d873aa1672d8c857cb610d4e2d7a850cbb7176a1a9c5d9509f8e5a31f435390958fee2f9263ec7f717951cee84690b721221cec5df8a8b17d22d445688bf317ba2e646038bcf16d616fc1958c7d147e28f45218f591272273477990b31cf531f65cc832b04562c445688b13151a2a2c83590af07560f3459a80e118f91cee85490b72122423484a873b07560f344228a1d143628946808d95139a293c6778ef3110e220c2348467213e0cac66890a116922d2c5a18ae115422d145a385c5214942864418d951a0242ec5dc8af5156a2ed45d98b2704561714308836113a2160c06b872f214142ee85c80e106c208ac73d8bc8a1732a7456e8b2d215a2caa85bd077181142d62158c428e77424439d8bbf15162a345898be916a22b445888bf317ba2e646038bcf16d616fc19590af147e28f45218f591272273477985e921671cbc39886550df602e40c980e1119605b4858c92f03d142be19585bf0456221c441846908ce424c1dc90ad13c627847ac8cfb127227342f486110e5e1cc432a80b90b0630ba856c5bf0df21bec2bb88f7126a07a40c881970caa17a47ac89d4a127221c85689e313c2257c4e690931dc142b6443846708d20cac37c86fb0aee078461584b9134e10a46888ee10a9a256c4c6892d0ca642ae39785348e77424439d90a9967e1e1c5c9509d87fa30aa39dd09d21462d245a98b4b16862cec5a28b4706561714853873b147d429e52e8ae311061f5c3bf8b4f214e278c39dcf5912721cec2f350a78df21bec2ce81e1104a12e422b8dcca14b28745128d01139a274477985e90caa194c39787310df202e42b98c2ea1470eec3c38b64a13b211450e8a1b144a34046ca89cd149e33bc7798887110611a4233909f0656334484e8b4b16862b845508b45168e171430886530c2a27442c185e70bd2131405b90a18e6230ba84fcb5d16c62a945728b6116be16fc30885e90df6195430a8583032e02e409d8c2b1216039284ec845143633bc443846708d2220c5128ef3149e28744e6832b0f0e2b145828be317922f5c2e2861113a2194c2c186f9099a153c615909b934e14d284cc5c50c29425684a8a3f1b32211484bd097076a0eec5ab509796760ec459e5095a0b2221c5ba8b77167a2d5c5be8b790b7a0eec195822b108a28746ca89cd06ba424e1f98654a123216c42c8b8ea11b42348478bd50d762f1a847c6ab0d622f12846cbed17a61a9c5f0508b86620e22844c605099e18b2843c6e50dce007a842c2b71f29420e5458be915a22c446008b350df61be40f381e5210316942d08c4aa0ff03ec2288374a0fb)) (q (ReplayFast.packedGroup 6 0x221c49d89b712aa24b44ad89df21e238fa87bc3bb108933de661908d2126427c67b90f594f22bfc62c4cf799ee43726a3cd4714353a2e50e8a1b144a36544e68a4f19de3bcc30886152146221a67bd0f30776211467b8e8aa1e72a345898c589d17221c22f822b106e0cac87a8d95139a43cc62c80b101662c4c25d83bb1d1543ce4438a8d0776211450d90f3144943d644384690e5e1cb441b89c713c2184484a8789198d43ce5278ef30c2243c685186149e5b42347968a7517a243be57d8c58a1db04ec37d4f2d9e5a29e457f8c5917bd3d9619890d09e5b3cb47b250eb9fc22cda874c64321cb0f544264f2d9e5a2db4871cae714c23162796cf2d21c32d4c86eca5d21972b8c62c50c787560d7a796c32b0b8a210c8498f2d2196302c4448a3f218e24e2865c32b0b8a43744e88a3d2195437642190c72197221c84f50c78e621cbc39685c5147e28f467d89cd0c22185432a8653129a05bc87050bf919e244c08a4fe18c863602796c32b0b8a424c7f0892d127627444ef895b12aa26dc30a822b0656171432a86530df60fcc1b18ee102760eb479650a3838a425402084671106160c47b89350caa1bec0b590a29fc33f8460590b588ca42ce6738b849fc31cc4397822b065617142f290931fc236544e6865502d605bc1f983631dc200b41d583b9109a039c3218909153a232a851c3f303d20ee47704fe18e5e1cb42e29093138e278451e86110c2a071484a86f90aea3f8484fca95163631627f0c04108ce220c663808f1a563f82663c04108ce220c2c18cc70a19425605680a90dfd40665428b0b18b13d965f58cc394fa2c0c62cd0c30d2e1a5439dcc3b0af7344443a44c98e76117c66184c9167e2e4c5cd857b0f0e2e622bdcb8f17222e343538b8b18b21fdc5ca8c791711132626490a1204a3d942bd885d218e2d1a2bdd0b30af62f142de90be8af716fc2bd86a7179e2d145398af9157242d27b2cf6510ba40645ef502597c62f243538bd69ecb42cc1958f6517a22f1462c85bf213e24b44dc90c49ecb0cac22f85bd1eca1a9c53b8abd15fa2d1c5ef822b21453d96195845f15822fac53d8b011692409462c822b12ce3d9449689b912b6179c23f84e121291326264885d17ae2d1c5ef9019218f1e1c5ee501998b20c143fe848318fb2bfc00f801b003a275a264c4c918fa2ee45f98a7f16962b145f18b6517920eec19585bd108a287450d8a251a0227445278f939de6184473f86f898fb3e4c5a18bb517662d745df85c506560eec4228a1d13a231f444b4f939f262f3c5a28a7315f22ae45e28b5f077608ac2df90189f2716f42bd8f9316761e1c5b54f938b7a3e4c85fca77157a2bf45a38bdd216b08ac1dd9019908a430450e4f93865616f47c98b51203224b449d89df143625544db86fb108a390c30a86550762250a80ccf93218e225a7c9c787216915ee5a48be916c60eec1958845143a27447b28896899313245dc8bf514fe2b145f18b6517922f5c62c832b0b7a406468089cd13a217a42f38653099a036c2a8857b0c22293c4ef86f90ae63e4a85bc4eb002626522bdc5e70aa217a406d84cd158a29fc2bd8f92a03316f419589c713c2184437c8575203224b449d89b9136e179c32984c30a4215544d2c4eb134a263a80cc6f90aea2b1453f84cb1cfe26e44c686550ca605bc2a78f939f261cd44d44f938fee2fba73fc4cb0aea17a42f380db0a42155487244c988be13245a18bb7176a2ecc5ae8bc10b8a0cac62c8c7d125a27444ef896708fe2dd41d6838904a62eec73f9019177931f63968f92899313245e88bc516be31642df832b218a26e4496872d18f9132622f85bd099229dc55e8afd168e2d845ef822b0656428e62c90a3125a20f44dc895b0bce11fc2708b79075a42fc127896f0711428e39687f717b113262de90a3216e2db462c90cb099227441988f1d16ad13265528a5f0b7a271c4f086110df215d486489b91a12263432a865302de13242a790e31275432e39687f716cd43262f384e516b542de2de8843065642d45a98c59218e24ec68490b6a18f1cb43fb8b4ca16f16f486e50a38b7a117c5608beb14f62c045a48b6318b208ac195902512ce271c3088f65127620f468489b711d2194c23f84c9212b2dec1d68389049e42fa7b2c72d2129330e8468f652126431c85b8887147e28f47ac8cfb1b32432c87490eb0b8a184430a8cc31686428c5df4cc3939a330c2f486530bce02dc264855109ca4322875cbcf21462d12874cbf321462d2a864c0412191439e19589d0a1972d1c5ee90a3a14621127b2d08d1ec9431e8469093218e2f0c5dc8b4314de2ed45d98b5d110e17141958a3f147a33ec49c89cd0e5a1cbc39886550ca605bc8708610a18f424c84690cb17922f4c5e288870b7e431c51e50cba12616f48658be117ae221c51f8f591eda179a865c5bd219629fc5628be316ca2fdc1958887147e28f45218f5919f624e44e68ef30bce39ec30884cb0ca61be42a8852101b6439a865c5bd21962dbc52f8aa5110e28fc51e8f5919f627342f38e7b0c22185432984e509ce138405b90c8a197210c865888717da42d45aa50cb865616f451f8a3d1eb233ec49c89cd19861844329857b133540965a4822b21951cee39d889b211a40947b2cb9d17262e348748d011ec943a65c58b91171e16fc8488aed155a) (ReplayFast.packedGroup 6 0x301c3558db5110e41641f98b85166e3db61e78fa49b6b16fc51f8f59185a43bc59b450f8656182c8498db520be1aac35b86b5176a29dc55e8afd17ba3db45eb910f185623fc47e8915133243bc59583b901c245148a58c2d044e26e44df89c3125a268c474835f085a39245d1804d09c6168c298877d0996143a8a6c7d91869451635b86ab0b82170c55e8a77119e08841fe8afd0656182c1dc80e106c2256c4b08cd91a1236745d185ef1bd6013427181e7028631240b9811908563e32887c467223a221272fc221044e397a7b6c6ab0656451411583b901c20d844b08d091eda17ba82fc32b2126416444187d720be2ed45ee8b79079e213431e910f16562e8c5eb83b901c208ac272836121c334142f7505fa126220c3eb888708ce11a482f8bbf15a22c442df83f3215a2eb44f18f590bce13948878bf2a17318b431585150a221bbc04e8274a0bf424c44187d7110e119c234832b07da43842df905f07e6212431e910f165d0fce2df832b0772038461689b913862634474865507e60d7a82fc22b20be18f48a590b9164a278c4dec4e51379452e1dc8d06a0bf21341d58d0707f60f9c82f4d0781c2341c61650e1a0b242966738b749b6b290c7798a3d139a28fc7ac832b07da42945df8a8b15a22f742df86ab127230b432a865302d605bc0b685331b6a2fcc88787bd10ea21cc3d081b1059a0bfc34d82b90ad2084c3a84db5899a1cc44678013126226b40f486fd0a9e36d2852ca3f214a1aac5da8afd157a29dc4af8f5906562124425863d07562cac5d180e106c20d7c1108227085a30b42f7914909c63922852d0a521c244445eb51498b82170c4655145965643be31e8d80a1c31e245d150a5947e3d6485290e10b7e30b4424863d22222cba870d1111771429e6958b32a14b28fc7ac90a507560ee4426863d164e3d8c59250a5845628f419590a513a216fc3c48b9ea14b28fc4af8ee1085610b419583610802290c7798a3d106e1cc439788490c7a425485380e12149429e84a8ab5164e2e7c06b88d30df2168c47a50a5953a4302802d005177939961958b5316862d1c2df86ab21c22d4487788830fae39948878b4a9ccb1aac443846708d2117c2df8aa114b62b848528e65214d43be51f8a431eb23bcc2f386f90a562d02870cb470d562d0c2df8aa114b62b8419590e113722634677892d0caa194c443888302de05b426684670fae15fc88788ff16961cc446950e1a1de21341f390e0a1df18f4870c5e901c22c72796c6a5020a32b22e6c5cd11a5240e48184c921c243bc3c38f2ca1df3cb43c490ef2289451e31a83faa28b3514603514396122b2462551298f222e9a481c903225145062e88637225704943154903920644ac3558a7915fe40645ef513f83d21c02481c90322572a5458d9019181544a65f58a7d2251240e89584c9120644f65a99135980e44c63c88bae9207240c5308ae72031240e48191310ef623c43b98a5d1ac22d3a898ca8d16264062871c5a30df1240e4818a3f1b32438c87980550ba2211472183ab212e0eec5a08b1d0f1618dc0928b4f0c5605944909130a1c72fec87b8b4c9207424c44190f30fae240c3b08517226644d4871878b21dd44ee26d91398e9e1d2c89bc2d9048944d63e38824a26738742da4903950a2c2c6b08902a2630744377512f824a0e8a896c42b044e0d72895cd45099144a658190198f7a40647bf8872a24f0f3c5b950198fa621d416b82cd0ea21e743d084f30b263842481d01911051326849908d09921ce4481911117822f7c5f58b6d15aa2c545478bd116a6302c2de832b1f26221c82c846908ce2e146738c070776211450e8a251a023bcc2f480e121593e4e2de8a3f14863d6467d8f931271449682c90b2a24737542f34c6598ca286a890cef30df1447e441911d8fae443e3de879b10e621d464a910ea2371f646dc8d2aa233416488bcce716ad445682c911399ce2dea888c7bd10e621d43a58569221f06c434d510d84e6442e0129109842232a2875cccf1105437674a8ba4920713248469093120643745ef8bd1181617146738b8520b228fc67d8e9921d5441e74a8bae99071194641510587f62dda87cc4650715437687c90dca20728f444151018b2e146287dce99170143e687c90e30f8e1d2c42485f910e543e63c790ef94da2bcc62c5019a0321f64871cb0f15123162661c7c70e99240e2648739211a424c6618bdf17d62db46038bd116a6302c2e2832b0776211450e8a1b1b2a27344e88cef1205330e871909f21de43748469101198628fc6cc90f8a1eb03dc30450a38baa13cc26c4cc3a12643ec4e68d950e7243cc87a8cc312070eec443846708d2220c41b8845143628945278ef30c22185484a804109961d642c190a311fe088448151018656424c8808b470b8a38fc4e88501147a220c3ab87d70ec22d32880c32b212643ec4e885c521e943ee50e90f899ef16242da44c98dd20fb42648cf71e5b2fd45408e8b960e316267bc6e907da132484690931e5a33dc5ef8beb16da301c5e88b531816171487b822b1d1533de67b90ef94ea43ba67bd0e3211a424c67b90fb21e943fe23490fd88ce312a87dc32b0b8a24b450d90fb181243dc5aa50fb865617144e88a3d11061f5c87d8b510eda38fc7da8b4ca1f70cac2e2892d143643e687b90f2a1e30cac2e289d1147a))) (q (q (ReplayFast.packedGroup 6 0x455e47e8e4909ce17ba8aac845143a36542648a1b19de340444188850d6e1ad4233914591fa23fc72484df11a644f62e180db1a45137e2e084df0bcd44de1958ad1162244dc4ad8c3d19b20e2c86d80bd080944de19584c906be036c5688b1121b644dc4b350db87163fb486d8116a26f25dc88fc4050e76100a864c4db0ea1416e49788fd1f1315dc37c49039b92240a7c3c9e11a553b9e5758adf1dce2bea6fcc5210dfd240e72583ed1f0e3e2448186a50d6e1ad435888811bf2416c3318afb0bb219c47a38840a0b737dc89e4df9865621d4439911f08521154331895b18a630f466c80291496294c202840305d623dc47f891722a60e2c1c480bd022e093c46985c12295240e82d89031bf2392a82dc87510e610a422a86631dc2314c4ad8cef20b2454a7c4c21f04564324481d0cb120644f27c3ce4b1f121ac489b905b110a30d47348f87065645148a9cce714c945168a2913da27a30ea8a8c3e7079e2c828a2c87510e6447c22a896118a6342400a8017003229d453283cf109a18f452c8a0301c23ce282dca3f12be3b84214905aa26f392c1159137110a30d47348f86a26f392c7c486b10d4a0cac51e89771bee44dc3318afb10ee1764214867102d239a4202513d8d1237ba89bcdf11be6379a88fc87510e610a422a866306be314c07090f394ea43bc52c50c990e6198c8644f899c963e242328e691bf23e1e6738f86a1971ef454050c990ea21cc22a8c53007242ae3a98a8084ff09fc4084f899c96220c51f895f215610a4770822b1f12198c58387bd10e542ae725905b90ee21d433186891bf2416c84fc037007237d282dcdcd1be2379a6fcc7391bf2379a7d1d095219e1bea7c4ca3f1d6e08ac13e8ce721163e1e5be8a651be13d46157879c9d1716f430a4e4b94ba2b8c1ff44c9865610b4071835e866f0cdc42d8c0b213e2f0a19bc229066e132489e4db583a212ea6c8c01f0036011a606c35f03261012522c74f0e96084489b4a4187fa253c1548407135302e40b947a98f821d42264c7a90991240e3de8b068f531ea4341887321e61e1c3de85d30d063d2c74543f988ae344464a856b0cea0fe430347a98d06174c7a590ca866f08a419b8bc118161ea43588d4517a11ea65e08b530f5244945e0832b147e3adc6a28bd119ce2e14232838b1fc2043c59b47a9875a0ee45c290e9166d0cde1f6833716360ce45e14337866e132239dc2eb1b25143e43b88731f0e19c2264ca7115ee0ffe86186870d121cea19bc32b07da174c341887710e60b6c19c806f07fe3d7419b8c0d1c950ce634188730f7a0ce21ffc68310ee10a457d905b1c5239a40b48889148a101219cc68310ee21cc16d85d31e963e2419c81ad00fa325433a83f98186417219cc2db0ba61a0c7a586070ad613e403e84d11ea10cde16d84291e9618d47ae8601109a03540d6856b075601f41af8e691b2108a684984c91206143c5b78b3b16da08a45b5830d8f222d6a114cb5d16c62d842df86ab04522d941868b6316c21aac88f430d947e290c7ac8ef30bce136c3a587c716b634ac5b442298b7e1aac5728aa5045217a44dc8d01131a33bc4f086550ca6221c44186f902da15fc23383f90a9e237c49689ad215508a62df86ab15ca2a9452f89a90452221c1fc865513aa3d64864422986720cdc2df8a3f147a29045218f59139a3bcc2f386550ca61be427084e709ca0ffc0b583f50ae6232c4d78e490b5608a43d4830d058d26a62df86ab15ca2a9452f89a9110e4164441846908ce2d5c1e7884d0c7a2c7c5ad80d909ca179c4dc898d125a194c39787310afe30ba4d4c5bf147e28f45218f591272273477985e70e5e1cc432a86530df2139c0b785731351143e481850f17d62d246da8be90776345c5ea8bb716921e1c5f183bb0b7e3e8a87ec7330e6a30ba7d1c32b108a287468085e709b61ef41ad8fa30ea139962df8845143a286c68089cd19de179c32a8653110e220c0b685510afe43f26dac9030a1e2edc5ea85bf16922fac2648e65228a2f8c8778b2d01c236d48a7c9611a1217a26dac32b1b6929164be8a44a28b2d248a289611a1230b48875145845639941958361225b0384887d0ef165939961d583b9109a18f45964db5a25a0d7a287c9030992424c2878a9315b22c645aa8c0b17862f842df8db518120eec4228a1d1a0236542f38e6517ee443c770912d88520d6a887c4db043e43063de87509ccb08ac8604db5978616fc5aa8b1915b22a4c1958db517ee43bc59c83b901c2341c6168e65043e270c3528923176201340a181050e9e32a42ed8fa5899e18c2732c5bf0656341c6168221044e26e4680898d125a278432a86530df205ac0b784cd0a9e310a6dac32b0456452c8778b388a1f240c26490931cca143c1dd8db50d561adc35a8bb514ee2af457e8bdf0f0e2f5c4228a1d143628946808d9519de3bcc8878c2b11fe23f44978fa5223a30b42f385e901c631242aa913ea23b0eec82fc32b22593e965da8afd157a29dc1dd832b0b82170c469822106c23b8407180e1085607a462487010b462e8a6dace65077636d44228a1d143628946778ef311063e943c38bd7223a2f7a7d2c88708ce11a484a89cd1a0216fc1f990ad0ca6179c2f486fb001602242a880e3135536d673283bb1782211450d8cef110644743c38bb88a1f424c2878bc117be) (ReplayFast.packedGroup 6 0x31a62e18c68a2ef3c645188f591aaa28d47798a2b19de36644af832b085e211477084c920be0d7c5688b110442036c188422d87da013c826846522ee08b48894d898d8636228c3c5830c2114b63618d0d070908b6233846508d219442178f19146228ac51a8f59123e257c67d8cd919de3bcc8c4822d027f2a8452d8ae110860cac11488fd185623fc4b883fd122a0f040708c2d06c617bc73d85c322e20464102840702e6079c5a087010a5a04fa116c4651542296c570846708d20cac77084c906be036c0708b1d19de461c112822d062146268c483b91e3228c47ac8465085e35548c78ce71641463e5158cef146a3bcc1148a3119f6257c7ac84650656461c115878906c6036c8c786b10b7a185484a803d11d9463e8778ba0a30f461c35885bd0c2a1be4308892d007a39fa8c4cf19146a3bcc5158cef146233ec4af8f5908ce11a4195842f08023b84264905f06be088406d80e123114636882918b87f62c82882d0ef220946268c486b10b7a185484a803d062146268c490ef15722be4188518995ba2a74188518799ce46168778b76a2ef119c232846908be217c1f6917716922b845508b51167a3c645188a2b146a36646778ef3108a390c1d58b1d0af2460e35286b1168a176409283a30c620d141a389e9168214543bc8b4ca2ef45dc5f49181877645fe422917d943a45ee6ac8f18a2f30aa4203517788ce1194234845f10be0fb478c8a2b146a33bc779850f07560eec1dc8ad116222e0c59a8f890af31bec44186f903c215e425c84bd11fa0b4c497845d031e07a27c4ca8d08be1a943588bcf0bb204941d18631068a0d1c55d8bad0a2a1df45fd450f9e3228d47798a2b19de28c46cc895f1eb2119c234832b085e3b84264905f08020d7c11080db108a2b445888311a23e08a635a8f88809f08a4027831087f31a0c43988770ba60fe42875175a1021be286fcb690fb22d9a85ac87710ea1f4c629431186222db226fc8fd1856137c8b88d2289bf037c06c8e4909be233a19bc7310e5e233a188cae714c20ffa143c6b11d15013e114804f17d62c0c53e83fe809f08a419b831116a6302c0278b3721be301c07083b910b62a3c58a8ad506561944143835f12b6258466c8cef1a1242d411091250d6e1ad48b98c2b08ce100c1758884a2e730b48b8c5c10b86233a85ac0e106560ee432890df180e0a1c1af89611b3a256c6778cd910b62c5456a90b5080a100c443888503860bac35a8c2b07fa45bc6f58baea2df070c0f381730b86452a8a2c0bd02310a1e07083b910b610b48a290b519ce2e141438bd10d6216f48aacfad11110a1e1158bf5043e216c5478b1515aa17945d7828722aa221451f8f590bd6456e26d874ea2ab1f5c8aa8bfd0fb21bdc60151558ec214546544287865617042e18e5f050e138c4dc85eea28b0ee4070832b06c22584684895b19de30f4215842d10b62a3c58a8ad5216a221c44286b70d6a339c5c2838b07123fb4083824f223f23f447f88d309be392286fc0e10772216c5478b1515aa0cac32883ed1c86287450d8a251b2a1e1c6778ef30992417c1af836117ea10a4110915d22aa117c23484670fae22048a286fb070a1f6c0f08bfd180612ec190831b0f6a1e743b18c73842e0ae2476c46921bd013e5a9804f0776301c1d690b2809f19445a9804f1a42301a1f8c967147a0e2c44381051a5d0a1e42d8c3d19b233bc1c48887110a3fac12786b5223d013e4228a1d1b2a04e45478b1515aa23ec7708a8f162a211450e8d9520be216c56a813911f60b942338469143633bc5128ef309920bbc35a88fd1c9223b48a28465170a0f3422f8a2318e63404195842907e2274425b820b06120a1c2f384e3009d23ee4228a1d1b2a417c2648a251de6286c677885b044245748aa846908ce220417743f18b7a2f4441b8845143a365482f84c9144a3bcc50d8cef0272216c5478b1515aa0cac172845f08d2119423383f105de2e1435a83cd024a45141d3824d11f50c4619b82290622216c8ad43118622456a8b6c7bd0e99458e2de8bd2a2b72c6c54a83fe9c970d141a38a0c86230c44725490396961e145a043118622240c1dd915aa2c317648af826f0c621b6c6c8515f84de145c6c8515b96262a341ff505b89ca17aa188c90306561944725916322b6211450e8a1b144a36546778ef30802132482f8ee106c210a4070878722be4584172846908ce0bbc35a88fd125e39240f487010b460d6c5d342efa0b607a437d42e58656211450e8d9506c2038406d905f099210045128ef3143633bc5118c7312ee221444386b70d6a0b948a288fd185623b449789571c920ff40f481730e0210242d185a50412013c188828685cb0b9417582ef050e10240b98791125223bc027516b854a101a8b4c1690ce1459e2019165853e1e728add15b0f122eb28b1c651005e08ac110822722b6211450e8a1b144a36546778ef30992457c8b0915522ba220423484671f1245164228a1d1a0245128b0ca4b153237c4562515d908a286c67788870d6a1adc4428a1d1b2a13244bb8d01044200bc195915ca2bf294c0528df11609457689e911f0b82179c26389d0a23f235c469892b11fe05cc88f515b951a2c4c6f88bf2a23f0bac2044359844a211450e8d95099225dc195913d22b60d6488f515b908a28746808d2322b317bc8a484e71c91)) (q (ReplayFast.packedGroup 6 0x336477984050806439413e91c0a1cb02e45e18b3901ce190c8728909170e24941c581bf02e50ba6116873b17862d545f686510656013c21783ed209a364c6048f19146228ac51a895f1d6e33647798ee106be3f8459c827d238a0cac4af8b551dc2088482f8b191526173c47c840712a60ba213ecbb10b461c0409d827d19ce0e345c35191842a21028c6c59f0a0a14c22e7c1c10b9d364e3c88bb085d30ba4154473b845a19441f6804f209a1cec5a48bb7231a46ac5808ac1065610bc78c8a311456257c66c8cef06be101444288871b2e064c05c91910386364a8c6cbb7231a46ae1dd83b917d23f84596518d88ca2dec8bf8ce717d11cee1168651009e0fb4826918d23562d0c39d91cb232d474600e89e8a3970eac3588b452376354c5a851bba12e0ef48dd8b1c8e77465c6068aa115c20cac21786b70d6a3c645188a2b12be3364677835f080a100c44280b90e7546ae1f6904d2356472c1d583ad07760ee48e69196a39f007450751cd8d6246d48d9884ca36b2e0c8da8b34a397303466b51c191f24702606c32b085e30328e0c5cf12a647024d9c9b314c5335e328832b085e3c645188a2b12be33646778ee120be0d7c2028403110a221c11080b905d61adc66b51c181160aa28d5d1c123560eb48524c0d9fde28c4515895f19b230328e4d197156a2bd4328832b0d623c648e18bb31ab22c9c2ec863d07e146ae55a8af50ca20cac8d591c5238f470c8cb51c59fde309c7f451c38d6a1adc195842f1e3228c4515895f19b233bc1af84050806221406b873aa35746ac8c28888a35746ac59351c1a3022efa8c6c22d07da013c8268465231a2cf48e08ce716a10af651a8ef30df5081610282bd055147068bf83ab077a2d0c2328b3d163a46ec5508ae108ce11a422f885f07da46e269ec6371a79045630c8611017e04528ddc6a50d6245045a2518d845a0fb4027904d231a37248dd51bf816e172430a51bd989208a461551bb809e0fb4826822d231a0eec5df846517060ee459a91b516222b441d5846708d2117c42f91b99e3228ac51a8cef1de615e28dbc28106c534f609283a31a7a0e9c1a283470c02133c02351b58d4a1ac48a08bcea31b4684232918d19ce2ba28c6c4650ca2469c8c6919f19ce2aa28cfc42f0656257c1af8fe91dc2088482f8f19145628d466c8cef1de6467a8cec221055146364af842f06560d7c23286511e3228d477991ad233a065c37d86a50d6246a48c691b38c6a190c594519d9e3228d47798a2b19de33642338469045210bc4af8ee104420cac1af905f23390006016802b0002050a8d8c5410b6946be2ad85b4a35b2ad47f08a9ca35743bc5d951a996ea2c9c8cc8bb2a34f28c478c51a19e3228c46cc91a1108a2c428d0cf191462257c51a8ef3145633bc66c8d99234146962338469065610bc35a919ca34310bc195835f08ca0fb44228b8323423fa40cb8b350df6468e1e68f88a34321142178ee104420cac1af905f0ca22b448cfc46708d20cac2178229233b2904615512d8f222bc288ec9611b3a050a238c46708d211c2889c221188511c64228a1d1b2a417c6248c2b0d6a11c27bdc4f30c01173e195905f06be237405c892b02e5004600680110b9d11c651f89e3126211c46154d179a2e447266ec6b508e315dc0f486fe845b1944195804f085e0fb4826822d17da2a4c56c8b1916aa3c645188a2b146a3d6467d8cd91de625441d683bb0772302459c90ef17a616f47438e7b18d224e426380e308e21014201820d11a624a40b986b3036e1bea238c471039206ec37d44719cf6038c74384c718d216f4195847105d2101c0b98929124a2454469892f022a1cc40f486171cfe1c02238c471131224dc04781e91ef5254678c8a311b32257c7ac8b1915b22a4c195842f07da41344228ee10992417c1af8c090442036c0708b3921de2f4c2de8e871272131c4658e4909c62ec2116c04f07da4134116895116923374889912d07722cb48778bc70d8a465a896d12d232f4614443512d865610bc0e186c5080a2f1c4bc895f225a0d7a889ccdd1692444c6e49191230a22128c8c32b085e0bac201897912fa257c51b8ee1154e218c10f8f2317c5444e66e8b490ca22b045809191075a444a8c9c32b146228ac4af893919b21014201820d0552018c113817301b60d8a8c8d0311b2e46168bd8a3ca06310bc47b892b1e320cac5188a2b12be33648c9840499bb2d24195842f17d20eec8188a1d143635644bb8cef10c6100c66e888492a30cac2178f191456336467784050806221444382eb127a3c645158cef110e1ad435b8885085e0cac66c840305d61014518895f1eb219446aa8c6912a22b8455088f7185624ac0b980e306c617a4102917092a33d6463488870d6a1adc352888505d622244af8651065625441d683b9230a2b7454e9190a30b465c8c2519b81c60d8a8cbcc690ca2465c8cc8af9232323dc615892b232146662ec863d2255465e8778ab892a3221c35b888505d6257c3288ee120be464c1108950927b1ad435b8f191462257c7ac8651065610bc8bb8ae115422d4447e8c2b127a0ff463481731206018c071873906c64656102822ea2ef19448bb5193865613241af80db02e545de78c8a3112be3d64195842f1aaa45dc1dd8ad1162230ac1fe8c69232305cc071918f86c617a48c4c22122e1) (q (ReplayFast.packedGroup 6 0xf3c5ab89ab866243e2287c22d05d10c36443846708d2219443086f9045210c42ab8c4a85d30ba45b5425195ca297c5b18b3b07da09445b086ab0b7e0c345b5850f147e28f45218d59139a3bcc77c88650caa194c162855308660fd40348939135a133429a85730df1143e5b08b630d564462128cb3b04a226ac1d98b5705d2143a4d5c2e916d62d8c5728a5f163e143c5ab89ab147e28f45218f5919f63564779886510c210c421990ef16be1ac42de8e870c2a1bec2ac8113219d26ae5b182e90a1e2d5c2328b1f16d622248778b5e8a1f339c5b542e9861a2cea128cb6315ca2a9452f8b3b05d22dac2878251146228ac6ac8f591d6e33bc4448885110e365c5af86a50d6e26ac58f8ce716ae0cc41c5908b1fda041c1278c2b11fe45c44698b5b09ba179a4d5c5d9233218f45ab833107e109465b18b3b05d22dac2878ae5154a297c4328861086210cc4d58251110e28fc5218f591d6e3bcc37d86f90aae39246738b5706620e2c845813b049e45242f4457995ce006c00f801d13f509465b18b3b05d22dac4d58865086610c4430850f15ca2a9452f86b70d6a339c5ab83310af2221451f8f591d6e0e2c8458107049e094488f457996c61ac45af85d90d6a1adc3d28ae5154a297c3eb8579185631243d78b65155621022bcc7d70af126ae58f8865086610c4430850f15ca297c8778b5f0d6216f44448a3f14863d6467d8ef31d0e185437d855911ba24d40dc81e88a1f119488b42e996c62b945528a5f108a287450d8a251a0235646778ef310ca21841148429086210cc3d282e9111222144438b5f0fae1adc28785798fc21f745b38b690f36209449091b08a1f30ac0478c49140a1eac3bd87e285d31e945728aa514be0fb422f846908ce30ac62487ab0aae15645b487010bce07848b884bb04020c8418d82b90f3a1f943bd8b66845b013c116850f16aa15e45e182e916aa15e45e18f191462366467d8be1108a30248a38fe11672339c5c38d4511c22f4a4a8cbb11a5630122bccf19146a3bcc515898d14623d645f08bed06560fb482689510b7e0eb41dd83b912722e1c6048b391eda194c32a816b02da133437c85731355143e11683ed009e413442f850f075640c45a48ae115422d1c355873b1e32117c234846508ce28c45158a35167a3d6467d8cef1de6443c5a1857916a243a458e884d0c6a1bec5a2813d213115e65a48b470d562a8457083ab077a15e2887c6ab075616fc6168578a063143c11683ed009e41341d683bb077240c488a8b7b17d2443c596511587da413439d8b7917ba2cac887cf6d232d40c628783b907760eb411683ed009e41348188b7b17d22cb47b68f19145633bc88a50318a1e0ee41dd83ad075608b41f6804f209a40c42f291cd221e46b478c8a351de628ac677846708d2117c42f83ed212a15e2887c50f07560eb41dd83b9009e08b481891cd08ce11a422f83ed209a217c5688b11237142e62e88125074e0e8c1a2834721722aea818c46708d2117c1f6904d10be3c8c78c8a31145628d44c68cef1de640c43558883221e2bd455a8578a21f1aac7ac8469065616fc49c86530caa15fc266816b1357179c37d86f90aaa26aa818cabd15fa2de459585791edb3db48464f2388ce11a41958bbf17ba2b4458885bf0d563c645188a2b146a24e44c68cef1de6194c32a88830afe13340b588df11ee26b449a853503d2153c37e450f845a0cac027842f07da41342878b4915c2296c5508b470d561cec78c846908ca119c5188a2b146a2cf44af8cfb1b3226346778ef31dc20d7c441884516a20f3c7918b4321d2213458e86350df62d1409d90989e4716fc06d89390ca6081c13e450f845a013c28781bf20622a5c8878bb7085e0fb48268ee1154e087c5f18f23145633bc44391479a8a4232791c3ed1e463be2887c32b085e0fb48268f19146228ac4af8cef06be221c070910f211940c62328b7b19ce2a5e5f487911749143e11683ed009e413454b873b22fa21145ee873b15fa2af4606850f1fc2471c5954a97837e143c54b846708ca11a4195842f08023b8482f835f044240c43558f19146228ac51a8cfb131a33bc779919f238a035c35590950df6429409d8041155218648a38ab8a33f3c6451a8ef3145633bc2f291ad2163425411486fb11fa065c858503188ca2af457e8b79234e43a48cf8b2a952f119c232846908be0cac217885f07da2a5c78c8a31145628d44af8d99131a33bc77984011dc2417c1af8221108a2b4458890312357471406b90a4a1cb174430250a58d5608a437c8c2b1892233c2a785cb0ca540c65c18b1115a21aac59a83cd0af12a5e8bf8bdc8a1f0cac217850f0e762af457e8bb51e3228ac66c8cef080622144438d9705d61adc818473b8d56465a287c4650a1e4294195842f1e3228c45158a3512be26346778ef308023b84264905f06be088406d873b0d5616fc4418653127215fc26690e5002714d44d68069152e004a872c54f0df11cee06d8f19146a3bcc5158cef14623d642338469157a2bf4188450f8a1e45fc5df427d8afe1334617422d845a1cec5aa8bc304fa0ba61d683bb07722e1c60490e9167109f6116873b16aa2fb4328804f05d209f40dfc8e9146e3c6205ec1bf017a05ca13ed17f18120fb48268c0d16322a4c195842f1dc2417c1af82211e3228c45158a351d6e) (ReplayFast.packedGroup 6 0x1e34586405f8ca2216c02783ed00be02fc82c906b167a2dd457489571a0902fe19586b70d6a1ac405f8ae114b62a845a88b43167a425c4228465186a44f450e8a1b1a02365461e90db21163fb40708c2d18560d841019170817f1ad435b865110b60cac05f83b908e22bd455a8bbf16ea390c2d18465186a287450d8d9512ee30f4726838b21163fb4083824f18560ff44a78173206111c61dc86b50d6e194419580e1062206746038a8b15a22e0c2328f211869067635a86b709be119c48a40bf8d621ad435b885b0656067457a8ab5177e2dd41dd8465186a211450e8a1b1b2a30f486d838b21163fb4006800f016e02fc1298c2b06c227441158736833b2aac35886b50d6e194442d832b033a301c5458ad1170611941d68c35226e10b421588bd18021f7447e9081125e07a438089e31eb23adc63490da833b0cac50290f7143630f40ce822d007a00fc1c88aa8845b0eec87b8a1d1b2a3344116419d877643dc50e8d9519a228947798d990d6a1adc42d846508ce2e1455488bd11fa11c45c0892f0b4a44fa02fc65110b60cac027805f033a221c234846712ae2d4c5708a5b15422d445a183bd1c86038445e8a1d144a2d3c6ca8ef309920d7c37c842b2101255e42d888708ce11a41dc81e706b32f045378af5156a2efc72185a3117a28745128bbd1b2a3bcc726917483cf0ee442d888708ce11a4441832b01c20c441ac8c0715162b4445e8c010fb63db41fe81e70856089c82f914b12b6170c8b88cd9054a101c031817283cf2b4454583b901c204e484181e713c50d661dc80e10622216c72184df144a3bcc114419d8ca2216c19586b70d6a06745a98ae114b62a845a88b43077a390c0708a1d144634046ca8eb90bde13241af836109b610ac10f88bd169e255c442835921822d2a4abc6b50d6e119c4408f6d11fa420462489570ab20c3c408419d833a345a726c32b085a39320cec3b90d6a1adc328885b06560384188819d110a24546038a8b15a23c8645e8c010fba3c847ac895f18d2417c26483610442447a790c85b0d4a19441dc80e1062224545458a8d16262b444bc86b1179e176435b86b5185643a43eb832b0fb23c840c7842d1876459a790cad1077203841888c2b07fa278c4bc8a8b0ca20cac84087011e420d848b789610812342414f91570f3a1ef45f94f21929e0ff4195822b04420aa48b89173081226e40b9892d001e1cda48ac0e107721ad435b885b0656390c26f8a1d010e36548ae8360862302b405480a70e02051c48f89e2833b119c07083b90d6a1adc19584df15162b447b6819d03cf3d644af8c2d23120d820cec6b50d6e119c26f8ad111fe245407083b90d620df4188842d03ce13240ce8961228a36740a043118d4a1adc35a846709be2a2c56886b1179e278c07083b90622247479050e986560aec215822718a6452c338917102d245aa790c5d901c20ee409c8fdb020a050c0268bac8623216c1958d011b2a31a482f836104420c4226fc0e107720cac72185a3143a28946808d951b3a33441b0822109be00f401d814280bf013c02f8b5316a236be5a0878b117a2d3a513c45f079a460a02fc04f00be289c68bcbc1177e22f43c68bbc944f345c5888a272129345e42d88830fae221c233846908be0df41f68d05180e2a345898ad1166a0f3445e8c010fb61f6447e8bfb125e345c7ac8cfb18d223b466a8e8b179d33562ec812507460e9c7c5834704e22aec8b0851519a9345e195897913c61bec0f4818f085a064461d9165080d341642d888708ce11a41dd85a3140a43dc50e8a251b2a3bcc66882ef0df61be456a81e9117a24c456685a51891017e02f850f977e1e445cf405f90b6013c02f88850a1e2aae05680a916221c04513cdaf21ed017e1f6805f144e02b40548f208a1f143c6cc90f7180e23ee45e8e0d1801143e3eb86b10d4a216c19589790a1e10b45028403080a301c5e7829f02d21764338886d0f39143e4f186b50d6e194447d8c0715a22eb445e8c010fba169c47e850e91f70eec87b8a1d1b2a334411682e58f222ac2116c3bb10b623ec172405f87da289c116805e944f366487b91a3166908b63588a05166a08b45e74a058776211464684c8845b038c216845f0d4a0fb402a83cd0bb20494318818f13c60e8c1a28347020605740f08701033a05a433b84d514062aec50985a7117a2a2202fc9e3045a168c5688b35079a017a2d1c3bb1a2d017e4f184670d6a1adc47e892f03d21c0402f83bb180e2eb42d388bd1801017e033805f10b60fb42388f88845b119c35886b50d6e08b45e88a73157222f447e85a317990946840913e845b08b4018802d151617bc1dd8d0519a108b623386b50d6e08b41e68a9d04a223f42d1d0810a1f24bc89f422d845a2b4456a88bd0f1a2b32116c46708be1ad435b86a51eda23f4624892f03d21c0484085a3045a094659b88bd166508b62ec8125074618c45138baf14da37cc5d5404f845a013c1f6904d16de09445ae8b631676143c5558a3f147a290c75b8ef3140940c61548408857f10c443182bf08053db62348467185528166ac8865085228147b68d4516be1bec0f0903119ce2d5c19883b3190d40c622f846509720f3c5ab4f6d9fc22c7a555c22d009e0fb48268b6f04a22d742878b6322321ac46a28b5e940b1a943588b5f0c6a32b442681050756)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ac48b2cd2b1dd23c628b0c46708d2216c19583b9238a469c48f895f0002417c840915d9e32455e77486f8a19b216c19583b9238a10bc5668a87161a2f6c39d8f1908d2119c5188a2b146a257c4c68cef1de60d7c65a905f01ae0884852497b80be013c66a897b230a4332840c0ad210127f64fe87b2a19b216c82c9151219a41e454e50cd90b641648a890cd228d452e031832b032e06440ce8362a28f46cc42750cd90b641648a888c3219a221c44187db0fb2451c67d87d708ce11a4427864315ba2cc447b89170ec2140408a514790b6220c3ed888708ce11a421789e314623fbc431880b222b425479586fea19b2ccc83cc643109d25ee66a91850ca2017c02788c319aa216c82c90cd12f62aa48878ab892f7017c66a804f11861944866885b07da44544bd878f20f125ee42d8883222a1f6c1dc8887079e469c48f895f000225ec88ccd4315f1445642d905917022f34887c3cf1a8543368668acd21f31e3c55850cd8772216c4438883219a1f6c8d3891f12be00044bd90f18f1e2bc24bdc3b9196a088482f842f06560d7c233846910b647147b69081148244844bd50cd8772216c195888711061f5c2178a87161a2eac02691a712be268467d877d196a2a9c1af8bf9043e08845f880d70ec21d3c28084db0c2246342e3893c99ab017c0278cd511722d4a856c1051d15420e2de8610a0d745c44e84f89931a277a791c6431b5f0f9c4274cd78d4a38a266ac04f00be22e44618cc699a3169c5d74cc798061e3c5d7493f9eba34147144471a22a19ba113c8b91709017e42d805f08e22d445f4893f07560ee41d68b83044e2efc6638bdd1e461cea663cbe91e3228d47798a2b19de3364518895f1eb210bc42d832b198e221c44284050806365c35b82eb22ed331e59a8b1115a22a2c5f4885b06560fb423484671f1242c411483630bd246247b64a978f6a1d2a113c05f230a11c45a8805f127e0eb45f483b9236a10bc78c8a31145628d44af8cd91de6216c443846708d22c44568832b216208a437d83631eda23f41108227129e24bc0f4819122f124fe5888ad115162fa45a8842f10b60cac6638bdd0d561cec78c846908ce28c45158a3512be26346778ef3196a0d7c82f8221235642c249ec8cf1ed911c62388a97169111c6027805f10be2324403842f10b60cac66883bb077a2b845508b1d19aa2d0c78c8a31145628d44af8cd919de3bcc49f86ab168e11c4442840508060bac49e4cd599a20ef41dd8aa115c2013c02f885f1192201c21791bb1e3228c45158a3512be33646778ef3127f216c443846708d20cac11486f90df642c47b688fd06c624fc49789af03d2018c03281910b56101c3c2919499a345fc02f4cc790b64684606885b2342335a4ecc5bd122b18442838bac92171d4447dca3b0f41137e6958bac899717841a3884082d71bec37c81b903d21694866405f80be28fc6cc816b16a643dc603416b809e017c0b588fb16a10d662328c8682d736bc51f8d9921ed017e02f816b17d5079e0a280d7023105ae0f38be880bf017c2f2885b009e0fb466888871106117c3eb835916a2301c5458a8d16262b44588906b117a30043ec8bfb09962cd41e68cc717ba42b45e785c502d6216c443846908ce220c3ed88f7126a07a42e28f6d134e242c82c832b122a137c033842b044e0d8c073800f02de46fc29a89c7139a196a0b5c32b031e10b40b58c3b0caa1e744ec829f12fa101a48ac5c508d2119c47b893510b624544f189e119f6273432a861502de23b2663c5d30d0633548a38841068e0d1488c8ab289970fb442d906b1106013c45e8c010fb22fec5468b510fae43e48a38bdd099617444208347068a443c55944cb8772216c4418c010fb22c44443846906562f3c2e28cc7044e417c878895b149e132a663cbcf0b8a04e442d88871622220c60087d908ce11a484189e319f624e4265c61109961e3c66351478ba61a0c420866f068e0d142a48ab2a1f343e437485d1228d43e62e98841068e0d1487c8ab2a28f21041a383451566451628a8760a27f2d3c89bc78b1681446683285490de244560eb8674a21f1454318839d0ed143e62a487a3149a0ae4874c2710ec542e65258a9d15520f34856c637217140c61a288409e4309c43b44e4f8212233c2e389d10996184268bc26b074134160d080c301f908b6116884499a3017c35286ab06b2301c5ee8a8d1626174c341866f1c5215042a48d1110f6255c61d84f9155706843034a279b2a0fc21acc35922622d4a1acc04f1b5e013c3c6879106b10fce45e8b8086b322f45d5419da33a101a02fc04f00be2fac5a4819d17d1079e0278b49033b22f43c68be680bf216c195804f00be0674443888308d2119c0f38b5315c22a845a38b51168616fc45e8b4f0fb63db44d38aab077a3b0a0f3c85b110e119c2348a2707720d6442d888707e6079a513cd1710b6221c233846911060cac5138c0717ba2b4458888bd18021f6c7b689a7155716fc85689e313c23d6449c89cd0bce194c2638e4e944f43dc682822d944a3bcc84a419d8d561adc35a8a77157a2bf45a38bdf176a2f740ce85a321ee28141168a2508ce3bcc47b8935117a07a45ed90810e01255e3de887a922b07a484086fe89bf216c44187d9110e11a44ad8961149e24b477986110dfe132c2d38cc688e311945138b3c817f) (ReplayFast.packedGroup 6 0x50c1b08e4d20be138c2638109222546ee26a91b98b1e14628dbc7250e56162c2db5125a33e013c8db88c510b6449451f8cfb1092191431f8639166e2f045e885bd1d3242ca8dbcde7236723144c987bd0cc621ca8d8cb0f151246628cfd19f16a6013c45f91ad94ba2b8c8ccd0c30d2646628cfce0d233d46ae05880b512d21c9a8d4c85b08ce46963ee888492971f444a551a1964e46560fe83cd09712bfe05880b515fe19f43934993a32a264a8c9d1a12325468e01a803914e21a3430451a1816202d41f7872aa33f30048cec7911755466e2e886029d7f07f431d8ebea333430c7fd84551ef9465601b80392181464e05880b50e51463e020803d0c2d26d603489b494530cac216919a93270d6c22b8a2885d310a425c4201880a0804201404f809e0ba44618992a31b45dc8c4c4331c92460e3d58860886710cc4324d17868a345a4c9ccc516d22cec3c78b5a89db13b44c988f4a2f3278c7c190e31c9145de21891758f5a218a8b9ccfb1eb23a2c09d8e7aa1db28fc5218f5919f63bcc73d90ed1d1545be1618862940f281c3f150db86620e2c86d85c3016e348a8b3c25321154586268855d09f145465b4914b8f162d6a174c2e9198b013c02f8cc4a28f13945d851199dd21bf2725ce4b108108e611c874ca1f33ba43804d938f1e3012662ccc516a9335615e8f18998b364c60488c3180a1e3c5d848ef91de23d2606c5bf0bcd25ee2818cb6922324444658503022923363c68c04862318dc30142a58ba61a0c301405f809e017c46182a4833b23e44a9842f06560672152c13f04a32f9c5a4878f174908066cb88850442070c1758cc4827f017c42d832b009e335442f842f04a22b84550820116863c645188a2b146a3d6448f895f19b233bc779813f0e76101420188871112365c44281c305d61a945a28c2b07fa2d1c2ec8169168619c433b855f0d46063c6348172827f216c195846908ca119c59e88c3169e0a9435286ab0d622d1c5a29199163a038409f835e8403094466a805f009e0c4410088c3169d080642d873b168e174c5508a5b15c20cac8c288871112365c44286a50d6e2d143ee87d90c6a1c5c65688ff169a14540828ce51082032c4f48201068a096c59e8391119a35644b3431184a2017c02788c308ca2cf41e78cd506221ac46a18b4486232d3c78c8a351de60a966958b4084a3335402f804f12f6094442d873b085e0cac18890cd0d4a1adc35a86b1181a3c645188a2b1ab23adc677888521f2359457e8add15f20a942ec863d075a0fc287cc03d007e2af454e8ab9072246645544d65865628ac66c840305d61014518895f2172023c47b8c2b12a624ac8c985c322e205cc110919a981b0c4486686b10d4a216c39d8bb51aca0eb460691c8a19b216c8cb500589ee1d42188c85b085e0cac8c288870622173e0df82ee86230ee4188885b0656471439d8ab523850bbe1dc8e2e84a3119446182ef0d4a1aac35885cf1aca0a941288abd153a2aa48cc8ab8854b2bf456e8ae923322be2128c4650d4a1aac35890a5065610bc78c8a3112be42e45158cd91eb21ad4233846910b63db447f83fd200a036c0718173080e0944152917111a624e426385e684a30cac78c842f08d2038c35a846711ee24d4518895f217228d47798250a14b2e045998bdb23322f32802d0b9231d35968d48bb48b9f10bc19583b90622173c55a80e11e32309e613835e86232bd407083108b9f216c19583b9238a1aac2178f19146228ac4af8cd9196a0d7c82f90cc85df173c6b28f19146a3bcc8528f19146a3bcc84a8a2b19de0cac2178a3112be401417780e3236d0bbe42d846708d20bba6b2cf19146a3bcc5158cef14623594852cacd1a562ac281eca411ed93596217832b12be0d7c42d846708d242c22e7c46708d210bc42d832b0772471478c8a31145628d44af8cd9131a33bc77990b9196a0d7c82f88830442038406b8af5156a2ef43ed8f6d214a29020ceccb50b9e06726aec5d10ba6423265bc5c70c2125ee02f8cd5085e217c42d832b009e25ec35286ab196e423457f85d10c6a35748b38b2b228240f45bc80d508ca0eb4513835e9abb1aac57e8abd10b60cac1dc91c5238611946b28b78996f1ac435b86ab085e216c1958cb721f244641d68f19181a28c4515895f1d6e33641af838b080a02e408b8d5d017944668a886b1228d43e635891b308ca454442750b9805a00bc1b14cb78d6e1aac461842f10b60cac1dc91c5217243e478c8a311456257c66c835f196a417c202840301ae08840b9892b196e33bc44287dd055143e61dc885b06564714217914b1e3228c4515895f19b20d7c65a905f044243e435886ab10b644648d2514b88ca216c19583b9238a04e42e986b10d561a942178847079e3d9c5548ae915d62ddc49f86810d0a3c6403e8a3114560aec4af8cd906be32d4866c221234942e642d832b0772471435886ab159a2c345e691c30c6a11946b28b8092f733548c2804f00be33544bd90cd10b60fb4443905908be452c020803d157a42e455c8f190b8a28c467d861aa297458442d88830fb6221c233846900be33544bd804f219a10bc78c8a31145628d44af8cd91de642547b6894f0df6452c795516b9a562e8a8b3c85b22a20f9c232873b16554586027805f19aa25ec86688c31e462cca866c8c3219a461442d888722c2)) (q (ReplayFast.packedGroup 6 0x23b21fcc4bb0e3620ba08cc46504fe013c08c88c107f242ca216c63f07f50fe623288c11cd2454c4609198823309fc02781190e3244d41fc8dd6880313d43a543f9917610a4232846906560eec87b85a30f0e287450d8d95149e10041ae835f04420fe450280e101b610b45628a81160a2c1c59784551a2218ec0fe8f7d0a9a16cc5d38bc90e4e39243528910885b0fe43e383bb065610a487b8a1d1b2a0d7c06d8a0506ba08842008d010b4622ec233846910b61154439867d0be23df45258a5314f2399435f911e87f310a41dd832b21ee28746ca835d0442100450d8cef149e1e1c45d885b07da10b45dc8ac515022c1458386330c820fe45e48b2f17ae239c4ee8882885b10b434686910cfa17c45388d108e3344d46eb878708be21e438c867d0be222ec25d83211efa359454048e797722f5c31986bb1791046613f804f11ce04646038dd791762c4c54691988233119422f832b07da0eec08c84290bda375c58b8b85166e231c701c1fd079a12f4169845d035a40ea6ebc32b077610a42f6878708ca380c45d919315022cbc22a8dd703fa3df471ac5b30e55380e45d919306560eec21485ed08ca10b43488dd79a2200cc01a8a6514b22bfe0fe83cd02cd10b63e38e6082330eec232845f065604643c385ed15fe22ec6b28b7d232a2cba08cc3bb08ca11a422f832b0dea10b46eb8ad5151e2bfc07090f7143a28946808d951b3a0d8411080e1227a38f46919171023123b646388ed11a1375e3c38dd691db07ec4764dd79176464c8d88d6591761f1c43a4ca38b7e1952473c27f11ce2a345898c071ac22efa646c0c101f9239e13f804f0f0e239c13f804f226222ec8d191931ac12bfe5c28b37118e4652520c3211055277642d85c50c2a184472785831ed923b625d88230e55239e5e08af7177222ec4c94119922624c408c81eb028121e645d88768b531edc43c427f90b60cac0278aff085e019c5708aa1169e09fc2d488e7226e2d448c286450c72221c8d48d97163a2d1436280e1011e3c644a98a311456257c66c8363040a100a473cb430c8218fc58e8b510d8f45f472145ed81c2390c646835e8b532a84570842f10b60cac89b8b51219a45ec51e91a91b2e3c645188a2b12be336420184050386023c4a982051bae32d2263c8c5109909fe2328b3d04fe27f4322863f0c722c745a18b45080f239c78c42858fb6141471a42838efe2d2a140c207045d09fe89f8b5083cf16f40cec61502133a74422406795fe013c37a88ed098e04240338d330c8a18fc31c832b085e17b442d91c7033a3c645188a2b12be336467782ef080a221454e8b2903861aec6b240678212131c37a80670c8a18fc0f383b90f1e2c920f3c32b085e17b4421911d238e06740df81e6840303840a141e788ce11a4217832b05de132465a835f20be2a7411080db1e32372c88f419d8d861e3c7014067898e04240f386f5033a3c645188a331d7228ac66c8cef08ca467c8e180670f5a1eac195842f12be42e41dc82010d860a02100c4651481019e7ac888108ce11a442d82850aee23f44d780670b7e08042aa85e680cf11a423388df13ba0cac2178f6d1eb2216c36385bd1272019c233846911fa26bc100c78f0b51019e0338406833b22042338465085e216c19591ad233e470c78c8a31146628ac4af8eb919b233bc2648cb506be417c11080db040209fc3d590ff0d7e0672100cf5908ce11a442d8577223d079e65184c708ce1194234842f06561bd48cf91c304023c64518895f196a0d7c06a8dff23161afc35d88fd11ee24bc48b8a411fd207ac14181e694832904462910483cf247c0f3518b93fa2de2706c8c51fc12906462918a840327f45ba4109898e2b3458681091482191459983b9040129065868acd14820806217885b06563c645188a2b12be33646778cb520be0802084cb0d150e2b3442d8e0d0c8a18fc31c8b33177a2f345d58109234d131e42d8d330c8a18fc31c91c5232e1194195842f0bda3c645188a2b12be33bc8e582ef153a131c59451cb96ea47264628ce68bdb02a456e8af50bda2bc288ec02d00562534200911d14ad471e3c78b9ea38b10bc1958b33177a2f345d582ef01c216f44ad8961149e342430885230bd5375e4628dd6a38727f457451ad93fa298a8cfc9fd155129061d68a409c1b1194520cb8113fb23141fd48d585a60c922f6c0e105de23546f54281a1fe0a04514440787fa0cac03285550bda036c5208173041a101a142c285102123b657f8e0d13f9131e0df85bd08ca216c44187d90fb6131c78c80db146223b47e049fda302300239bc8f913f9131e7b6842f10b60cac1b1822104563c645188f59127217b42638736946f28ac4c6865292fb25f451b4aff809e467c57f91ad16a54706684893aa36707f439251ad916e46b2892c5bd16852bfe8cf804f224a2bfc6635113899e13e2770d1c3185537fe2e986790c052bfe46286a50dea444c8e0863915fe37fc53a919895ff46cc8e0863f0c8a231435286bb15fe3b841dc91c69dc346c477089611a1247148e3ca59233147168cc8a7114da16f482dc0e120b5470646291b32381241e48386c6a383464c8e24ee1a362470411584291dc147163c191b0a3870cdc49651c1a33221dc33e8a78a3632a048cc5113918a46c2084c04d0b7a03841dc832b1eb2247c4af89390bd6) (ReplayFast.packedGroup 6 0x228c03988990b32465a039ca75002a005c00c8eaf142646544518a7d23620c9c039845f03ba225405186eb091e299481c8367229e44dc4f783ab22e1225644a91c5802e41928e1c7fd014546c635286b1152a4656451889b08f211fc81c836723293abe53e8a750032005c00a8a6d1eea2a0475786a50d622a5468d91a18f02009a7afc4791ebd3abe53e840b00e201d442f869f107e1a8c7b38019002a005c32189ef14da3dd45408eaf23371dbc4f650cb87ca0a62757ca6d14ea3abc54a90cb0fae33045218ef31a561f9454450cb94ea20fc0388019002e00543b18761049a140428c809f0b2a163c33b8189067a0d0c4fd90b19f9e2992757c83f00e2006400a87f70ec2146404f86e10b1e22847578676a15b34ac4f189e119f63564308883310c142ae1788c4a937b120444c440b807200dc2058df5079e0d0c5348017002a006419d89fb006600dc42588ad11862a54013827f0ed6143c542440b94ca20fc7a58a71002a005c00c89bd142629f453a8a4b007200dc20588ad11862a540138853215a21843d287a7215542b635888530b7a28c45158a351eb233ec6778ef31cf63a647c08cc10fba42c2205c40b1a7e29827f2c92d1455102e53e883f1e9629c400a8017003226f450990cb0852299453a834f069a102c7f28a951136466c35283e718fe27ba7f2c8530d62219463f8a3114b233ec8568fe4a337299441f8f4b14e229d401a8033002a226c44c86a52086166463f8a5902ba07c48cbc7ff0145432e5328a75006a00cc00c8017002a46544fd834d21962a5423c889b11321a94821859918fe29641f3815d096e07c417c80a2a32b0f6c55b50cb94ea1ac45328017002a0d3c1a68c7f14b20f9c7f28137039a11dc25c4c7f8b7a31fa7f2c6b110a616f45298a4b006a00cc01483e702ba078453686fb13c627844ef8f5919f6356467785e70c2221944308fef11123fac2718505058a3f924dec9bd11724652607c1e10df526f641f8f4b11720fec32488b910e60f3c8cb8a95068629a442d883f1e9629c400c8a7d14ea1ac42de8a5500e601c403a8a6d2336303c8d08671137a432c3b791b1150a146405187fb1e4146c605080170ede2a148d6c7f920c526f600a8019002e275c29986530f7a27544de8a80a34320fc37486f1233f164433a519b806a00cc0f8812102b9465e41f8f4b1146465c78e83cf08fe0fec44c85990c92466c090814f01460be425e519b806a00cc1d3815d060607c40515197914646568ca887686cf40e41b3917ca32b005c00a845308860d328c5c7ff1131460641f86351ecd45f681c8453156d45c652a8019002e0054087838b12da255474c8e8b0b8a285c19c89d6a2a71fdc542514f87c2114c89bcab710ee198c62951358c66466a898c7c10f7e01f288fc2530e660e3408888d2a23b03e41ba510588520de2866c5090a1630ba85cc45908b601f2659c87510e6116422d8cb29b4f21d4439874d0362369a859c5bf1859417e3da8824a07b16f407089c10bd540ee0d284249fe70e2c635cc6b12cd39a621082cd084d399641c835c9537174c6ff86791a0a19c454d86749cc3313c42e8b909c9f09043e087bf06e60ddc0d6807c9c9b215c6278b909c072c0c00e801b142131061128c409baf10d43d888629ad30f241d047198082312438c4d65987a24b41c583890e66041c085825695ff10bc8a7835e93bb0f646d649a18dca2004450493d915a43ba476c8b31fe521e60e9812e8e3316040e48c2a85db0e2c176838c8a07171c28186168a1f09a41e982988443230c67341198c0618140d88d6881af046413f804f0a1e21e41f6885f118e119422f91811706035c59a863b0c8207f41e68055097a0b4c22e81b1035a0574082822114563c622e7c01d003e0112110cbbf179e16f45d688c7149e185430b86a50a02141c69a8bfb103a1d8206bc42f0656173c1dc8b1115a22a2c217846708d2216c1958bbf0c662eb45e7804d1e3228c4515895f134233ec66c8cef196a417c1af8e4d0442035406b871917ba174c33c860709b623b42988577207923b62818505127921e64ee827f009e0fb408c885f0a1e231c8c9846508be21e44768b831c062cd2476c3bb10f2013c08c850f085e1194195805511da28c44af835f0f2203545b98aff164928160fe816691db216c21788630f4a0fb442f84650f222dcc59283cd03fa1d340b382d7035a117243cc119085e0cac2e7827f009e04644639193077210bc1958879177e2eb478c8a311456257c67d8cb506be087c11080d501ae23b2488c6bf070923b66ff8bdd151a2a2c38c8bcf0ba2180c3478caa8e3333bc42d85c50d761c644418fb70c2121e650281188a1f119422f827f009e143c43c88c7122121e6232845f04fe013c3c888c711d9143e2878119085e0cac2e7450f823209fc027850f13ba119422f88c71aca21e448886410f222c926b2c1bf077232d453cc21f0ded28161dc842f10b643dc50e8d591b2a218c65a87a51db1143e28789dd93ba2eb43c48bf293bb1e1c894450f84fe013c463846508be143c476879112232e0c8ca8b3491db2dcc8ca8b2491cf00d401c860890f346845ba450f9bee04640df850e8b4718b42ca8d488a1f013c13f83b90232117c65a821f0a1e168c3a647198d76184402085070a061414584893c8b47231c8c988d10d1e))) (q (q (ReplayFast.packedGroup 6 0x6400b8015006e478c1bb8379141e0eac2148a899a9a2112051ca8923e2470c23c84810906471405151f5876245fa8e1c015002e006454491f5141e470c5448898a3eb22b444c51f39abe2972758ceb113ad47c654491f0a3d716fc8f551f1912e005c00a8019115a22c46ba8a0ea3d3044c30a498191ba260421c51c3916235d66ba8026a197146c3184a898032005c00a8a65238647a48658a0f013a00cc01b8d7515121fb44f682770ef629741918296a3df1b8c44d51ed890622cc8c6c6d91135454e42b918ca197120c00c8017002a22b444d86a50dce076c0e88a7523da27bc74c89cf12de043c0198019002e005401b91e313f60ca41d7838d049a454c8658a5ca2a7094c8a951ed806a00cc1f3815ca3d7038457f51e380e600d401b91e2a3d316ec0398840a3871ffc8e151e7925a286a8f2c443083d3b5e0398035006e3b5a829c07307560ec48298a60a3c70f6c1bb51e185f20c92658c85b08d232c22f6c3bd0bd9477e2aa8e86a3bb066c73d51d98fb61ad444151d588220ae2142c6c30509474e18b8306a39b1a9c6955181885e271284fc5a70e012ade132847b074d01ce00c8017002a2adc0138073141e35d63bf909e956f006400b80151aea2adc45e8a12956f35d455b88c714f92ade55b91d30756460255bd1d9152a214c1938a53149600a450e8a1b144a36646ac8cef187a3bcc432886123aa10a41628a810f5e08a48e686b723ba29a4217843314c2312487f8c2b06762adc4428a6507563fb28eed1d9152a366450d8cef144a3bcc4298a1d1ab2218443282c523aa2a043d791cd0d6e08a461e8019002e00540398a0f064e294c5258029067a0d0c4fd8a6507623fbc6248c2b23b711ac7f68884a39b214c1148883110e214c5298a4b005222041788f83239a1bea8ecc8b11ae940e615a879c9d631a0c3034d758032005c00a9039152a46046ba833b07b229944f787e7112e22640ee845f09023ac405186e5143135d681c8d7515291cfe6ac873f10c130a66148844a3af1e1c4f45039a072006400b801510a6216c50989db0f6e3f1281cd1810756474c50e8d5923aa40e239fcd0113a21cfc2f351d58072006400b8015006e1d443d287c710c2284a8e9c019002e00540398845141d47360dd8c4aa0732a0400c8017002a01cc507878514d935d66ba847908fe40e278dc033006e3c6a8c0c019002e00540398a0f006600dc7ba8a810f0e46028e5c1dd03ae108a8cdc1d902b9460652e8f1b86460a72758c019002e00540398a0f064e043c1db8f1a80e701cc461919b109501ce7588a6123362adc214833d14d20cec039883f14aa006400b8015004e114c5098857238e29f44328a351de6460454a893d115a29b469586a51c1e226c31884831c4546067588a61067a29a400a80170032466c55b84531426215c21480732302471c53e886514563364677807500e21a8c19d8a65107e41647c686a50d5605a433889d6a38f18e48d8c8c51b35466e75883db14c1465e397873111953ac600a801700323ac45098df79172212c6fb83e514b9397e5298a4b00520d842648e5ea2fb0fa44264eb180e64604538834f0032005c00a8f7515023ac41d5884f109618f453689ef09ca0ebc0708a150bde0d0c4618f5914d2009c5188ac29d633dd45408073230229c453684e51d62258468485ef00e646048be8a709d6301cc8c08a711d6245f60708a59229f18f46d74eb19eea2a0419380330032005c00a803706c208ac52e83e5053a0c8c8d04073864e006400b801514ea01cc758917d14e216f48cb89fb233627bc0708f75150246c454488c1109629b427285eb138623a41f2914f06c146c600a8017003201cc4628d5f0f0627a28cdc3e700e61914427519780e646564628d3ea2fb20fc31f8f66a26f1d843b387fb04e53ac600a8017003201cc7588a61067629944628d9b0c8a27bc1d98e7d14b942c63ba80269d630eac039803500663ac452c8eb38c8a2812758c015002e006403983af23922852741c5bd01c23a0c74c4eaf940639562de8eb088171edc3cd43939b6e34aa039c0150032005c7578a131afa29d40398a9514fa005400b80191d5e284c8d8840b064e20fc75986831ece190c4eb8a6d13de21642e28f7507b62a044fd917d138e273c4e8896f0e5a2a1472a85010a321fe43b1824d072642c272ac3ab064e1d9c89b824d1caa29928bec019002e005474c8e390c2228545428501226d3ace53e8a710b7a0eac8d883270032005c00a83e713de3dd45408eb307b627ec1a68d0707a6453e11589e89d67006400b8015067a0d0c4fd8c7f14c901ce53a8a7d002a005c00c8eaf142646c4039833d068627ec5328eb3229e29c463f83e714b1453e75983ab14ea01cc1a18a650816005400b80191d5e284c8ca88a314fa46c4193883f0d063d9c32189d714da27bc2e28f75021e3a6454089cf12de0e341c5824d08be22642cc85190ece466a759c015002e00647578eb314250d9e22f8e9e80e7005400b80191d5e284c451807311321fdc1b3513787261d9a1b3c015002e00647578a13114629d4205919514fa46c4193883f00e201d44f683670dc6275c34d85c51ece190c53689ef1c72273c4b7913714ca40e48be810f07560f7c1c6825313d144de4258019002e00541e988959bee27a21b3c019002a005c7578a13232a) (ReplayFast.packedGroup 6 0x5c00a83cf0796475c5074eb18a0e3a762e286a70c213a4e36f862a9cef04b41d44e5f8d860e12546c2f5097929b62e28e5e8b830e841d2847d026100ce53685c1151a3dd45408017002a0064019878913d100ce00c8017002a00ca72fc6bb0c2939662d888249bef216435d88869beb229444d4d758b8a1a9c30a403380663c6c4f680271eea1dac54040378ed6009a019c029006600dc2874d4d8b7a185a6a3c66f198b16643cd4c3f8ffa1b844504a95837606f444349d784ea0c0c4eb4a85879a29f60928d7694eb0c0413a4a7185721e8a52ac8b114a929a64538fc494cb07d43914a5588fe2262529c10f1d15292e42a8864940b16fc2f449fb8c6e43924ebc2fb0f392706672825a920f0ad43d148e7856a122c21345058d861414308489589c2234a292c8871b2e241a051c2b5084d01d63538e9880e703842de903d06be256c4b08a4f1b3a1492038c0e1138238f201cc6391da100d62df8e3d0d763a4a014c015002e00640148a130b8237dc5464029802e005400c80730b822a3453280a3152a294c50b8017002a006401b902313f6217c01480350c8627bc1d78a7d0c6a29d4358810f14da0ca444a80330032005c00a803707ca3c6c14c8027049a2954695403580e200e401a80750c0a239c2e9869e8053214c1948a4b007200d400c80170052005437a8d4d0c7e281446286051bfe27bc2dd85d113ae213453a86bb07ca043c4f48a6d009a3a644e389cf1b2a27344e8892312de3fa432a865302860514085838d099a02e40f5824f187d29860a18e59071929761298a598a0e3f3a529ca531502179400c8037195129561c68c3d13bd294e00b8015003217045468a5314b20f9c536878914ba3c6c8d04a5394ca005c00a8019006e01cc2e08a8d204627ec0518a9514a627a43c48a0294a703841d788530652294c5258019002e00a400a83e51e36009c3d38953086e10d452a8361044a21845188f5922b217a252ac95f146221824a9cc2710c5236e139876291af11b41c581c7110d1d1621a9174821711b4085838a8d73211474e86168b83006400b80150d72170450146b98032005c00a8d748b831e1454087b5007200dc3a94337917a3aea173c93b107a342447485eb0e8a0d8215fc6830553174c303427d8d562164443865508be05a4210413f849a0a62039ca65014629a4154807304fa296454a8019002e00545078a131dae27ec1d8813f057e29f435c81fd002e005400c8ed713f60ec42328331006a00cc1c5810502ba0f8c44a42bf90b611945298a4b108a286c6778c3d111232c44428d9721b504fe00b801500323b5c4fd83b1152a216c2328331006a00cc50b82bf14fa04fc1f186b9071604140b18637108a351c53a42bf802a006400b8a170c82468a13ec019002e00545078a13152a119419883b7057e285c13e8a7d23461a343198f4b14ea16ec2e9810f13ae0e2c35d896d12aa3a6215fc015002e00645098ed70032005c00a8a0f13f62a5401c80371bea03841db885b08ca0cc45298a4b0052390c50e8a1b1b2a33bc61e836120b222146cb838b0712080c0e38fed020e30ac19b906a84fb2a5437a885b007200d400c8017002a3b5c4fd8e43143633bc82c86ab1aba3ac2039c015002e00641548a1314d2028c54a8a6511723b5c4fd82bf14fa01cc2e083af05ce286413e8a170c6a17447b3427d875e1aac42d84650662294c52580290b7e30b468389b919de30f44c6892d111a0e2c32982071fda042c083827c8b83005400b80190552284c45c85c080e7299400a801700320aa45098ed713f622e403983ad23e501ce00a801700320aa450988b914ca028c54a82bf14aa275c19c8a711dae27ec534807301c217066908a5888571cb471f42e794d2119419886b122e101ce45c8a9500e643cc2de8a6d05ce259c68085e885cf2a5453e846506620e2412685bd0d6239ec4dc8a4f1c72184454285010ecd01ce45c8017002a006476b89fb13ae216c232833100e633141738c2d14c226e2173c33106be10ac1b084c914da0b9c4b38d010bde138c72f91f285cf170c2e0833114a6292c014838b0712080c8a488d711b63924495895309c602f42f789b919b210241738204998b005c00a801913ae1194198807312b6298661e838b021e3cf450c42bf802e005400c8ed713f622e453484650662353415f8ed10c7219145308a7513de275c08780e11cee0e2c2148c6a94c329a423283310032005c00a86390c8a29d44f786bb22e128161f38a04857f006400b8015142e18fc8d142a994d2028c5328cc51fe6298415491e315190aa653280a31fe6298454a905310b611941988a531496211450e8a1b1ab225dc6778c3d205641646cb838b07123fb40e3808f12a6216c1988465057e01cc01a8019002e005401b837706f20f5c21489e90806093c1544ff38032005c00a8d4d1fe645fc5074ff39a9a10bc54a84650662006400b80151a6618e431f864514ea29c44f7810f01c23fca502c035006628126a6c03500660eac1d783b114b23acc5464cc581462a54534885b14ca11941988a531496006400b801514fa35344fd873b085e331478c8e25146228ac4af8eb719de33647f588891b2e10142018a1905d630ac1fe91c3151a0f948e283af000629628e2c35f0716064c05e51c3a0a645fa6a6c0a3152a29a442d8073006a)) (q (ReplayFast.packedGroup 6 0x214c0528ef10b7a2b7c05a80b10cc61c9c57986a51d2a2c2c69f85bd016602c40498091012a15e47778aeb021e3a6419483af139e01cc4b784291e92321a777c095012602442bc887f016602c474283cf04fe3bbc25e50ab820a3262778c8f11de13b3e2ef88409d2f1f74235902a9cb70f2c7c745858b0a461a6c4ca4f19de3622631c5e118c5340e11d837895331f848154a89947e220a052cafb014a2c4c462925894a328fc51e8f591ab248e42f340df9b962812052ce9715be17945448e5b1a0625a457d9265162e2a6405a80b1014a024c0488a51012a1c9c8d586a50d922c6c5798c7d10a616fc4228d23143a286c06f8d011ab2273467785e71496218465186531106221c27182c5038215fc8554a899d9e25a457d9265162e02d405980b10126024404a842915121c9c8d586a50d922c6c5798c7d10a6292c5158cef24812a262148afb24ca2c5c2f2926b151225a457d9265162e024c048809510aa215c63e8aef0d9217646498840a4d72b7c1d583bd077e0edc5738ae315d6090424d833b15ae3de276fcedf15c53b3e76787b5161d3d1e0678f4724d30d244c54e5b95be0eac1de83bf15ce2b8c1208e5aa4cb22fc93252678a9219ba932caf324ca1ef458387b71d494996439867d0be1498e6778c3d110e20d4643526186ee03047bc41e583ca1bea92fc187084926d64da85aa936326c42d552318d4a1a9c91849bb938e3a644dd525d917221ca92dc1870ce9390605980b11c81496631c9192a3572bec36991aaa4af259c6435255897a11e422e525387ca0a6a928c5c521a237da62dc0cd18b5493e305837d07c602c40578091247549362808ca0a49702cc057826907a20a6a924c46b0fba222a923ca4f19de14143ed8833110549162ea8f7aa48714643b0524191061f5c4148f26a47f136c3a5523d849a1d9a91dc16702ca030409b523989b61c7443048f195e623c458592378f0a1e2c583923587ee2c3a919c7bd162d48c63378c7ca45f03e4301522d84c60a5a915c7bf09e21e6c2cb84d8a45311cc91381a1186d489e1e18374a44b0a2425a52238646209a910c4571875487e1e9884a8c1f20ec3074a75874a29d41d1521d835e382c90dc02301fd486615b87a0a4230ddc1b981ad2421485e19e8373242b1114223807ca4270cfc1bb83730e9a1d3c0d6856b24230b6c03e520f8e9a1ed4906cbf924171e2c5d4520986920d2c50a5207856a107c182879c85c70b8c8d25205888205fc0d95203936e290a8ffc5d123fd48062f086df030619c28ffc6350c0117362b681b100f9172e2e585cca3fb47e43498f7d1b9a47ee2258874a3f321dc439844d1b9947de61d845b10ed47ce1338762930b10bc21a846f130a39220ccd0e30df21bec2cf8199189547c637391e38906226a8ebc8a723ab200c4de51c595d6007400d801f1429470e45e8323105d468e1a0833f15660cf483191a189aa1d826edc3890fae376a8cfc5d3233e38a2824c0cd209127be56f801d003e006c4f7442b865210aa2d2c5a50ec9170641f85c0a333031c08051679796459c5c64cb786ee031c7bc44c3898632da659c7f70ec1005600a8cb2a173005485c45cf802a173a4a5c015129544c600a91309ff700547fd4c59802a3162727c0151c9d369e00a8da68233005408c50b5802a42d269ec0151a790ffe00a83fe9bdb00546f6515f802a457a6c8c0151b2141ce00a9072a18700548615019802a4062834c01520d1421600a90848133005404c504f802a413a833c01520cd2a8e00a8aa2812f005404b4045802a011255dc0151575026e00a809a808f00540235061802a4182024c01500912ace00a8ab2943f005450f4f7f802a3dfa468c01511a13df600a8f7c9f2b00547ca4ffd802a3ff27bcc0151ef1373600a8dcc9ac300546b04df1802a37c2688c0151a2137ce00a8df298a700546294cab802a32aa03ec01500f9315600a8c549877005461d4c5f802a317a744c0b501623a228bac83f0cea0fbc33b517189aa140437a83ef01220254352883f0a2a2bcc3758afb0cea3d1c209841d22e22c5c43b888f0f4545c68b887a50f4145c664f90ad161d43ce0d881a5084515ee00a857b008e01243b389ed13d61dbc50150e58ad613e22bdc7bd0af541ae27c8606941f216435d88828af74394013857b20d6283a2bdd0f313161a5400a88b90af543ce43990f310f545662ae854aa2930b348ea50f3802a114c24d84a908862aea872c0151316358286dc2cd0f41414e16582b89ecf00547b34ff3a0a63fcc45c8a0f004e41ae00a804700921dcc3b389eca0a722f47f9c4531c2221d27bac1ab03fd3c6e0d2818a9c23384478d8a0e9ecf1f5c3ec8ab313d93c6e3de89eb0f6e1dfc0134e11802a262c61d845b0f6e009c3de89eb0f8a026404d8f1b114621dc62981af1c223d2c19e90630fee1dac4f64f4b86ea0de41ef82469e3700544c58c3b0f6e009c3de801508b6025c023804501323c6c5078cbd07b622e443b81ab035e12e41ba833d09253c6e3bf89ea9daf005476b4c418412096a3b2c6b10df1138627384e1188116063f28764837b185c2c086148283043430a81bd02813b5e45f91989da30f2c2398d9e9d7711fc540c3cb074d10b6462842c837f06fc65a40338ff640e2014c8a5113100660e98130802f205439340159eea2a0401980290032) (q (ReplayFast.packedGroup 6 0x8c062834b01960d041a38aef0af22bac42b842f10d228c44af8ec115be3b9607083af06bd3b067528b07016202bc036815d07d20914654439d9d820cf4577885710c228ac677833b15d60e74049833f04e6333458783db109622b458d8c350fae1f643b18b0a9d830e740028af71d4a2c1c0498091012a15e47538ec115be03843a784db21c20e747538ea5160e2b8c7608adf000a2bdc04a8093012215e43a7832705de10bc57783490686262c13984cf15e61d9c3be8b0a9d83001442f806b020602cc05880af00da0f9c0ae8b1707360d0c22e84b4962f01ac08180b1015e0244760439d800a2bdc052806f00d6217c35180b3016202bc0498091012a394477e85790206262c58b83e5053a0a6c10f88611462257c7a38adf073a3b927a3c32701c23b241b183af085e2bac1a18aee873b0e740ae4f419ca222b41f292549dcb01ac7288103016202bc04883e91d833bbc949815c962f025404980911ca215e441f885310aa215c58d8c7d15de15241a191750cde2bac20e86a50dba1e8c57d888f18fe4a621f7c4f30c0d00167528b0707de2c4c3318ec1246a001477286070c06024c05980af10822c5c77e827724a53bf67528b07016602bc11a8219052d3b962ea85d713160f947a04ec187de2c4c91a92a71ca201ac07e85d724e539467528b07016602bc7284cd78d6a0e124b4c45f0715236607c83dd06ed17ee07c864c87df3bf4002d2351d4a2c1c05288d91d8225a401184f30baa305c66b8b131e8e2bec00283ef108217ec302864d24960d343fb8ee5112d17ee03580fd0bf6492c9278aea800b02945898095012602447528b07182e15e43a7821f0c02181c32680d5249600145754f4780d63d3c30086070c6e03f266bc66323fe4aa24b4c8d9012a25a428c8cb292d348d4760898b19ae182c4b490d51e8e2c4a86ad2731eb93d1e91b8af29d833a9458380b3015e08d49164cd7812a335a46cd235012a23642ea8cd78bae174495548d99636214c91a80930122025442092b10af2335c011802511b22bbc1a692af1d0a492c5188b1315be366472148d99636210404a8093012248d4958857919ae0d0c5758c9714623d1c6cc88d91d822c4a7a3c02310a62bcc5188a2b1b3233bc44187d70ec2145495490d51625335e6758f4715d6335c577834b24d1335e42980a51606024c0488095255e1194515873b19de31f4444888712d2335a958cea5160e39742798c169ca3090472852af885e218a956c3d706e500161d88004a5533a9458380950cc64aa430384f32557262c28c8c20a5533a94583806b2552190c2fe8c1701f94aa6035884f19fa0fa407e52a78c860fa442752a58696210291acae3254a2c2c7528b0715e61e3c91a48d98cc6029458186a50d622bec7ae8635109e236465652a58efa2bca951c21904e54a8610c88408c1f183c74c4259849a096294fc8c31b014a764568fe0a5370f9c777529995be4a5e1f4884aa52b11fc1d052938c7a04da948c213048d4a3e15b879c99bf176466f5255816602c4036806b24aa12fa946c26107414a2e3f39289916248c623c88988a3f2bec2de8501014a2c0c0498091012a2bec28f861109ae1354918528786520e32942c8ad1d3d4a0e23f8e9ea503009428c527f88fe385293ec0d508520dd277ac5bb10813a967528ef4a4f7181c30485d10c9949e6221887aa4ef28c46cc90d515e549d624984b49d4b2bcc93a88c31d4949d65798d5f0f122b8a939c0c510812576194895ca4e3008c07e526f9dda2212936cee9192d49ae35885bd0c223e9c64b52658aae1c026b4c33b1ad149661a18f3ca32708441234f918bc2177c4c54f499ace325a7a0c0b3015e0a74108829a9e2f0a7414d821104913bc626a851a9c7717744204dfd8d62321c74d907c962f17cc2798f40958f171435d8e388de713cc56345f1900a1e72052cef10be2029457b9265162e02d405980b123261c9c31f86a516262bcc37986cd1636214c6fe8b0f21aa287450d8d5919de220c44387d708be20ac25d87a51f2137f69328b17016a02c42f887270de61b3458d80a515ee464c31f8b130d4a190456f8e3b1e2d1bce0528af7232618fc5898af31e4e029457b91930c66024404a80b5016217c439386f30c7e2c4c6fe8af28be3029457b86790be137f605a80b31bf902960528f490c8a23c2920c887038a185286ac0b3015e024c0488095108a1de43c2879107562c2c5838ae31c420a745758241076215e271dc853016602c450e8a1b1ab233bc4328e3b110d3d26778919291e323c45894efb89c6179a777c0b1015e01ac0b381650182040a755c3a321aa0e9a744c65310c238de2998efa93771f9441640a59dde2c6c7788adf1d5602945898e37108902967778b1b1de202942de8adf24ca2c5c05a80b10126024404a86630e4e3a2457986a518fa26ec42a85bd1a0235642f3886109b613943d2874b160d3aae77880b501623aac3528f490e4d461e39f84ea9d57286c5278a1d1a023bbc58d80a50b7a2b7c74c861515d6041471e8eaa9ddf3bc49328b17016a02cc05888531dde2c3c7a487270d4a461c8d5c8830fae20b28c3c0a5016a02c47788f490e4e1a947778b0f0b7a28fc67d86110a022bcc71c8ca116153d262f28ef12326029430586630c953bbe0528eef0bca3bc48c9860b0c953bbe4039265162e) (ReplayFast.packedGroup 6 0x3df4688887c825304a404b49b583b2034a273c6b118f216f44298a3f147a290c7ac8cfb1ab23bcc7438e7b0c22325c432876509ce066c28587b1136945de41688270b3a1e9493686f8a2eb161c8d74cbf88ca0cc465f517188ca0cc41c851498b7a3d6a8a1c8531ded43860278b58a1ab1dac5b450cd800a1c440fd8ffd105542261328e14a0cb45cc37d505984c60a62829c6390c5140de2ca83f69f2333bc4c688871106194c178857f1c593e362a38f4f8a9214627a3cb5906622d5a7a0c6a70df13cae2de8f279fca218278fcb9717261dac5ca4f0ba06e2cf277fc6770cde06940c44efd80ee1a8a778cb970f4e2e4a777c0c903113b9e3b7876b17553b7e5b48b671d4f1dd45ad45cf800a006c2e744fd89fa19dc3378ea5834a15a4351483d8b7a38fc41e850b0a1225bc4804e8583b63972741c48f231539fe3728d6a98d731ac6434e73800a007400f801b142539ae0ec8c9c9cbb0c0c05a4e51825a18aa05ac0050169391600286e7210e007400d91c5008e01141d44e41906e39fa4cdc5bd1335035e1a780d680cf09e40334aff8b7e2bfa13fc87f04fd017e1a7805e9a2b0ca468a4ad7868e2b5a34ec005034201f234cc69900f21a726d9c853237905ae84a816a930b10dc4c240d784f2035a033c87f00cd138601784e09b2301048664aff86562bfa13fc34f04fd1cee42b873a80bf21fc02f45378a6e48aa69ec32b23d534561d78e8299d702a47954c738baa422258dca83228510ce42b843288031f242004b1790ae45da589c5d11a792c3e2cc90649617215c9574b078fe247ca488c85912212c0e42d905895f7216c7c64af78fee1da255bc3cb156d2bce17d8c7295c7163c7784adf8426414a43cc0c910f128be002801d0036007c4f64019819200624c5c47f114e3a7a331c0050036007c00e8ab287ef00146d940b5803a3642059cbc118160a1c5e840b19246270a04ac44310ed024e4188882800b0014579409186760f0c94a406f88ca422a036c02104763de2035c4d30ba213da002c00507ee02d40598e7315f62bdc049806d012a01ac402806f0f3a086c4c5834b057101be56f8af715f601bc27b8095012601ac4028ea5160e0254517884080d72b7c0378afb09ee2bdc7528b0707ee1d3403585d71082198c92e809080d73a94583866300d6262c11d8ae30c6a3d7442783e701f9024605980b101260244036806b1cba33ac10a824513160f941a5845d24e92bee7528b0707ee2b7c05980b1012601b401284d1000a2bec3d082b922920cf420b874d048a0f9425a4afb95be134c4204af787ee2b7c57b802509a6134442088ad15f600143d04afb812601b415c91491c812bde1fb88ad1abe350457b8ea71d4a2c1c002874c95ef2b7c03784f707ee22b44248aef8be62102517c5d3145d2bae2e8884095cf1aac37c43f796263c9c5898ea5160e1de41fb8b0a95c7025401282110a321d9a56fcea5160e1d2c002cea5000a2c1a51cc619199e2222478c33b024a0f1c1d2439d824a0f3475540058f4a0014919439b86763de4930802114e902be0118188814b345464b400591e200140528ccd161d02960028e511dfd0016057839b0756217c0028c97163622b492a4005946a3bcc5188f5907360eac04a8093012215e40028af7014a2c0c42f839d15d60ebc1d68adf15c63bbc31e8f4115e62bec58d8e870d623dbc935439d946233ec1d58095012602442bc80a516060df478f8b1b073a2b8c02783b915de3b9c6bb8105050d0e7678f8b1b10a60884587837d145633bc518895f1eb2029458180b301623a147358b0b043e1f644428cc108be3b9c25a80e1185a10a441d83628737025404980910af22c4c93b8f1910d62bbc2148e44815f0e745898ae715de02bc04a8093012215e40028af710be270c7ac88e91462325c58d8a391e8222b45758ae31c824954194842907ce0bbc56f40af873a2c4c04a8093012215e41cd800515ee217c0578a31192e2c6c456884124aa16ec1f38c2d15bd28e678f8c97163502be1ce8b13012a024c04885790736001457b8cfb1dbe2bec71e8e7b1d0e2b7c06a84db1dfa210457d8af7014a2c0c05880af0bc20f9c58b815d020a0a1c51c4efd95f63a9458380a5160602c405780930122025463e8d75020a05741f491391deb178c4204edf812a024c04885790736001457b8edf1dea30b276fc39d1626001456f863d25352b9e04a8093012215e41cd800515ee215c217886914623d644af8ef5196a087c7528b0722b6179a1cec095012602442bc839d15de147e42b9180873b30a41cd8093012202544298855108a2c6c63e8a1d1ab221ac2148479083e0adc7c888408737001457b80a5160601bc035885f0d46024c0488095107e0e745898edf0af20e6c577834906960d0c4c58aeb0762211450e8a1b1a02356452788611f66325c4198c7d1636179c2a4866f09b6136436e91710a3d0e6e04a809301220e745898edf0af22b9c56f800510be01b403583ed10ae11748c08095012602442bc80b3016202bc03583ab07622bac1a384b502060e6c0ae4edf9d4a2c1c05980af067a0cec5778aeb10ae21845188d99108a0eac1da8ede95cf3bf4573833d06762bbc5758857076e30a277ec00515ee0ef407088451a4628744198f0a9d83215c2178952873b0c9c0028af70126024404a839d0042))))) (q (q (q (ReplayFast.packedGroup 6 0x26c9be839f0ed14e262178b0b12fa10129c3c345012d4e16669887708ae252a9c1c125079a0e9a014c7f5005103f63028cdb01f94e06092914107a2421c9bfc265074d4dee1e8937aa6fb007c2889332a6f712449bcc121074d4dde28a8048a6eb04b499b4e779cee0ea4939933726de011273bc4911ced4dce72e8766a6e31da43f787f100394d7628b847d08f64d729b7c5150ed14db62398420a6d709a41e593699cd6396a9b3c2f710554d9600d801f14194d8e2cc81dd060a00729b0c12b0bba18c29afc47d07ee0cec1e1847b0b9e0e929aec01d26a14d6e3fd87f90b9d4d662ce882ca6af250447a53558fda22c444e53538a924af27c7c33b078a3e3a9a8c5150a2e006c024534f84de00744008f96a69b007c00d801d1431457e138915f0c614d2e22881fea69306bc07f53478ffa22829a2c07d09ea18029a1c079034e16dc39153419ef203fc03b8246a67f35647d9533d85a20c9299dc641258e180a99cc23b06ed4cde40088030b9d4cd612192110ea14cce84385db0c614cc624488a0a4eb1b3c93a532f87c607f40b0532d9b721bf2995c341067e2832994c5bd1c7d4c9e17a8324a64b15b445c9325097612dc0d583e700fa0b3c211841f1f36072c1a5867d03154c962b682d500fa43cc17987b706494c8e1e68d76a643120c44c531f81ea0dd298ec26907494c6e228844f00f94c667ae91ff035a15ac03e5315a62a19c298bc5d31c524c56337817f0a8201f2480ceb712721ccc48053138f464c465268af2a61f177c2f089eca61b18d438b530b88963fe2984c5c104c2011a891c4e522463d0275dc2691d76048460e8ca71b894c1e11983729a6718fc69951898f4e325a880c76322021d9a62cc8b918b1131e31f84c68d83217450e8a1b1ab233bc8d486c123121f6c35f8882a31311a458b885d23111b0650d8cef235228746ac8b1710ba221c6cb86c1231323f48c4530384761d328c6c8b126061fd43f9801d09064632982c2b300394c0e44b889903ba1b5c240801ca603229c62c52ff8dd6228297ec5190ed141c640188988bef17dc22c845b20e117de41f837925fa17dc4a5887aa5fb20fc07d8378a5f7110421f807ca5f31134225807ca5ef1e2c5d0507180fa252c83852f58eda2f2a8fec8bb23f94bc62e892f117964bd43b385d522021d8a97ac5d125e22f2c2eb85d51432098c5a2879117414bce15b821ca5e317443bc8ba0a5df11cc1d052ed8a0e38fa716c8851b2e38b2975cc3b10f54ba620d92b6a5cf19445698864a44348845a5877b17dd48863b687871699001600292208b9b00142e65211800a484290bc005242d47de00291f6a3fb00148fe51f9800a47e2909c00524253b5e0028ed6802b001400a50b9800a42e24a5c005129544c600291309ff700147fd4c59800a31624c9c0051325393e0028e4e9b4f00146d34119800a046285ac00521690ffe00283fe9bdb00146f6515f800a457a19cc005067141ce0029072a18700148615019800a4062834c00520d142160029084a0cf0014833401d800a007200dc0050035007e002801ea10f00148434a1f800a287a7bfc0051efd234600288d09efb00147be4f95800a3e527fec0051ff938260028e089b9b00146e64d61800a35826f8c0051be1383e0028e0e9a2300146884df3800a37ca629c00518a5329e0028ca6995700146554053800a014a64ec005193901f6002807c98ab001462a4c3b800a30ea62fc00518bd260616289809e37109420f81d51e35479e2de91e710894b9600286850d0201f2971c0f9035206ac88e883f0c054b8616b8248a5bf01e407f52dd800a014c14951cf800a007c8e74f55800a1b843718f54a5b715ac2b68606a5b3001412085ad0e9e15ac90852d78c4e04d296acb7b04a62f92969c7250e5215942db52d19a1e37da90ac00524294b3e16d82d906f540fe07a83d9207d005e4098016a3a3001400f91d09cd700141d287671cd61d8a907c241241d4b362c985d90cee337c3378eef834a3bba965cb7f17061dcc5c052c9818204ba801c1dd20054b1e002868b0d1e01f2962c6810ce94b0e95985e10bbe284c4298a0ca5674acc605885517c14ace429885917bd4abe6018853180932e600287df19721ef44388c3b0f8a06940d792b3067a4abc2128379056e4afe1eb8246a56b2f7442c8c08a567001495a87df256232e43db92b30f7a2e4c61d81af10e24afc19f837904664b063c18b3ea57f4ad43ef92b121222e7495f89bd8ffe26f295fd2b50fbe4ac48488b9d257e226444b81dd161e4aea95fd2b50fbe32e49589091173a1ef45c987f7172a1dbc5c452bd8f421e6c17f82b8a577001400e801b003e276a95ac45325694ae600287e720cd4ade17e82b8a56b21743ef92b107da21d43db92b306b62f5c3bf8d3f17b94ace5cb885d17b54ac600286870d1242e47fd52af800a11247fd8877255706bc1ba52a9800a22e41ff529b858a312294cc3e5109d4a563588e94a5270f944618850a4ef163c26a854aa4eb00142a0807d0cfe05e4338527382560ea2934c23520dd49760118130a4ab200c4504eef83a63bba929c725103e1c8a927c67708361e82925c30505fa1e7291bc17f084948d63b68b66a4670edc5ab522d918e488a915c1fd0e5147ae3f98896a37b120c2408578a35f0c8425f5181800a209c41283210b66) (ReplayFast.packedGroup 6 0x53762de8e388b17162c2cc882aa9b7177c2388d472902007aa6ccb69179a2ef45c08c7f1665097e18b825e9ed322a47b44c6f98de1e827d4c3491f51535e04c85f0a98f531c33a48eb869223aa12fc25f060d514e3fa88b128a52856022804707560ec41d38a14a9ab061421354d386922102a68c5950b321da269ac8c71a69533ea478b76a7930cf421e93c89ff33fe403e54cda432026ca65c79b29022012a64c673298f10543d05055814241520a4c149096953162e9945b0c05530e04c809b012e00daa60c76b172552fe13883a0a97b415c3cd54bb84fe2da45b38b3b163e2d5c12987d9076611947638c34a9730f9c0b24f05a902351c78253e9a7d22da2a5bc37906e60f8407f4f45907e19d42388f449feb22ac7fa54b5a09a2192a18c83f286152ce09085cea6674ccc42054b1816a173c1d354af8b2a146aa56cb9704fe2da2064c0c9008952a60ed94a8a9574edc60454a983a619ca8b1d1631785529ea3d8882a94b1c4425d54a381ee4cea6a3c5471a8d528602280471501527e5c886b11719527619d83c506e5526e169845ca933151c365866ea92f2f2c74c8b30a92b05e403e54939e322e32a48c01b02fa51b403e501583464052a47cb731c722dfaa46cbbb176638e45cf548ba12a2c02a44c3311705521e331906d156536460888d90a807500c5b8548581820112a41c3d706ed52063cd82ff0f4151fe1d883bd164151f65c98c3516f951eea3c87d917022c0c5cb5479972a2c0c5bf4037803628bc00e8036a8ef2e045b483b106bd51d600d8a2f003a1db44f5547399de374aa38c09d100951be5cb8f1916d151b63ff82ad0f39060e0c18096a70f0d1c9c3546b8f4e2c2aa34c23d06e5519e5be876b1701519631680c120c1518e982879ca8c305e40c1946100f9516e337945b0ce951867a880969e8f3d847a3545f907e0ea41d083c7209109ae1d183a1008a09ac2e7545d88ca2dd2a2dc1d727ad51663f8831b27b9515e5cd8465170951568b084f90ad219baa29c31b105551461ed8374a84b13442ef87a12496309420d867703ba5092a27cb7d07622d92a26c2b10f41512e420834b06924182a24c7e70f39506e19e941aa88f492c158879d0f42151c402544583b2173a52cc04f17222dc459f8b9d16b22e245ca8b8d1646094c3588a58a80b50145e954438cbe1e6c2cc8804a88322b46cd543f97323c645b5543d86e60dec1a080fea877353c00d41898bbe0622a1cc8410dda0d0404b4189804615240c44df1917237c2a1bcb5516de0bbc59c5435809e2e72a19c67f00f950c619f834120c150be5c58bc304fe2d72a16c1af03620de2a0fc09f283d50ae5c6810f164550a698d939ea79f0cec9e75427914e37c2915c8b3245550061e39400a84b166400f54238ad213e29fec33b27f9508698d8374a6cf0c149b3541f8142124a0c4c1890ced4fb619093eca83b1ca424f884c831306940ea8188a83748541bc53c1a78230129fdc5d927f527262f089c9003550660ea80970bc219c2a0bc5d322c219baa0acb7d076e2cba92dc5e124b53ab61a08eaca7130cac9c454138c6218a431e8878a7bf2e6460493df16a150462ae84d109ed503e603940d8ee6300aa05cb9b18162d4c0338b6ca2cf2ddc8b38b44a8134c6c1bc540797322dac1958404a80b2e3413f8b5e8003000452b5403a7962e3474c8b22a8030cec1bb53ff970e0ec45b753fd87862a7a9fdc6db003e006c83053f9899e14629fbc01b004d4fd619d8cc8a7e71b8433793f18bbe178404d53ef8a0e4ca29f6c8bd10554f5e06193d6a7d7177c2f08098846f08dc16e53e997f22d3c5d58b81166629745e653e78c3e14629f2c48b091a00729f1d04d10b62e6a9f0c887110a4efc3ec93c2a7bf019c5b553dd918e20aa9edc1dd03aa19ca9ecc04f1e3d4f5e0d08188998b16446624db1865636c2950d2a10ed14f560b18165034e040a9e9cbbd0b7a2f3296ad2d516914ef69de8bd2a7a3344443d53cfa6364f361e18372a7972e342de8b8aa7930f6488e53c787be4c1a9e2cc0b17a21ac45f553b3a7662f229e1cbe50d622f2a9e0cbf70ed62ffa9dfcc05179a1ac45f353bd97da2ec45e18e5517fd4eee5fc850717554ee65e98e8717854ede5e786b117d14ed618e82dca7671ac45f153b186520e22226c44d00f94ebe2b184f6a1fb0cf46824d659aca24b423590fc806f00dc4f553ad80fa150483353ab867a1e743dc8ffd2753485491b53a783b2074c213413783a6032409b53a58d0a3d729d1c07900f611729d0c8c72455499e2ef926688c711842318c2aa73f09041eb837aa6cb00749b24e35918e38d29cec317273711ec25e539998a61154344867d144211cc0c284b709760f340ff460f938e259c3075397a6560de298fc07d26364c7a9cac841067e0d040245393846a32a29c8c4db182d4e3e1a0833f26ed4e3631b922ea71708f41bd537d8c5218ac28b81230b9d3a266ac89cd1d114dd671b8652a6c303e44fd534f860209ca999c347068a15ea73bd3330dce1b949418893111e198c37386e5269e09c473b834526ee1da273bc271075239dc313906ca69f0d1c00d827124e54cce9a793331b454d3e0109361269e123c2489350a69f4d841a388a10ebe49ca999d34f114249549ba8f8b26ee18c4999883f008e0ea29a7c48f092222449a793510cc6)) (q (ReplayFast.packedGroup 6 0x255449d563b83fa19140b2923b03b212e2b1cc211008d34662838d18ac6f139c58156358efa2d22892d125168958ce19d935f04d558ae2ec962b0c5558c63588c78ac5f28c47e5562d804604baa2ed45d1715338631c85d919c258ae3148ae31ddd58a63fe9620ab770b4416b84ba8fa31f44add56278b664c6ab12c3ad16d53bbe3378eef0ced588e24088a0ac43120424191ceac3f068c03e43ff914e0ffab0ecb650e5a2d9ab0dc3c7026158662cb859309b2026ab0bc8b323c5585689887930cfe5852621c7ab18853f4e3fe8fd2ac2b05e433952cd8b2e4b32b09d2672c233bf4a48560f8596311aaa9d49316bd52462a492672aa64d4aa31d46329220262b06c5471499582e23f88a08f5308fc3d456098a8e2abab03c1cf03b20592b02c3d704660deab01c1131ca550861eb9420ac032fe45f78b950f4e215c4304c718a8231c2affc481090639caafec31d09694e2642b9388abf72f045e88e3d16d957e63fa84811139576e24680972adf1784ab752b98fce1ed495c95db0f3a518c5209453057117ee12192e50bf553fe5c594ff21162dd2afbc579085e4aeaaa1c8572a854f5e71482a903aa4f5aafac79d2be72b7c3a851fb98a61f3c8fd55b78a8e56daaf8c483090254cc8e755ef8fea2262af6c8b12a6557ae00e801f13d557a6af48ba6aa1b1984a8655e997de2ee4a6e8bc8abcf2e545c68b89279638e2af2c48f1131578e0ec81d52a2e19daaf0c1fb0e4d577e1f184bcabbb122c8428098a82f505c2e9867127ae181aaedccff0dc216d295cc0792571536e2a494daaa4701dca9155d989061b8c44e4a918bbe2a42aebc48d27ca007c00d8a16abab047c02252b98a824ae2ae9c89325d219daae8c8af112d573e0b58e8aab9b0ac4ae18c4714190ce604a8338ab97516c15455c998761a2462f8876ab8f16f488155c596b20ef459155c38562497aae0c68725f221d2adfcc5310da0c7425b55bd85f6085c13b510390b6440c873c85b21cd56ee3438872ab7303dc6ff4ff38bb24c227efc45306e60dec19f845310f61f0c61d87c51fbe03bca2d85491fe53f7e0bf8fdf275150f61eb84530d06314c344823d28794ac695887deab6f293498b55b59d322e1aad9c76b17cd4c262ef85e12611394e1d88e52ab631eac64b55af834e06a41ba55ad8ed62ef2ad5c76b179956a65e185ed1671569e3dc9520ab4b55fc9b28a0d056a497aad1c349084936d60ee8db4ab430bf421050cd86361fac8664e818cde3a04339559f92de0e3aacec5bd16e9380e00f8e02ab374bec23a84ba85270f5c11e8292ab330f2ca50d28d15ae5282acbcb9106562d8aacacba10d622e92ac9c0ad01521c02946c34525195646283907cab1f0d0c239958da5f655924d7d583135d562e22f958986460f5c463931b096d561e3d78c96888b1eec22255858ba61802ac1c7b108623f2aac0cd59192d55fea89957f00394d4e0129352aaff1faca31557d918e018216ecb911e322d8a118c231055e0b72abdc3e303fa12faabcc549149954de0bf94332a6e06a439355218a8248624dac34b2a4226d400d5577a75215043d055758a92544ca8c9506a5574aac03e53a9867a4ea403e4445888a0c7c158823d05b94e666298321273155ce2ec8187069654846ad84270dbe0ad400d508586924212ab8d2191f52150497d556f86965482ab6c33b07860e8298bd2e5262d08de1578236a3a3006c8e8556b809e2e42226d5652616113285cd0b910f555a63ac8610935f10cc87f45ab935e16aaab3d215067a5596210841f02fe558a7fcd31b067611cc9148ff8aac70ac403e556198a64c52948c2cb252122ee45d887caabf4d7c1d1555b8b6601f2aacd5592ab555762a093d0aab7090c6298956aab30b5c3de823b2172150495e5557972e30d45c055558a9254a493395538cee069489855518482393c3a8554f823a0112aa6c0f506f5552e5ad83b116e555265ae83b116e9551e2ec8c7aaa47174c07d9522aa8b17847695543885e0cac201511f8e6a447aaa0c3bb077e2c7aa9fcb3f076a2dc2a9ec42f1c4954ee0bf9539a5f64db2a9bd3150ce620fc3cb8424a6db0d0c9b65535a5ca38a2a99c6e123d554c65d7850717a154be20c85430ced54b63f9882aa4bf0d2c92f552b8bbe54a62a484d90f36165ca655527a4320adc10e85470f3a0c0c40255259af22212a91d2e50c0d14f62ef86710cde05fc29e807caa43061c6318e69084219dc97294330362157c351551f8e4212bc391550994765424122551d87b24c7a8e7c01b239d546e2ef85e1012d48261a19208aa331fac81c54338cf650ca9d0c63b2741545e5718630aa2b007c2e790caaa27151c3f4879aaa2311d4a73550f886a21922fdc6010bf6181aa86ce6925c93bf603d8efcaa17290403e550985ae108aa83c5df003e061433b55058ad213faa81c83f0cca39a2a80cbb70b4e2e7aa7fcb4304a62dd2a7ec7e7184953eea26866729e953e615892e499a333445f554f7969e300c5f88b9716d22ccc11583b9037d53d697d8422a9e72e245c88b8b1caa2e526f6c8b91bd953c617f82fb0ed153be45684bb23c22262a76c6db0dbe007aa75c6cb0d9e007aa74c33d087a0f6c20f82f3096d539e18d84baa7df2e9c5dc8bc927de2fbaa72c323079612d2a71cbbf0b7a2f3aa70cb5d04562d0aa6fc265060d) (ReplayFast.packedGroup 6 0x28c45158a3500ce257c6778ef3196246a411488fd12e2192409c83c1174213242d38ceb0e0101ce0388ce7115a4134462822100e62d9c5ae8b6316de2da45ad85bd252901ce68d807119ce23144568221073204e47fa8073172259645cb407380e62f945fc93c322ca2ea2039c073209a43b61be90ed0fb2397e19585bd1e32294451893e11982397c7ac893914f62b045808f6d18d21ccc39a88cea1db10bc1958a87159a2eac78c9687146101ce0398b8a873301c467388ad118a08841cc8b5d16c62dbc58f90df0d6243b21ccc07119ce22b482688c504420e645ca8b8b17224f2c5ce8b9716461ac461687d913e10e6668d807119ce22b446283cf009e4c24b09884109960d1455d83990086129414d4ff5ad2a2ffa039d04d17762edc5e18bbd0d621f648c2888280e3346c038967700e62e6c5e08bd116da2e1459b83af021e590c60589ab12ce340471e4073acee3d1cb45807317962ecc5c68bcd16ee2d7c594842f01c20ebc1af895b19de30f4b4188c51fea357c22f916680e75a2cafb80732d1f2e545cb88f38eea2e22039d6772c2e16f40398b6716de2d5c58f90df186a28fc5ad8cfb11e501ceb3b9617118a3d1c0398d5f297501ce2179677170e2ce41d7810f00e62ec2b0bd04d17762f0c5ae8b75177a517459387d912ba3b1444255f7acee23147a38ff52c2e225c22f84810ffa46f400e801b2bee007c4f791c5142e31ae07083af18d501c60388bfd17822f442de968f1806590c60593c52cd34f8c88340719a365a3c038904d2cd22e2c5c88b8d28f62e72b34d68f00e259a45e58bcd16ee2d7cb4b8bd2acd3346cb478071209a59a45dd8be528f62ffab34cd1b2d1e01c482696952cd251ec5bd8be716c65a5e3ec953ca8f716f43588a5128f63302b34cb5d177a10bc3ec9668ad2b3014b49c77517615a466608c3516f55a36b468bc280e33d1c456889b112e212c240848307560f9c3fe8070ad1f5a2c68d568d976e2d745ba945d164e374c762895c80e357dc00f91bd269a007400d89ef00e2285ab45d0bf2d1145f6322917cad131ed43a5874d282223eab43cf59038e456c74356858f6a1d2c3a69411048608ec95e5683a29a2f4a85fc7b50e961d34a08823f046a4af20e3c5070b7a257c67d893906c6537430b87330e6a036c0e390beacff0904b3f5681847632a2b3fd2d90b5a32a441f87c1292159f6a089671a90259c2b3dc5c118f5456e10f915aacc306ac0ef4e2fac2650e268dcd1b17ea2ff46e8c76f175d346e68d8d4b1ba238bc5f78ba70eea2fc2717cdd11e3e346c4628ce71c5e2eec68d8ba909ca59dcb308b7eacef23146c0c6451b0159865e58bbb118a2cc481e8d3f16cd40f6198842f075e40f2717cee71ba3346c71783ab1ba20f3c1ed83e507ce352c7a38de517262df45e48b65165e2e9c087842f00e5590659f8789171137465dd8bb907ca3742af1c78916893f5e191829b053a08449708249097e0b647eb4e578a0e395a852c32305360a74108827706060c04416871f097904fe10f813e9c5f346c460884a9a374294b2190a5115a226c22f96411a36578c1d583db07ca0f9c78f8e2f2c6d3c2e3b88b489c5f3c7c7a39677158628c44af8eb72cc23c2c845825316762c742178e2eac6f2ee45ae8bbd157e2d0aaf1cd1f2149571e2ec95e32a29346e68d90a5acda4f6485255b397c656cc5f253d987b60f949ec50a5a14a59b4ae38bee93372ffc5418bcb278616f479586110452266aae3cbf90f022ea2852d66d214a59e2aa3cc0b17a24f14ae350a5acda551cb1b80032c7e59b4a608f79214a59dc3ec8ac30ed6359ca3e56779e8e2da45c08b3328de10bc1d780e1184d4296b36860b0ca20df4852876b0eea2e9ab1bd4c1209a58dc5e18c0517ee2f4c5b787a70e5a0cac7955547aa8e59dab3ccbf50ed6300aaa3d6792a8e594ab3cc5d90dda59b477e964726a63b4ca6150eda1da3302b3bd66d2b5b58dcb1f4f79ab5a2ee22e0c33b0bc2177c2e096391ef159b66668ccb07ca59b4b32483d875e20f2b3ac0c3034203fab39c327107631d41ba567195be1e82b37c72d09ca4702b18cb8716e62ddcb188b7c8acb15b42b2882eacdb013c6e88b92acd71df45a55635ac6a2e92b34cbc117162f0c7128b74accf2ec43c48b54accb013c5ca51c1a382179ab31c85b0b7a3462b30cbef16ce2d3455f9641075a2dfab2fc2331ef159765fe8bbb172a215cb008a31145633ec6778be517fe2f2c9f082872157117c8554e4b875a0ee459049dba1c2392c02f961310820d141a389da9c97584c72552d3918a19140fe83e725a6027c91d565b9722596635894f2acaf006c4f556558f022ec2852cbbd17e22eac8528b6928de13940708a311eb217bab29c5d90ce219bc5719412aca352b4602564f84fe2d92b26c30104ed592e60187d9181559265f887d917ed51c604f9470abf757ec59b56478ada1f52a3ed47d17ed59162e986790c7e180272bc2531cad4fde00e93f6aaab1764b1595552872210431e93951c4618c2036c33f00d9590e456889b112e1ff4aff55eb803657aab1fd63f17ed59064568da2ac7f1dac60254c1a9822e5ab1bd637174e2fc45dc8be3276639545e4563790fe56acad6876b17564efc63c559f90fe56acad6876b150e2c345f393bf2c6e2e0272bce57021e0eccacf89ceac7b))) (q (q (ReplayFast.packedGroup 6 0x22b44de483d88c61a941a7883d218e551c5c68bd3179a216c3ec8883147a3564aa992a917a1551e41e86a52a8e53cea798b96aa8f5a6c863883d255224a4b259546ad3720f44b150c7915a1b8c37090c7137a4aeaaf3cdcb10c1431e37086e32bce5a1c863568d937a4d32b43c3e71a3d431e37186e10d4a4aa419588ad2d0e2f1c5e8934d165210bc24080e11e32335444c8a3103c20be44af90c709795a1e45689291ce657fc8c555e7915a46ae4de967a907b37cc352883d17364f2c8d5904d2bce271c1108f6113a146ae37086e32d324aea41ec34f1be6230c352832b107a5a1cb4691ab065624a4b50568dad0e37cc35286e10dc65a649a68e730b7a215c71f85072d295a1e1f388c32d1a013c1918f730de20774b43568d8dc21b8cb4c967a907b0d3c6f986a52d365a34110883ca3572f4c5e38bd110b6524c8ae804f145616741918cef23555a86605885b2652141c5d7569f9c7a2ce241ec83d17a62f445bb94931ace2c0a41ec32b12522a3c58a8ad518162cdca2b8b8510b620f2adad5b516715a364618bb32d1a5a7690f804ead371a9437086e32d324d344f7967b2d3647141e7847f29615a6e68a842f1be639cab4cc4812d3159ee00d801f2cf55a6645495eead2b006c00f801d140559ee00e8a169b630b4c41549298b7a3f92284c5c70a1238fa231c07117f6118c4948c459802263e3ba8bac92531cb45f9834f2d150aeea1985e918d20aec622446388c601c44948bf3132601c45cc832b179e2efc2de8c0710ae24b4515834f287d24a60388bfb0ede2eb2231c071177e2e645fd8bcf0ca25a5439684632cf6167e600872d17e61cd4399883117d22b445888a8b180e10bc43281c7146228d48988f591de6063c7438c69119624bc4c796670aaa169c27544639be61cb45f987b517d22b445888a8b0ca2301c0e3c42f0e6a1ccc3968831065616f44328407146228ac51a8f5919f633647798e872d2231a426d88cb11a6233c3a9892f131e24a410f96670aaa39042758617038e167c05e84631b615a560389683977e5a0c5cc569181c617a2b43c1f109795a0e5e785bd17f63f946039683100e5a1ca138c10ad0f3024a5591038fb2440ab41cbcf0b7a3f946038df3180159f6603967bac262fca9f0c87f27c1494642c925098d70ca463545c18bb217029fdc6df27f559a637a805e90e321c4814503f88a240fa32cc5bf0cb14c662e69318a4e70d1c9395229888e48a284ac7f71156225c36686d7113207741fb87690cc60bf43d1924b0ac249da186d09506193e4642c8f90833342540cc5475803e51d27ebc8c71fad4ae6a8992b88bf7174c2fd49b5830e26d2891c5bd224539060208e40ac670f0cb34553780ee54da923c6c3248d035e43f80d68a5b142c29655bf878658ca9a1c5cd2b7d00de00f8036a64b06bc9a1487190e24c92722c6e51c8940fe03b903e80cf0d3c03350cd8e264332b0ac6cf2c2953a623a94e8a8330774a0c55f9804a4e4a698c8591a61196642a8658a303009489b5111918e4602760c32b1d81406680c9110ab731904adc55dd8ffe5772149c31d05254fb63e793ec831306249334db190ae36c29e3c33f278d4c6616d9318a73b0f2c9ce52c58ba64b12914c33b2451561645895f8a7eb1a0cac253e787864fd29f1c59527cd4ce619f9338a43b17fc90e4993917e264a824c87f27c518963129048a2b313448ac45cd85b617327f2c32b10ae3f9478c56678b7a30b437c87010d6607a2a89c7b52a2501c69548070ac271ef4ae3c74b2ab359f43a655558f7a55643a654978bbe32a287dd3d3179a2ccc9df90fa9f63525c5bf4d1bacce2fda670c82f1b5216d21cccfb1176501c60388ce107320f3c68d807107ca0f6c2ec96132ca621046548efd042a09124edc897113654cc3fa95c6873301c468d884b1186276c1cc85d918f6584cb298e0b2aa959a6120949d095a0a72b21d6430efa1dd45a7564397561ddc5a050cba4260904717c29d05320c5c13b49db873201c468d884f0c7a176463d8e2f2c262104711939519bd0e660388d1b1096347c427863d00a61764b098841195208541cc834d2c722aec252829b13b50e662ec80cf0196356c865407180e246541cc5295977613265cf877d16850e6603883db1a3e13241cc8d1b00e20f6c68f84c924264a545e58bcd17a64cd45bb8c7b0996177c50c53358fb22e3461a8a3d1ab2325c3d285ad0eee2d1294acd1b00e2132480d83db1a3e484c94a96432cb64c7cb2c8c7b0996177c508531f86761f5c63d8fc30bbe4c7c27b9334acb70f6cb3d56598b7a41345288cc0ac874a5468d80710992406c1ed8d1f2612596c94a8d1b00e2132480d83db1a3e4134b21947b17c9590e68d807107b6347c264901b252a4c24afb81390fb25a4451f8a3d14863d6467d8d591de62c5c3ba8ba4ab9f126c120949c9cc7172473152138476484a58bcb170d62355421995ceabef16f482695f7172a2e445cb8b7116461ac43ec8fad110557de2de95f717ca2dfc9e19497199e374aafbd04d26121f64b4885bd14a14c26826947b17cd4a5603883db1a3e3fd4264cccd00e101ce2b4874a80e301c41108ce7115a2314039839997fa2f045e88c0318164f142de966880e701c467388ad079e213c462822106fa210c826807317662e345e68af915722f1c5af949317a6) (ReplayFast.packedGroup 6 0x2c5c6008bbf17d23f04352901b0eee2d42822cd011ab248e4743501b87ae59fa7e0ce55175935be44d9629112d2c5e45887e72bb220f24b1cc11101f22c440795331eaa5884af7480f916257c444d471d838e01c4352880f106220dc41c92a9162e258c5f28bbb17962ff48638bff1ade34046ac873f1d0e325c5f784db0e3935be4e38a3d050e51e4855888692c7071c58b880f255201c4352872d1a82258c5e88bf52d0a43b24b1c1c7101e2c5c6a080710d4a3f044b1901b1add258e6a0872d1062258c5c68b8b172243445c949639a8201c482b905510621a94822896317a62f343ec91430f4a3314a6595f5184a1e742a08adf2009258e4b180710d4a43445f68b7b1606437651f8cfb29ba2e92868c0710d4a51ec873504580e21a94494963e9f83071c6668b169ecb043c8224b1780e21a945b38b5916be2d745b18fc116d239545ad480f80e21a944078be517762f2c5ca8b670b7a4aa45fe8857218e2ffc58b822121a2597258bcb9516fe3d94a3c480f80e21a9458b8ccd101e35bea798b8c901f4aa46a08ccd00e21a94407901b17d6302c601964b10b6220c51f8cfb0166041464c876b17ea1ddc6b795cf16a5406e19d807120ae41541ed86a510ae406c5e98bcd0fb2220c51e8d59192e52d43d2842923560dca80dd01b10ae01c435285bd2b5a439c86e90d187b6596c98f9658901f4aa46a090d117a22f045f58c0b28ae203a868cd41199a43445e98bcd16ee56ac99a8bc8a1a335040388ccd0d4a43444b185bd10ae439c98487d91d2a220c7b28b72a1cf4ef460250d190ae56ccb1f959f1ef22df42de833121a2374a832cf590bd13fce3b88b429faf0cc49764b1780e21a945ac8b5f16c63f045b48fd716de216c3ec8883147e28f45218d591de64aa467d8f5916ba2db48328b169faf01c437086e3115a46f48c585789f833f047e8804e9f831b8437196990af1397e6808d5913a23a84b394e3f9dd234aa407d663175d118e198963d1d31071e23186a505762efc5e78bfb173216f40e386cf0d961b348e78c0910b6203c3968bf31326301c4ec8c010fb25a5c13f888317062adc51f81051f812766463831b0f6a1fac413480f979e2fec3668c090d4a16f4873859f938e27620e3c2bb17322fec5e78bbf08c61944407872d17e638fc82a81c70f7a37cc66294cb288655720e3c72d17e62fa45688b111516301c2cf87b5038d38fe5f98be90b7a2e6454586a5069e509c603943f22ba554c518483d91624ae2407c2bb2d050bbe1e8937e8577118c352834f107a1b34407883105762e345ca8b8b173a1cb45c9968b172e1f644418a3f19f653745c442bb90621b3436586cf0d4a4aa415d8bbb179628bc5ff8bfd085e0bbc5fc827f1c7e218c3d287a729963b745f74e3f946228ac67d8cef1d1651e40828ab685df28bc5e58bbb118a1a94b3b831b166234545bf83cf08f6433425e42bba55220e41a7872d1cbe0aec17788c51abe09fa494c72d106e20c471f8bc885df0d3cb3b968b00a60d3c5fa8bc9174e2cbc21794dd138e36541778d0916950aee1a792a91cbe1cd4399872d118a20e441b8bd315b22a4c58c8c0b26ca2fdc2178929176253744e38d011b2a3bec15d8fd70f7e44c42db81fb0e56191459c94371a2a4e745c34fd7a9023b76a08874a9c7f2fc474a8ba69b93333ca6e4929ad162fda407c463107a1b34407892925522ff2494c8c517762f2c2de8b9517fe216c195892d12b610bcb3b8b3101c237241af480f88c620f436686cb0d9e1a944078b9d25522e2c95d8b8d069e41245c4850726520c9c7a383cf08f60e84132877d167d203e954832b08c620f436686a5069e397c40796a117a1227ea6e8bae901f0d3c36786cb0d9a1a9472f889f10ae23143529677101e0f94428870f00a624a49a68317097a0fdc14d4929865616f471f85072776440c5d8480f90ae10bc195834f04fe458c4079436913f215c217834f1cbe0cacb3b89291dba0cac5e98b2904422ddc581889f1dc93b762de893b12aa5a2caf449298e720d3c4948ba100a63424af14e5f97822ecc4628e5f19ce59dcb0b4e5f9cbe5a2c5dc4e5facee1ce402992951a130f947eb9292907b118c41e92a91a122f2c5dd8be5172a20dc3528bfd22ba3c645188ba91eb233ec74385210c21342641c88310d4a0d3c3968d092552397c5568b8d14ce2e2c5c88b9d17263e4c44187d92d162e5a72fc72d1a125a8c41886a51cbe2f4c5e68bd10fb23b74a494e5f906220dc684872d2d46523482b905510721a9472f81392d3643b47fa8ff321bb43745f350ed906e20c4605910718053fce7fa90ed28f5397e1a7804f07ca5a3472f8bed17d657dc2658ff310820d1483185491421397eb468e5f151e2b54605964b1f26220a72fcff5080e397c3ec8b32a91b1a945e18bbd0fb2220c51f8cfb29195a8e6f986a5069e5a2cb4dcbf52bd210bc7d394b49fa3230c1f283231ee61bc40ee8fd0ad1b2fd42038b2ea3572b7c3ce4d098e5a1a9437086e3115a3424b4688ad235626f400d801f1c0600740138e552d29342637186e12d323422aa9cf5919f639043085547905a3dc67b888269a1322a400d801f003a4ae44f5483d88c61a9441e8ac917ca2eec5418bcb172a16f419590c717fe216c87389391276278451e8a311a125a44954830d17f9431e37086e3145e)) (q (ReplayFast.packedGroup 6 0x1f5c5098a0d1422330451f8f591d0e285c08d967a9423284408d8e02941b283408d95a49427284c08d8e7282af17c41ed8843038e0cf421e83752046090c7cf90e7115a510423c94ef02ae435a873c5f107b6210c0e3833d087a0dd48118243047637c406a843d067a1d64ab2807d0d3a117c23b8475035e3d9c73993651c0659ec868c8530d62221c6338e7a9ecf151c9f886748be317c4757d5130f6a5a244618323226620ba480c7d7244517c66f88843038e17c4456847911ce462c85a8c3f11364344b3d801f0036380c3528eaf004d17c642181c70be22eec0688bbd0eee2d0a2f8c843038e1d6497d8df11f721ce42f88a8315922f945b38bf917fe2dfc5fe93c310a60ca47c9892927c2330422f956506963d9c5d493a91a561e9493645f19086071c3ac92fb0e724eac91b89012aca3ea441f8327069617c45b78bed15262b646028a0d098215249d487a522623cac430817f0e6a28c451a86771eb23bcc3528e8718d2395437c8555216d17c642181c70eb24bec4809565069620fc7d493ab0be22f9c50887d921bb15249d487a5226205fc33b8c438d4a450a480d0dd246e4eac2de8843038e3ee422f847708ea439c5b78a9315b22c646028b8716aa4d9419483ad04a615c41c4890112ce28c468089d110c23fbc3a28c690e661cd462150e79086071c23a847708be437491b85bd1f7217c49f08b6314f62b045808b7b1692380c51f8329075a15c44804759a84a4a522f8d2372756210c0e390e708be17c4ab893bd11d517c69d5923721ce117c86e8843038e4a5497d9565064e0d2c3ac87a527524f9404d8099147617c23acc6b11e5649ac3ac9142a7cb210c0e393a92009439e35885bd27c2346451f8a3d14863d6467d8d591de635c473d8287192e2d6c5d580e301c21eb40b550dd9086071c873883f06920d2c9f28843038e439c1a58349107e48dc9d5943721ba28443528549275219dc9dec17f2261439e42181c71be2292494a92fb2aca11dc23a944321ce4d9435293bca887210c0e38a49246e4eaca1b8df11086071c86e86a5252a4becab2847708ea380c9dec54727e24ef294ac7bf0a824a549f894caa1bb2f9c3ec90dd110550de2de90450d6229444e38cc10c221f649dd5237a75637c442992af246e509e3bb8b54a84b1efca9052379086071c4299237107e0d241a593e5941a15249d4913102fe19dc35290e6a46f210c0e393e514930adc11a9527149244c497d9236a7cb210c0e388531be24b0c94a92fb2aca11dc23a93650a8e439c35293bd8cde19dc0bf86a2a75737c45f58c03278a39545d753a98a9252f47484fb988e60d0c1e78ecf099635dc1d080451f7255c444ac44122610cd67ac89390bce0cd41998894a6ff13c4a129566a66b2f2c3bb8bcca65322a473e531f866a234a955c33d056e4c7c9d587e9003a061421295a7242931362de8c4c8237061c2f0833d013e046c994837124be400c9555329830e178406981351369046e075811b01a54c7e3f582b527554346473801d27ca43427bccf7917754aae0c385e1067a4c54ab78677081a1504955530f8bbe152478295292902510c27e530980ee090c65552eda4b6283295cc3e123f54a563df85412902532c78294430a6e19dc0c394cca4130f7c96c51fb867a485490b8375048603d403e51f98f7e4ea28f7c8e7187e43449a651ab8cce108a8c5c8e7222e123451786e10ffa58342a388970f46329498795d2a22f239c61f90d1145d441e19690b69d9702d400f85cf238a482476551038f464fc4ae950ed86860e8285ac6e3091a226a7e0c4db152d1f4645190b50fa24be27b4cf69115254cc7e091ef2cf5434e45195c92b8221ca866c48d21a142ae7eb90cd21a257ac473d0ab0696061c47350d1830a23ac86350cd89164f94246801f2cad431e04e86e32bb642f62a49506a1571ffc15a95dd203715243d14fd78dc230fc2a387fd194a4fc49f986771dfa591c20d879e9f83122caeb4ddd9dfa591a4b1c8b523f647e2494c8871106117c3eb908488571ac42de875708551c7603886cf0d962a3495483db118a1b343528963006e1c745dd8bcb17fe2fbc5fe8b7f17f216f43d39479147e28f467d8d591d323f2c598842903fa12fc17b84b88e3b1c7449495ab179124a6a338f790b7a24a458b4d918226364238ed2a90b3e2f4c8b1871c92c701c436786cb07b623144b18e5f145d258e03886cf0d962a344b18ddc951b0f6c46289fd06764d7c1d0870f151a52c24b1c0710d960f6c46286cf12c64d3472fc31b0fd6433425f8fd52635258e03892a90d9a167c35285bd0e3a258c3968ba716fa53746678b0292c716f458b8b7d0ede2dca38ecbf717622e1c3968fd688c701c436686a516ce2d7c5ae8b6f10b6118cb4590df110628fc67d94dd16b5118e03886cd16de1a94b0e885b16ba2d7c2de88c52cee2c7c23191168b3f215c42d8c0a838f071c38e8bbf179e2fec5cc8b6b0b7a258c60494ab10b6167c3968bf32aaa301c8228a51138e55a4441459f8e3a258c6048bcf1732071c5b594ab1f82555442d8bbf0b7a2fec6038b1717060f0c72f859e9f832efc5fd8bf31f82301c6f98c109f832f3c2de885b0a5a2fa45688b1115161dac2738883110e3f044e387570c213f066808d59217a26ba58bc85b0662434a4b1c71d038e2dac5e7896317f6) (q (ReplayFast.packedGroup 6 0x1f648a1518ba09a218c5188a2b12be33bca538bc316722dbc86bc0e106c531be5fe8c0b16da2e1459b964b2092515c1d78a1895771b7c36d849329da007400d8aba8c434aa408d842b00e21b7c36d83cf0c4231bc461902721de37b40ffc31b08f607fa6f6d69523a21e24af54c6f806e11ec56b8d1729863b3c625c549261e37747a2890780f201dc3ea4621920e046c2ec8841068a132c63d8221079e10ac038884f22721884a0890b108f60e9c17d83030f45241e08d85d910820d142658221079e10ac038884f0c422adc858481b94fe2b145828c4a89fb0124022863088574aa4215918b0236176463784fd1036241c86b94d31bd9435e36f86db2ae611d400d4ded93d2280c3c489ea9037046c2ec8ded29a6206a6f6c5d9240d206e08d881b0a821ee486b9575009113f69548c6f0236176427e86a50db61b7ca69926c89fb31bc954811b0bb2534c27e4c6fa552462c08d85d91082534c63787590696206c6f68475216137b608d918b25521764a698c6f0eb221041a5881b08561b6c2ec8841067a0d2ca6991392162504415a94cb149243cc898481b823617648d596528857046c2158ded087a3e7c9e39027103613f26f6c81b1bd94ca65b68b8506522db45c28b37252b0ebc764481b8236409c36f86db0d4a10ac2ec94d3103649b601b8475056a55cca618549188e1e8c3d287d723de450c927cc05246f59545fb51ef97ea300c717c781175d206e08d85d929a60f948c58841109e206c1a5863d0eb2014c97d8e2f047e01f40bf90b1216b11d415a8422a1631b7c36d94ed2d2a42c45174ded823610ac8c583e52ca63bf42ec94d31bda47bc02990b489fb046c2ec84fd2316594c6ee952b2986481eab9818708ee11d46ad9514a3df046c2ec94d30856462c6af884111860d2cb29875923571a8c0bf86772a2e15240224deda00e046a215c3e5117237b4221809521de314c9a1831d0855462e92c811a90e322e443880949b8304941ea8dc1225d447ead08424920f1524a7687eb120d439e5a98789175d437609685cea1af1764a098676a1a30c6414d50b5849238ba855c0e1028d21e62ec86290c562b8c43c4c6f8bb22a5c3da94112a3231bc33b867529da382a40dc84b200e014c2ec8a970f6a2104a08951906921e6c13b881b0535401e1f480029fe758045fe4f7587be432a7b4d64317f22d343c78ba89e171b6c36f801d27f53c1611f87529d8f0134757c0e114c137c63448c531296402a43cc8790ced33b60928cec9ba315ac27f4dcb85ae481a6e0c3f70749309e313815e94933c149de867482af46aca26411b9086071c0ab811b08f2434c8f741ff897a12dc0d481fe8237055c5248bcb0236303e5e490270ee22d12524c15702361cfe5e495ab179510ae25f84771ee9046e0ab8843038e37c4215902307b61cfc11088c329d2090c11d9513152e1ed49a6937f0236025a39fc1571086071c2158f9f0e7d10ae0ab8843038e3abc2154a199d8e2212273cc2710c910ae6f88bd109ce10ac39fd3351689139e5e98bcb179a1f6441f83490696437450c442b8eb22f4c429958d1492117c23b847527c24d3451e854727e2356464b87a5198a493a0abc843038e055c273842b067a408c21e873f08f24ca4948841e8e7f10ac1ed8843038e0cf421e837501aa139c6f988c30e7e2eec5f28bff17fa4f0c73d90d11a02117c4f08c0f09711cfe42181c70e7e253606884c88e7f1cfc0ab8be309ce409c6f2473f8856210c0e384e702ae0f6c19e843d06ea03548118df3255628348138e7b2522091c4dc841f0f765734677845f1b8110ae27388c302ae210c0e3842b08f23da4b4c9533113642d451786a5133657aa215c15709ce37cc403894d08562b245848bbb17ca2d9c5f78bff17fa2dfc2de885306521cfc4b389c713c228f4143822919823fac444837f200d10ae0ab8843038e10ac0688a139fe62ee2215c4e702ae10ac5f190271e1510ae273894d02ae37cc5069027142610ac3588a178ee22d52215cc79100e58c45ad8bb115e229ac429842a942716f453f8ac5160a2d945be8bf716960ca442986b1075a14b47c98cc11f021f8447f95e927de273c4b7911e941b37445fa494d9086071c1a184732b1a1ee4a9083cf074643b4461921f07f63b3c13a8099023a1922273c4e707b6347c27383db1086071c19e843d06ea03540ab92a9129a3de45f78bf917fe2ff43d38e7b1b96325a4a6c15709ce4aa47bc95b307b6210c0e3833d087a0dd406a834f07da283473d89b91a023d646778a4f13c228c4508876b255e21843d793bf146221944308e8b291625347c1898094232fdcb248cc0941b4aa40ab967889cf055c42181c72552139c456847911363f5c47390b52156445c352967b133731e4b4a44e782ae4aa4ad98f79141a210c0e38a11278216f442984e716ce2fbc5fc8b7f06521e9c39f8c97138e278451e8a311eb2266a273c85328ce284c5f88b69161a2a1c215c4e708563302509c6b110a61f643b58cc114fe2b145b283291f252846ad983ed06fa11cc1a183cf1aee5634082854d2782214c3588287138e33ec6808d5913c628fc7c18d71192e2194a4586fb198222244c08a9505e22612506c1570be359e45fe41579086071c6f885f1204610f41ed81570442230c68f94e9048608eca898a970f6a136c9bf93af104a) (ReplayFast.packedGroup 6 0x33c2097c03720ea55bc55d85d909fa027c28b86290c6218f492c812e89fb00dc83a8abb1bca1764ab780371cbe377433792670f26421427e4de58bb241d4ab78de5214a19c255dc03720ea55bc8588aba9863144c61850b18ff2345684287610a262aca55dcd15006e41d4ab789db214a377455d50a5a0ea324c3df91312b1a05fc879883f0f2e19da83ac8711e3f22e46af4d15806e345478f4fd7985a2d7a78fcf1f1dbe318c01b89db159e177c02380369e3f318c01b9267262a10fc7d48047808e01243b34edf9172025272fd56f0bb2276c0198e57803e007427e4de590823b341a493772825359e5b2832916f9345663187f924ce421404d4c93aade276c0198ac3803e00740248ac2957700cc00f8aba959f42143fd801c95874dcca434abb8a32521c3fd801d2cf65a549b2934d1ce657ac5618026889b1d8c136821729aa198a0abc44d0d0e4be4629868918760ac40ab444d957620fc22687c30a82532443d4abb9082558464987c510f52a361e98d9e93d72ee45e48bf72766420a493c7671cba1d8243cc5930b1e1d82038c7630b2e1d9a01bc11b006e1b347af80708e3f4bec25c471d918245f2258c7d70eb1128e03d867b262900de08d80370d9218e446290ef13fa21e2207d11f24be0d2404c42bb8696249a01bc11b108600dc46084a3057601c420786cb0d9e0f6cb42871d1cbe4aea251c037199a00dc08d88c10e3e11dc2398475096234246f687e9094512c608d88c12cee014c55d89eb0b621b2c25184b11b521f2c468943303f6005a4f5c9eb2cf5128e2d886cb105a0c8425194330e4d27ae4f7934d2d2a28bc2bc91c523a2043c07083af009a0ca41298a608e3f00dc4f587eb0e3d27b66f28a8d174d1c7e01b89eb02360c6c4608fd5105a566c38f884893d700dc08d91fd13d62b3c6848d1513b627b269ccfcd11a112c6460832128661c9c258884a93d700dc08d8acf1a1247f44608d1513b637b42d889eb1049345636586cf1bd934264608d0922fa014a567c11b044259dc0299689157723041f290a525252a36b358bee9493214c4438a039ace3f2a4f6c7e91bd927aea9b8ffc8eb3214c937474385b2092229ed4330a7919ae01291388be31ed4a8c40378236210c01b82bb00e21b2c367840f151a17c438e8f1e8be3046c42182bb081e0f6c46280710d9e1b2cb3b805300da3dd423185f10cd60bdc92584bf03f644c2335c4b9096e07ec17c82f322621e722f8c493100a2b3c25b4463a636113c2a087bf2579103e2318b58806f046c20786cb0d9e23142f887090cf650cc3359075006d19ae18a959a8be3046c20786cb0d9e3f5c462851d0d4a025433580371ef22aec23a94e90be23fd4429873f0b7a59dc72b8e99138e34046ca8edf1a720ca40708d15075e136c4e8836108521d0c15a8a911f52497c4f5466b823623143ac92fb0cd60cf481183db1f3e53a4121933d06ea01f40d384be8cd7046c462875925f6103c36586cf1fae1a946af805521624fa433586690a922104a69834b14061dd44f6466b8eb24bec365925b1492532c080866b226207ec0d950b1918a0f9cb1d4fd7918a27f423983cf0e1e12f487682f529613ee615891310f41322e029829c98df56745bb449f8ac21d2a207c11b0fa231bc20785f10cf650cc97d849f08ee11d401b845f288e58243d287d71fae13fe4299524893f50ccae18fa92a0613fa207c11b0fa231bc7bc88c518c6499ca61834919ce2aec7dc845f08ee11d401b85470ce63294207858d0e4e07f424f96751cae0dd439f8c8b16b62d943b78b669f73318c93394c30692046c7bc85f12b1a55c47d485670f4a10a421e951f1fae191472b962f12be3b7c772c3291dc9395e5988b330ed62cba637c11b20ea42c42a387591f7223146af805525a631bc2dd883f2b1a117c23b8475269a4714b4a8a2f23a2395c4f750b1a4ce318ca6693bd0ce541d63ac867f286644c4158944729f53fcea19931489ff530c2a492670cf613fc5578a912c3214727ebcbff17621dbc5fb4c6fa4ce318ca4c8671262a534c420841d0f82535a625c74f05b21d2a561c85322912aeea338b7e93b725940c2956f11d6025a4b2c09d013e42f245bc24306f11f4645b89648237046c21586dd0fa222a44ed495188f2226a3e8c11b08561b7403887d121a63f5c08d842b0dba01c486989510bb2239ca8a4951813e43323e8c11b08561b7403885d90fa2534c4738951218e54524a8c5d9108230fc20c8d5a8c432b0ca37442b88562aecb3692a91576188408d842b00e21b7c36d85d9006e4f6463786ed1fe6312c4a88f6898970d0462594c292a30c5c37695b30d4a3b3ca6185f1209a2544a5a886108521e941ba837301de08f483a807d096a1504182879a9fe731bc55d92a9023610ac31e8f3d189650c2637cabb2552188421580710d4a31bc5b390d516c931bead991ef209a25447f98f19298125465158a3519de3bcca538950957710ac55d90272d0a5a2255dc11b085601c435292a90c4217644208abb18de01741a086ed07b61b6c427861f216202642a48a91299613c43a4931b06f64874a2d4c6fa86a594402790492ad6529c1c98b8895774aa4193842b00e21a9408d83e5109e18f40298f7515760c5c14d829d049a0bec181821f0f3a1e94637918b235610bc5b790df228546ae5ca8b9d172e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f9618c94dea7af5254a9a4eff813e151c77f53c184ca49fa9b4cbfd16ce147c5ca5233a8fe48cc58f4ab3818a15ea407c23f052917ee6018b69085e2e5a2aac5fb172906262aa86f8819f033c559880f03114c3e24087ff113906260c480cf156631166228bfa9d5b43348e74ab395663ab49b487e72ba13ab655993690fce4c3c9eb8ead27821ed4a898a9726123f0c3a6879d29fa54d4a318ade9d5b174c04f93d90d0a4b943408ffd1ea216d441482c905a60b446238ead012d4f5e9b487e715664f5c45053d9a4ce19bc338854102f23ff4a3053d7a6d21f9c98793d709064f029ebc7b52a2644cc3a6879d10522b7c18c8a3aa7834da4af69369261e2acc3f394170d0a1a047fe85b511622092987cab3261d4ef693386710a36074c66f53ab9a921d2a9d4d03324194dfe47e9152a6e71ffcb114ab38d9a1b8406793731eaa4dfc5598c00a6ff033c9b98bad03121dd45fd45098e6614229b9c6cd03121b8c370936915665a543bc8a2ea6d340cc0c4920ca68741743bc877b0f6a16b45a051b3878e0e8a810c64123650c7e18e9020847b0c7c11e829c9d1b1674746530f88f24a96458889aa41701540ae505d8eda1de45d3504f81f20dea559c7f511620c6caa34aa3863e0a7416c88288bf72d9c2178bfc857f1dcc905418983121b745518fab0ba630e433881d51369062615f85fb15462acc2fd8fab03121fdc2e98c3924850afe55985d3057e3eac0c494551f564f5c551c7f71f564b94b06930f12cb120c33142bf8fee4a9492f86e10dc6413c3fb8aa31566174c4938519057e008c2a489650cea01e482e42bf8a32133c15f93f4a6831e2c5d353358f022fca98acc030efe2fd2987c48124a9497e45891d48bf71b84371904f0bf613cc92f52d38f162eba15fc5d327c6133c26a945b057d4a9637086e30cc530c6618801ea4df0d242bd526d887e0c5425a51e389e6534c420834b008d3cd60f88f34994f1e143c38b408bf71b3437186e1019e312c3a7925f124e17ec12291fd194e47ca85ed2fb083d2ace2e988410fee534c473834b23c62acc8fe90bca4bf1b8437190d2a4b722a44254c9b8fda326a92cc3432a19481e24788a0a3fb1b84371801ea3c71b843fe95b6a317006c00f80429fa31f043a64f5f804600941a6904a9b7b190c1f0884e8c1f28c46ac8cfb0c1e41f26a7d1610f4527a63d29366819f22b48c580cf23aa27a400f801b016a00747e849e98dc236f2067c8ad2316033c4de801d0dc235aa067c5d31082462c45689e9019e26f400d86e11a9d27a68c585d313d21b8404d85431ebe3bfa4f4d18b115a26f400f8a2f23c6358c4f451e38efa5a528d5c47f079e3aaa8c5c8ad0dc6478a8bec7fb23e543563fc9608a1a7146449350c7995244e4122807b09ed431613483d326d142c65c48b970f1e2cfa852c87909aa249a84ad341153d41b63fd87a2900300dc09788010dc612347d550178fda198a46dc8ad08f23a7a400c12f006e200436e86e1209e236c80b504f804a007428c880320d9405e0978801006e1b84473801f1fe702d47e8c04915ed236e473801a900304bc01b88db100200dc09788db0bc2061ca1d48db89164952400c801003a379401b4801825e00dc023861f136a495400f461f90020d9628987608577425401b412f825e00dc15d818503ba0d944758aba86cb04bc15d86cf006e0d9436f8fd103ba061404e8ecd0fca23ac46d44a39c3200721b2c12f057606140ee88eb2a3604bc15d8ecd03ba06144758c3703a2076c36f86cf006e0d94420834b209e152423884a3099e1d3c3a59139226217341f290f3096a1e5480b44a3a0ea1d9c8c084d907ca13c442792fb0d46192425a81af051e05721b2c12f05761b7c0ee90750d9e027c35283650a02146426a84711dfa591c3cd87d70c3d0d9609782bb0d9e1b7c76681dd030a23ac01b907503b6027435287610ece1f5c13980d10946025c1a580d3200603542148eed159e2f4c5f68c0506ca2ec2776cc0317a22ebc5f5836586ca39ea251c54909461362567c8531dda220a30fc61f159e47ba717ce2f17e92b3e4298883147e28f467d8d591a2a46244f5461f97a62fb46028c0b17622fdc3d390ac857704bc01b861f0bbe17842ec82bb209e3794378461f825e00dc15d8e5f124e1bc428a861f28950aee01b86cb136a249c56786cb057531be5bb8c6f0c21397e2ca85990ec134565e693d30c2114f63789377124d128ea8284708577128c3fd82b50f460aec2a4804889471b3ca75801b008d0be617c82f50ec50bfe17d82ff0ec504be01b812f0a7a128a649cbc32d3e2f4a29ecde50a8e1fe4b0693f1286619ba251c12f006e128c3f28ca10fa23fcc29e85d90a311f4615887bb0f39128e01b84a300420094a6985d90a321f4400e87fb290d1f4601b812f09461f4423b89db159d25965598549155d128e09787d1006e2aec2518ff312ca26d4ab78c93008e1f042a4801f0ff62aba4b2c037157625949528096825f345401b812f1bcb151c3fc8ca4889b164c2c78e78825f04bc68a93f1089a2104a97809a9a2b04bc01b847713692aee2ef85e1008d26d649383f7193a1d8a4b1d11f136911362f092a4825f04bc4b1956f006e11343f78d1489fb49ac862444d806e13f41a487e5089913f64b180372ade276c64987e51ffa198c559817f27d6) (ReplayFast.packedGroup 6 0x58dc5c5499ba85a52da331c4d50a310ffe4aa861682af02dc4cd866302ae4b341ff85d9019e356c61c8eff02fa445a61fcc571779266e05b86631ce6176441e83ff219a266c61f8c7518b9337e5fe8f1916cd31d686685d9019e048c66f93bd2c22146a61fc6630bb20ffc05b8e73107a43344cd8483254a30fc62ec0cf0c9e58aa61fd0cd0bb2033c0918cdf277a146c60acefd2c8e4d4a609c2631bbd266e05b8e730cc6176441e84831f5525964cd8b96907b006c72b4663819e055c33181c70fee25942a3883c92cb055c05b80cf0cc6071c73989648cc7198c61f847f0cc602dc73981570ffa30fc44b83ff1826128425288b1182a2f445c68bcb16ee2f343bd91f50efe2d145af8cf91791305605b815707fe198c3fe8e73112e30fc25284a11826117c2a380cf182a58347e987a30f4a2b7c57992b7052a484c84b884526d21d3c50e8a1b09b6340461e8e8729fd305633180b718261ff444b88b11821304e0ab86630a8e1ff441ed60d0dbb1e8c57987628cc7033c1ff81571ce602dc41e866308fe4a9462e8c13241a503497b86dd1d5a16f43b98c1528de101c5188b331eb231d488146dd8dba52c42bc83ab22fd440e1e6812103e2191c0b04ead98f60f0c8d985c0907b39cc05b89651d5a4d345e58483254a20f2756c0cf016e39cc0ab83ff1d5a259488191fd26824dcc24192bb003a47148c591f50ef646f48e883d721954dce067815707fe3ab405b8e7312ca440c8fe92a520654d0605b8e7312ca033c88195ff254a50348fecbfd172a2dfc42b91f516ce411450e8845076a483c5a65103acf6120c9528c129d5b39cc7569103090651d2881cead016e4a946084ead9ce602dc4b2cfab0fee25926f2c21704e5198e7d587f70922198a0abce73016e033c6f281571d5a1ff42a38ca527e24fcc33b8efd02fe31c403e4157a206473c24681569bcb11e46f2511798e21a8a6f2d1fd016e55bc4ed8e731bca445c61f88a1003e00743f38773004d440e3fe9103112d47f605b91fca207151c65293f127e6558443682b10f3d37967d587f7091a225c33185471bca58348815335842209da67cccf9242609da942cb7707622d7a903cb8107622da28f4c3b123d1417e47a8e4911a6417c08882eca3fb229c4a8504184820f741b9450b8a1641028f4c32923cd1b7600d80b50db946ce19d812123653536020803d1a9a2ae282fc8fd119604440de50418d5e420a7f9cf0915753d563c5878d16810a0e820828316a13d3e4738c011e032fc43c28baa91cf239c99a8bac9d972eb42728bf298672edc6198be29ce702dc9b9499b97261e045c448e78efe4d02371ccab047e01f2370c6b323d11b7619d83a12c360ea2138c7ff240d02de06786e10dc602dc8fe80b500360074024827115ee00da138c6e30dc202dc00e91fd0036380c36e934d0d4a3d5413888e71ce6266c8e28ecb257656fc23f8579142a45fa4cdca2f019e59ec00e801b016a1dcc01388b1133657ac78088450ef60ec48e88579064633e2780ca251de61be42ce87e720bd239e05b86e10dc600748fe801b11ce37cc01348e7816e1b843718f5504e2118e3b98a2e84e302dc37086e3003a47f400d8ff2816f02dc067803704e24a12180c03d1e0109c606780370ffe1b8436e830105fa2bdc7a787a2816f1ffc47386dd019e02dc0e3846314aa09c462ecbcb107b1dcc5e642718ffe118c52a837d04e2239c36e80cf016e071c24082df0d4a16f441e8c5d27f6211460883ab0e72345c9f58c7b182a4bdc78c8fe522ba28c47ac8cfb1ae2390484153fb8b7a287450d8a2527de34045278ef310ae39ec8418e8b231e522c37d8b95237e142c0dc813b1e01317606786dd07fe02dc47381c708c61ffc52a9064907b1ffc52a8c5c88c7239c36e80cf016e071c371846317961dcc5e6883d1e431db45e4446384e2239c36e80cf016e071c1ff84810ffe1a94790846311620c6c7ea8827105a504c2ce83ab108a448451244638b7a0b7c83292f710ae4fbc42292cb18220eac1d883b7182a484c8228fc308c6271c4f090831d16463c37c86fb022615d40f08ceb096a063c18a807ca7df16f450e8a1b144a36646808a4f1de63e0c73d90831d16463c37c86fb0aea4fea97bcb970ee62e52832cc030ee62ff2790c8e70dba033c05b81c70dc62f943b9876d17ce20f45f14d918b7a287450d89d1149e1cd48418d911d1509c647386dd019e02dc0e38c13019e239c05b8bbb0dba071c371883d0eda2ee205bc0cf07fe120436e87ff11ce0b7c352925f25ee2b445888be9179e2efc6008c0720ca0df41388f210a02505c5188a351eb233ec7798e7b27de1be437d80b7037204ec2d08f00a82f50fc19d945f108141964738b9910ae033c5df86dd179e16f456882df0d4a2e0ca0b89c713c23a2c74c86f90df6044c2d08ceb1f06065c832541791ce2e6436e88570ffe1b846ac88610f4a1e74a3682fb26a6146457b52f7a4be1b74a0b92f71799505e3ff90e90ffe1b8c3709417108a249c8be82ff212e1e8c33485492729505ea0b86e30dc21a9450d8a4f210614044935417a4be033ca0b8bbca863136c548542583723c02a0bc78d22fa2d0aa09c4b7097a4bec98d82db035211729fdc1b9027633aa9facbe50ef22e9282ed05d17521e145f753ef8b7a184a7b7cbab1ede34529f4d5011779)) (q (ReplayFast.packedGroup 6 0x2b3c604549b897212f480a949aaa3322b4673551785920c928fec02500f647f2a2dcd0f160543568b0866f08e21bac6a3856b21a943f6a2d90fd0ce954563558feb2a070bc40cc5501842209caa7fc5bf1e4d333e6fb8ccf14d9343635d8d0d1bed53f657987a2a69b37149348269183a32740ec83a50a2a4e1a8f8c0b723e21e743cd92b700f649da8f8c0b70f7e1f0493b92b70f451c3637386e5003514f633784710e1a14f27fdd2e52b9535ee01e803f250e2aa2178c88305e2221a6b6c3e31af522ae8f688ab137a35b400d4da78f7a21cc3a585691b4d1246248801a8d2721dc3498ffaa3a315ac3004f1b89ca2c924cdc3c906e90b3e45c82ce87332ed45de8b75073221643ec8ac288931804301856b0d390b3e224887713360b3c05b8683025d266e2248877238a0cf40108ffb00ee06bc7a542cf889221d443b856d238a0cf478d82cf1efe01f44cd81af04263d2a8e7c5a7224509f6677898d04f937566958dd51ec54716224835aa1d7440426b8766a0c322b44de8e7f202f47c40214e038f4e3eca6f6c1890bcd35ce692804e92171ef44854a2f845202d667586fa809316fc683401b803a007c00d8049016a1d9cb4a8a2f00861de48e74ac394da1aec87545798b8a216435d8e9480875a5400e801b003e010c01385790eea28ba4f7cf59216515e600d8ac280875a542bc9017145e02d400f801d0036010c694877d23a115e605a801f003a006c0218d2913de33342bc49ef869e4d9400e801f13de35cc86395ea9ae71ce46f64a5d9d364a1a4f7c8c313de35cc70149efad2a230c7f089ef0036007400f9061269a474411091c500921ac452e8ca1145d418631a85d120c107e607b81f902bd53ee30285691eb94cd699a829c995f4acc97287e50fa118960ed81310c4a32baa79c5630ad21c9aa77c6411ef553a619d92d8a9bf51e46068bde823f048c08f84a300893dc670082f90fe23dc2a6bc62703b6249a828ce5f20a2249a060c33b07b635a4692826f018153565d18ccd27f71e045ed527386764312934cc1d0a2a09a40388dc524e6011c1a28f8b24d24372976c33b2a39461e1e9884e93ff17340d889fea1b717340d8875113ff15a426890db00f9243e2ea84f30c0e17343a8465991863f821a9d4db25d9039657e80b7163102ee6ac8d0110aa16fc52588610bce0b140cd85591c922374034890f132a27fc32c80bb01ca0d4c9fd89d08177003c05d91868cb334042df85e70ab213943d9457d90aa003c05c8659194615f429a546790aa519aa66c6b10d4e519e5c380b716f147fe31a85d923fe180c2d1946725921b7c38b54c98b8a3a526ffc63f1bfd530e03b869ea98310a456754bd80ea2cba921cc0b0d562f7a8d0c33f06824ddc6505095a34221e49214a9f8bbe2aec137910081832a7c0609094a96f16449f954b18bbe17840238263220152be51f8eb7135530ce5db8c330bcd52562808dfca9272f1c2de8bb6a91b1ac44448ccf2105522e35d9082a2c7458c05b8f9ca5ff1f944134f9d9f3a4bfc5d95487a11650ac1c7547ba06a2f12a3ccbaf09ca2fd2a3acd4519513e7697f8f9c9c030be4700546d8c92213a433c887147e28f467d8d590c22219c5e854698ec21fbc49347218da61c82a33c5a31a92027c9645463a566302cb258882a8c3214c64b88650aa606544c0545f96f61aac5bc545591723512a23d46900f9510e5c88b891a562e5a2d1c6350ba2168c65640fd8ba2181407e80c1004632b4a57862ca87738fc7d9543790ea21dc3e28f7ea7ab04949ea542d848601f2a0bc211220149be1a5926e9cc32f9c5f28bd51cc23c1c5f653fba32e1eca9fbc8b91805404e5ce8b8d16e22e445ac901316454fce0ed86ea9a2b27ac51f888693d733ec68a877f13d54ef614d8299063a09229c5cdc5183a11f464e5373907e1362630c8a7090612e215ecc6118022f746038bf3179e1e9c35382bd1f651bae37580b70de14da62b6869aa6831b943144293852601f2995c5e925ff16fc2de8bc498c331845f452f784ce0c5c14d52e385121d9a966cbdb17ce35d45e652bb86820dd290bd31b271601f2906c80520c547f62b592bca37b076424951b38b1a1664394518ba2062ce45d880fb00ee17941ed8ccd20fe301441f833b26562e1c27995230c0e336c5f092c70c6a37a42e28bed211a043c6958f0f9e1e18528a3c3db20fd440e953805501f60f8432192e302cd43362df8be0907b18ac091883c9fa70cf41ba921701f60b6403e4f3380e24bf277fc21b1e661e742b087a29d97086441f80710ec61fec3c98471003901d62e2807491232e647608b6a911f223c44881de9ccf28bc73387752d2939ce05b87a30436418c95b80a1013a4bfa2e7c6290c5a1b9437380cb008a173c3ff8f329adf44c43a8824304764af42af807c9ad7583c9a94cffa2c61b845e941b9837606e41c546cd876e211219cc8bf0cfa0ce2231c46d2c050aee5e1914717ed033e7658bbe816f033c05b82bb08c639cc05b86cd1add118e05b86cd1ce635ac7398463016e1b3467f80b70d9a4c3c8f68e6695971eec565882688c739cc2314ead84861d32231c0b70d9a3a3c4de91ed08c539ce45980b69ccf007c9fb4e5796463b945ac4cf9847e32aa63ac489113531763d289c498af07c4aef41578fea579205bc0cf016e055c73380369873) (ReplayFast.packedGroup 6 0x3d64518875f0f02300a4b2c965180a2f845e18bb117da37545fb496592ca282c3af8a31146a3d64779944316062de45be8b7318de16fc5ba4c6f98661be464293e89417300c5d78bf517be2f046ea8bea92cb28fc51e8f591ab21d7ca6f8bc090cf4acc7ce908d10ce2cdc6058bd117d62e14a2b915490cf3e743af8a31145633ec677940310ce14043b087d71e022b3cada48678c2231bc5818bd28577011c00287a5031a44c414884292636173421e85611d6634fc8039677115a126c7c78ef71f3a423495982bb0fae1d842808fad10ce515c3af8a31145633ec6778965160631ba15dd08d14163c0415d8c03175e2fd45ef91cf17d50aee846875f159e28c47ac82ba9e032f4c5678bd09def3d14a5888409d67011c0c691311e9d1d7e569886285230f5c14880eb0ebe025c19f93068ebf3acc14884d70ebe0dac4204eeda7d21be23afceb30a26135426b85150522011c0c6913107ae1e9477687d70fee1fec3af801b05320a540f88159063a33f43ea96470ace11c477b86a50e46423277bd2b318c23bdc6644eed8ec63acc26a802504ce4ab419e90629d673ebc3b08291000a011c0c691311ba21e943eb87930fee1fec00d83d71d660dcc41f937328713ace0f880eb01aa0f5c119836b012e210476785bb2586176c97184b508be3c04b3b908d14163bb4af385e8857b11dc20f4291852207c415e87611a2b1fe44e4c7fb00350af614881f103fa07841eb8047031a44c496796472c0a21b405087f90a26145c2ca91a3012e27247a58c19057921b68be801a85230f5c023818d242e15841bd9131259e591c0028dd10f4a3d4c18b828905221d8c3b3807102ba059c3eb87f70f2a14047e9801b2952188c0ec81d32566108c68a8eb31f5a423443688831e92515a68acf9d2566318468a8cc928ba30648fb4f5387ae4aec7a951f798022fcc7ad8bac9ea70f5c25a96051ea60dd28cdd2b705fa3f7e23b801a9ea7025c22f833d1e8a4dcc95b850126ee1e8c3eb87f710da59dc9598f0198c23456a928cc9980a302465cc78b1761318698a8c0690db4acc7d6908d110654945058a3f1eb2537a0c6c07900ee114407a939f0fa9011e1eb8453008e1f0c61d87c503ee03d4a8e837b2c0a4f9c19e8341012e3184453886d036632e425a92e903aa124c0c6854920d932e618b8291214a074c0ae4c61897e12e418b8291233642924f5d3770ed23c041fb404787ae332468680051ea627ac22983d71fbe4b3c1bd939f06ea58149f3833d0fbe025c2b6943d1efa485c0d58061097e12e418b828908be32e4852876718c2140484680471a2a42b27efc9eb000a4d248fb4f539ea627ac229800507ae47dc2b6934906f6581490b937703561d9c14484be9ea70f5c664c341199203bc61d4e1196720edc5c34c3f8bc2177c04b4a8997020edc59949eb93d621b422983d718762a240778c3f06e6210411985db1c2130fe61d886d151203bc06a87bd117e22f44538d0d000a0f5c41f833f067a0cec1b58e1126ee3f7c3b087d70f26136426d8c3f147e51f47a992b521222214aab945f08ca1dfc5cc52b5980a1dfc6044f538fae3d4c8d6877f180946b684888829ea7302495a8eda987f3d6461f85ef177d30fe7ac85ef187d3c060ee8f52951345f461d845307ae0dec1ba9605067a0d047089377214a1d9c0f682892ac927ae43688bf117a229c6868453000a0f5c61d87bd22fa3c041bd83752c0a4f9c19e83411c2242940f681b303aa05e425a908d008e0a2485687670ec6424428087d713d62a22780c0051a1a1ef48be8c3b114e21b445f88bd07ae068407781a71e0220fc19f833d06760dac70881331fbe1ba48468047215a424485281df08be221c51f8cfb1b3243ec3bf94151089429600d90a523593c0661d80ef03421ef468688a7117a114c1eb8373108208cc55d8e1109ae1d843b3879504d2109478050ad96722e1c5e98bc3076e043c0f34d0d917234fa04cc5c51a190016002809b0ad615b4856809904c608cc10e87950ec54b6e1918294a15b03cc2eb86069fa74d7c7c74f019832011a04ccf01012f025c04c4fada11a30145d88bed181642b45e94f01800a412a60cc8e71e01026e1eb907f2636511a04cc09b0132006a023cc09166a2f745c18b99179e1aec2e28fad16050016002836b067e03ec07c80f307ae011c96d8fd3183150863c98760a5b715ac60cc07d00a630627e9d17d107e15848d184d90ebe014c14c40059fa645f400292db0af53f4e41f85d70baa520c11980468af70f5c967942928421f543f291a2800b0f5c96787bd187600143e18f7f19920decb028fd3107e0d042bd8adf0c0e133c6a787670ff20a2472e81ed2acb06cc0ea84b4aac307bc3da8bf72abb554c604555597ee554e3c28bb085770aec9dc41ef864654dc0f787e5105233dc3b055378fca1ee4414855b0f3507be46381eeaa6705e433a41ef864607baa95c7b90b6620920f7c7e5104e3f5441685b1160e006c0f78ce304c61eec3f287a32a5632820f7c7e5105a16c44138ffd160e006c3dd8fd50ec607bc131809d2a5e0ae2a95d277157654aaa97d2fb08ee12eaa95d27524ed54a61348ce2a66b190c90f8053266a0a6a8d3c5e527723d648d355278fe21fbc00d55238c961c92a8fc8bf1a2212e2988c7ef11623a3c945859129a24c4464f551b980e))) (q (q (ReplayFast.packedGroup 6 0xc8435084bf097a02dc21485cd08be2d542588a40a35f41245a99433168e46bc25c84290362292c22e8a3119f629b47458b550d4a1fcc99851af88be11fc6678b54a09346bc7be4497963a07f49cd95c3003616c452d8b3b16a6125c25c84bf08be11fc239832116aa2cfc82494331e322d1c5158cef1bee221c5a286a52741125e5a98b1d03fa4e6cae1801b0b62296c21485cd2a3e117c23f849716aa12c49ee551f83622c740fe951f0979570e58e8a5b03fa11f409095c3097212f40d8951f85a6572252dc1fd27362ceca8f8a5b003611f409084b9097a0b4c02a815d035a5726991845c94b72d4c0fe8a5b15c216c43958727168218ec32086a50d961b5c5a2912516862d1c5aa92b32b9227545188a3f0caa194c4328c971bee0bc42a981c1130957267ac8cfb0bce148ca45551f83fa4e6cae1801b0b621c9c2c885992b92547c3e6879aa35f11548d755c98f6e21f424b858aab8707f423e951f0d221f34439539b86364e6aae0c6d91b45553652a87ed0fe64fcc7554f1b9e362c9a45dc68d11750f761ee954ca6d30ecc1298a18a15f22fc43e487790ee4da443a500596be42bc35880b716dd32fe08783b3197e3a623e1c7c320093bd610c8ef4ab7f0f9c6be55b79cfa56b64628648ab571a9c72a412f80ba569409785aca72b14549ca55a7a4061952ad2c0252d01568e355911aa38b13c403e4d6f867e1f7e1a08096802b47143de87df06b600540d88d6eab431ef42d6559f81de025a756c7d31d591b6636b86d8ab3b44e489b90c70a264fe2abac24d0cd555ce2808c1caae30414561556f8b321baaab4c0532195436e25c84bf05ee0c92802c7bd06b621cc0d8807d05ae436c80252f98f4259c451d92f9256e255aab2d61322da1ef416792f90e9621eca0892b711f51f0e3e18873121732542b4890a8db31b6400d440f881e447c10d834b8696025a1ffc3ff12754de61e89378aaaf009488054ffaac22ffa9ebc63f1975097e5ce91310f7e1f041a785d30f4a19c4933866f27ae05a40be87930f2e151c00d9389012e117c12f9434a9bf302c5f68be129af3ecca6acee92399520e462804ea8c71d2c3a69671147645642c9879ca88f0adc3a5943d22b248629edd4d3108244e41a584f3012d19ae038876722024fe43354f858fd21fac00d4a17942e264c5f64a59ace21d4250bc6f50c16179445c8da0902f4f1c420449596662e045e6810f199d111e3da87b91ffa1edc3f587e90fca204c40b87930fce006c223849517fa2fd40e784bf0ee22d4ca3e83e5180d214619e8424892b1f9c3f287b71ffa1ed43c987eb0fd2006c3dc844708fa073c40b88130fae1e9424a8bf717fe12fc4288a5900c2285a52ccb9d17fe2fdc22f8b6f0ee22d541f2904d28c62c2a428c7eb0fd23f7a24ac8530fae1e9422f9524888f073c0ee881710261f5c3d285cd27b6005c23e842908be520c223845125f6125442894471f0a190c99a8a58a88f4acca234447a566302c5ef8beb17ea2ff45c286ab111a1cb451e94d513a20cc41948b9b088e2db2a6ac5c50b7e2f446a28bc0a9074acc214845f25f6518c4318c0728fb2fd43b68bfca8c728ac677888528fa30243b68bfea88f1d645fb8b6f17fe2e1c5f08bc30e5a0ca4a7f543d8f3a164c3d04f978ff23e5a2b0c79d0f4615842a554218b1e1e8a9e3c5dd0bb6025a9bfc1dd00354d7e1e58d7681471214051534997e2446c5d34eed9dda2eda93ec9e313c23d646ac8a0524fa292a71dc34b1c754d165d58ba70ed62ea2983c9b90bd14ba65fc8ba91baa2fba96fcbab1ec62fc2838c7d9141d32065b18c81178d36fe6df889b20e21b9c00d52cf8ffa006a961cbdb25771dd45d152b790023c7c34c52b58d56450a7bdc63f1da6180c7bd92ad81e2025a94ad2fb084148461949294a3ef1adc9bf4c63a4ce318c04b51cfa8c62ff28d1cbc3176e2ed49f48ae681bf037c64b51558e9e1d342b5921099e3177c6784faf856e568a3f0c7e108ce221251bca371f653eb65bd8b0317213d4e46395e09e97120c240801a860f006c13693050ff60c1a532c6d514c93c0628a86290da23bde31694d70c513b4e96393449c9f44c46d6c74d0e96090c27a807c99a303ec3478602996f006c13994d094e30b6412349e59cbe249a4b2c83f196d219e3fb94fd15ed15ee05087f914e10dae9bb8517003610f423b81811e0503fe15d8047000a0f5c43393c7025e0c2407f8cf5067a3e7c6d6837505b2031c96f87d48613158493b942081ff0aec43393c707ae213c69f88c5000a0c242b580ff107e0d0404b84d90a2a192207fc7bf00f601e49e38f4b01fe031c76943098576219c9e3812f1a7e2314456917d008e00141eb857b06120dcc72782d90fa90c2606a92b3109e45f43d2833b0682418c1b580ff0fae01dc3ea8c1709b6014c324829d0c160c244b285ef137226fc7ac8cef1d7228c44f28a0b90c2302a4f2d557192e33444084965977a2ed46f493e9176e2b9c4f28810825f34fc456917d008e00140978abb1da6025c852854908e215b49a4857a90cf0aec023800507ae1e94228931b0b9a10f4898856110ce3d1442085e12cbe2aea433cd3f09363e3c21e842907ae213c46288ad10ce182c4b28c6f29aa32145058de91d671aac5db4c85974a1aac5d84c6f97ee2f8c3558bd69417535427285bf0bce) (ReplayFast.packedGroup 6 0x17742ed93c7107e352c0db8b2d176e2f545d28b6301c21c245f288fb16920ee43c48be3195258e410987670c3a212442788b9095212845f5841f15fe2e4247dc3e524dd1c262e88d4b036e341c5f385db11f64f1a0dbc5d120c206dc5e185bb278e176c2ec8d071bc62f8459c90b31a0227845d88c050b4e1be47ac8a310e124acc9218a0b1eb63c643d28bf7288e2e72384d061117200e46af8d1a836f4f1c2ec85d11a0e352c0db8bbd0e121f5c3ec8bbb176a216472b85bb1dda27844e686530a66329498987628e132ed442c8e571b723bb20dbd3c70bb617642e890611a0e378c6a581b7165617645d18bdb0b4e17442ed93c70b7630b468089e10df21e3c5a383e5272649bc3848c6e836f16ec9e385db0bb217448308d071bc6352c93092f9036e2ccc3c78b1c836f1aac42c80e1216626e44e18d0119de263449189e10ca61954ac986f90df634ac2b981b7159a2d3c1dc804d0286013c178909d21b14be642c86ab164a42cc4dc8d0119de278497c5327843e32a297cc04f1252510a930c5d10bb64f1c2dd83e527263c6c4dc8cef24de1aac42c92e92692220c93087d9175549be9e38c210c3a213a930c6ab0ede4ba26f1cb6916c22d745ad8b6f0d5637545b2878f27262cea683cd4b0bb21744253906125664f1c2dd90271bc6341c5b08b6316ba2dbc5b686ab14a224a48704d079186378c42583ab0bb651d410f82210ba2129c2dd9261166e2f045c283291a0d49862ec85d120c2352c6f182211186176ca3a821f10960eac1528f310c3a1774b1c8767204e129c95993c70b7647ac97c926114a249bc5958b230d5624a297ccb8b0f6a511a937ca511a0e3d1c194945f12510a965e18be116720a945c35261ac6a2f928f5d027009d46be5a4878917c544fe232873a9bc7409c798861d227e32846f1513fa04e1d544f64f1b985a179c78d8b2ea24b20fc8624ee9963e2ce4773c27f16451b9637291ea95673ba452548fb8eea590c7739393174d0da63fe87ff00350a96194804880731ef424f803922da449447d86350ba2213c4208369042a2acc93782a528c523ee3de874b22da584ca0882cf11f544963de874b22da13cc27884d12c260b3c97c50cda00e014c7ba4e3b966230b45b3449fa8aa433471d849f2bf2025a24fd0cd28aa00e495b95650f7a13c470e849f0add4336a2a9612a0b70cec1a09377226d247e48f814492770cac49d5049968e1aec5aa4f1da0b62c726f1cde317dd3ace3488d109d57006c090847d1d55395e7598bb49a2f2e8c2df8b9e94e32d1c2df8b4294b72ddc2e28b78942b2f4c2e28be0928751745e14903967a1e245b948b597ae2e8c3c48b46894f1edc25340d381a6025a387cb711cae2e2a384cbd90ccb1dbc5d14127973a0cac5b74045824e0112312d0cd1785129e45a887310ea06c442484a700fa0b4c417871519c1129e45a884b094e159217ac30305ea209a2c5c8ad246112c644d848300350e760fe88c7097d07fe04e81fe85070cec23f83a105061b6444e93550fe6397413a81f5042212f49e7839b103a1a2c393428388fe371c19d831b2b0a4e6c68b84b70da61c4438781a90e12514c31288d114e24982135c1572b81047618d8481097900a61358b3b077a2c741d89097075644fc1418b47023a2cfc02788b108fe00a45a281571cee0e72014c47f1692182c24b8b531e3a00a4aa644978b8a1a9c42e8cd51e3228c45158cfb131a35d44a18654823b425c23983ab16760ef458e8343227e047424b94bf1eee0e8400d952704de0d9450a4497969a10563bc8b40850709ac59d83bd163a425c1d580b7009e2cfc1a184730506047608e83a2850709ac05b90971676013c59f8473227e125c20a936d02fe3ff41414415892e09ac5a480b716aa425c59d804f167e11cc1d583bd163a0d0c8978b450d6244fc1d8842908824bec2218b530962162c20a8fcb145628d46778ef319821bfc3eb859d095a234448144ad905212b441244158a821e942e980b70cde19d423886f10b3210543cf458b96760ef41d8826b169202dc5aa9097009e2cfc23983ab163a0d0c8978b450852110c5a984b10ba64bec24b8ae11542162c51e8d59085202dc5aa8fcb0f4a1504a63458b90a61ac4660888905e22a542378989123224dc04781e90b063e0c67d81148963214c5a286b115c22a845a1912510ca28c4515858b1469125e1358b49016e2d5484b8b3b009e2cfc23983ab077a2c741a1912f168a1ac489f83b115c22a8424b8b5310a612c421492fb10ca1a045188a2b146a2d0c892858b9eb233ec6778d891de631a474582f1284a1bea258c26b016e013c59f909726da19947664497917a4e62141cfa929b62852135cb3b0756425c1de83b1092e231c4598b5504fe2cfc2588b1d068607f4164843f08823ddc99183a1023a162c0c5834307420a0c1a18ecf04d50a0ea198b4f10861b2c98b8c6324ce084465482828b17109c10b82fb04ea285400d935b06c90b261a184b50b160b2420f458b86860c94179841e892f2c740fe8b3b092e12c425e84b909620b4c8f093270b1622645aa458b896209fc8768b3e896311fc2398b5504fe2cfa24bcb1d03fa4e6c52d84970c824b1c19084bf097a173423e801b0b62162c3944497963a07f452d904916a64e6c5a195c3003616c424b8105024a2d148d7807b00ee)) (q (ReplayFast.packedGroup 6 0x5f433894991ef61b2436790d3006d103e3e09433081e025c2ef92670a9253ac7bd80370aeb0bfc836440f8aea103c11d833f1082174ca4b45758f8250cc16091310f7e1a740bc8dff006e3b2c420866d0aea1fe49898070881f1f04a19840f0ba6176401b86690ce61e4c84a46698d9e1b2c33485758086137e982906c881f1f04a1991310cea19c4a4c92750f261b2400d84df006e56e42078dfe89bf00941368f32881f44c40d387c1286652643df87b5020218fc2db88c50e550b0616091bf10010b064b182c10d9e1b2c898817f0f8250cc00d84df0a921efc97d840e89bf47e49f5867485831ed405b89630d4a1e94160857518022fa46048c97146a3bcc26f4575a37e0b0405b87b5233a258c35291310f7e1e949028cff0aea29244358c05146236643b9878d108a2ffc5aa8ed127fd15d605b86a50f4a15d4a9d93ff10a636167a488868aeb05fc0c7953908523ebc05b87a51b3e07742ba8f670de2006c2ec8d85081d15d60ee84290d4a02dc924911f0036356c2ba52498cbe1a9405b834b082e15d43d1830529d9367e21486a5016e1e942118421056a0d2ca76857499ff1ed4898919d12c61a943de80b711920b048df920502fe063c3d2845f1b3e10a421184210f2e20fc1a1834b0cea49242ba82b529d915d64228a1d143628946808d59149e3bcc64b8c0516de2fb45c38bd319fe1e2c3b98c7f0ae949261d58db29b3f1ed48ce89630d4a02dc16087a510d628c45158a351b3233bc7798d9f16d22dbc5b188532492220a6cfc7b50f7e44c48ce8963016e0b040c787a51b3e4b2c602877317fd4b2e05283b12b1e4b2a6cfc45f0d4a367c7e58a2b146a33bc77992cc9b3f02dc42290f707564ffc6cf8b54a59b390c429888305e24b345668be70df608a454a8ceaa59b1e2c5d29249901a1be2902cbbd01a21e345a151f991d64d8c65251bfa26205fc3e091be858346743de87b512c644c40bf87c10f7e300c5f58c0705822f048dfc5d325ca3fc633a854918c70d2c42042c195aa02dc6058b6d151e1a940c78c632a762e141d88845143a286c5128d9519de30f4779924906521bec37c81b90b424204160921119d5318e352817f18c654e45c24c6395aa02dc605818f06520ec42f68845143628946778c3d1de6492437d86f9037216846754963a26205fc3df896325f63eba4b1d13102fe33c41a587c10f7a318c7f880970b9a06bc2f08962a33b44c40bf87c10f7e48548df8faf0f2e467433b8cf10bc2025a8ced13102fe1efc90a8faf067a447c801919d003546fe8fc9576a33b0cf49f888409fe3318c9f885470cee06940c3807d0a6e025a75ac5bd1b1122de2ff88b725c936ee2de8dbb10890d2e1a4834a9bb346745a74db38ada12e425b81ab05aa01f266ec60b0dea1a9c6ec93be90cf29344334575a1063a1c37d86f9098607a42ba892f132e143217bc2f7267925fe50d93ef19de0bc221dc1c518022eac21d8908926f2eac0e28c0112131e445a7443b838a1bd43058647221610ec24bcb8108c709a49c58a8126f24d6c6e2443b8862301488581c50876374c51f8d99272510ee24b8c0306fa182c37a8431277e301488585e5038a30045cb93c908862da41d883292726287450d8a251b2a33bc61e8a4f1de6118c21d885917b61a0c97580f703ee481221dc1c518022da409c8b0d159a0bc4484947706c20b047ab843b12fe260c47e893719b9242617891bf1d6a039c484890d11fa24cc66e44978c161bd421893bf180a442c5d581c518022c345668a8710a64e4c50e8a1b144a36646ca8cef1de63e0c7c082f11606438c6d98b9727922da41d88329086a3fc44e24431a2162eac0e286f50c1604e45868a87016e2f6c2e286a72602300c77b84972726287450d8a251b3210c46ac89cd149e3bcc7d988650caa4b3437d82c521b224948bc5393980221147a783b116d24abe00285ac892f02dc5ed813917023b4423f8b971f1e125c5b444318d4e171450e8a1b144a36646ac8a4f1de63e0c43286e121c61bec21890cea2172eac0e28c010ef22fe2877c8b9203141e646290ee9b931aec6e48df69edf03dc34286029def300c42a92af1bb302dc5ed4d2181f25002225d4370896317c7bf8872838b3c8c8a796872cee4efc5f38dd91a0227844dc8f591a4230145e68139159a2ef49e993f7149e0a1c67788531f0622241788d890df607146754dd987ce41e48a78bcd177a3a1c6ec8bf109ca2eaa6eccd21117223145de914f2d0e4efc5f392af18062f3482289c713c23dba05ac6b1137234047ac8cef1b1227847c18f8105e202d26e0d59d221619aa6c6cd8d06b9327628a8ef693d7009428a913687ab0f5409289eb107e37649e349eb87aa18f48958c1f13d6189e56b862693d718f460f8517225607746e08c9d068a0d1c4f5515fa6ba11f43b389e5073e457a9bbc4510969189e9bb86271f154d260ee89b4a5270f9494988c306464cd40509546a5f31dd43c08beea4df18d494c52619c3e12947c7509daaae4ef282dd5270ed109263a1824900f63382168c3d305a13a4e5bd94cd16ed378e2ec863d02463a4a287c3d32062014c168c50f1c3e0b441244db9867e416a683c85922351c266028c0b17623d6c5fb45dd836e4f1c41f83d50bba33b402a46d38da6225a2eec63d0ba217741ea93d48c3b453c0dbc5d10bb2) (q (ReplayFast.packedGroup 6 0x1e943de82c1003a02dc3da802705d20c1c3e0859f043a44c40c7917d008605e494c86492bf2176479e86df064e524433b86711952025c9c387930356087c065876303be093422f813d17822db45c28b3726520ebc69b413d90c228c44af8497027a2f0c59c921116dd04f64308a351de628ac66c8a331d7228c475b8389072200f409e8b1f16462ccc1708b24827b0ebc09e8b69213e2d6a24bcb7116ae2c845ba842f21ad0c1e5c88b6317d62cb45db80e11d820eac1dc83af109e2d245bd934d0c910ba605b801d05820ba4ab582e9038e02dc3da82c127be0ba401387bd0f6a007416087c1092e167c4da804305fe0be483683070a92431a2cfc5470ff253f40384497838a02dc6f194352816501410e86b1009e50bc5c483e9a08a3e1a174c1c7004e02dc3de87b5003a0b0410e87c10f4a1ce417483e9151e302c56a8beb180e2e6c5e09007065657e49e28bd122fa1184021849728ae3e4c443457ba26205e4a9986710f264f8c3b044618a8e15ea1f4c7bd04f204e405b87b5003a0b0410e86512262063c3d28861146228d47ac895f1de60fa456c8c0518122e745f68bc3200e2f4c9dc8bb118d2136c2d38d2b0e9e599c38086b30d5e087c497893319d632d44928973078205cc230938887d31e943de82c1016e087400e88610f8244c42cf8be9176e401c1f495f9178e52c442081f711e61a94a488ca92202025c14680e901960572479ca2b19de28c467d8fad2ae6420a2cfc7a50f7a0b0405b821d003a1ed44308a351de628ac67781392262063c2cf8bbf17162ef455a900717664fa45cf8cb123521ac492391148b3f1e943de82c1016e08743da8861146a3bcc5158cd914663ae409c9131031e167c6008ad117322eb4170c5a71a561c0435b86b519d61f74233881105c2550a2cfc7a50f7a0b0405b821d0f6a218451a8ef314623d6409c8739200e0714a588d5510820c9c2cf8ba124d61d947208f2a8b3f28d47798a2b19de0b04898818f0b4e34ac3b287010d6e1ad455c8b8d235233aa174c0b716d22dbc5b68b6b16c6401c64b90051c7e2d6a0e3c7b522a202dc00e87bd0f6a210c46480270582087489881c718162fac5cd8bc128160cac12f8c1d1b8a45f42cb801b092e2cdc9c581ed07960ba42f64497983a140413483d1269a2f44a46845f26f1097e5cd8c0b043a515c5c283b1108a286c6778c3d110a096484541c7816e00743de87b51086232401382c1043a44c43d28861146236640e38b9d014a43dc1d595c507622cfc0fb825f16e1071e3d287bd058202dc10e801d10c228c46cc8027009e071c24b8e430aab1e2c5924497804e210c05b87bd003a013c0e387a505821ed446491310a3e1e2c1d581f72a96097e9c58269269a4e749469379214a44020e3c7bd0f4a0b0405b821d0f6a21845188d991c8647d424b8b32804f1ed49d480b70f7a1ed400e82c1043a1f043d281c7180630146008b9716d210ac585805f0ba621ac515926f19de4efca5390310996009a0e3c0b70f7a1ed400e82c10f8244c412f8555006e071c6038c0917322fec9ef8b6b0bb21f642178acf0eb238941f186a508be2e0c56b912f29224e0c10c80968aab174c7b786430b3d097e12f80b70f7a1ed400e82c10f821e9401b81c7177e301c6048b9917f64f7c5b58b350bb21f64070842f159e1d6471288910d4a117c5c183ab2922528212fc0b70f7a1ed400e82c1043a1f0489887a525ca21ac12f85551192301c6048b9917f64f7c5b587d9161628ac6778883186a22143528b8308be38a41e5819f293515562aa86351e1624fa2aac0b711e62e545fe8bff16ce15549e1827f1492117c23283e516fe4a34265809691e702dcb4980b7043a385c67f88f284bf1f04160886b25ca02dc3de87b5003a44c43df80a115b6146c6cf905504be2ff470bc775175d097e2e987c1058221ac89892e51c5205f404b903102d202dc3d2825f172a2ffc5b38b7f08ca4e2212fc7c1058221ac89892e5016e1ef400e821d0f4a23cc67f825f16dd367e2e98635274a47fc818946499ff1f6467f8a3d1ab22c2c7534cff8ba6220c61a86a51c5224fc0be8e9318cb40c404b4adb843a1e944648c0718122e645fd93df16d61f645858a2b062e33bc61a88851706117c1e59412857f21ac2e98adb0dda025a00ec40f003a1ed415f8c0120662fe24c7c3ab131e2d3ca748b81076e0634599498f876a0efc5c092ed16650afe207801d057e167e4c78bfa857f007415f457582fa025a26fd2132b3e0dd210ec59f209a2e6a00ec57509be151c3c9821d1c2e007236ecee7163d087626f87930a8e08742ba80250f8249d42ec910925f9137e2ba87c10582137c36e85750ff2585400e44df856641b210ec5750f8250cc89885d329320874a99826d89be007210ec7c12866174ca4c8575004a49d43cb8793003a09b410e86010c664bf210ec7491d9608722bac7c128660b0489885750ba65264435809702fa03c433a913524ea434a435c5d30a9213cc7fd45758f8250cc435809724ce53ac2a4857492c7258c603486b8f8250cc2f09499226205f420786750f261ed4160817d2866178433886cf0d921a94435496396d630245cc8b8308ca10bc524486b803602dc2f084cb1082249c8f983410a024f7ca179405212e19a62de8c651089103e3e094332262103c01080230bc2) (ReplayFast.packedGroup 6 0x167e07080df0b3d13062608b6e8c1f1e943da87bd003a03bc0ad82f7092a22ac1f0449796de2e1c5d88b391926141c73843e187ca347c95984970af61a741f08bc0892f42349598f9d0272183c4308a2b19de125c5de8bc31e0e2eea307d5fb18ce473a24bd08d1462125c7ac91731fad125617b815b01de00743de87b5200e352c24a860e8a9f153c59c460f96da2f7c5e08beb166e42cc4dc8cef20c2490c8e7449582b61e943da87bd003a03bc17b8d4b20c2401c9598861146228d47ac8ef3234612545b78be121662ce224ac54f0bc2281407090df256a2d8a17bc15b24de056c95391310f7e1ed424a801d0f7a1ed43d2860f2a324acc17b869d8d3a30145fc8bdb17562f345638fa71f651a76846869d0bc23ecc5158a3519de3bcc37c85a717523c1c5d8469da11a2f545f28ba5178e53245f6460f82b600743da83e51a3e183c5f38bd517ca2e945e3857917d9183e3da87bd003a056c1f28d1f05ee423495987a50bc23ecc5188a2b146a33ec6778ef30df2183c5e98a152b69183e3da8883101a2fe45d58ac7179917865ed859fa5762f620d4cb6104fe2e3a0cfc1a9033e3eba2bdc1c51665153e5928b2d0a7a429a260d0df2a49125e5158a3519de3bcc37d8e60892b2314347863f03f646da035c74f195201ac719442ba10e18a21f0cbfd17be2fac5e895ab175d0d0645689bd112e226c3fe848300850ba645683fa857f316c099415b8f6a3da20accfb1291e185471c810f164903be07788ab092a0cf419d80ef0f8244c43da82bf07be3dd41209569109e39f4866815b02a205641bd92a70e9e068ca088e730ffe1ff44478e66857f125419f8341012e20fc07787c122621ed415f80fb09e6181c2e681ab07b622b486d42bf81de0afc1f08d1e857f03bc12fd0610c925102078c0f1180903be174833d24121efc95c92150f7a00743e091310f6a1e948a383db20463fe4ad7806d06ea0afc077869d118a025c21284210f2e1e5422f919b00da0cf490492b319ea135c9e386e9211a166c2ce825f17fe2e1c5058b5516722f4c12983b30c1d097e84692b304be4f845fe8bc117d62f4459b8a3f2c9645cc99642e98f7a007495991310f7e1ed43d282e901f6462c8a383db263650a441f833b06f6440c3a4860719b61a3c31a908d085635e4a5342e9892a0cfc1a0809709820cec19387bd003a4acc3da873907b60ba45478c0318162b545cd8bfd17822f7c5c287d90b7e212c4628c3517d628fc51e8a4324863d6449c89cd1de619543298d2b0df217a42f387350172153c85b42e98f7e125419d87bd003a1ed43d283db2566212c46288611462125c17490cd1ed114f659686ab1655125e7ac8c050c4a2ffc5e185e901aa50a4a1344958f6a48247b4442b98162e6c5fe8b53166e515c5c283312c964da217bcc0318162f445fe8bdf0af22eba174d08d1f3a4acc12f94a714a2250a15fc4bf05ee12e212fcd7927c103c624a8bda803b1f0405b82c1003a009c078825f057e10aa12fc0f1004e007416080b70f8244c43da825f057e55142cf80ff07b634fc42792131576025c63d85490d5e14f4324805520861bc40e881af02b905f6324884881e3009c3df80f118f617842ef809704764f3a078c17d0bb203c405b80270f7a1ed400e82c1043a1f04aa286ed012e1abc35282e917f630046048be922362eb2174d033241e3da20bec0f102fa009c05b87bd0f6a0b0410e87a5188a0ba490983ab18510ba60139545003a0b0405b87c10f6a025c2a486af20ae415483140f182fa02dc013801d05821f043d2825f01e230245cc8b83276e3d2458140f1816e1ed407882bb99723012078c0270f6a0b043d280f1014a2dc4a9f83b705762c8a078c0270f7a1ed43e091310f7e0ba41d58497131e009c00e82c10f821e2c909857b145633bc58186a50d5e025c2f080f12b291abe2ef94908af702dc3de82c1043a132e3d28860892f2e041a6c78b16e50ba63d280b70f7a0b0410e8c2882fb02dc01387bd0f6a007416087c11816301c5cd8b85281a2ff40be945b278a097e2ec80f082fb0edc1da8b3705762d4a078c0f10a92524428a94ed027b53c483640f19e7a1bb43ef4027816e1ef416087c1004e04f42e9886b038e03c41748c0704be2db2078c027027a174c3e082c110d6071c972801d016e44c4420859f1d960d340be80f12a6a180c9d2857b0de10ba609e85d30f820b0443581c7003a1e941748b7b17222d8c5f483b10a3d0ba63de813d0ba61f04160886b038e02dc3da801d22621e941748f6f0c6e125c35784cb250a552c3c5843a8d5f30249db89628997211428f8a1b16de2d7ca398b56892f2e5c5cc84618f162e22174c7c1027a4b942e9802705d23b2c42042e98f820b0409e886b25ca174c013801d2262118404b817d01e254d4301864d27c6480449341c78996319209ec027016e1ef4160821d0f4a071c174813d180e2e645b58bbf166a10bc19580e1080e254c5e783b9075e2d445c18307a71649a209ec0b70f7a1ed4160813d28161e943da87bd016e0b0400e82e9027a0c1c10e86af17162d64591886101c228c47ac8c2d0bde16ec24b46af816e007409e804e892f40c489d4307a816125c183804f16e1125e5ce8bc316722d545b783b901c23b02183c04f285e1b745ac8c9701c228c4170cf5912be17bc8ad9210827b))))) (q (q (q (ReplayFast.packedGroup 6 0x18a24b0ca9503d51b7631d8c1e84f70ec419488d682830c8c9118829118e45d2035c1fd118e35b2024c04916e21b74035863913f901ae618804916e21b741ea814100d64494101d2730a1d01ae0a08b9300d62cfa0cdc3d3269905066188b9100922dc40a08b9b040633b45cb827b173a2e246588b8b0d56066a36ec27b173a2e246768b9719622e2c6188b8d0dba2e443588d2b13c6277c7ac8cfb19de3a1c84184e50a022e4c3b096130fae33045cd46dd918a01246738b7084f70124a8c8b7084072e3c36e81bd803a071c6b5874c828332c4b09406b99da1e0c5cb4049809201ac69f404999622e2c7338b2300922e34a15837d279630c43aa8aed155a2d647a380e1075e38f44dc89c3187a293c49188e9250e0bb40de81430282484410188ff04f62702035ce67009250ac5c68ced19622e2c45c88ad118a2e6c55d8b9d17220a1c4e38d59208a25ca024c04917262e246768781172d01260248b9b1e3e39c2024cc311a962e446588e7107ca347c5ce80490ec21f5c035812f0b5a2e3c3d292b480d730c40248767049a1d843eb8e7107ca347c5ce8e6719da352c42f8abb17222e5c5c485a716460df46588b8b16b23d1c07083af1432139c22f842912c21d3c3a6856b00d5258610f92e3242212d44b081e11e1901266188e711cce33b442f8abb16460df45cb8cb117161454654821f04822d647a383af242201244af8b8f1462299c4304e7199da42c2733ce672b7e2e6a733ce67172633b45cb83e710be2aec6588b8b00062e248a48b8c9ccf217c55d8ced172e32c45c5967707ce2e445c48d1f0006169c5ce8b8d1cc341144f0876499db37246764e29918636826e4c3e7199533b65918b891b9228c46588b8b186233345ac80e11186129c55d8b9b10c21e9471489c311d233b45c987e524461e2459f4ced999a2d646588b8b044233b43a64e2999622e2c2f78f3909b61d2c5c94dc999622e2c6668b5901c23d644af85ef1e72136c5c982210e9e33b66228b70996331647148dc918622e6c6588b971a662e4473083e51ac6350c5ce8b89171a33b42d387651b8a277c3eb8cef198139868588cb1986239847148b231b922d644618221204e21244258d4516e219ac31f83ab171a50ac1268b91250e25b44aa8075171e02dc6584e61972639845cb90272c8139865cd8e291b9230c473083e5109e358c31f8635173a2e24029909d04d233b2730d2c1172538ce45692829c534a9c7f088c3216137266de8dc89bc71f5c27f4dc987b6212c6188b89199a2e5c6bc8b910b4e2c8c6e48b711bc62cfc67e8635171a358c5ce87650d62278c4ef88b919f633bc5cd907d1f6e33026f1cccd17121e3c5cb4dc99b92190c6a84dc99862367e6a88635197b32f40808c7a997b0f2419d826f074232f4098c1d90261360e9ad879e9af318fc8d84cb19862190c6508cb119c534de321927099ff071c93385491cbe11c43754ced971a2e443588ced07270e4c6604ced90fe30c43eb87610ec632c6280824d202532be3eb91ac98cf35bc79e45eb9ade2102058c5eb0162050a632c04d2aea298262dc6c31b05066e69589e313c23d646ac89cd0335311610f921098632e5461883e51096230cb474c31967e1df45c44c19a04e27b256dd6710e992b5e0fe83cd09792aee5cd821d016e2b4a54fc68327a1299e3d2880725522e6cae38ef08afb35bc1bc43878a7e4af20cdca670b7e17a442a88650336179c430855915da0b147248e2b124a194c26285bf10aa1954329857d02e2023429a41cd864622c423f8dc714720e1c0e6934a947311fc1e584b6942b32ac22883dc8bef17dc11d8100931f0354069497d908a28746ac8dbb0ab2325a4b9d04d1de2218244dc6b7152a1bea0f2c6b703c902ee68080bb1409072636c889a8387070c0e4940692c72c2c4a9c97d2a8524fe022817501a524ce3208603248a03b247dc63b2255148629085e691e70404420430d90a60c322e7c0b70b9d05663058158913f1ac451c4353816e0d4a435c0b72b99219e0798840901b04047bd47e19086035a215c5db08551f7e3fb886686b30cc41ac475f907e43f2387c85b0fc103fe66680fe8de332bc10e46dd8bb22a7a359c5d929611abe1a28cec8d3b4d0c819460f8ba63dba2ebc5db1e0117062ef8c308b3f174c2e044c19d220d2a051c3430145125e4218c18868f1fdc3cd41018baa0d1a079c3450201025e079809682f705ec04b417582ea025a0c0c181012d04ae095809681d303a404b40ed81da025a075c0eb012d061e0c38096818b031404b40cb8196025a063c0c7012d0d1e2eb80968187030c04b4101868e025a066c0cd012d008e01181008207008c081418b8046062a099c02302650086010818a82630084098449587aa49cc47d83cf269a143a1f0d13128790e661eb937684e3028404e86eb04e103c63de8bfd01de03c20adc8b31d065702078c7bd0f6a503a077c01d22621efc3de87b50f4a03bc0ad82f7092a0f8430780f117fa2f7c5e08bd11816592c35d8a0f147e33ec44f40f1acee03c4462921e81e34acc1cc88c501e10e665e18bbb07322eca078c49701e213045e28b2901be03845af44c188be3e741f281fb097210a497d875f1462257c67d870f02b2119435d8b7881e3125c078859f0981125e7ce8bff092e2f4a2cfc59f16522c945988dc91655) (ReplayFast.packedGroup 6 0x2c40878221170d3ba65ff8b550efa2ec22b9c573176138fe0fa952e9c571ce45d882b51a9e1fec3b78bfe9c0b07540104d4998aa3eba68bc79d0f42164c2a54c89883e121c242801a95ff20049594a71918a357a4d2d23f0bcd24de1a5890e90cf11cc83a480b81da057a341cc970d5638fa2fdc5db0ba6202c33c868325ca219c60180b7180a174c82585492af20cec3eb85fb159e1a949df8eef1959202e2e99031038a202c82592670a923d1458784710ebe4e946ff86ea9017174c43345db8ba63b32295c6390bb6414c31686d52c5913b62178ee4801f003c57f435f8f1e2d1a007c85f25660d7c31a86390c7a003c2768b390a7a2ccc5938d2b13c627847ac8d59140a219406a84290afa17747668ee889db18d431e863906be003c6a4885f256613b46028bbd0d56202c7ac8a051ff203542be8429149628d4779852b0df1202e4f18a31147e219443082c5191113b631a863d0c720d7c0078d4910be4acc27685738f1e2d52276c5a70d562b9c4f189e11eb235644e6886510c2380c16287ab09da1e3c53844ed885200c432a8653032a13142b98af509d915ce8598a0501aa15f43c78b3a801f217c9598bab17622d0468b8b9f164a003c2b989e313c23d646ac90b3140a21945ad80d5126d15ce2b98f59216628145ad80d50afa10a45258a2b131a1e0c4d2457393aa28c470189a4801f217c9598d4915622eac6428a6b15e22ec468b8b9f164a179c4dc8d011eb233bc4c689e114623e0c65186530df207944328861230615cc40582c51c92222c4928e2b21fe14d400781709a9335245de8d838f1e2d0a6a4c85f256616fc2f389b91a023d6467789e11462153c4328861058a322467fcd9316a932260f286ab1a562b34543950295ff2d1c5ed878f17452696355865315ce34ac0c484c50ae626921cdc5a715cd0d7e31c86350c162f9c1af87a71c0a0e6c5ea8a758bb2270640081bc873718e45a4863d165a18d45db839b0bba2d8c63b8ecd07722bfc024439b8c6a18e45db85bf17ce0d7c30587a71c0a1eac3d687a5158229ec5808bed1c9a18f419d83c900da4f1c7668049138232245f28a75073604ac121874b14a213c4488888500fa063c87f4c899d9a0f2419d91550e96090ca08915f1ad23264579812d1b0527061e48be717da1f5c3ec8be5228a1d8409585171ccd0d7e31c8e4d0c6a2184518895f169218f45968bed176e27045ea811b100201244cd959716c631dc21783b906bd2706726886114623d645db85bf01be179c61980d518ee136c2be874b08a244c24cdcdb91e7924de214857c92131f943ce42038336080a313d12519fd1166acf80d288771ce442190770eda53fa218c431223e19c433a8591003510c60c28c88867310d48b78e64864b071460083cd064a2f343818125228216547388e67225e189c1a28bf91a922b8c19c91390eda2fc219cc7032282165473883cd225e03cc1a28627024a4c8c55b938124190c960e283cd064a2f6c05b8c05126e0ce45f3843b221609a49c583a71c2a04140798f4f0862183c279894b0e950ce649b832517b602dc60285d3038a0f3419c8679086204140e28c0120663d3c5fc94ef01e64c72218cef7175630043bc8bf9183a140430c8cfb147e1a344414325975607146008909038a30042e2903317f219444cd8325146228fc2188be70c821162218c1c5180217148198bf9064a28fc2188c05141e1a363eb8dc488b30cec76884590d1a51bc601445983fa03cc41f8ed104d20f3422c860309de133c07b807d0ed20c743eb89c1235a30124cdc5c5064a28fc8198bf904d2396c93f845f1bee301222cc83f0c010c9667d86110a0230749dd42d388fe0f340fe8ad709720b4c19291e12bc904661bb8243023218141ba84f31add0dde1bb845906f5243e78988008d2f174cab392ab0a821ee4340867529b6061a2cfc59f108117de0878501247a45c22bec33b133511664878d6e86e30dc47bf84590d2d0dc62fb8371129603ec22d86070e9213cc2be4371a0aa404c3a8837110f541562fb8607202713d485c46978d2e3dfc4a5824320260de4821cd6f202f13cc3a850139efe090c34b894b0bfe1d427fdc04f100201227fccbdb0af642cc5b44fd7918a351227cd2c92c5a13e43024fb1835a108a7d6c3052889342e44c889709161b6249dc1f500351f0e39684e51a1624ea00ac0150f85392e7258b1f07662d5a7d3c4cf22713e1e886866a9ef72cac0708bb492a72d944a98b689eeb015475f4f6f90fe013a799d4ad0092593c13f89538f062cea35ec9531e3104362e286bd021a18520b1c0eb2a9e058a728c6d51ca13cae1e3911c9e1b4b1c8104f0b8b623bc2372d6990dca405a780c6d9112d20760fa88c7103a16cca974ef1916254b2773c6df0db6006a765c3591d8b3b146e94ea786424b1a72cc8c72a4e39647534ec1918e1b4436a8ea7aa4e006c18d8826984330843164e9184664b6a741c3d11d052796610862d0c52048c4f24c2198424f1a08fc5150a2e047a741c125183a4c7428a80f29ce71b149204e7188f611f400d4e678676557a718c8c7263612e425b81fb19db0c8403e4cb18db22272618c8b10fda48c260fc7ed0e9a22c43b182f52a01299e5188a2b1b3233bc422888717ba1aac5f449fd93fa074c01049fd8192074c0c549c1916638c24b9c6330a2e)) (q (ReplayFast.packedGroup 6 0xbe494082729e0322bc703c7e70e2937ce2c891590ea133fe3c58ba299f32f64629c77317b52d5616193570501288e74f8341119b397c9a448b7913246ac3fe93f28e830d3c7258b3d075e2c7238dc3af295e2c0a38ac9bd1e0119f640d878515e11976586850b8f162bc2140c74105010dee05b8abc86bb0c6c46381fd073a12f42e69366847301ec03b86a082bf02dc0af820f980a04bc91b415f816e43f2097c0b7025e19f4605815f009a461c00e85ad0e9617e487f415f841e19f405b8c09025e0dec664801d02be02dc6058845143a356411c8eef296a0904214949c8473356468080b71786302c1a1823910ca10a4285423990662692107c67d016e3024605812f06f60d746648845143a34041078833209a0d0c2f8951326ca121c0c289db11d61a9432e865f24b23b9c9f98bc317a64ee4691866909b6035428084d901a5083e05b837b0cfa302c604835d108a28746ac8cc9025e2194214820f178608e41a1850b8be2544c9b28487219908e6a1a833b07860dd406a8fa4841f02dc33e8c0b06ba0dec604801d108a28746ac8865085204bc9728239286a0cec1074239816e08e4664435d816e2d54604850b016e19f4605835d1199142e33d9433025e090c9e74223830e1092097c0b7025e19f4605420f848622dc3a9412f841e04bc1118715006e142c9724715816e3322285c23f213d088e05b8cfe841f02dc0978bff044630241078b6f003a16b412bc77b16a9083e05b812f0446083c6044223816e01340af8036841f0d3c05b835d041e2f0c0af82392869083e05b834f06ba2fb45c3832910be04bc5ff837b0e722a4c56c865101ca17948fa8845227a2e7450e8a231436289468090a7149e3bcc00e85f12a26006c0da847713b61a9432f8ee70df21bec85687a117a6458c9dc91df02720a7c2858e390cd2130c85b90cf04ae3904111820e86bb0dec05b94330cf6231c19087cb104e20bc6d4871b108a28746ac8eef103a566c00d415fa5ca1a1467c412f816e057c1ae8715009a43f4957812f0e111c5605b8c0906f6332498492e5108a2874680801d0e9616b426d93b91c0e382a1aed4330486427a0afcc530e2a02dc62990fd16de37cc0af8b3906f60d745e180e11f4943f6813804c9f4b302c60488451a4628744198d011ab248e42f7435d98a602dc5c392e50d0a32ac11f835c98a702dc0af8c5325ca332402683e500a60c7a629c0b716de2e1c194815f16720dec5e180e10cfa312e05b8c0b199220047a2486b94e2013238ad433118e0c843e592fe8d4700cc00d415f816e2e1c351804d18122d5446686a306ba50cc33c867f118e07f462583210f9632acadd882f1cb2076438a80551c16040c0af435d816e37cc1bd943504723bf484f80b7009a30244228a1d1b2a50d45b78329043e09141ae8349085243f211cd2e50d0a312c3e5843f195613cc11c82cb030e0d2c21246a3816e1a8c9728685254e21aa351c0b70d46332435180b72ac11a8e05b9677200e409c384437b803a02dc1bd8b6f1f4a1d3411f8c5325ca302c87f8c090d461d2a87fc0b717861d3410f8b6f0e96200426d8049024e10bc7778a311eb2257c9dc90d7200e2ce27d2c04d16aa0eec604437b875602dc881837b048201346048fa521fe1734039437b86f617343a6510781fe16b2881c1af213e090c03e856d00e543fe05b931b1f4b0eac1ba837b067609046f8cb87076a2d52351c843075602dc1a783bd07764ffc59c8b550d462f0c972868510d708fc6558cc88d47210c05b86a3286608fc18e8295176209a43bc8bfe8d4717942b484db016e302c66486a3064606c40d584b51ce211cc5ce91a70bb2049436d8fa51c1519f662987d3047202dc33e874d1be23ab416b886b286943f6a8985f1003611dc866d00313b516862d086a90df1167e19d83c30b3d42c619d93cca14f34046ac8fef10665a42852c78b1809427e00e874ca13b30fc0d881ad2a6615240695087a97e52cc1d14eef9dde2e7283ac0251a2d418e16b81ad00f9415e11a823f00fa15d4a9a50118fd61e7415693ac98df56cc63790110d561dac5ec5055a566200410e501197b61aac5f34dfb9e8e52ea640c01d260602c21b7c36f2b3e44c43a64a17a0222eca2d2ca431de628fc67d8f591d0e35c42d284c318d2441c7c9457399022eda058cc3f108101360268b550ae6285c0588b6f1bf60f6c42786492316393a829c8012c25364e714870881632ec45aa8d931a362d541a78bb10f6a1bdc51d879d0fca02c250bca170cb233fa6e4c4f318c5285e2b9804d1b921c268b18bc317a62ec45f68c050b4e285c6058aff0e1241144f08d2b211a40ce400801d2b8d2bfe57f904c942f285c9548bf722462f82809c04f00913c4e07c81188ae7453c5d88b550ae6129c6c945738ae6404c7898b870652346c5e18b3901c22d541d98c0b1e8a200467f8a7905493d16024821d1e89404e5b78ccd19ff33fc5d84f138ae6302c5e18b55079e08848098b6f1e26003c427501398162ce41a783b901c206dc7668049043a049c7a2c42f09cd3c4e4cd80369ddf3c645b7457397622d546c986351e6113e62e88635261a18b40ed84f8809b15cc60293d70ae6301465d8bb116aa0134058c77d17fd01365aa8bb10c8a2ce4026863922c62f4c5e18573180a33345b78d1b01c20ee43358a4509b6) (ReplayFast.packedGroup 6 0xf2c9a68b1b0ef22bc22adc05900b601fc040808300ae19f2237c5951ce10f7635386b101c904761208282822b197408e8115162a2bc445e80ab15c20c8c3c28b050f8e470c70e8ce0822b0f7457283b115d20ef456e811d16020eac2ad8b1910a604543588af914fa2bb42178708822b047458083dd15ca0ec4574855b163202a405686ff10a60ec457483bd15ba0eac0558ae10106020403f805b00ae01644f189e113be33ec8bd8cef15da221c4418ed114fa11bc58d8af9131224643ab81148e1302a405690f910c9156e0558ae1064602a4056887f1162368c51c80e50d4a10a442a911910c90f760558ae106460eac1ee8add076e2ba42ad8b0900a6387a2adc0ab15c20eac1ee8add076e2ba4041808100fe016c02b805929d21db440d43dd81562b84578870926361e142ad8b0504820f72384caf100f2156e0558ae10f0a2c1446885ac823b0eac0558ae10ab62ba41d883b715ca2b740fe865d0646231c035880d08be10a498d8453087a16cc58a811d16321c2439386a503ba29244f484928e1315b47948758823b16cc463811d09061b6400d87270ada3bc22adc55b0a1518963f78fd28a1702ac570850b161a0c8c57880530ef23884584455b8cba0eac0558ae10646231c87f443b86864bba141c33b08a64f32125ca251de6564a10ac3c30506368c36c81fd273502ae03f808100b2020c02b805b01562c6c3be8af0828b564c58040aba25a02ac58840bf821e0512055c0ab199a43c458640ab8106020403f805b00ae01641258b0d01561e0c40d40ab842a02fc055874d0ab60b34898876308822bca05fc43b0157092c5868215017e2c5405580ad0c4a1d343eb87a5003a2bf4408933f1411189610a874d003a0c243d1443b8ab610ec3b1455b842a407a21dc2ff042a09e410b827308760ac49b6855b0ff21e5472e8753030205dc8e2455b8ec2156c898817b02ee144c00d455b8ea61e6c267855d030e49da21dc2171fa20ae216cd01513f9092e10a8083010201fc02d805700b21bdc40d878915e1085613c8083010201fc02d805700b228ec10a881b04960b643c1890916190c3e3da8908842b09e451d8ae5061e085454b8b0c842b2b9413c8a3b061e02fc58a80ab015a1e3458891390e96291410a87a50ec601c43eb87f70ff60a940218811141235648bd8fcb15da10a415e430f8e9202fc58a890904f210ec05b8127188e1e8418785d328210c3e631830e88771e743d087f922b10c3e13f8aec817f0c3c5828da7117222f405f8b1086a745b475687bd0e9659c42ae94111efe42e2187c2e30f062c32171c8bd0fca1edc3cd88250ab6344419b42ad9f4e4602097c2e3061d049e1568709054a30240938f6b2aa9049e0938709054a3024aa9874d17ed049e1528cc90e120d4cb38854108760ab41528c09024e08fc3124127854a30fc1a98b9d16de45ec50e842f024e1c2409794db181201f42ba886b1b262ce442293ff01e6553c0694d93854a390c604486b854a302495680e92b5110ee1568709054a30243e195610b5a2ffc3b68bf6855b0a946648709054a302477487e50f3a0ab451d874d20ed0ab677487090fca1e6c2a0879d184604bca6d8353054a30246b7931b087601dc1908f51055a30fc00d818328324f6435281db0d9e074477380d310d612d407583c3215910ee77487090fca1e7409794db06a60a9460493ad15e610ecacf907704261d3221dc7e5275a1e6c2a0931b29b635bc21d957f187e15d41ba867101a60f641e192d70ed110ee03e931b02f2083e0f681b2825f0a94604812f17ee10ec1074c4b8676489a435cb9d054a55843f2804f0f3a40447a8957926362b7c04b9396901b0f641ce47c3854a3322384c01d17ee17c6152955c84af095c5ff4353854a302466487090c4a04bca8985f129b60d4c9b2834b0a8211dcac64709854a302400e862588762fda152c86b0549103e07087c2809b0a943128bf7081e013415286790e9a08d411f880c8c4b0a94b2285d30cf218fc39c9161293253142388e2b00850d4e90c8352854b0a9494c804c854b43f492786250e120a9487e804d180a0f946be8bb10bca37a431a8c4b0e961d3427982892201312e3d2801d29bd189638482a521fa01341f28d7d181630145d8864300a62ce42f28de90c6a387c14e829b170e087c108824d021e04046258b6f06520ebc1c6896712da36548bd8ef306c22e7431280d502be0aa48f190d4989743f40268241249d1c26152864300a601341f28ff511860c8c694929306064cd2152c2a50c7a364a152c04d1e3e014c02683e518161c24152884b16de2bfeb19910721951c265d8804d17ee09243c08c0484930f9446183231a5239f414e8211049118965f691cd17c10a963128d93170e0ca442f8aff1786401c59c80e1075e409c6258be1054a281410f8f590e9a28c43d28a0a8c4b2f0c1a783d30e12000c2ee934d167200dc07086250bd23d645188ecd1ddd1c261108708a20723443e594a2a1ff2b5c8268e70a19b190431d94e2a09b07f41ce80178b6236a44168f730b9a005a7d2c34f077600a41d88b7b00d651fa56bc323118e2b5a390c8b3137a1c8240ac8b30fee1c52390c8b30e2a47b496746d3915e1b4c31988150e411fd68c681008da722bc36941c9915e1fd40e44c2f95a22a2c61742f9904a209c3b187610b62))) (q (q (ReplayFast.packedGroup 6 0xe6009813900720eac42795ad109500e609c8ab500262ae401c8aa507b64654a3640398b7a00ec01e80e10286246c527918e8027004c6af8aa1156200e43c48ac4802700e45628ab10f02004a01cc2e3079e00e455e8aa905c60eac1568aa50652418456c8d7b12da3bcc34b884911862b344628ac107362ac2156c3db05c500e617183db000e2b2401c8ad505c60eac5528d7b12ce45ec024890f10020d2c1a4926f05591a5e17183ab007e00ec01e86350c7a211c55a8a9d14c2038469f8aa485c700fc01e884f1a862ac431c8ac105c62af405b880115b22ab434b8aa50da62aa48b8896b134619f2369cd4305c629d455e46979a860b8c55e8801155a17640018a9d156a03841958697037a2aa234bc03f007600f41d78a6085c7001c564884f0c722b040018a9d1a862ad4558803b007a0b8c4df89c31346248c33e8aa501c2050c1d783b91552066c550467d807601046668acd0f1e169c55093910a610b8e2df90b30bce2a9426d8ccd182e2b34005c78f1541001e0038ab905c6002c6a28ab5007e00ec01e884b10922ac41d5863d0efa2a74550921f1cfa2aa455283291d5d197644c889724961c320abc1570e19186e3f38e7f1e96226224fc78b15610a6e1e886ae82ab09041eb832324260a7414a8093273e5274b26805302aa251a049c24108a232aa005c2e30026002c3b58ac48017002c55088c30eee2b32044c3db1a85004e4618acc8017001c55c849f15aa22b456c88530eaa49bc01b8abd1a96230c5608acd0d56446c5584007800e2b6417188ad05362af42e2803d00820b8c1c7861b139e25bc0058aa10efa2ac2005c84b0756487c73e80099af62a92003c2e300820a6c55e85c5007a1aec30d89cb13f233ec51f89c7139a356442c8089001600240038a4701262b342538ad50ca6195432e8fb310ca1ec43d781950025197614d8abd0b8a00f402086bb0c3633ec51f89cb13f2024c56684a715aa271c4e68d59148e0f7602b88551f6621943298655058a154c0ca8736871f1aec35382a511562b0214dc29b05c72b443bc8ab085371d5414d82e3159a1dd455842e3a7ae00da14dc755006e02dc56c8ac10d620a6c4e589cf19f627e44b78a3f01262b342538ad50cb2214c54e888908be0b8c1108aa885c702dc56c803f007a01047e79171154a1a5c0244093807e01043ec80930eb90a6e05b8ad915821ac401e80410c31092e199931e845b18ec91541c980ae293c745811119de3ad444382f107063b820a2cc3f0aea034a08acad310ba2f7a063d00516c502fe15b82b1030205dc29f807c815b02fc17180ac817f22f42538da717e502b62538bad094e1dbc5fd40ab8ec258243318aae81533c642178a3112be435a053cb7b17d62f8c23287a709fd020e14d829d04c64b82040c74f099e32a203fce03174d016e386937c80b30d0c862405180ae3f744e38d011ab2292c64b918323ba4a6a015c057005623bc028405781562b8405f8b1100ae409c586405780fe020402c808300ae016c0538b1b0eea2bc2053c11501562b8405f8b1103922c54429824b15f2029c57283df01522c040a283dd045a277c22f8cef1f1e220c57487d708ca2bb43b08cf5067a10f484284d7018e0dd2054c0bf162202ac57080a715ca33f412586450c7e56da053c0ab15c202fc58880a715d20f4c42588c5017e2c440558ae1014e2ba41258af9022a072458a88531602051411689e108be45ec5468aec814f092c57c80ab15c202fc58880a7015202b49538d3315ba051408783af123e278a056c24b15f2072458a8115017e2c4457a80ad15fa2004576917b085e119451e8c6b1ba62b74b3b8b00815b092c57c81c9162a045442980bf162202a405686bb006a2b74b3b8b011e824cb44f187d719f63ed47ee424b817e2c441258d4b1601092e08a81c9162a02ac57080bf16221bd41f284951a862ba457a824b028a18f44f189e115ba2bc44af8d59192e1e948138b0d0f022c142d6874d188a2b92125c0bf162202ac94c8ae0839302fc58881c91af908b605480ad07ba40b444441c981562b8405f83e51621045658c80bf162202ac6b18ae0817f016402d807f0102020c02b80bf0cf903962218336817f197412580ab15c21c2419188c710d62c6405f8f0b2446397424181c8817f02ac570824b118e21ac58c80e515ea1fd41918dcf0e1209341168ae9022a1f2c88192c715ba1b4c57c80bf021e246c61e9287071e562c572486b8496039457a80ab15c2231c1918dcf10d62c54384824d045a2ba408a885311761e9446881fb108a271450d8429187a55f425d8ae508be4ec245dc8c701562b841918709049a08b45748115244636a441787d71cba2074576833108ca2862435c7c71a2222ea072c115108a092c0558ae10e1209341168ae9022a029c0548a1b144a30f46ce8323118e373c072806f15da3e7c97d8ae52af642ac56e40e5849602ac57088c70646373c50e8d591a0203944c98b15140a292c06a8429285255ec57280e115b9092e5808115049621123add17b07e11d5e3458e348e93221c44588350eb51c2657887790f162c246718b0c8ab705ec03e40bf845a2ba408a80a7015202fa285c0f71da508b62ad8af90a162c041ee81150459142e28580ab15c22bc43bc8b0927162b5c32e455b80fe020402c808300ae016c2ad80ab15c2) (ReplayFast.packedGroup 6 0x1c02b88e4816b001c05a49a3800e54524cec00700ae47da4c4c05728c1261602b8d909303001c02b905e8603015c180497f800e398a4b6c007216d0cd6003833492d7015c00389ae923f015c0038e2c9237001c8cb4919800e015c6b246c180ae001c360490980ae260247fc00700ae3e422e5c0070b950666003819889c3001c02b84e091fb015c8bc48f980ae454a38cc0570e3123de00380571ed923d60038cea91df001c840430d800e0c32467c007119d234e00388d29197001c46548df800e015c61548dd800e015c47f48bb80ae001c47e4897800e015c46f486b800e015c47b408f800e015c04747f580ae23723bbc05711f101a602b80688e3b015c47a470980ae3122378c0571c911b4e0038f928d8f3e148334697947e33ecac8876f165d19f651f8a4319f63bcc6958bf92b2215ea309c7d7298117fe2838c4c8beb10f415e4561994e44a45a544e5a432157c83a4131874a04c41d044dfa58e44d2259c5c50d7632fa24fd48917310efe3d185910ac10e3e5ca876d17250bce7cb89c885cb2dd45c58e5716050b8e90d9484822b045455d40859ade0212169c1f102460582156c9fd0c5905d6aea8160810f5754315408581d60dd2020c2f32a2d00fe00382f11f0628ba01ec4030812065405e403b90a6519a009c85312fd002e36886d500350026536837f1bed001e0058ad11562001c5648009007a004c5528005077d004e1728ad5000e2b240438aa10076004c0058ad1108a00ee1568acd010e2a840038ac900162b441d883bd15520dec54e40099562002c568878b0011004e50e8a1b22f630f45568ed11af500265668ab1001200fc56240099562001c564803b00821d343a584db071e2b04004952705c602142ce91330a6224844ce8ab9149e004a042c03d0e9613cc3a68401010a2094414849f064612cc03e82451ade137a004cab1071e002401e874b09e61d34200809f2266021401e82e305a62a8411f807d03da05d2042c007159200f420082e515aa002c568931b25f612b45528aad0fda45ec0278a1d108a390c042438f800e2b24004803d0e9613cc3a6840115620b9456a800b15a239640fa838f00fa0b8c08092ad02ea4cec98d92fb153a2a943638aac85c708d41714175a55a05d40d9438f83ea027c463803d00160c8416b9309047e56ec25f8db51ce240841f54009807a1d2c2fa85ff0bf20e3c3a6821f15620b9456a800b15a2002455681bf154a16b41dfc7911541002601e800715921d2c2fa85ff0bf20e3c3a6840115620b9461892fb15b21bc41df88c7093e2b04972800915790e3e01e800b15a20eac08c8aa507760ef45508085871e2a72004c6ab00162b440038ac9108a0b4c6c3808514362a8422f8ab9187a16b49348008893f08fc17143bf800e2b2401e874d043e10041728ad5077e396496381f506424c2425f952f154a0eac0df8aac877f00f42008ab119c20c8c17142e5807a358456682ad855a2ac2042c5c500162b44084918e807b00f4562803f156100f60438aa1156a001c5648085143630f4527803d060e3532042c00b15a2021454e80871542390c4228aa507560edc1df4085893e2ad40038ac9010e2a8450d8a4f1a9a2ac401f8ac5187a0f8c9a6803c807f002c3c28ad0807b00f40428ad9007e2aa48b88aad010e2a841728f9f0011127e0058ad109ca127c56644e5810e2a840058ad1156221143c2838f15890efea748aa8871f001c564800b15a20dec55483b1154a090450a437b84d237149c593792a4d0b960438aa1010a2b640058ad1007e00f48b883b1155a3e7c55242e395420b4e005879115a102160428aa1010f002c1728ad0810b2ac40438aa5010a2ae40038ac900162b441568acd0fda47cc3b08dc518261c349a88aa9191e314456a91f515590ab6005878b15a1085640191f2810f001c564800b15a22ac43c2878b158a2b3412087ed01021d82042cab500162b443058d4d138e34040428aa9010e0ec41da8aa515422ac474384db09ca305c56240878c16002c56881091a9902163058ab500162b446a68955144a21140058ad1000e2b24042833b154a0eec1de8aa11d762a72042c47f0756001c564800b15a2396c1d183a1154209bc1df8a9d210e187caa7403991660854169400b80162ac2009c03d008218646ba86b105c5002e042803900262a74953800a8027021c56c801315720ab43588ac11a6600e2156c0131572021401e80410c32272c4d182ad154a0dec56087810cfa2b121bdcd7900710ab60208013157200e401f8fcf15520ab42168ac0855b01040098ab9010e2b6401e861919f628fc4e589a3010a001c564803b0b4e14c43c0878f09b62b14550874b00b2371400e8cae810f02143c78d63154102160098ab9000e2b2401e8041159a129c56a808515b202dc92d8abd0b8a0e3c30989c707b630c4552917b155902160098ab900722b349eb8ac1094e2b5401e80410d62214c30c889f138e33ec4f190e30cb22a7402b8d59094e2b540098ab9010e00fc0428a47008233345528fcf130a219201cc039153a0ab4562837b15821e243c08aa10e3a2b321bdcab5055a2b142728013157216f401e80411d0e26e45278613050e0e3c17142ad80722a741f38ccb2cee2b3456085a705590b8e1bd8ad8855b2ad40098ab91afa347c56a90551cc22b620a1c9e10df1)) (q (ReplayFast.packedGroup 6 0x200498b85d30562342c9e1876b277e230c1114d0b98c61524576906d2a0d33f642f86a50236333440083db182a35bc1b98841016208448754c15982a499a675cefd26a52b965728be699bb0cf40244a3981b6038c51c4cd3a2ea1e7a657cbe5191a2f2a653cb49191a2d1242bc87f211a1a948b48856991f377477e8af31e75215e42b8f370809323635886a7054a02dc14344c19002174c260884084472a942e9931729a63e143dd82b12af213043cf822322ea36c2635c3d9209d2bbe62c8d6115dd31968499091173931362888fa09893114c023887a95ff3164577cf4f153f1ef48b6874b09ea13cc6888a9f1a2e255c1658f7e916b0f44aa783a484ef09dcade87eb0f3917ce0e581d302c9143e68592b289534f742d885b31c7e006a16cc3cf1aee11cc16c936c86bf1dc45a342e18fb6237a143cba305c22d1c143878917ad0c06892850e85c30a1c5eb8ba3204e4fea143c28706be3e7c5b088b5117223142548bb517aa230c5ed8bdf115a4acc1528a77060218748038b2b1ef63b344208b79064e0ebc2738437086a0b844f18a31147e07948c182290de222ec2f0c46b234914f626a8c4c850f22d4143830106be0fa61ed900700a62bfa1afc8b51746230c1af8bda860322d445688c5211a2f1445c84a9176a2f544618bdb17be4acc1f48ba2850f012445a88b9118a12a45da8bd517be22b495982a516c23c648bd8a311456271c51e8f590a7a2f148468f9d1c7a0a1c6e982f11b1239cc63483008a7b2d8402485f30bc214f22f9c8b5115a0a9446181a88bc322d445c8bdf09523c64518895f176a401c0cd8b2b09da2de229ec8b511722f7c02488c509522d8478c8a3112be22b4152917b147a0cac2178bb511862f6c5ec80ef0fb21d3413f91ad043e401c86b853c895322d445c88c3115a23145ea92b3054a3c8c25488470c6a2f142f085f3078e484c0808e4f19ea114407d80490afa2de4a3d913708ca288e280889e8be722d446288c3115a12a431a85e1178a42345b085f315de288c0244aef916a22b415288c517aa22e45ef92b322f628f44418dd30fae37145bc4a23916a23145ea88c3115a12a431a85e10be62b244238f2300a64bdc5b086e9178a2cac1528ed11082318c5bc8327026613cc1d7874b22620c2462285010a2637f400d845f02ee07b40ef45f3916a230c45684a90c6a1784152866b035229142f993da895322d446188ad054a4a6442783db094212a40d493db1f52040245acd5f168e2e8c45a877d17b122de83089bd115611fc45b48b5944622d2466c8cd2a3235044248d5f23aa36fc6248f8725462bbc52248b59086319445a8bd898cb2e8c5ee8d5f0efa2d1a626c511299522d65ee8d5f109634fc67383ab07ce31340278049116a4acc6af82a51a7e339c42583ab07ce31345958b7916c231946a28bc5211a51ec335824d1f9e4a1c2808eb70ec228fc76d4c659abe34fc673884b07560f9c6268da1036e27ac6314c4d96c22de41948b2b168e34cc6a58ba31ef651ec6324c498cd61d9c3868e0e916b2f7476f901918b24adc45a4c45a6e60d2a617c0a1013a1baa615c8a706b6304445387df9d1e3a7c23c96210b2216543ef445b835e116c1ba4c13a82e1d325aac9cd138d2d2e68890ae963734449da4b1996561a9c5964b1591723f82588c46500912c365818f2d13552c260ee903682630d140984ad195a214d2582cba30d4e2e92580c1c10ca90c462e8831095fb01eca614adb803a2b6a57cc33b1e552bd604b860295e303e4789933902012bb63fc87a295d3028404e90d295cb33745e64ae181422104951807095bb2f5ca5e8b7c95b3043c52e80748bd704042f54ad78c6e016a56ac6eb261e006a568c9a711bd2b3628a90a295930f7c0804ac58c564c946464ac197421df45e543df84c6555a1e3c24119fa0f7c60b85fd06ed04662e880f9078e18dc08c43c5878a53a2248d42d279d123e24784908137026c1eb84f52aa12af607d940895772484a9390e900351a5666988750d2a344255cc0f703652ad60ed8e2295632d6c5858b88955b02841e58e711b85054e0a9814d0c092a9623b8aa5030a174c2a48471258a4b94554c2b129e92a960c28aa5069654d423b8e68954b0d2c2e981dd03b6543452b847093bb06142e9847713ba0d2c73492e52a6a11c40ed8a57830a1084734854111d6427403e49dd8582311ca7c94da928b51fc4a2497b987e061c33a490d8da6221a469cbe9179e52ac35380b717b9141684b8b512c4a2e0a157c23b13b9039e2f28643164a2cb452b80e682230abc03e40e781ce271c67d8d5913c628fc432950f1345039e1948aa10b8a25ec2828d750dc2039c51e8a431ab23bcc7f7950f21c63e8a073c11106522224178803f06fe23744af890d11a6081c7328361086e039a01fc9e3007d2a862e2925113a224e423689c713c228f403a803e953b4a443ce4a8d96be17145b04a7d9f922eea3e9c6951efe34443e9887494c31df45ad4a479bf601224c4c9d5146228fc32a86531606262251cc8cb0de128be5f884a717e9282645d86f093d32d148248b3b163a2d044ae8e9b2b2127265a9877d175d092e5e58bd91662043c5614007800e092a0e4c0070391015e02b8c2e937f015c5aa473780ae1cda4d7c057219d169600385a48177001c02b80ba8a4b001c02b852491cb) (q (ReplayFast.packedGroup 6 0x1d843b38349042e1f5c3fc8e5d29820af202ccbcd16ee2f2458187a71e91014602c83e719962f9c0288be30f022e92028c05907ce1794b4382a519962f9c02880bda0660a1a02cc5e510be014c02c8b63017a042c14381eb29260946400803707b6266c79e8e7d07d24bdc6b78ee7182907ae05e8be7174a393414285e502160a1c01b805916c60f6c425884f0c920fa44cd410b817a2f9c02c8b630bca014412f8bec817b01646668b6280b3014c2f28b2d174a094424a82a500b20a1c4008049085e45ec48e8967017a08845bd40bd869e179414388012b2e012407083af1dca042c4d584652116256c1268cd91a522bec5a48deb032202f40f583fd126101661288b2d01c2281402c89c3044223a45bd8a792421125612888c30bca279c372864884a30d3c45b825085bb162c45683cf18ea10ec6bb85991d0909465f3834f165a39342f282a500a222a414388010092565c8bd8967147a09445bd824904fd09461d7835908ca042c8d4852484931254324918680b3014c5d28249235d01462df88070bca01641ed89c114623d640288c331096213c32483e904a1014602885bf174a393414240598b7e2e947268059050b3d6c5f1405980b201462df8ba51c9a29ec8a78bc7004e24dc1428be514a2283c6fb82f10fae1d84280948b00a2271c46f89cd160101665b185bf174a39342f28b2d115231dc7ad85e901be2f8c4e18f590f4a23a4518874b0e9a0b74a08821f24325134908824500b22dea4e0ce4d10c21e9c5f187a5100e16b41284937974a15e45e3490f879e54644278a75001d22a64548ba491ab418432448b7816e2f542df85e520c219240138573115a0fec5bd48a98eea2f9242bc6ab1e4a2c0a38dcf1d1681196631c8b288b573b5c08d457794e234cc6e042d18302108208dc11b17ea439c81382d0893b15dc45d85aa85a3300c08d8e2e83370f9493082d0827f3b144d5411b823623545fe411b827e2f445d7811b170a12745a9819b1a664654b3b8bc116da19ac7258b37065222a20cdc49d16a6046c5c2819b050e04fc5e88beb0e363334714865916da19ac7258b37049a2b6238dcbaf10ae127624e819b050e302c09f8bd1175e409c5388c03116e189e4f189df19f633bc7ee8fb7141d046e24e819b25660a1c09f8bd118160f3c110811b2716371413485c18fae55c41d3419b8336174c2e08ecd03790c7e1e78d33063e4b9431345c1833634cc24e88d517fa3c8c59b8053027e4f142e98bd118162e140878937078e0f9497b8b6d0e362e6c4878aa50696478c2e04937970a270446a8bfd033634cc7918b3717d6174c09f8bd1093a302c5a983b3126e0f6c67a92130092515c89b8331292924de24e813f0cd62914a0584f3126d270646a8bfd033634cc7918b37027e2f4424e93c5181608848138ccd19962e145b6866b0756043c12690471f9e4a1c2808eb70ec251a451f87d713ba515c44648d591aa409c4e448d59c2e300a0cdc13f17a22ebc5e080371002066c53888c5232a59dc5a9884b19ce2db43358b3707562e147a388a9849a043c763419b806e200424e90551782302c09f8bd117d6066c5b695a51152515ca468501220e44da454c19b16da569461f89c0833704fc01b8e29093a4f145f58801009241545e08c0b04fe1acc0de8049065604fc5e8849d18161ce45478b850da6374a09fc13f033622a466688d5036e088479889eb0c6a32a48c890c691ab04fc31e929e91532ebc0cd8b530efa2ff20cdd027027f2ebc60188a91a96235408d819b093a302c570880128ae012480380532bf241545e08d5f07d20f9418f92f7057204fc51f8885003a3cea09fcb37170a2db41d7895f1d6e4ca409f908a95c32ebc60188a91a96046c8038b37093a2f0414388b713c6357c1f48f5921662db246acbeb093a41546058bfd006e490c88d48b797d6490c69548a9975e18d494c885798061e3c5a942fb85f63792260c8b7068112262449084893b358c26088a910ae326c6ab925b2bfe12747b9485793922ff23b5c8d5097113066b1811b998e2d4a058cb3317ce2f345c08b6900ea45ec4e340ab867e340a039c7c900e5009e3528341211a0a9401385d30156007484f84c11ad659c442080490a8235bc82b804e804f1a941a0908d1002012468586a50682423440080b10236009cae3411b8d4a0d04152908d1002012405880c722f628f4572811b10be4ecc60a8d1f28d628ac66c88571d2630d43b587d7191e1d8a42bd125038d1dae3528341211a046c1528801009245ec51e842f08ca30d442b87d71fe502c657286a5068242344008049054a214c42f83db044635bc64093b30f4e33f421484512636218c2a08a2b19b202c47408673013e52a40b48e6715f63a4a058c6a50682423442f82231ade32041528cfd26361504214811b016221041ed8801009237746388c232ce21e843eb8965260a38947bb8e928447200460a8cf124ce0074752874a81574ecc111804910fe423442f86a50ba61dac4208ae115ca1e9c0558d6f067615249338e930d0211946f18aae81574ecc43f908d0446174c3b58ae115ca1e9c024885f018e45ec2178b0b147a28ac66c8d1f254e0c047498465186a215c3eb86810155347e7b7804895c333348138ca104423d7c57085188ed7012443f93c30ed64efc685cccd23d5088e43f908d0d4a) (ReplayFast.packedGroup 6 0x5460078151032a071c4499282838f003c456800f1d3e05420cac151001e1fdc007847f1142003a0a8c00f115a358c260414f956634aa066d0831ae239047a04059a0c2003e007822100b101fe677898d110e01fc44140c18d5633bc4c6888705e2335c32a81c111c901fe17886530caa07042bf88e4801f01440078027029e01fc0a8805100b2003c01380c1029e065403f85e5054a217c82a888301de437c0e388651e3210a4024834310823ea41e78d77019a134c3a541c78bca00dc5188a351eb23bcc7fc8d2b0fb22ea203fc5e5006e01fc143419580a20a9442f85e520aa003c01380c1029e117c9f08037147e3d647fc8a3d1ab246245218ef31a562e842d28b5a82a31794007814f006e3e7442f905514a1053e060800f00b217940a8814f032a19ac1ca839f1aee404a0cac14f0bca0a9402c80c102a211cc799414f80b21794152800f0182009c0a883cf032a09bc4278649009e01241a19323210e553c0a785130592184c3b04195854a43b468f415187a6213c134938b074e01c4124812102a24bdc00d40c1801e0164152885f0bca41540608a3f147a3d646ac8c9710ca1e94214857d1cda03542f4932b0b7620046b581c68183003c2f2885f018201641e4833b004e0a9482a8195110e220c22f87d7193235a484381e584de0d94aa74195879251b2060cf6900b20f24a7485e5006e0a1c007802700a201fe39f934500fe4ba463c8a10801f016402882a510be179482a8195018200dc14386ab001e07949a292e922361dbc5f841e587d2487a007c037001e3542060c059032a0144152885f0bca415493983d503ca080c143890f00fe3a8c060420380b249cc4cd41e580b206549398051054a1aac4cd8286832b016402885e5032a07945188a351eb23bcc10183d51ff6064a142cb5b01c22c920c9c1930549080e0f28a2b19de28c47ac819500b20144152885f0bca415401b82871ff216fc35582031e0e38ea101ca85202507960ca80590bca17744878ecd0c4201220cac05900a20a9442f85e520aa17740ca8c9710ca0b148038203006e0a1c35581e517522eac5ad8b250fb227c485941e580a20a942f28037050e1aac2df885f20aa0a145438bf90af63fe44dc8d011eb233bc4f088fd19ae0bc40f288ba850b34ac4f18f59223638ea128d11b17dd06568038a351de628c47ac85dd054a1794101803703270a1c7fc854f0d5642cc6958b5a80b3179402c80bd00a20a940c98a3d1ab2325c42f85e520aa1aac2df89cd0ca6154c43282c50caa06545218ef300b21ce41428031098a01a44ca825109d50a160c98a3f1eb230320c9c0510b7e016414281930bce136c077874a8327014402c82850b7e064c3d289a483270a94355885f0bca41541788883110e16fc7d98a37145628d42bf898d1de619540e088df07fa0af458185e9017302e40c98170857b1d5415286ab0b7e2dcc69588fe850b0a9435585bf10be179482a89b91eb2263451881eb83d6325a128cd2b07b907ae3d28ebc80b30164143825103d62dcc5be876f16fd07ae02882a50d5616fc42f85e520aa07ac51f8a3d14863d646ac89cd1de6325c43286530caa154c0ca82c5050a3d8c5358ba90eee1cb44c18939162e0ca421c41eb80a20a9435585bf10be179482a88830fae07ac4dc8f59131a0cd20f5c2a500a21aac42f85e520aa220c3eb85bf057a07ac4ea83359462194c71b8c96857b1aac97487d925bd07ae02882a50d56217c2f290551fd60bc42df880703d62e9c5f78efb19ae179c46f84dd134e274c29a8653146e26dc3d98a35058a21920f5cfeb0d560bc42df8f6314d62ea43968cd703d5094602882a500b20a1c35585bf10be179482a8251057a0cd4515898d0ca614cc46190270fca3284671879b0f7233dc7008273194a404a19ac8c3192e1e9481387e519c6209417a917504e6085c3cf42bd84a21d5415286ab0b7e217c2f2905500fe220c17882bd066a4b7c5c089b91fd623fa19ac865192e0b143ed8e0323062df45b28feb1fde206a15ec2a50d56217c2f2905500fe0bc4441888704a21d542df8a31145628d47ac898d1de64b7c32a8d2b0fb607045b98ba716b623743c187a706523c6c4cc8b411e4e401c397850d09f9094615286ab0b7e217c2f29055069e0f6c666807f110e117c15e8251145628d44c68ef30caa34ac0b48b73186e2c42128ce0304a10af635585bf25be2a1c5c08f5913110946152885f0bca41544328c97058a1aac4438ba714fe2df44d1846519ba49f203fca3f147a290c7ac8d591de64b7c695807e80b3217c2f282bd00b2088e01b8335133501662f282bd199a0944111880100920a9442f9055004e2c0c02c8b7322922e0219ac03710021acc07f88411ade33aca6d42bd8bca20040248223057a094419a849516e61e045c04495854a3c64518895f160613b4013857b229e1e045924335900247ac02442bd96b61e04027902716d1094611185e510020124152885f147e28f467d8d59192e1e9c12891eb0c41094666681c500a6094487d42238bca2004024805110be2e9c15e8a3d148645ec7798b65199a2fc469586a50446009a15ec2a516fa1794400804910be2c0c01382bd16ca013c78c8a3112be401c2768b2e857b0a94400804916fa2c0c3528ccd0447088c6334285974e29fc695873683d70cd446e410ba26e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc8c35c48398ebe2f6c463828717ba20b47ea931b174620343c88053039e2d1a410c1fb1ff9205e7d4881690373b5c5ef47b3850e2f7404988451b3229dc1868bd48eef349491489fd186d1dc60fe86410eae261c98d957d00a91d7e1438cff17b91d063bc8bd88e331db45ec40938d9a0a1c1bd8bdd0e322f5c0498b79076e2cac5d18241050e2f743c58a1517b5024e1bd871917ae0904a4e833b050e2f749b5809319f11c6e5eb871997460a1c3c28bdc8cc73e6ca72437b850e2f745b083bd16560ec45bc83bb168e0a1c5ee8663050e2f745d1878b06f62f6a331c66317b11c5667f8bda8dcb0c8c1ce46cd850e2f7435ccb470f222e8a247cdf51922123a149c29315a51ace1438bdd0cc71de45d1465d917621ac378891712fa325c89e85591e86045a32cc287108a2f72322c76d17ad18765eb80b717ed184e4228a1b10a636244be8a088bbb0ca44298845143630f467791db143a36546ac89d106723fbc1c58ec3165225f435c871903cd15f61a492f28aef549c3b145538ba616ec97888451436293c3088617021e2c6207fc3d701fd15463d0879d28e2164c72e454f846a4162295c10115e9149e5128ef3072a08a447244ed954a536c1a58187084e467c275c2b50035089e6cc8395007d00ee11386410c6e2dec74984eb016e296c5bb8b7316f2000c5c18a6300761e2c5c084ed13c633ec74e924d299d13b687186f909da28c467d85271d3913b63c58fb310ca0b147ab87850e6d089e001872116e619340018b8309da2df4113878b1701143e0018779170513f63f38f4c89db000c3c28b8289d74c045c244c18f4a44c44e280fb220912564578714844f1ed43f388b10cb9000e5b9822716fe000c3be8b3c844f089c5c08003167a1e3c5b9413d8ebe04f2113c003094e2e140078b7501b3338c17d8ca11e6218d406c8c9e800713b4113800316fa1e045b9400396e6003c5ba84c1078e2d5c00184eb16f612545bb8e9300a6358c5c383e525ee34ac313828713c245ec0248aa500360b0461144eda04e2e02275c5ab001e34cc5ba44c196fe409c5c0877516e512561f28d4316ea003c113cf1f1709000e79183e700062df4113884d0c7a2dcc94b8b75001e2e142538b810b562dec2d38b7722460a1c24a92b116ad089e5ba800f044d000e1f38b75001e2e145b984c111462e1c275800316ee414c00785ab16f62e142538b8116f2189c8e644eb970e2dd40078b85094e2e042d58b7b16fe00dc5bc945f1a0d13065ba800f170a4a5c00a4495816e20045c3805f16e10c3642989e3146228fc7c186f910c22194186855712110aa66038b850d9a2cda09ec54924ce0aa458784cf027a006a21cc8371ab227349ba8ef887d30ff405c429da78e318a149c85f256622bc3f3850e839f16c42d988c72b124c6c03081cf03f60fdc1494299943a45ec3608b6081ff3e7c12085ad29d24b643a787a50ad620fc1938d6f285213cc26884cf01aa59d4029921d21960a6414e867518921d841268323022a1f5c3fb80ff087212544a18bbf16ea2c9c1f48bc288732e1459b8c07173610e460544959992037c5bc8bdd16562e3c21cc46507d30edc50c43d58ffe1c321e9c3212a5d0bb619482ec87930f8c806439f85364f1a1caca251de6286c677889a86cb0f0c2d985b11ce238c2199d3ed1ef90be6191957a85b312d441084b88457231c1918d39244507ce60d8c6281b321e4331400f81b2465400741eb9e9237da0e3c4d50f4505f60d7872a82a307cc090816481b3054400788c51b02003c4628d5f02fa03646f3417d81b2003c684817d1c961d0459d417d82fa0a1c2df80d90bca003c4558d0910be415416c8a3114563d644af8eb7038e07ac1158c2d165d08ae41c8cef0b7e22ac152880712061cb438d88d7045623fc65d92110d7619620e3c5bf1272359c4818329038d0b6606c800f1a12231445582a5192e1e944f68cbb0fca18e417c41eb96ca071e5ad8789167505f62f2800f118a00dc4008cbb0c721f946718ca115962bcc7c68c9e81b3003c538800f014603640078639197641e430e815111560a945238639197622ac0778c630a7a14aa06cc15101b20a1c2df885f0bca003c4559055054a05f46e081c71976191416c86bb02b2271c67d8d59139a28fc0f542d98bca05440be8dc115822d120e3c5e502a205f46e08f6882fb29c40074151a392003a06cc5e52065028e6a591c90aed0166024827f054901467d78421084a0ac48cd4041879e11cc16c83a3074211044fe88eb014609d2007c0411a82003a020c05900825a1c007404182a205f4013800f016e0a1c42a85bf00a201045ab8b6714be2d7c529810f138e273c68089cd12de17a42f3865301b213142a881c70e72358c59d877d0766094c4b683330719071e00780b7050e009c028815100822d5c5af8a53138e17946ac817d16ce2d9470194d9204e1dc459d404180a205440be8027001e02dc14390b31372270c52788e9115a071c3a08d3d0092162c4a8956f06ca2ddc77284291b6a472c3f3804086cb02dc14385bf14a6523a19acadd1791071e6b1800e80a32ca40be8b3102a21794013800f00a2192459289e71caa53620bec00f115a01640e385e502f90af645686e4838f003c45681c71d3e003a101cef5269d071e00788ad001e3a3c00781dd127a2b540cac5951965) (ReplayFast.packedGroup 6 0x117c1438bdd07522a046928343168e2d843f08b8e84274f1c15b943c833b0d14980828717ba024c422828717ba06745ec864517be0d141098479171e11fc5bc8a1b187a2874049828717ba084c22f819d17b245ec1988b610ef60e2c19f823b168e2bac46c947a868b084c22f819d17b20a1c5ee8be1068a0adc1a48bdf0ee62f6c1bd8a1b19de40ac3eb879d0f6a19121a4c345033a2f641438bdd0eda2f5c3de9446868b06745ec8b8f068a19945eb4213850e2f741098bd7033a1c62109c213033a2f641a4828717ba4a946294349833a00941a28b8f210a3ea447581a3004244c4312840128e10d161a28a9f17bd0d161438bdd0126344c8bd8b61033a0ace5ec82870d3a2f72109c213042f3ea447581d703460082109c213033a2f649618b8f0fae1a9401282391f0a1f9c5f086e9235a174451e8d6117be45eca1c8b60842700941df821b042642140ce8bd9042e16443cd82b326021e945c7828717ba2f7c08a8093138a147c2148b6106e613041eb835f17ad0ace11c82b2842f00941df821b0472085c159caeb0dd1085e8428b8f004a0efc10b821b0566006c0ed83a916f20cc410983450f3645649808b8f033a2f641438bdd17be04540498845143a45ec5b086ed0ea216ec85d8bd6868b0a1c5ee87a526022f7c08a809318510676012819d0fee0d147d583bf042e0acc57b94d10e1a14621a2c19d0fee0094394819d0e222de43fb8239050e2f747478345107e17441a48501074232941a38b8f0f4a1a4c5ef80930a3e128424d8553223a2d82349d30103390e8601291b8869332cc0ce43458fee2104950821b28423bfa0cec755004a08e41438bdd17c2067422f834517be4acc0498845143633bc81588870fae42346ae8c63171e213c5bc935d1cf10d160ce845f050e2f7411c8bd517c200941a28845143633bc61e8a4f06922de41d08c63171e1a4c43e43a18b764bc46ae86111112222c28088351bb50d2601293330b764bc46ae8611111614043eb8e78868b0eac1a48b79068a09bc7354349850e225c5ee419d97c20a1c5ee819d16f20e845ef8349112f0edc1da83b116562d1c5b08453046631aa1a4cbe1033a2de41d08bdf050e0d245c78bdd0d26211450d887d850e2f7411c8bd519de30f46e9806f178a4bc41268f971dfe2102349c28717ba2f843eb8d0f18690d261a482b723c90e861438bdd0eaa024c4298845109e28745c78d591d423ea20cec025068a3e2c137810507420eac0ce8bdf10fa2e3c84282b70d2506761438bdd04724ccc2dd92f11aba067243ec3ab050e2f744228a1d22f60f0c5b0484f86621194049828717ba08e45ea8a7728b6299c42286b70d6a286c6778c3d23b6267448f4729877e077410b94d126091c461438bdd0e522e3c6188bdb04721c440498845144a3bcc352916b17a91ca64c58bdf050e2f740498845143a45ec3948b608e8353449f94729867611fc72d86cc8e2311fc7d54693a74e4d6a1cfc39f11f51a4656f874c8cbb225c503426b915e09aa2adc28717ba0ec41dd83bd16f22d1c2ad8b2a8cb30f341a190868c4b558c68b45a98f1a2d1a2adc26926f108e611c82988a770c140ee8599003508e611c8ba28957231c7ff8b4a86670c8c6e742938652476a11cc239050e2f743f28740847308e43af8bdb05261c6c11586cc852718945b0833317be1d7c5ed82930b664bec5c7917b143a2e8c11c828717ba1e445a3806b1c862caa149c42909561e943af8bdb06662f7c1498093050e27145ee44ab8ebe2f6c4638824866708e43af8bdb0666231c255853b22221c4441184ba8a7712ac3af8bdb118e16a2255c75f17b634442d987cd09590cce46383331a221a442d987cd0e4e12ac4154333918e0ccc8888dcd10463f32199c8c7066621f47a98dcc817f0ad415880bf003614ec2a2855a86f7024c32c42398c4a0dec11c42998ebe2f6a11cc62516c20a1c5ee869317be08e43af8bdb0b6222a48bf8b8e84730a6444d869325662f844278bdb0472196214cc28717ba226c5f0869317be4acc22f862516c21bd453b88c717b61dcc32c8a1d14360a646778c3d171e40ac4438d9708e61f745bc832911ae394c1c488dd0a4a339430689d104161e3412d4239850e2f745ef845f0c4a2d8437a8a7714360a646778c3d171e40ac4438d9708e61f743528b790652235c7298525206a07f4393865d0e52190411c484f909e20b2349c8b711362f841438bdd0d2622fc22f84431a22126463286910e4e1a946c348b7850e2f743498d110b661c52454c4751fbd1a4e45f86929137213c22f862516c211fc23c848309023d845c7801b1dae2de4459862516c22f7c8bd89670712093444d882d050e2f745ed87730ec62f6244dc28717ba16c438a484f850e2f74427871491271eac504465d86520a1c5ee8a771d2e221c3528727258e21145da8a1d143634046ac8c3d0e8a3fbc72988d70cb9213e19186cc8b530ccc2d44839978a2de4595947b1fc5206e46385b10b66006c98d958509020c6ca5246258ebe2f6c46386251c0e2f82312c81b16f20a1c5ee86b90ebe2f6c1438bdd064620e43128bd902aa191240dc093050e2f74687875f17b6231c40d8293109e1f5c4428c3508be2e3c21e889306460f5c25b48938ebe2f6c1438bdd168e1dec3f28bd890f31ebc384484f8ebe2f6c1438bdd1072)) (q (ReplayFast.packedGroup 6 0x2314a0e42f78c6a53ea16ec63f0e450a2e2e994d3036f174c4548f670a8e4b9433b853b2c1901060db85db05ba0102095c8a3089501fe953830080830104433811a8083102c1e7843b0082332c0db834305ee23cc15b85508083102c1a1807f204e230c020407f879e35dc205828b01260a940db8c6f00fe17441a1904b29a604aa03fc3cf1aee11cc1528859036e0d0c1be83ed0e7e1714825807f145621942148fa901924db2205c1b7079e10ec13781011d990a2e21681b7900206dc20588670236003c1458343079e10ec26b804113ae230c0778f7889af20040db840b079e35dc274954f0686210426b8f7726b61d82274c8670236003c1e78d77100206dc16e82a5142e3e74049885506fa0fb400c936d085201fc5158864836f20042398a850eee06dc766440b8bc640c21b3cbcd178e2f245d98dd517410ace804887685333fdc03e4193854a024c35581931dd90a2e433811b001e0342143c6011a6e181a11cc049173106a61528c08833b1c244d84189831213a2049c2990d662f640ce82b316c206a45ef828704722f740498845143a45ec5c781d305162f6c3f28bd51ab24acc7f78be1144a3bcc50d8c3d19de29dc1ca886110ca08a43d282c508521e6c3ce8709056e237c05f936d05262de214cc6b317b206741598b6103522f7c1438bdd0126211450e917b171e074c1458bdb0fca4acc6ac854d10c21e943cd92770ec10a2e0d492b317be0a1c5ee8093108a28746ac91830d662f6411c828b17aa2f8435b81a917be0acc5b0828717ba024c4228a1d1ab24acc3a28a1b19de47647f7917b171e29dc38488df1d2e19945bc428b83520a1c11c8bdd012621149598bd517c228947798a1b19de0a2c54a8da517450a2e143823903522f7c5ee92b30126211450d8cef17c20bc41598b61143a35643a28bd51fde28947798a7711de1be20e9c4791f55067614381a917be024c3598bd905662d845ee819d17c2211450e917b171e30c45ed85a90d662f6438d819d05662d840d48bdf050e2f7404981d317c21b9c4228a1d22f62e3c50d8a4f187a2f1438881d103ba1a943fb87610ec6140412686690c2220e45da85bb07c6478c7e1874f25f648920cec71b03a60774352823903522f7c3598bd905662d8443f86e9033a2e3c8bd805f147a49a45818b78833b0a6438d86b317b2074c0ee81d705661ed4475819d0fca1e6ca0881412a121d4a0e9c23903a61bbc3598e5f17b1074e3598bd903a60a1c5ee870d100647cc35c41d3847255bc37585950d661d845ec41a98d662f640d481d3178a0cfc5f08553050e2f741598b610e360d9c0ee855b081649a45bc945b171e07440ee844320060d2c28a876722da0a2414584b4881706a438d83670d662f640e98bc5067e0a1c5ee82b30472013c5c78443239628ec661871486cf1acc5ec81a903a62f1419f82391cbe1bba19fd1d70e19074e0d486b317b208e430586e9114e0d9c3598bd9047206a430586e9114e3a7c3598bd90472182c374871116f20a1c5ee82b316c20ec44228a1b187a0ca41c4824d09061bac2ca8af68353154c3598bd9050e2f741598b6104722f543128be103a62f1432281a907762d1c7689091067e4e2c1348a81183a0414511433f881628fc67d86b317b209a419f81051f7e3072205c6b317b23b4434691ac83530a1c5ee86b317b2211450d864503a62f143128be10aa6102c5ed81a90ccb3b442d441a999de293c3598bd9056608e45ea9091035246b444482690fae117c3b488e31501102e2058d611769102e1438bdd03a62f142a986690a0219143598bd90c4a0acc11c95290fca1edc205804f1cf21e745c780bf144119165bc82990d662f643128be1050e2f741598b610762154ca2d80e5171d074e3598bd90c4a2f842a9828717ba19143328b7928b6074c5c7466584721acc5ec82b30c4a19940278b8f05e711cc22182f28aa71acc5ec82390d4a189484685530c8b1acc5ec82b316c20a1c5ee83ab07620eec1de8b79168e2cac13481250d5e4e0c9e3935d0c61154e11c86b317b21a94312908d17c20acc3228b790cca013c2a98b8e8ccb1acc30d8bd88c8b0a1c5ee82b316c21acc5ec86a5108a286c61e8cef143a25dc11c8bd50c4a2f8435a86b7065219145c7909100be119403789ab23b609e446f88dd07fa339401ecc41007919163598bd904721a9431281d3211918964538e8e8c3709a47cb8e711cb62a04079812d26b64dba2a9c23917aa423c352844303a62de423982f38686205a0e9c4430d662f641438bdd05662d8411c851f03a6145c28a855283a73ea49e383b10c5218c40828845143630f4943824d0ed20bcc0e9812308460ac43ca92791efe193a2a9cfa90696108420f8181056a31f228fcd8f115113062af879a8943344464a83a98ad229621d0c8a70fa60dee4539384833b06743da8a9709e613d41a5862502f64a521bcc79b22ea20a21afc46b15310ace1af82b286e70674080436b887a0cf41bc92bf06e90d7e3af8bdb0fca0d7c92f88b126224c8463e435f86be2f7c1a7823917c20dac84687b286d70dcc5bc835f17be2f843aa92b3109e2e3c3af8bdb050e2f740498845143a35641b587a5192d0dae3f280330f3a1e6c15b814104e60dac3b4437385320acca9486cc86bf0cdc14c43499162186a1a2c1cb09750cde2298336867f) (ReplayFast.packedGroup 6 0xd9c280809882bf1ff420541539172025402192b7069621c420b88a90a8a1e8a0a6c2fb269e108a0a4c83f0dde039a095c51501df37449b940e78c5218c431e8e22818740a462f8c3b1f5e069476f404398b2039c1458043020223ac2e98fa902d210a410b83730b7603bc061811b10aa009c1a082a5029204ac90c41498f4a280c494412b854a009c42a87d70a66053432d40e78516010c08088eb0ba63ea40d180210396122c10b863f118a1c92021cc6300860a2c825841d01ce1e84268812b21e62aaa095c0432096107407387a109a214fc29994d302a60cf40b48149050e024c07780c30fae1a7c09582a5211a216432b814da406220a0a4c0432096107407387a109a20cf431f86051c1a49c2073c0432096104c20e80ef01861f5c14587a501ce43cc2b68c3b00fa0b540a4814d1bfe23141a2818a82930a2c021904b083a039c879833d1876046c3d280ef01861f5c0a49270829b046c013869f2286057a0a4d29d1c1a0a94013914281cf412c19e804301ce181c30081a11a6d039e825833d09de13cc073807d05aa05240d386028293412c0218413051618fc3218f9b0976211c25a40e78186010c03b81771f0a31643ea404381860a2c631904b067a010c3ca84230b9a039c27794f481cf181c30081ad1a6d010e1458c632096534c07381d1029a181430381490c7e190c02141498292112a0a6c4ef029a01f2021c1530126046c42a80ef004e010415f904b01861f5c14585f90d3e1d2c29f9481188a14042cb851d0fee0a9402181e1110628fc5218cfb1de63f7437d8bc683a3318c073904b067a069e791927082a70b74623414990de3dfc158842281cf0a2c0618c6329a603bc02080e7035a06bc07b81a7084613b443d82bf056a1e640a484f30bfa34cc0a980438236009c04988550fae000c15286e903be3e1402187f91106092c39f86972689052614580c318c6412c0778c4519b6165c31f851d00361fdc24640e78516030c63180e709a21e64879860681cf030c631904b01de1e84208814901ce0d1c1b487fd0a3a4dcc2fc820e81cf03bc020828b0186318c0a48643057e18fca6987a105ba024c825841129020cf400186e9211a074443d81b30c0e13cc0f6811b054a216432187d71f0a010c3fc873f01ce2b0a0e8c5f9035631140ef859700850526a69828b0186318c3d082dd0126520403b80ef0fae0104001860303e63dfc96381ab0236009c42a814902a60a9437481df1f0a010c3fc88830e7e56cc33e934482a70da44478848829303bc0208daf026503be06180410ba203bc0a48c630ba218d466d807700f213cc26884cf09f2520431686290c1e03dc99d842b0246166437741498ba2318c2e880ef029201f417b8635209613bc29f833d189a5204938801b024632b40e8900700aa52e20a6c34b09a251320a4c28b0ba218d4077843f0562107c211834b289a311c26a82ac81df174431a80c30516135c3ca931919ea318c21180ef00fa30ec16a814d083218146828fd715fa198465681530291106631a85d1099e3f5c314866115f9053631a85d10c023d742678d050c5a05340a440ef80ee43cc22440c38516421408080c305620ad416e8419069603bc31a849909ae01f466d84cf0c52002c20d44d78ada474224cc79b184a14fc66d807c891b1ba40ef40ef8186106420e834b067a0a2c84282dd056a04040208c590b1634cc374841b0c860afc24685fd24e201e40d381df003615143cd8c450a2603bc60c8aae891b010420c828b210a040406182b105ba0d2c699841b0c860afc2c586e9083a0ad4246860709321e6c29f854500fa5984021449985164214080848d0c0e010420c80c305620b741a58d330836190c15f858b0dd2316420e82b50f2e15b4622807d0356077c00d851301de3064b23448d8516421408080c305620b7420c834b08220cf4699841b0c86162c3748c590236009c02082a5083a0c9c04982b5000613bc2fc86f309a2133c612807d204e230c0d9827303da1da400d859b0b3a208c25b83ab091a17140ac80e7139e33ec4b789e3071a2b9c96a448da2ee2f1a20dcc5908361804709856d0981106e79886f288330a2c84288f2877f1cfc6078bca81cf215431f810f01ce2c7a180c5c52c7a185216ec2b505622a9498b92e5003616448cf897b083a3b3a061c28b210a030c16e901b06950b768258187084d030e145908505ba0c0482580c3084d0c0618082dd05164214080833d06961e8c26886010c8649c46828fb086030b7414590f3077e01f43ce82db1876107c211869f067a383468242dd85ba0c041dfc56d0abe1e7a180c28b05ba43cc842810118b24bec34f841f0f3a18fc1a58ffd0de6181216ec28b210a04043038dc91a9d0a2e145841911e60a2c20c904b0836534c2e98e0500f2345c62c88a905ba111c3fc80ef120d0b76a6985d108f2174c62c92b3054a0a2c7028419115206940cf83730b76412c20d8169194a0efc299858705ba423432d89cd147a24a2145c301056e0a2c1f0d43d11510a2e14583011f5e122c15b80930f4a317c08d88a908f2110424d92fb09320f841528c551ffa159c3eb93630ff21c9c95a95b289170adc2e684e4881712342458042860304046318479054a316408d88a90516024c8258545082e1e8c3d08aed0fae14ec3f4858d0f4a03bc95a95b30c7e))) (q (q (ReplayFast.packedGroup 6 0x3f4049808903960104024810b0006119462c811b227e2d7c5b38a8d1a31042e62c820f10fe03f437a80410092046c08588c32d39042e07e8093011209543ba8089008201245b48bcd22f6042a12ac09301fa0224020804916ce2f2c5fc917b13c24732107d10f008203f437a9061054a000c049863500924a6462c811b227e438207ec0151086083c3058255176e03f40a981a881fb18d4020804910fe3c8c07e83fb2532520a07ec0410092000c23286352b2e2d8c59680fd075e168c082838b03e707cc4b342558c7200547eb825519762ef212ac8ab118a010440382519abe50ba107c093041e010402488b9118a230c456811b16c62f945e38be7054a45ec51e9070841f005404980410092083c45582a504a22d7c5ae8b67151a59dc35d842d0c7e2c7c001929908ca32fc4f4425191560a942d5801501260104024917b138e09442e286bb04aa2eec7f0842d02b1095604988ab054a00541288041009216ac8bd89c7158e0222128c041009216ac8bd896711560a945d98fe1085a18fc5948003109a11941d783e522cd083e00a8093011201040248bb716c62f945e38c590b8a046c013917b138e38e200ac0930112072c020800f0b7e046c2d588b9002a2f94acb90192cde2f8a00ac015001e046c45c85ab0bca2124b4388d4802b024c007811b1172179415286ab04a2083c6af801484a30a943558089001e046c25385bf039601040248f631a0227846958bf90af6103c5b4420f801e02240e58251145d0226020804904aa02245cf800f0b56046c1078f1f009d09560448b9f04a7003c125cd0d0235083e8309687164a083c0448b9f001e046c2d588b925522e843248b0518fe366c5ad420f81122e7c007811b19d2000a0b9c0410236003c61c408982e62e84830817317420a9404481731742350c020804916b6083c45c811b22f628f44b3817317420eac5869126841f01040248b5b041e05cc5d08d53042f0f9402f420f82e62e842e886350396010402485ab085a471c70680031e8e2d6c5928465075e1d6a0b9c041009205cc5d288ab0b5610b44628e0d1af218fc1528003109a2c947a38b5b08ca0eac8bd925682e731640b9820f1c660a9410b819b854a0f3c30581cb254e212c13483df00a638840cd831f094a37142e08092842f083c10b8173079e332c3058041009209fc65e8b5a842f0104024929d1fc236f4a41420f82e608847b48ba9023605cc1e780410092409c5d593451ac653a41528b5b0fb208268bd8a3d198105ce64681cb008201240018173253a2c54152811b08ca221c51e917b1b7a2d6a0b9c00302e601040248331191a210c5a08b25021e0ecc10480930b8a35d465f89cf035225bc4568c87071a117c1298e9f175108260208049016e04fc0264173808201241988c8d0396409c5928bab14d6043c1078093016e4aa4026811b08ca221c44f8a3f147a3adc67d8d5912ee45c430a85c90b8e23e42198925132e25fc12a82090a1a10240468172841f01040248d7519f628fc6b18dd3054907ce8bd81ed98b2046a0e5c0410092210c42e885b039507464f593268397024c05b81a88357457408d41a7816e024a0d0c629156a18b209ec5490ba611c409e41938082404a0afcabf17c5054e0a990611ac62d120a9d061158105268bd89668217271c75840ef982619ac574827281872cb45e3810f14ba010a04acb1d00ea2d12021c02711c22f1a020c0410086200404a85ab001e030c077812b01a2231469f8d4b1f0d03be0778043012a16ac0078bbb0b56003c26440ef812a16ac007804301a1030e04a85ab001e010c06880950b56003c0218bb91686010440080c3177603bc3c18bbc81df1f94460952b0ec203bc3b140c3812a16ac00780431425025606180950236003c021894c8187025408d800f008603445db8801012601045dd88db054a395c061810b02921f5c3fc92b5159e22a43d284291f521d2c267829d27f105263b18fc301df0bec93b87a28187010c40080950236003c5dd88db054a395c5db809310aa2ee40a480c3251e24a43d280e7a67e28f2061c043012a046c0078bbb11b6010c04a811b001e2eec5dc804101a2039c04e827302a6009c4008f9d1686000c0618b5d075a0ca4a70809310aa0a946c68435086e03ba0a9c043012a046c0078bb71002024c83093c7054a318c9b781498fae1f9495a87a71779039e04a811b001e010c06888010082054c83093c71082318c28a814901ce028465b4153812a046c007804301a22004049885500823e740138153056a00cc83687a50a6628da0a9c01b04e601c2095c2b500660c2483640ef97662edc5378855173e2a84398872f01de11ac236819913c2277c6ac8e0311fd03be42a8887199e28fc51e81131d6e33ec6ac95871301030e04a811b001e010c0688801067a10f481194512522214420f85f52cea06840c58e0501d502568148043094e0b3c45c80950186317c61d80ef10824f1c3e292b70356069440082b30b7610943ca858b1002010404982a510b2423422f800321b60f9c2b98887147e290c7ac8ef3032503be61d88b9012a06943de8c5f094e010441f81530f2a108c182815f01de04ac04f85990b2e039a095c7930696010c095880481df010c400809302a630ec45c8095034a317c3ca842302be0a9422f879306961ef4253908d01de) (ReplayFast.packedGroup 6 0x72c02c8003006e003c00a8d79004e01040248465110e290c779804d012602540448bc707362f3202cc00f00b200546de8d9e809b02dc007804d002a35e40518041006e2f9c95485d30092017403f884125ca35bcabc85490fae2b6c05340a3806e005400780b7009a01046de8053012a0f6c02480a30af62f3402e807f00064b94087813f076633cc5a740a380ba02242d3800f008202dc02680270092000c5819121148501fe00785d3002a010402c8dbd10821bb409e8d6e80bb00540078dbd0b3d016600780590126174c02e4059801e07b402c807f17de02545e5803717f200540078d7917ca0224a6a8e0280ff00540078037078e3da202ec059012a2f2c00a800f1af22f940208049016e36f40268b3100fe0f1c5a68c7b00ba000a03fc059006e022497c8bf8804f003c00a83db1a861a9402c8015001e35e40138caf016200540078d79004e028c846405981121df402c80370af61dd4044405980b200dcb21405980fe1d5400a800f078e01641df8095802a0f6c6a1800e80b31d5400a800f078e025415280371af202240e580410092171428380932b661dd42fd800308ca016204ac037002a003c1ed80b7012622b42e28d530e7d01fe03f8755002a003c1ed8d43006e003c00a8b45078e1cfa03fc015001e35e41ed8089008201243058507017a0a9404a845f08ca000c19d83a3020a185c67d8a3f00fe046c0138037002a003c6bc82a50112072c74a8be70ede00dc00a800f0112046c3ba8a1101362d3a05ecd4100290256044860b006e00540078d79039602545f385791d2a024c01380a3a552046a04ac0890396346202ec3b31d950166087889e806f333400a400f802a333400a8d0d0236003c0448059038a00dc3c08bb8806f016400a805d00b2071403f811b001e00dc04a88ad054a02249f48bb717661dd45dd80c30179025669f801480ff343400a4059802a094c00a8ccd006e0054421805904be06a202cc015049600dc43f8089177a2edc00a804100b2024c8d1868313be1e9c6778bb905ca0cec9048d8280b3217c01b8015044600dc00a83db28d900de8ca8015808200542d58037001e22ac02c88c504a1005600a807f1e3e064a00ac059006e0104024811b001e2d749f48bb7002a009c8ae40158082012408d8037001e2d748bd89e112ce0cac5db805927d201fc1528015012a401c1248b2700061c041d789ab02763d1204ac059006e046c007820f00ff016401b8015008201246b1807f0006025408d800f16ba2d0c1d68173037e07446e04095802a189407e807f1ac622b405b80370fee3a7c990820329a22b5203fc8ad2506005202cc07f006e332c79883e70c920af402c407f802a028c01b84a70236003c0448a7116861e245dc4059806e129c08d800f11862d74152884b0082085c024404380862cb201bc0ef006e005402c92a71ac601fc78f8d33054a000c04a811a80b3005402c822101b1016601b805918b201040e294f680b301641d584c700b2042c5b18b490772064c94e8b2c821702242d38c590215054e3b584bc821703bc01b80410092046c013815880b303bc01b80890082012402c863f0216316408d802702a6169c0acd1570c41054e0af8b62821718fc0a940598082042c59d8153115601620a9c0ef167602245a48ca70b4e01040248c590355042e62c810b01de022402080491086046c55f87a716be054c68f8b63035202dca6b809282a703bc5af803700820124455842d1c1a0a940018b1f08ca043c6678a9b0125042e0778037008201245b28c59023645ec02c89c7016e22ac94e82e9066a2f8a07ec33f0c4903be8308fd7008203f40244037802a010402480a3006e22b407780fda4de013a077c037115a0a9445c811b002a3c8c05180410092025400180ef178e066ca4140ef802a022405180371172046c01388c3008201240778b5f22ca2f32077c0150112028c79180371172046c45682a5012a000c4618041033652b42d3810b0126030e3138ae6812b009c00a804100922c0c51f8a3d1d6e33ec8bd8b5f163e17dc83e4037802a028c7918d4510960eac673800300823d1c6af866b049a00dc07780fd012902c6312811a812b022400a80a31e46351442583ab19ce000c0208f471abe19ac126803701de024c024884300de521c0d4845f0742233408d935522f6030c05889c70f1e025207ec04103e60122077cb5f018e2a3458f8f651d3100de00a8ce71abe35143358a4509e6007407740158082012400a80b7006e03f481393d7009d03f60ac80fd02a5056600a8d33006d054e00a92a902360224013815316ce1dd45b44153816e4aa408d82a5006e02240e58041009245ec51e94a702164be42fd410b8ba601040de40fd802a02dc152803700823c8c6a1926f079e291a00ac8430126005407e86f502162d740a981590d5641840d44159802a03f437a810b16ba054c12a9061002a042c5ae811b02b203f212ac6f502a62eec04481cb094e2ef4830911b0549083e020942e82b30104024917b13c21bd415291a3204e017a0a9c04100920cac5dd808903963e745d990a11c72271c4e8917b14fa43bc08d410b98b2210c08581a92a32210c08581a902a6083c04980fd02361bd40138843021606a494e8089008201242e28159138e33ec6ac917b13c6337c8e68a610162409c59d410b841e)) (q (ReplayFast.packedGroup 6 0xf441d2428b827e0a1e0618775024d097e42d888684ab0c6c41440898112034a026d5d50099094e8c28b028007000c28242518006234a125c00318550926001927a8447000c3ef42218006127a10ec0031fb5015e0018056842f000c86641c38006070a107c0032a45080e001956083e7000ca8d41ed80063d3a0e8c0031121033e00180ce8397000c47341c5800659f20dec0032c4106de0018d348363000ca1f41af80064f7a06bc00301ad06ae00191b48337000c71341938006191a0b9c00316a1057e0018be882b7000c545415980060faa0a2c003170504fe0018c00827b000c464412b8006301a093c0031759046e001864c822b000c5e7410b8006192a07ec0030c9d03c60018bbe81df000c5b540d980062cd2061c00317f502fe0018bf2817b000c60840b7852e0f8c02940b1956e11ec6b940a78202025c29594230c09028e3c28b72812b18dc07b8c7281130314420405d80060174051809517e602245fd872d016e024c1a48bcf0b8a3c0446987e714aa0074945849f13a2271c48a40a38fce22943db825d1cea13046884095a51601747808089012a2f943b68be2812b022402e838f01120d2402e80b7012602542e28f21179502560448f010692017405b809328fa025481286a725e9025604487e71162017400e80b7012602544f092210df20c8c9ac4095939a19546ac843925ce0fd44e84089869222c478087e71e2a4c4499086ea80bb1f9c24a808900ba1f9c3da928f0f3602fc05b84791162488c68e92a52a1237ca044c4fd06921f9c3da879b00ba02dc2c88c2f22b257ca03fc003016e024c5e785c511a60074329405d8f6a512200fc34b05a10076001801d01262154959801f0fee2ff460387e70ee63bda00fc003003a4acc0498855180e045400f928b262901663ce80bf0f35013607480d2803f007c00e92b31e7e045200fc01d003e1e6c2c891590e95012623c837d06864cc4788815b1afe3914a5b401f800600740498855180e007c3da80f11dee01246e2878d16a5012600e92b30126215400f80f1022a074c40a8c4f226204ac0018b85180e1c343b08bd10a02165474e86eb12aa05dc5128d1d108a0ec45b64043a6a21d8200fc003003a024c42a8c07003e4c52013c8b31961007e00e811525124aca00ec0b7043a007c013834b030e0adc00e87a31f2a151c454401d800602dc10e801f030a3e1400e88531991007600f80b7043a009c0c3834b030a05fc00e80430582486433680488087007c05b821d030a3e1498a8042809354846a3807d0036372c8374043800606a44298c06804f02dc10e801f0ca2010c01385f1000602dc10e801f008605fc4298c07003a536c7fe9314804f2fd4429861c803f02dc00f80590099007e05b821d069601240138faf187e10c402c801e804f02dc02c8049016e087497d8541194a009a024c0b7043a0d2c02485470f3222a42134049816e087402486770ce630fc15b87a10b9a3eba024c0b7043a0d2c024859923f230fc4bd943325ca14ec21382b51dce4fcc069805d00b3214c09340498562109416d87a0803b02dc10e817f0cce007402c8186803b000c33380b7043a061460382b7194a1e847c2801d2629007e02480b7043a007c0c386671949007e05b821d00920d2c03f81b1035e1a147d7801f028901fe05b821d004e0adc6a44059830a1b1c00180b7043a01340218c60809b00940134049804a009c2a480b7043a05fc0c280430d8e47ba021c18502fe177c2a482c11f72520403e85370035009e05b821d004e010c026801e808730fc7b38675115215042a4834b2b19007e0018bc1016e0874603801f009222a402192d31805012600180b7043a0d2c0828c3f106a301c61b8421084e56345b68429056a157c2f68677166e1a94773954f17a22e141d881e6803f02dc10e854919e202240ed88a90146007a013c0b7043a016402680270091013697281b70d022aa2013c00301aa02dc10e8833180e2f0403f85e91a46356c68088a9143a30dc0134049987e02dc10e804d00b22f0405b821d0a9233c404488a90092028c773809517a1028e15a94810ada53d2024c0b7043a016404488a919e2012421382b51dcd02560018c07067a0d0c1a58b6d170a33c41d886a50cd236ec28094308093000c02c8c3f17a22f0405b821d1066301c069854919e21a9404488a9084230dc4ff804909b225542808a25004e19a2044ccf1016e010c3658cc5003a377203fc0b7043a06bc02e8cf1020630dc454853b0d96445a02ec0031782301c5e880d51cf6340450e821d1066348c01380eb055211cc61b4027800608746038b6d21ee0ec40148b851da2009c8324059987e02dc7f8821c809b0d2c0694049987e1a9432f86110a022a4462280d28087000c9598c072a2601065fa80378f0a2eba013c831043a4acc01b8f85004e006ca948bfd2a26283201bc0032a522ff41a18c07013a121c552818513b62f0421088eb0d4a076c7738a57213a2f447fe95310cd2420c1d589cb074e27e4126879b0fae1d72013c2b5090a4f9200ac77916b5003e0018e99179d000e4218015000635040d4400380b2000c0078c59023601340498015008236f404a80271af2072c0248465110e28fc67d804300ba072c02c8003006e009c020804908ca221c5218ef3147e33ec0268093011201d4695857a80bb) (q (ReplayFast.packedGroup 6 0xd5c1aa84dd11ea07a44d7892f0616232c15082c68bab252c22b824a851f153c09382550a9e03bc1d787b5027e0a3c37a82bd0f4a44c43de801d0256175435282510d56102420c8265034a0a922eac5a7031e15c48a187dd192e28ac51a8cef1de63fac47a86fc851f0a3c2a7c7b507bf17dc903428fa262057c12a80ef075e03640fe87b5027e0af404f87a500060eac03c80770bb6264c00e812b0c1e0454147923b0c820afc09385d501861fe41ef854f06fe17cc35d8a6d09f2271a2eac5792d2e109421684190ba90a3e147812700e21dd4061460f8006057c4c9812b003a095407783af01b20ca415e85710c76181406187d909fe117c232846b08da08e497d8fa90be64f1c26f82bf0b7e325c5188f271eb21cd43998c6900ad181628b89e48bb7095407783af01b2000c2ed88bf0beb115c1e445db8f6a04fc3d2812b0756095403c80ef075e03640fe82bd0a1e000c2ed828707bf397c3fc81150006560451e8df707bd176e36882870ff217e22eac29702fe08e2287c45f08ca12d497d823887e71bd41288d8484ab17d45c082550ba90c66a9b85b484ab181437a860f000617d45c0832304aa1f5c1bc42558c1e0b3c0a2860507e62e1400185db0bea2e041918b5724660eac12a861508be40ac51e917b0ef22dc45bf88a908ee549c16acfd9105109560a2923303e2078430782cf0c0a1bd42fa8b810bb6000c16a86110036549c18c8255080216d216ac60f0c0a1bd41f98b85000617d45c083230a1e2dfc3f7892110520b54749859d205d143e28782ce8c2b1bd40a28b85064612d4a608e930c2a248430846158dea05143528e930d5613dc308c77916fd13de2048b070036048c0ef862b0c6206140bc86370a2a4e8c03e84f71e09183e2fa8b810f6a176a302c14507e62e1400185db0bea2e041918b5724660eac5bd8fa5118e0e74199845f25f62dc48bd8a3d20561f5c3da922287e721fc00185db0bea2e04191814516ae48cc1d583f30f8e16a46d4860516f63e940fe84ab0739181637a91328bfb255c152840f1a2117ee03e817f09190f7e84a83df149a102c2c682a48bf318ec8a2876304c64f1c04345f78f160b3a2fac2cf0f1605122f9c58d081613922f8c42d0549137e76980f709bd178e21f84411da5177e31d85d68bb70b3c0a285d98f0a0b022eac05d170d174e20782a48957231c68884570886373475985b3283e4d9c9bf84aa8b9f027405089b48b8f0c8c9d0863b0b6618ac39284e91a22386a21cc12303e2581c2f9843903bd170620c879a8b5707c4a9345a9917a0c8c8e187cd1b9a34441e445a382fe024a1ddc34f077600a22cfcc1d27f21d2a1d1d4bf21ba0e8a2cdc1870919164e35d94dc8b1b107c212807c8b1709a4540457b918e16c42c98f532a150cce46383328aef22a425c4575918e061421881f5091a102410745738b6210b4393455d830a10c4210883f0919156e0ac84b88aa7544400d4551918e0c8c0fa8dcf2a5d152e98d85b3274115261d780d880ff069c0af811500fe2d5475844278ca63e2437d412da26e249c096831e85ff0d2c00d84a305fe109a2a3c9eb1c1210e455d40b7864602dc96d454382be056c08a825112190c663f8826706321da441482b30e951506279874a8a5711c42954427830e109a29ec409108114ee355830c8a7320ec41a86ab2b4e220a295c44900f9147621c84170035143643a887308923442282c3b901b1123e7aa8dd882af22940ab848e89ab18cc3148c63248a135426392c689f316fc74444ed89da13e227ed23300d6000a27cc05d16d113b65ad878b01dd13a61f184bf035a05821fbc3f70aed0e7e005839e89cb10b4189c4190549033635380cc825f04bc18944d18a2a14f2009c6b100250b2623982c880b34a3c02c44c9914e1a5219ac6d10669131e03b8fb88983194434f44a78ca21bba252c6510d41127e328869a80431944010418b8ca2062a24cc6510d311256328854a812719d4049448d8ce2024a0c1c1830125061e0c38092891715d404944878a86024a242c681012511ee342809288e31a24049444b8cce024a0bcc179012505fe0bf8092830b061404944498d0e024a21cc6df012510c63678092885b1b2c049442b8d92024a212c67f0125107e33d8092883719e404944198a8e024a20bc6db0125104e29c809288231524049440f8a82024a205cc3f012510262ec809287f7174c04943f590be00747f743eb90be0074432429387620a4a084c3af02110ce6418833885930f3416443e7907e173a1f2c0a11ee10f6eac3896a81530cac05443d1918e41321e7c8552a1d0f1e1e68eaa877f0074505404da78e01321d6c07b16350e9e0168a38874303cc45a426b81e624fa0e6c26b03990e6e42c8ac2806300c44b6438f88f642221b9ce710cb10d9e1ec8770868b17445644341805e26fa19fc34319110cd62e88972863f0f0c73343098b9a36ca17ec55d23f90bde1eb921683f319040fc42ef8baa53ba174c47524d90b964d9815a85030b0c140420380ba080a16ed3f502bd0b56942811485a3571411c42cfaa96049a160d44f017d0afeaa480f0857b4ffc0d442b3899e4eba014c02902e50ab6352810521310aa6a938dc4854b19bc04942978ce6024a132c6770125071e092829b278e23ec36e800b04ca0bbc14b82fd060a071c0794297824a) (ReplayFast.packedGroup 6 0x1c042ce88292a4e07a6167877916cd06d60018255076213b45b7832300ae117c45487590fae0b3c41487790b121d845b341a390ca28ac6778feb146a3bcc66c84650662389457d84030fae0bac41488bb0b3a24bc380819103d1039e191839d16c613b45b788bd097e078450f850d10ae2d62063c2550762031c5b68d110006015c14485a90ac60b3c3c2874b0581031e12a83b103462d8c00184ed16de0c8c02b885310ca28ac51a8cef1de606f406382cf000609541d884ed16de217c02b82890f0a1de41608b6701ce12bc24d8921036906f64418e8d0df106d635286ab09ed039e19180e72446117c62b9526834709541d8800309da2dbc02b828909fa231c0fe845f095600745b6886501cf28ac67789012055015e02b82c101ce1e1416740e7837a01740738003051206f4147812b00ae03bc16087a5057a068c0da82be8347000c14481bd051e0a8c15e81a302be04ac077801d0756015c19187a504aa1ee47fe81f701ee143c1638a49110e10a42178a3d04724cfc23d816e858f1a943558d5d08f60a948b0860883470a8c0af80e700060a240de828f0256015c191825501de007416087a5034622c415e81b501e218dc3d283ab0f723ff40fb850f07e506d664b8a3113e63d642f385ef106e0d5c3a341a38546057c0018289037a0a3c09580ef06461e9412a83ab00ba1ee47fe82bd03ee0f2422081a30a1e10a42e68239149244fc35281b504a10a8e0de8ffd05120eac0018057058206f407780e706460a3c035839d118e0b1c15185cd03fa04ac0938441088e08e48bd899f06161c9c2ce8f170ede012c0618fb50a610c2e385882c85470c8c1ce85cd00d607f40938e3524a64bec0ee8f010926173c0a5c76f0185039e1d580030512015c0de832309b6033c07388c703fa0e7432082c70eae173487a807c81cf06f402e83ab00060a2402b81bd04aa0c8c06784db051e04ac00e87a5057a0c2c31b814b1ffa01e40fb80f70a1e182444380e708f5052e02b83ab00060a240de80cf061618dc2e882a3103e204c15e815f09b61a94355837f02962b8c7fe847b0549052e31b85d10c5e336c26b89fb00fa052c551437f93ca047c315430b851206f418581f71ff90c2e14481bd00060a3c00e83ab0256057c15e830b0f4a0b6422f83f28617094415182bd0756000c14481bd04aa0c8c147812b0f4a10a42578a490f72143a151c2bd00060a240de825502be0a3c0958127003a1e9415184291f9628c45158a3519f633bc779830b022a0944444845f06fe35b430c81e11bf10c2e1448057037a033c2e684db0c6e182416dc0f71ff90a8e0018289037a0c8c1e48ffc851f0c8c6e688bd0be90a2612a92330a9203ba116c11502be094478786fe840b04ac093813f02be0944a1d4143a67e050a0dec05703d9063e390815e82df05fc7d781b3081603a4208809280af153c02b40a191a207dc22082d880af1ed412a80ef075e036402b81f72261015e3de80a102de04f4095801d01de015c3d283ab031e28f46ac917b10c608e42148576831f1ef4050816f027a057c095801d027e0af412a80ef0652015c00183ab1fd606f418b801b031e0c2425c820508ca225411c420582be221c35282510d5644c4204817982f212320c7c7a508be22a444388851b2e08e435587dd10d6237c2178b0b2712258c898892b129e28c4102818f12be26a41b141bd82be007425f84bd0b9a0b6c22f88a9110e117435282510d56068c0dac409091905be3de812b0142007409f82bd04aa03bc1d780d900ae1e9400183ab03fa05bc00d8317037a28f411684b508be06d2116c3ab0f4a03bc3de801d014204ac12a83af01b207f402b816f0036000c18b81bd147a04fc15e8895047211940da41bd9ab245ec4318239085211d425a41b5910a1f5c3ec91f3018505be12a80ef075e03640fe87bd0256028400e813f057a0ca402b87a5000609e40da816f037a10a47e58a3114563adc67787bf22624bec0d1823908ca258c12f91a9229a365c35288dd03be33940828c41072106f689883ab04aa03bc1d780d903fa000c02b80a1057a04fc3de801d025605bc25a809d0f4a560451e81bd0c76002c99282d2837b04540de8c35141e08e4212855c837b1f6406187d70ec21d8c9fc82890e9d05be0da83290f4a117c45481dd047245ec2178b0b2712258c51e8a49146222146cb91a9229a257c3eb886b11be030c898892b129e17e40c78205022a0d8c35d89a8814302843e385d48143015c0de80030756028419187c91162504a050c12b00ae06f40d3825501de0ebc06c87a500060eac09f80a102be3ecc51a8ef302de1a94106cd2b024d05be02b81bd1f560a2a0b6c1f11e6a048c16d961f03bd02860fe88b3097a0c2418b86d90e4e159c2db40578f4a095400185710f6a0a3c0d384ed07620ca41d780d90baa007409580a10dae22cc09382c71e1a0afc2df87fd113a117c23c8239085e21a45188a2b1eb23364202840302de05b414f830b045a045473d85e71df624e426e820d074e0a8c02b430b8b0e1e8a163c31d05b655ea050c25509da0ec409583af01b204fc0ad81a70ae202840af8fb3146a3bcc09391cd022a1c3415080f10ba218dc9a0805b0c562b8c2cb85112baa1e8c10d8aea8543169c7d98a351de628c47ac8a330b7e34acb488a050bce31a477d87010d5a))))) (q (q (q (ReplayFast.packedGroup 6 0x45412a832905420b063f280c28543141c1ff829f87021d7201fc8c7083e4e8c2b988a88013031c0068009015a04aa004c103001a201c12a80c701de0a2409c805d057a0a7c11c82a102be045435d85c502b600fc67d86e1001228f45218d59139a4cfc77983f5079e0f743d78fa28543003402b828900060eac372806b081a0f8201fca3f022a1aec42a815f1fd600fa14fc0c70206045412a80ef001a017415e86bb04a5040e006805d00060034063805705120eac14a80c3053e040c16081758ede049a081c63b00d6231c0fe82950646488c0ba89d907a23e147d6800b05a618bc27481030a350a7e06383ab00060a2402b800d057a0c8c077825505420a7a165c4110f350a7e191829f10510a86056815f02561f5c7c287e92a7a07c40918239115212d421482a103be061435581f285431a940f9429f815a04ac19180ef22ea0a7c03c85af054208e4a9e87d720cd0a8619188a920ce3e1440c8c56853f45d467088190f350a56191826d05173284a9b8cf71e5d09b619181fd0dca231c035922d07a2549c7d686d50b8d08d68d984a8838750f411140118812174a006c0c7001a004476b815e829f07a420792bd01260a940eb826c80230034063801115fe03c2008c011057a031c09f8235001a049c12a8177029e000c12a80c7024e03bc0bb8471089201f42f2832900ae07a4111823908ca216c145829f0386402c06782948387031c02b8255024e05dc224847100fa07a41118239038630d214aca3f147a3d644bb85ef06aa100a145c05700060eb411f81ca84470ac4a2688a9089653d20e1c255018e049c0bb844908e201f402b85e50fae1e6c3ce9411059643040e5417790b21aac2df8d2b13c627844ef8f59139a33bc2f38653110604bc27184dd0afe426a0a7c235001a015c00185e50dea49e40f485b910f6344422a840f0ade4af417e95f909f501fe20c88a8804f049c3ba813e802300340638057004e030c5348010804f229c06382228023069c063823910ba003402b84c9057e049c2df88a704aa03bc194966f017e0dec250824a801b031c09f81cb001a004406380570512000c1d5814f05aa030c0d38127027e05dc08a802706d207c403f8ed502bd01fe0c0847911661b6425c92fb29e61d2a013c18108f21e6c299802700fd060615a87ff0f3905de0bb870d07aa40e20bbc47911da069c4a888a1268e0da42dc81f10246223c0bb807d145a1e8490c841d03022bac27884990add053e006801108f2015c00182150fee0d1c7d5870d212900460068721018e04fc095801d001a004405f8235031e053c3d68003042a03bc11c917b13c2069c093815b051204e40af820503860afc2d082a0831f04ac0778239085e4b9c0d3414f818e0a2c0018215031e031c077823922f627840d38127051204e400191cd022a070c15f85bf029d070e1a28ad6829f169c5158cd91462257c7ac80ef047245ec4f0842f02b628a477d814f0e02070c4d7428b80ae3b6211ac0c70515004606381270f0204fa006c0c7027e015c1448003057a004400687d70fb2030c0f681718f361d2ca08817120164b1a0b8c641068a180c805850a801b031c12a80ef057a0a240088127027e015c00183ab0eea07b43c0800c80d308d41318294801b030c095953d04720074194815b054600cc04682e1110607cc8a18a3f147a10d421b87ab139a1fd4034892b0019023611a82630af900364d680c305c2021c08a85c50ca6195449c84cd0a6a2414046800d02e1021e31d800b010d0b8635286bb022a18ec043d3c70bbe021a16ac31d087e3f9a151c1fd032e22a4151843f2bf90a8e0fe858d03c6103c97d816f00f9078ea4092190036102c21882a4832f106426392190be5004602b80c701de04ac15e815f00060954144801d054604541d58011032e1aac0f186a5027e049c3ba80c32a7a08e4163c03305021fe4454801b03e2048c0c281de850300cc947879b0832104420788a9003608be97d801e83c71aac3eb88810f361e7420c8411081e0a7c35e823900b222a41a59294832f04fc093815f0b4e04ac00e815b00c506463ee82e0825f17847f582e11105018e03186fd265a27844ef87dd0fb635646778745192e3fac4494063a2320fd2008c13d02be04ac00e832904f207841638063086e0fd40f18191032e28c45198a2b1eb2257c75c8cef19b226341b18afb047200440f988870fae117c25c879b25f614cc32b840e8023087c09f8cef0bc2045409385a70d561ad4204808f12b204bc00888110eea07b43eb875301861e6c8f19410802333bc2f086b511ba250443586ab043e1e9c14080bf045e24b400890c90bdd0b1e0af812b027e056c09c82c70d6e1ad447a87dd08d613fc3d587ad135d0b1e0af801d027e04e41678a431de60b1a167c5e11fd6220c3ed88f482eb15047b580ed02e90b1e09f81271a56057a151c13f024e1ac469589e113be35646778d3b198107a63fc85c0836b06d43cd40c7859e031c3c59206818f0b3c2ec81e90512000c063842907560c8c1ce8057054644cc79742a38fde0b520f4c255076207a2147c79b0fa206d6207807c828305043cd41a3801620f2073ccef1d6a3e0446f40c787be000c12a83b109da2dbc02b828902720eac19180c7073a2d8c073801d16da21945158a3519de3bcc11481a316b206d425a8f3503c2) (ReplayFast.packedGroup 6 0x70e0ca80ef01ce011c179812f035e06540d4885904a2045407387bd0e72057c0ad844308e628841a1930b10f601640b48f7f0fae14e407886d3057d04be0ca8047053e06ba073c0471bcd02be51e827e808f011c23780ae81731aec42c884525a20e546878a1d14360bc405c852707fa039a057c04706264174057411d917a1152057c0ad008f06540f6804703520dec2ea824b1a22110c2af83a8808f065457780f103da1ce409f885f13261ef40af8047018611340a28127038a05dc0e1404783da264c023819504a22bbc0788115015e051409794dd024d02be43f81ed1326011c577819504a2057c0788739022a04fc08e80ef015e216483885790b4902be4c980ae88930654229824a86032164180412f808e0654078825102be045409f89c719f628fc6e98239025e070a180c6bb0601011e02388bd1b4e1122237c8bd1b4d1126224804720ba02b222bc1f508fa12f222ac50d0f9e37342958dee88930c4c023441d915212ea206c9b9138630f4474806f2422093410f80b6862722f43f287b72445011e18995a115de02f40ca861b028a03c476b815f0626114c12581a9027e049c0bb804686273b5c18982f2820703c419480d901fa040c28a80812896087c11c8ec908ca289a179c195081a107417981ae883b10740ca840d0352057c09f814515de03c40d781b5053d10766f3840d832a06a40af813f15de107430d80c3081a0bcc11c885b024e568c057440d881a10760ca813f050e2bbc0ca81a902be04fc0f687bd201645f47b593c7083a14ac28e85fc883b051407881b582ee049a0cac1b5032a0e1e4538da68627229c1894195832a02f2189ce7f137a1c342584195836a18948eb88a70fee4c840ca801a84ab0f640fb80f502cd06d60da8bb1036a4292118c4f3091506d620e84972b42123a057c7bd053e113428681b50a5611c443787a9063a08c4a088e0b081602ba0dac7bd0a1a113414f8957070e344422a84570936103c0da92bd299651c4ab782550625019611486f90df6127403288f4888f138c2f7441d892e111c577841c853f1ef414f852b0892112a223ced709322f9c2238bbd16d2125c3de83d521ee21145a7846f0005126624784970f7a11bc24c86ab0006125c3de844710b2211450d8cef11061f5c76e879a89333b5c24ac78b1749116e22987bd12ae4af422d855f093d08061de8200815f1e6ca6594710b3202bc132446f889a4ea21c3c2f307961ef486189571a22115424d94a1251a0e1a226cdc50c361fe42cf43a39ce20e8a225c2230832131a223ca9f092d10760e19612881b186c05e44059ce2421a201c4090a3a0fba097c8591fd604bc1fe80b8866316fc13e403d90b6453403789ab0662119401e43ef862612340c2801a808f10240238c492a0a21041f78d6e87ff2e4c5c58f6317110fcea4f940287df102420884d109b1070e0e1829f88860fbc975829f0815070e2388449187601f415881c287df110c43d92eb0b46104420c8797069622a48f241a1a896210428a81a087c35504014406780ce0da4037427f90b20df435d8e731bee0bc422f88e51cb609fa1efcb5d0b7a2d7a1eec5bf2001072642c8b5d16be1aec0e442ed866a18cc2e88ac4822f233c08b41b98d5a06e437d41179226237c08b82ec842f1aa410b4031a9ba130c01843d58d5616fc42c8a1d143628941ca8d01139a33bc47f8ef31bda179c32982f11222131456840b98b7e340405c43c98b7e34b469843b18b7a1ac44448113111619a441a85851fda1d2432e40b9939a17a405c8ca285cb0b9452f43af9ae229ca1d6d23516c90e9e0c2843109190e465de8b690bda2cca1c0c409085618a21b4c20b04b50d5e218801a8617122c24641138d8a044c0f341b5987606d214fc17f1f5d0606205859a808706043fb829f18a24a3c02142fd8b1e1252175c7e5228a512a170cbe30f0a2e9216bc6290a2a512a166c40f0126002600481851f090b062268aec857f283c44186ab178d0af624385f0854334c46fb8bc68493046c124860309a6439214fc3470fee4252144c5d12719028e0518b7c84c307f4320875684ab20fc1308e14826309bc09842178d5a237a0cfd141162611bc38141878b6200941a59069194a0adc0cf84410b2240ec393417d804a41a465280790929040e8288628818f579c502409b80fa54741ba810b02f9015e1209043013500fe055837502020fbc6b7403380b230da006c43d03d200cc454801b030a3c0a004c17f059641a40c3400380ae031c081803f04a200240d382bd022a003412a812700061f5c05687e5003a030c4418507147e33ec4fb829f0c31015e001803f0012069c0638127106e20c40818251057a045400687d7110628fc67d8e390581000e0068057000600fc1918378816b02d4743403f8012069c08180c7022a003412a80ef0652015c1448003075607f4372806b0956007401f858d084a106c16b82cd057e16f410b91c10f423154a08819b0ea602fa10bc4db0ea6033a01fc00d0006015c91680c7001a0eac00182890dca07f400481a700d612ac09580ef007e4bec11c917b147a507c00e845f118e015c15e87d7060a223400d86a503aa1c948108297042e5044150819b0e9602fa150c7d7018e00341d5800305121b940fe8009034e01ac255812b01de00fc97d823922f627d400e81270206)) (q (ReplayFast.packedGroup 6 0x2d4a189c5d1056202e4454841706250d4e3d8887885d73144275879c8127106c04983ef0822103c15a82ea81270fec20d82a480ff0fec05c82b100fe024a158c33701724beca7a842105620d2c03e841108f6024a1a4c337017254e219bc4850f720b32060c01d01810cc63528264864f02e4210911f11521474189c41904c90bce28e826485d70d2c85e42e783ce286a15fc03720b90aa646382f904c24bea05ac8c71f0a209441385b101690a7e12680b6806f00dc02e81ec853b1fb445892228397011c5d74037839600da14acb8d1da22dda140c5d722fa0d2c005801b0c5604a415b93a684ff1aec4704037806e55520dac1e90d4500de13f8561006e011c5f881b5052a2fd20dac04717ea072405240378ac209fc0da803703da0a0414ac845143a356464b83230f4a54dc0f485b51e5d0a060f6803700120feca9481c90516106c3c28ba116e6211400e8329118e0c8c50e8a1b1ab230f44318ab108520be45928c8708be12ec2ae81fb1ffa396213fc0470ac209fc5f88bf717ea0c8c14a8be30d560a04422429580120a545e492f105150a56023801d118e2fd40e4952916fa1aec42289c5143610a452782f911c22cba13fc56104fe080c602427f84fe2112145c6330bae1f94650917d1e124d4400581290c5509fe00e8037036a28746ac8dd71fde28947798a1b187a33bc8bd856104fe0a2c5438b9717ce3b44355958717020bc4384827b0452237a145c27f143a35641918fb305071e941454281803a28947798a1b19de28746ac8fb30f4a06f213fca1d1ab207b400e81c910c1079e00e8a4f19de171435d8a0f1b1239cc178865c83931e943f2922c8337007c00d4179886205e20cac5830cb9052e2d881fb032902d618d801a809700744b0400983da002405f824b0096000c00481e6809701740048127017e052c023804b001206a407880cf025603bc05f81c9028a0ca413f80b5033616ec14083e30fca338c14a9145049a1e946318c97047228c475b806e850306a409380f1017e036407e80e11e72103417582388337011c00e80bf0256179c8e08f59033628c47849145053a06c205ac047003a04ac0af811501ca16f405a427f824e071405f41578cc64db2072c25118fe0452004c0e50012000c0ab827f16c9055e004800302ae09fe1dd952920b90026023801d0096201c13f8a7f17ea2f8c5b28ba7108a45fc50e8a1b144a2e4c6808d59214e33bc61e8ef310ca218402e8429086a1e9439b8bf709c649941ca822907aa17bc00480e126da23d41498b7c84ff017482e801d0096211450e8d5902ae201c01b917b05c21e145d88b8910c20f5412ec7a50fca0a02041c8c703fa3afc9cd839f00a9012e04180bf0096092e0ba80c28227007421b80e309cd02e60bf8ffd0011020e82e804b80ba044c0d480bf0172049c06781c9000605141258173008e03bc19487e50256231c0fe832307c601ac17c952b07a2143c41688a90106167411c804b22f6259c4cf83890a62093428085808497049c3c480be839307240934113808206d408987e501720074463856105f2488c2148c5c8083011c0204243908a0b9405d8a1c83a310ac204862a8227000c08e83ba817301740238113017204ac05f80ef01e2036407087e5024e079c001878902e6231c7849223228a4f1c3d28c6303a1079e09380bf039354a40e2c78902e502e605c80e59bc22ee205cc047036a039400181130fca02e45fa8b2f1ace03842f68845085e28745c98d010a3e1f4450290850b1a10ac20482a50822060205cc113036a039401b80b90f0a2c9205cc01d01c2000c4228a1d1a0235646ca8a051fde102442083271d921cf405c85c309c217ba0dacb6502af1e145ad4113808e055c089812b017e03bc07880d9022a051446387e5015a05cc1919223105a3ff406785b103f6065481e8238832b110420e4113808e055c0018113032a2ee45e08845143a45ec5c580d10f0e2d0a0cac0470226055c00181b514fe2fd40ca8bf6836b055c01b801d118e000c4228a1d1ab21f942b084cb244500de02380368227055c0018a5f16ca2dbc5ae8b1f16be0f7c5ab810f108a044c0f38a1b03921a9461e835916b21f943e8858d118e0a04410820e832b2cbc5e48b7d0b7a043c2ee415781ca02fc08e812f815a05ca08ec8c706460f2c22b82a881cf06142ba8e690b190396a948560803b0074023ced7008d02e607082e6808f2bbc02340ad8f12049a023c0b9008e02b414f8352815b02e4023811d01ca02b409f81a901e2057c07381b5028904762298ea90891011e02380e581720cdc0ca40b995de03941c380e5017203c4073814502be06a4056813f036a04ba072c0b9008f011c0568de6817306540e281951ac2065408e819500ba011c68d824302ae065407280b88487011c5f187871691055e0ca8349117a039c0018047009e211450e8d010f6e3f141ff40e781ce0cdc0738157038b22f4023835b038a09720abc0e701ca039c12581570486011c8708d1b2ad659a4854424b8486039c6b0805d049603940238d1b008e55ac05cc047009e2d645c68b8b077602e2125c11d01cd090e05680e6838727bc4ea40e7832a070c22481a901ce0a0c121823b27ce03541e1833b08a6057c4ab83710a5603c422d85bf06624c1a0e1c0e7032a011c0e188a706f6092c0e2c90b1a21) (q (ReplayFast.packedGroup 6 0x1f5c27c89e0856b1ed4204827708524bec27b82cd043e15a43a94277881202e429a8faf082e147413b88a90fd63f1a018c7b50646057c0ad873902ae045412885bd056a28fc52184711eb233ec779832d065e3a1c6f68030856b0df41f682b5037a03044ef430b825603bc05b823914f206fa059c07f016e1ce40598bc307522fb45498b6f22fe21145ce8a1d144a34046ac90a71de60efc1f582c50852084e40387370aae156437c85e70d4a16ec2df8534816701fc05b8807061603441098845143a286c6808cef075e02cc5f28b6307a22f1ca49833106722dec1afc7b505690ce64228a1b149e33bc27e8a1d1ab20fd46ca835f09a20ce430943319a0238f405d42b588e60ad2059c07f04260c2c0688323016e0cc44228a1d1a020ebc5128ef31436293c61e8cef1ab2201c3da83d5071e0f7c1cf84c3016610741d882f10706138a1c7c0b907d606f421486a51f5e102c29a433180fe0c2c0688845016e11cc50d8cef100e1ed41ea82b5833602e43eb953911d6114c207840b0661084e185807f01a2123453d83d116c62f9405b88070f6a211450d8cef187a055c5bd832906be09ec10985bf0486244489e84ba8427182c20480b90a16117c0cd87eb0a3a100c29c8534833702e4475879d0f360a3c16582b5083211040cd41578f6a11cc1c781572b32084c29b92fa891b0c8c05b848d1089121e204838f02ae566497d84870a2213c426c448d944a3bcc50d8cef100e1ed41ea8409017206f43528535091a14e6132855f25f5055e2398a8502ad14d605c805184ca104420c834b00a10c2e03f90bf016d01fe03f80b701de0c2c293c0c3098b05cc3be8126848b1ed42298245086d0c2e0d482bf0646057c095823922f628f41858115084314d4660430b84720a662e887b5152e3dac2a084f50a4e1b8c35286ab08f60c2a03fc29904ae0a64027807f066f2f943bd8b4880ff02dc4228539143633bc3da842107f601fc19b844b08f601f2210c6ab0f6a34c42298245898a117c3eb87d100b2091480b9073069611042104539972a1dec59f42bf8f6a0afc2a0834a85330a6400ac01516cd0a6614c838a8a6b1f5c1e5c7b506f10e2e1ef877903950a6605b817b053213cc1a582bf8f6a21047b5810085332a5c05b417ba2fe2e54097c779171102861a18473079602847b585410202553c07680d30e9605ec27a86e2816f017414c82bf035212c415f80bf025e14d415f9529028a12c4463838b016e045214cc2bf049507e63e88298826f4b1c0fe826125f601f40fc8137157114d60a582388a6311cc0fe8261079a1c7a1c5c2bf01de12c41c58008816f0afc09580ef22f6259c00484b10c661744a948145135601bc082824d0c5602dc0058ec11c321d0a1c5c329064604ac8bd846512ce0e241c58c87049a041406c80b70c820984abd9063265d14b62398ee282eb0fec20d83a709ca05d400d414b8fca231c1919223105a052c7fe452b883601fa1fcc8c7258e0c8421f83f8896307b402e80ad815a07b224dc49b2b0e11d61fa8708815b0afc056811504a206a4077812b001211d4125c24b017d11d63aa831304720d261a482b1900e325c5158cef086e131422f8101056217140a643498eaa201c05f812b02b61e9412e87e50b8a1e6c299844313aa27344db8cfb147a28d4178845307ea0d4c50085850fc50c4e0d480ef0256094c027952902890a7e1f68c97145633bc21b84c508be040415885c509620ca4060422f87f60d22056c0ad03d905d615a906d0822318a081c2670ff611d415a91d2815b0afc00480bf02ea030c0d48103053e08e43f28ca1062624840569145115205f40b9832322fa54dc1179350853f0afc07780bf025645ec4b38b0b1462257c65a8aa7043e05cca948145053e01ba081c0bf015a040c0b94527825645ec51e825f04a6117cacc8144871f0d0c9af838f21b906764f18a3f0a120bc40ce88df09421bf20a6c98d11fe0704224401fa6da05343b48f9726de4d44454801e82070c8c141401d803a040a032c01d00c9149600e85e0859f007416740c7803a031a031c01d00c5109e00e8426837b00740de4205803a362a023c0470409147e00e8542831f011c0c744f9803a13e2260c0470981129602384a485270074149449d803a12721cac01d0729089e00e82268a37007462d450f803a3baa286c01d23b509ee00e827a8a1700742924509803a335a27ec01d1ce513ee00e948c89ef00746c643bf808e0efa0f9c04703e50636023818c85e3007417844eb803a227a273c04728f1138e00e898489c3011ca0944db808e337a26bc01d2305134600e91e8899b007427344cb803a1422264c01d2089131600e89288987011c9e244bf808e515a25ec047274512ee00e8918896b00748ec40b3808e02ca258c01d1e4d12be00e91e68957007452844a9803a235a250c01d1529127e00e8744893700746eb4499803a328a24bc01d0a590fc600e83f0845300741144471803a1b4a237c01d1271117600e892c88b700747f54455803a3e021c2c01d0709114e00e8882889b00744424449803a1952221c01d0ca510de00e8886827b011c09e441d808e2e12095c047025510360238b3687fb011c5e043ef808e300a1efc04717f90f460238bea8753011c605439f808e2f421c3c04708b90dee00e886086e30074434435b808e) (ReplayFast.packedGroup 6 0x17e00983ab000603bc06c83b902e60c8c0af812b01ce0b4414c80f10152087c645404d8162019406181a901de004c001804d0272057c095837d150a08e402f873b22f609e42338469147a0f0428488bb12e101360d48a85012a08e4026805e816301941254095824a2a14058823880cb00540098065077a025459840e788e6121a05bc7b51f0a20a204ac013077a01fe3bc8b2480cb00540098003150a049405b80950272039c1dd804d05ba0e2c403806517fe2e545dd84db0e761aac2df807e80cb04bc8bd8a3d0ef22ec43878c8522f628f44f08cd509420192026c29b278e0c8c092851d0c62042473885970a221624079882911a2122c026410985364f1c092851d0c622b8c19195990a220a9400d93ab00e605b2073c3ad0026002404a83bd165e1db459840958026000c1d5812522822a140cf87030b2a39c489780f3012a02dc28e83c70036130419184bd1e6902de0018ab701620eec5ac401380ba004a052cb8b164600d62df8ec2802705ec0738159026e0f7401a81a916de2f4c5e18b8700262ce46498bb1021e04244e18617124614a4100403582f604dc0ac814d0eaa039c4038013035a03bc06c80f1022a00d40a24013830a053400980b7042202920d6c84505ce0f7408a8b5f16523b0c5d940e9823a231c0fe83cd273603a404f847d0242115c25c920b064206b41b9838681d3549c00d87630ec216c41378513104a553c46880e9241505ee05b814d02f354a40524137829a02dc20081590026231c0bc81f5026e05ec0c2855108ee4bec2ad41a596e245fc5ab4185816e004c162814c82f704740524137826e0b120acc013029a02dc0ac82cd0aa202920acc159118e248400d89270946380458382b3227105664638921080217440bd952700362aec4da876306362c1c17a910302b213820bdc6330ba2231c0fa86d50e4a18ac96381c303b256ea09bc2a90426015409b414d80260614061817b016e049c0a68551045106160c2801502f6039c0098807034a0e2c0bc8845143a286c527822b046a09145638a6b06622e7a122ca7301762eca115c0b70aa2211450d8cef00aa04dc23b855103ea231c3da824507f208ac723413783ea231c298826107a604da11aca8317760cc45e54213918e190429882a903fa098402a92fb026e54443e58321046a006a0d2c17b01ce004c0bc8477042606941c58807108a28745128d9d00023e6405dcd01017508ae23b81f5118e16cc40e92fb00b212e4a9c8158834b1b540fa88c70c76048c9d0872503be16cc0d284a484271b540fa88c70c661d5c3928ea72a5d05ee0bd8239025603bc8bd89c7018606a40bc80e7002602dc093821303ea231c095917b12ce0cac06181a90daa0a5c115863b2742048c14787250b660c8c27484a4852f1b540fa88c7018606a42e886331ca21d5c39281450d1e320c3718172851f05cc02a8c831d7e0512115c0f1025634f406c4213958e04520e1c68f195505ee00a817b071506161098bfe82f3004c0a680b681cf02dc0bc801301ce0bba099c26721a1039e14781c3052e08ac0fa843108ee061407381df06960d0c099422b918e549c11581fb05e50a5e463828f03fa08ac14b841f07a6163214bc185086206dc14b881d212908ae463952704560bce4688825104e16cc676422b918e109422085730aa50846463833325f60be20e1c8c7051e10041fd841b0422070c76692fb074e22a4a93801b04560c6c0ac84b6851f102449082f30a8e0bfc1d384250fca1ed414742ff87ee0bfa179c2f3124210242158b07003606141d38265084a1634a0888d11e090bce204841b0c66478c30042ef802605e4166c2c5016d084620d83fb118e07f4810910305de24cc2b984310e9a1464108905a858b0c3c3da89d90d2105e60bc8013016e066e3da80b9032e22a40cd88eb1f0a102c1d3841f056b112c2c64277918e0c8c22b814c84af45ec51e896706561194a9e84a91fda142a0bcc179016e1ed4aac8a96837b1dec20a4179802602dc0de80c3024e05e4114c77d02e506f60de838a84271de45d841bd802606f400a41c388360fec2d8842d1ea60a9446884130af506f6295817a82f30ccc20d83fb029a05e4371414d8f6a02d203fc14d1455004e03f80b7014a004a059ca251de6286c67786ab08a60bc41ca82290cb902961878a3b0ded01fe1918013016e1f941e54013816e01fc059804f002603bc0d480f102be04ac11c815b0e72029451f8a3d14863d646ac90a71de6325c1f58429086a084a052c2390f6a057c09580c30e7214240de81450652116c08981c3014a045428f82cd1981070e2df86ab08a60bc43eb879b0a66109c22181c311e9029620480b9014a110497d828f081e1fac17940a58812029413b41bd8a120df41af85bf0d56030421b82f113be239425086fa814b14d418d851c802702cc12b80b3066e02cc00983df0ef60d6a009c07f016606f44228a1d1ab234046cc80b7014a355400983eb08520ad4162830d16be1a9435584090a690b1650e8d5907d610a41628d011aaa2894779873907ea084a15ac04f167e1decb3241bd97761dec5a140b380fe02cc0d480f101de02dc185832302be04ac061815b0e721ed40188145065206f415a811504a2147c2388453059b117c3eb819a837b201c0de8a3f147a3d6405dd0b3017506f63558453037a)))) (q (q (ReplayFast.packedGroup 6 0x20c378892500bd013e0168e77002900a601684ed034e005409c804f000600dc39c802905ca211404580b30929022e0098a1d1ab20fd45128ef317ce2eac57283cf1f66438c39b4029802a013c09c802d09da00a424a8003108a28746ac84ed093e069c1fa8a251de6286c61e917b05ca00547d987ab0e1202d416f808b0e1a26bc38085a703a62e2205ac5a111be085c37d878b02d606ec7298b728053004c0d38003108a28746ac83f5144a3bcc50d8c3d05ca04e45f38b811756090c1e78fb306522ef41f581b90c6e174401482df00b5013e00a802d09da11fc73b804f077609a42c5937b266e1d04b05404f802a00b473b813909da069c0098845143a286c8bd8a4f009e02cc5c88bc726460ab40e940b3834e211450e8d5907ea28947798a1b149e45ec1e78fb30f4a020c3538d75054e05aa041c0431719013e572832501062ef2016c02d005f004c8a8402d805a004c038802f009d01c61de80130aaa2cca017c02d000600541dd826900260eac017813d0f8607b4aab90eb1b8a4e2c60e83a100e21f5c9bc91bb099e1d2c37587a506124ad4152402d802645440178013108a28946ce8a1b187a33bc50e8d951ab200543e1802d000203040598be716f62cb45e3849f06523a5c13d851b1fd202d2059c013108a28946ce8001143630f46778a1d1ab21f0c3aa80d7016628947798e931a562dca06bc013108a286c5278c3d19de2e045998ae5179a0ca4286827b20fa065422940c1802a004c3e1802f108a28748bd80c1091d00b60288013005a013e24a8be6805b00bc0098845143a365400a87c322f603040168a1b187a33bc6ac804f01660d32027c02f002621143e18139009d03061be8ed11b8a0a545c887d7203902ee20480c081673a5c13d80ba805f00bc028c013091d00be00a802f0c36000a017c01322a2004c3e1802f108a005401b8307143a286c6ac8d9519de30f4016805101663a5c13d84950177127c1fa80ba818321041a58411159902ee25a80b481670054183834c80a3005401b8307143a36540168a251de645ec6ac873900261d545f38b81172e0fd405983290812019464b80510e6d00be00987c3005e211205bc32922f611941f8402f802a00dc1838a1d143635646ca8cef187a00b4017849f0f162e945b984b507ea116c14980b591be56c4384402f802a28748bd8d5900261d545f38b97016645f464b851d0f4a0b1a016c02d005e31b453140b1887e088c7d481808153127c26b847481430e9c272801a812b0f8c0fe82a30f8244c42c6844102dd01fe362846904bd019621a837105862512028c54d25f6325c3d2855705aa1be403e86a502fe014202fc2051aea43646d5404f943633bc0098ae5044d00c61f7878b039500a60cc86a9042e23d49328708802f0dec515898d089100569d48013802e00540098003023a00a4018804daa82141407740318026000c00a8017023a231c1d580e903fa00249cd864104c201540b3815101ee549c00d807d0b620c84520872b0b9a0e7200bc05d002e005400981790005005e00b81a9002600540019529005203bc1dc80d902be04ac3aa837d001206ac1898239150a0d2408a4017802a004c0019529077613b40098015000654a41dd83e10756013c5ac837308764c8c3f781e4802b017400980030756005401880ef002e03641dc817304ee00c41254017809a00c408a80130756000c00a805f002e015403280c3024e06a407885bd0a0e004c00183ab002e231c0fe939b005203bc3da807f138e28f484186170b261a94082819b241608e47de80d7089a1f5c3cd8419003639c40ef407f82b604ac403917b0662066c11c4065918e07f49cd864104c205440b3801b01ee16c48d988d12a15017e00a81fd002e004c00183ab0012190402a815102ce0b6c05a4031802a004c00183ab00be0f8413b80310759017e0188b67002a004c00b877b005100c600a8013077a0eec00b8b3100260eec00183ab04ee004c1de83bb00be005e46383230026000c03582f903fa005c7384015809a004c0018015025603bc0d480c302be0454128807f01b20ee40b98065012a03c4203803104710256191812b012a45ec15f8238812b04540af81a9025628f4210406581de004c0618003001202fc3b780bf0bca056c09580650e5a0cac8bd842f0996278451e8437070a23dc1ed8991146206244f9895f08de172446782250e8e0d8c06e835280ff0254026801504a2045406181a901de004c0018127098a030c283813902be04ac03f80f10b7a17fc01884fb092e0d54071823908d2119c47a850e812b0054125406584721cb41be8807045e0a7c2e280c10f5e1ec451583f509360fac0ce835108dd005600a8013077a019400983ab00060eec82e804d00fe064c04a87b5064611cc1bc8f85024207c49bc8165051a1d3204ad05d0026000c1dd807f217d020e68083af017501fe05083230f6a2a5c2a0874d1ed613d4aa780ed047e04043718ab7057209ac7c28cd3016d0136026807f01de004c00183ab010603641dc817304ee092a03fc04d0026000c1d5808307c201fc5b382770eda2d9203fc013075601340018083077a019603f8b3080bf1db4597404d8026000c03280ef0162013406c83b902e6055c03281a902be02c4026805f025603bc00980d9077205cc16881b114623d64859829901e1) (ReplayFast.packedGroup 6 0x94c3eb8dc50289008e095917b12ce0c1c0a2953d04b201ba008c051000e0074008817500964bec0118197036a22a415a855c8047012c97d87c1226216340fd817f036605bc01140118002004408a80070eaa007400981a9027e03bc09581af047209e4195917b12ce28f403f91a90a36023c4358949125600b40a282531356019c01e860d08de25e2016cdc5271609a4016801880230144003801d0dea004c00081a901de04ac3058011035e08e418382570289014600981ec8097107c3df840f032e078a011cfaf2332008c062911f01410046215801100f6131c3e08411083222a405840358352114c0f98a3d085227349b6816909310046204842b0b1a00442fd401d80020074014c1730002004c09f878f024d007e85a801e804f03841f584cd146220ec7ac8c2c803b00040af812b005203c400380ad0e72004c0d4813f01de056c00e811504a200ac0a2832901ca147c089847108d611b416780630a1e10d4477401d800e02b4000815f005203c4009813d035204fc0778307028a009c01a812702ee102400e4035800204ac0778013035254f411c813f024e05dc1f181030806147416387a50612117c27f402781de1f5c78493c7004d00a60008013027e049c014802f8f1e05ca014c00102be004c09f80ad000e049c0d480ef025600a408a8251072600040778013015a001c01482510352057c08a802b028a049c09f802f01b2043c69589e313be3adc67d9263201e4a1a017c00101de004c09581a9027e169c0ad81391a56018c4f089df1ab233bc1fa82ce805704ac7688dc504721f5c1044029868a057c09f81270b4e06a40958307028a009ca9e823901761aac5738db708a5009e09587d7228a1d8c631824d047205240374015865610bc26640078002030c00980268003001c00088150029001e014802f000e000c00a83bb08c601c2010c64103fa0f34164843b0bc609bc0804007800e0142004c3cd03fa35dc1b982c908764bec137841f2a9e102c15e40078012004c010802b14be2da45b78b5f163e211450d8cef149e146c00392d10d761b04086827f05e22392003c01316d22d7c58f8845143633bc28d8a4f187a297c00a827900021d5400c8b570a4a11540878359011e23745ac894916b6140c0038c87071a117c126825b21d63eec1058707095e1a940498b5c8057004c15d8021002a0024009802b006a211450d8a4f00961e2c5b98b2504fe2e82025cbcd166609fc5c0403586fa09a46e2938b15021f5c082917f07360a52015c015000200d400c804b02ea00aa025d17f08c10066134938b183a440454090eb2376006492e843104c900d600a800100262a1c5e68b33108a45fc50e8a1b172e35646ca8cef187a293c7688b810652043c13d895d05263fa40329287049a3eec22986c311be1c244be817517790086009915100260aec00a800908c6008401a82e5108a1e2c05a8b72806f0d140468933258e1f0480540358042005401b800122fe0254230402da6f23452010c0150eaa004c5e688451436079c0098015006e45fc5cb8095000100260098001002a00841d5800300120eec1f0805f12a5002600a8001060e071c13480090c660cd42e88e511ce2006ca50928d062e145496e871725c22ab438984b6804300848a5804b00d200840168cb90026123c00a800101061e2c5928035173e18cc19a85d1016e0a045c44083964200d45ba8633066a174414081a4809700848a58015000201a4041802d004232e4009848f0057211450e8d59093e28946ce8a1b19de365417280010dea09e43c58b73164a2e7c14283291fd202a426b89310056012c0a340698042452c0458021005a32e40098015000200dc052848f0c7618142ef834d0166118445480c1145633bc06491f300d21f5c9e395d51a5e114a064d5f9010d030652584291f52040c04340b5943a286c6ac8cef187a02a464b852504f6202446f86bf08a502cea9e82530fae1a942fc40a5800218ec00a803700260cd42e884df0346123c18a83e304ce203a045c0010c76005401b801308120e040e885150a2e57540d1848f00d30f8c18b8068804300b400a801300022da45c08c05011600845998035177a18cc2e880b703422e5a010c013005a2e04602808b002a00dc0008139014a5944059863b03fa0cd42e884df0bc6015445481a300ee0aac04e84230042062c064880a814b000431d813900262e040458b69002a00dc1f18605014a02ce1218bbc814b18ec0fe85d109be02dc0d182e9172d022e0098b690652005430580010dea095c5d58b9701162ccc0418bbd072221140708113086a287450d8a251a0233bc6ce8447150e1bd43fa89350096051c29785ee811710ac204863b05ad020e215801308360bb489a405f860e3dd2016c015006e0c1c0284001800200a600980308003005401681a709da000400180370e72211417280290116017c24a404f8f4a0dea014c001000600a400a802d09da21145128ef3143a45ec6ac8037034e3ecc3d2804f014a11e44d087f705d5013e00981a71f661e942e8804328861fdc7af879d10821a9410d80cb1f5647c43184001805200b42768015009e01c40d38037108a1ce450e8a2522f63674000808b00be2e445968343006a1fdc5db848911e5017e4228a1d1ab2127c0d383f5144a3bcc50d8a4f22f627347d987a50f56)) (q (ReplayFast.packedGroup 6 0x1c2b0406386b60ed420e40078002005c191800700c6231c02981cf1375018e0008031011e001c03180170756024c1918053050604cc02b80fd00fe248400d809518424e3c03d4095a78e3274094407b81fa4f1c10e8c210a3a14549a880c703ae263a031c41d076e1032003c017011e00c41d5807b000e080c00080952342018a04ac123023e51a2031c0310756024c015806307a212fc1fe84e707920142049c00104c63a42031c02b06460a0c490886d278e018c28a91450c621f5c6214063800203ac069816903aa060c79a837b085228c45158f5919b20ffc57d80a2800f018c003405f9ffa017a047c01700d2005c2b0800106764daa045c089013e2aea044c00106760e8a043cf851ffa20aa032c00106ce0c6c19080870b1a0194b1381b6810f10b41ab408380024c6cac4957d283e0c1449d407f96ea0edc593407b800218ec0fe806b0dca01ec0ee8493263616cc1ae8e3480f700042a586e480f300042048055001218dc9179361207e10e4242916100fa3e14526407180020f5c96c404f81fe0002021c0011bbe00ac01f8c1f2b4a08ec10c88d10f922af2018c043006200640348041008701c4021804f0032123c03bc0012262114414880fe80e30004021804f0b5a123a021c04f00d2006201fc001005622c46ef8043007d01be000802b278e4e54096403d80020f0c01e847d097100f6000874b2636387427884ad0fde00f4a93402180020f0c19d802b00aa00842028921032500fe139809d07ca206c70040278002100498d804700fa03ec0558101255e009c23d8607007e180c27983d91ade122c08d80d31242188c0964069808e0c3c5798ce280cf0004002829c80cb000446383d9101a07f418d83210ae612e400d81d9086205740db80f52ab5018e0008345000a0f5c31b826d01f20dfc1698e5f094d017e00083c3067641fc3f288c706ce0d94098945914824ff415c807d012e14fc3cf405b8002016c02f868b2635017e00087e5118e18cc02d92c70642290411b8705014e145438b405b8002016c2e887e50c660cd489a860122c21e7c17d876926de444c04b856314ca4c1202dc5d106460a2c49083191e5d013e0f685610032211450e8d59009e07ba012c0010fca0fec02b80490f723ff43dd931b01f611ec81f824909ca181c463906b03f6353c01282b92336539a024c00100921e7416592911ade502407d8111012d015e00087e5000a0502028c00108121f945838f09194245149a88d6f0252060c044404d800210243f286ed228a17aa025c001081608cc4b2404987f601ec242814e808f4c240004045918e07d4218820e80871fb452a403d808a0c7a01bcb39165a2c846e98b28806b00049098fb325ce1e942148541010900be00083d92426002e080800a805b02446e3800101f20e5c9fe402b92ea0002014c00100f201dc0fd84510135009e011800108360fec0fd845101f606cc30380ab0461008e00088d11b59008600083c32426095446884910e9613c40b14019a752005e000905d02aa00560de8ba90f222d32009c0030a75004600083d704820ddc07d913100ad002e63d8000801300041ec863715e1001e00080f9051211ec24282f680070d3c000c017000e205400380170016000c00081a9002a0454004804d02e637149c580190fae162c082839a801301440008015022a004c00380170016000c23181af0042002400880f0802f002c001800101de004c0038023002e09440af812b034e04fc09380470b4e1e948ae83470fee09c411c80590091008e028800b0006001c000815f00260eac09f80ef035204f400a8115005605cc0d7804d08e60d0c6bb8373297e04140a981e103ee049c2d3822d0b8a44c40f44017801639dc00140158002001c0058003002a013400b4015800e004c005800300023a0c54281ae8017002c00388150029007623f8e5a802b002c00387f7034e0004095815f002604fc00e80f1002a074c35284f913c2083200ac00b034e000400e80f10b7e001c25887390256057c009813f01de056c11c818f065645ec2178fe5037e00545188967138e2784013820701b63d6406681151cee049c0a285a10372179c26e8116803b002c00381a7000204ac0af8013027e049c2d3801d03a6010c35287a502850076000815f002604fc2588007024e169c00581a7025603bc11c832b22f600544b389e101aa473408a8e77028a3d7c00e80d91a561c04352813b12d23eaa00ecaeb0ba2069c31b89fb0622016c27a82150902495426083e700aa07dc61340178c3605ca008c0010352004c095813f0d7617140778343006a1f5c3ed84f9138e02ba005c001001600a2007c02f024d002e011801100a2001c00e800103523b440a2800b022a171435d8127002e283c51f8cfb001e0364016803701e100b65078a3f19f63d6435d90830a463a1a00bc1150d76171413c83ed0eaa004c09f80ef02561f5c3ee87db005a05c43d2803701e2005c0f580df03820fa40c8402d822a1aec2e2832901b2043c0078ccf0602273c236896f011e4a1c4a4836880170004077800700460044028801d002606a409f8ed1028a0ca413c812b0206023400593c7010e135406c80f10b7e044c0708a0501be26e44e187ab08ba23a41a08360804700440288007002600040d480ef025606bc11c917b147a008c08a86bb141e) (q (ReplayFast.packedGroup 6 0x5c463800d0fca0164019400d8016005c0ba80048017001c0088015001605140af81a9001a036400c81150026001c0088019022a094400281a9002e1d5412e82b080330244002400b803a0016003800502e608e40d4800d01b2005c00c81450016045425980248017006400585d10c6602bc00b8ffd00b50066002800b002e010c03b808b010a017a002c00b002e0c8ca948005118e48b441785b30105002e003801b02e6057c11c81a9001a036405f800b028a08841d9803100323b2c08a4031802200541d984650d562c0c51f8a3d1d6e35641c48e6f2b0e560c219824f020e1bc438e85cb12362c5a00cc04d002d002e00d800d002e01dc00c81310015006600b80770086021404485d10fde145c73c80a1012e3ff4626854509de1e7c948809c801b01740038011001a051405182390196057c00b81a9003600643558b03147a356499f94b50f4a10a43f28a9d018d00660038011003600340a280a3047206a4065815f0062006408a8f491ba500c600b87a50fca012200dc057002d003600380cb02be00840318017008602ec059952901423ddc01b9193003600349b880d7074a06a408a850108be04142754017800e005c0618526802701d467d8012805f049c0038011002a02fc7b18f5900250076051803908e64db403e80bc8033008403c4017800e092a00ac00702b5004609580078022001c00a8081002d005602080118022123c00380150032000400a806d002a004400c848f00e200c400c40158ac20046003803b002201fc42084d3000e00bc00c80a700fe15ac04f803b01a6023405b401183da00ac03d800701a2004400c8007029600741704011802a00b402580070032014c69380931da200e401d8011017207bc29a804f01523ff46e88797026a2c2426c80688047019c01140718002001a036c0070072005403b808f019201b41718d76800300ec038830f0f6a1f9417d8a9700021e6c3b48fc3184a0bf206acfc1181900ce3e8803301b6019c7fe4059830e05f2018c00700762bac00a88f3056e09bc09882c10afa00c419f401f80720164947801e818b01dc04540338fa200cc94788a901b6019c0fc40bd807214b494880bc80fb3e6c03e40918ba20352006c0b3018a0244741826f048d00060068000806700cc00040dd839e000206dc36b0001035eab680008007000c18640d599ea0002069d2d9000103361b2800081970d9c00040c998960002055c0ab0001031e6358000818b046400040c382aa0002060c80d000102f6858800081772be400040b786de000205acdb90001025e04b80008167348400040b19ade0002057ccd1000102b6ad28000815321440004005800a0002053c5ad0001029611e800081474f2400040a1a7fa000204fd41b000102769e7800081374c6c0004095aa3a0002036c06d000102464788000811f48a40004085a0fe0002040cf9f000101fe60b800080fb251c000406180c2000203bc3c3000101ce228800080cf03ec000406381f20002027cc370001010e19d800080770cf40004039887a000201bc44f000100c61b68000805f0904000402d87ae0002010c3d9000100560008021000e10f419e80152082123a010c001002a0f6400391fb067a10f41ba82af01d613c43e4874a802b07b400a8560803b00042df8007087a0cf410181ef04fa1e945158c96802b001c82e800106460cf422295372a3900460008409087a0cf419340078002001c01883ab0022005483d8091006e00744598815242609d418195e4803b00dc00380110062005483d83ab091e000404888b103fe0074036803f04e90076000833b20fe1004248401786b61e440e540158022005c0038037091e010c00a40178022123c0008011000e00e401b80170042005200bc001006e0044003803107562bc4017801700760ed43c5805d169d006e01680008023004402780310022006ca0a80070efe017454440118022001c00e8037000209049d48c170e9a0204654818d0ad6187c98d807d124e0c742418f34806f00740f640118022001c01b806703d900de05e801d80ba001a00dc001078a001c00d8001067600740e680bc80370004003833b003a4ea4000833b27823ddc00d847f11621fcc44c401796820ed45b94007800e005c247403583da00dc00040178002001c00b8035006f01dc2d64035800e07b200bd3a9000f0004047801700620eac003803720f600d41b381fd00c6011c909807f0fde549c04285b30f9201cc3a581b709e2076c075920a810b00040fe8e3100fa3eb407a920a80ff231c03f85b30f92209203fc001242638c49a7876280c700dc2b04035800200dc047803120f601546f88063002e0eac0038035032609542b080472426234403e874b1c3a13c4075808502ce16ac2564035800200c41d58561008e484c0138401006a4c6c03e8a2b010a07dc677854105b2117c15040378002001c047801700620eac1918037118e01ac02981cf105a20bca938083000a15b40fa810b1c6901ae00088c706460d9c03586e5263616cc7ea85652a4e07740db4037802e00ac0188007011e010403f8e11282a015c01b8c970f4a07ba01bc0311c2228c45158cfb19de0fcc3c28037076e2dca03fc08f000e005c01883ab00f6064c000832303de3ff407a81f7073205848be91bc80f7015c00b406988b20002003c01700d2) (ReplayFast.packedGroup 4 0x18007001e000401a8003000e0a1a001c001000e04fa000c0010016000c4638017001200140218077019a02b401488d11cb207d401e400b802e0314000c0030012005c00082c480070174003801500220014078815f0012201c0d4800b022a09442de84c9000612ac4e389e11eb20bc427e90830eca37b4290849c8017001c00881a9000a03c4004800b001a325c5188f5901a9003600b80090056011c3d2830f0fca338c00f8af28017005c004802b016a14f2004c011000e02fc00280f10012002c0678c0d001a049c7ac8a3106e210a40e288c7002e00b419186e500c2014c0fa80dd2a4e20b2006c007017e005c005812703920712005c00700ba06a400280f1001200bc0af4009800e02fc0058009001a049c02981c5118e001400b802d06460374052882d0b1a0114a93400d8012002c4638005002e0084035805500ca0304039809b0b66107c0db8431010d002e0038011002a069c0d4800501e2057c0678009022a09447438f59000500260038127017e07140288016800b001c00b80050046100404d80ab007e06a40648145008e00ac0b980270012036400581150966000411c400b802e00140118401013602ac490806e8013001c0a280950146002405891810472045428084650131001602e800b000a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470377 : (runProg 6 (evenMask 217) (s2470377,get4 s2470377 0) p2470377).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h46 h52 h58 h59 h64 h96 h100 h113 h117 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2470377 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2849,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z792,Z3820,Z792,Z792⟩,⟨Z1448,Z4162,Z1448,Z1448⟩,(R Z2164 u122 122)⟩,⟨⟨(R u7 Z286 7),Z3231,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u52 Z966 52),Z3926,(R u52 Z966 52),(R u52 Z966 52)⟩,(R u96 Z1569 96),Z2360⟩,⟨⟨Z471,Z3385,Z471,Z471⟩,⟨(R u71 Z1153 71),Z3999,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1746,(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨Z618,Z3602,Z618,Z618⟩,⟨Z1330,Z4073,Z1330,Z1330⟩,(R u7 Z1976 7),(R u52 Z2659 52)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2900,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z847,Z3861,Z847,Z847⟩,(R Z1477 u125 125),Z2203⟩,⟨⟨(R u71 Z313 71),(R (R Z3263 u123 123) u125 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1005,Z3945,Z1005,Z1005⟩,(R u96 Z1620 96),Z2380⟩,⟨⟨Z506,Z3437,Z506,Z506⟩,⟨(R u96 Z1204 96),Z4017,(R u96 Z1204 96),(R u96 Z1204 96)⟩,Z1800,Z2482⟩,⟨⟨(R u70 Z664 70),Z3654,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1370 u123 123),(R Z4103 u100 100),(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z2019,(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z886,Z3884,Z886,Z886⟩,(R u96 Z1510 96),Z2262⟩,⟨⟨(R u65 Z396 65),Z3307,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1074 6),Z3963,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1640,Z2398⟩,⟨⟨(R Z550 u44 44),Z3491,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u121 Z1252 121),(R Z4036 u100 100),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u117 Z1886 117),Z2548⟩,⟨⟨(R u7 Z700 7),Z3713,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1400 u32 32),Z4121,(R Z1400 u32 32),(R Z1400 u32 32)⟩,(R u57 Z2072 57),(R u117 Z2786 117)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R (R Z3179 u46 46) u58 58) u64 64),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z926,Z3908,Z926,Z926⟩,Z1545,Z2306⟩,⟨⟨Z437,Z3331,Z437,Z437⟩,⟨(R u7 Z1113 7),Z3981,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1701,Z2422⟩,⟨⟨Z576,Z3569,Z576,Z576⟩,⟨(R Z1293 u58 58),Z4054,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1941 70),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨Z739,Z3759,Z739,Z739⟩,⟨Z1417,Z4139,Z1417,Z1417⟩,(R u121 Z2109 121),Z2824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u52 Z2860 52),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z804 1),Z3827,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1454,Z4166,Z1454,Z1454⟩,(R Z2169 u122 122)⟩,⟨⟨(R u7 Z294 7),(R Z3235 u64 64),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z978,Z3932,Z978,Z978⟩,Z1573,Z2365⟩,⟨⟨Z478,Z3412,Z478,Z478⟩,⟨Z1163,Z4003,Z1163,Z1163⟩,Z1760,Z2465⟩,⟨⟨(R Z627 u69 69),Z3611,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1344 u59 59),(R Z4078 u100 100),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z1991 71),(R u52 Z2663 52)⟩⟩,⟨⟨⟨Z35,(R Z2908 u116 116),Z35,Z35⟩,⟨Z858,Z3868,Z858,Z858⟩,Z1481,(R Z2217 u123 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3295,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3949,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u96 Z1626 96),Z2384⟩,⟨⟨Z513,Z3445,Z513,Z513⟩,⟨(R u57 Z1220 57),Z4022,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u52 Z1809 52),Z2486⟩,⟨⟨(R u70 Z673 70),Z3665,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1374 u123 123),(R Z4107 u100 100),(R Z1374 u123 123),(R Z1374 u123 123)⟩,Z2033,Z2766⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3099 u116 116) u122 122) u123 123),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z896,Z3896,Z896,Z896⟩,Z1514,(R Z2271 u100 100)⟩,⟨⟨(R u65 Z405 65),Z3311,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1086 70),Z3967,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1653 1),Z2409⟩,⟨⟨Z554,Z3505,Z554,Z554⟩,⟨(R u121 Z1260 121),Z4040,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u117 Z1895 117),Z2586⟩,⟨⟨(R u7 Z706 7),Z3719,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1405,Z4125,Z1405,Z1405⟩,(R u57 Z2080 57),Z2791⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3183 u46 46) u58 58),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z933,Z3912,Z933,Z933⟩,Z1550,Z2313⟩,⟨⟨Z448,Z3339,Z448,Z448⟩,⟨(R u7 Z1124 7),Z3985,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1715,Z2429⟩,⟨⟨Z580,Z3575,Z580,Z580⟩,⟨Z1297,Z4059,Z1297,Z1297⟩,(R u70 Z1949 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z760 u32 32),Z3763,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1421,Z4144,Z1421,Z1421⟩,(R (R (R Z2140 u44 44) u46 46) u58 58),(R u117 Z2835 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z2883 u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z821 65),Z3835,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1459,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R u71 Z301 71),Z3246,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z989,Z3936,Z989,Z989⟩,Z1579,Z2369⟩,⟨⟨Z490,Z3422,Z490,Z490⟩,⟨(R Z1187 u32 32),Z4009,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1783,Z2470⟩,⟨⟨(R u6 Z635 6),Z3633,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1348 u59 59),Z4082,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z1999 71),(R u52 Z2667 52)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z2923 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z872,Z3876,Z872,Z872⟩,Z1490,(R Z2222 u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u96 Z3299 96),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u117 Z1039 117),(R Z3955 u100 100),(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u96 Z1630 96),Z2388⟩,⟨⟨Z522,Z3470,Z522,Z522⟩,⟨(R u57 Z1229 57),Z4026,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1821 u44 44),(R u57 Z2497 57)⟩,⟨⟨(R u70 Z679 70),Z3690,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1379,(R Z4112 u100 100),Z1379,Z1379⟩,Z2045,Z2771⟩⟩,⟨⟨⟨Z164,(R (R Z3104 u116 116) u122 122),Z164,Z164⟩,⟨Z903,Z3900,Z903,Z903⟩,(R u96 Z1519 96),Z2276⟩,⟨⟨(R u65 Z412 65),Z3320,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1095 70),Z3973,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1673 65),Z2413⟩,⟨⟨Z562,Z3522,Z562,Z562⟩,⟨Z1270,Z4045,Z1270,Z1270⟩,(R u6 Z1912 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z721 71),Z3733,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1409,Z4130,Z1409,Z1409⟩,(R u121 Z2093 121),Z2796⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3204,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z942,Z3918,Z942,Z942⟩,(R Z1559 u32 32),(R Z2325 u125 125)⟩,⟨⟨Z454,Z3372,Z454,Z454⟩,⟨(R u7 Z1130 7),(R Z3991 u100 100),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1725,Z2433⟩,⟨⟨(R Z601 u5 5),Z3581,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1312,Z4063,Z1312,Z1312⟩,Z1958,(R u52 Z2651 52)⟩,⟨⟨(R u96 Z771 96),Z3776,(R u96 Z771 96),(R u96 Z771 96)⟩,⟨Z1430,Z4149,Z1430,Z1430⟩,Z2144,Z2839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2893,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z832 65),Z3854,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1466,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R u71 Z309 71),(R (R Z3259 u123 123) u125 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1001 u116 116),Z3940,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R u96 Z1616 96),Z2376⟩,⟨⟨Z500,Z3428,Z500,Z500⟩,⟨Z1196,Z4013,Z1196,Z1196⟩,(R Z1794 u100 100),Z2474⟩,⟨⟨(R u6 Z647 6),Z3645,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1359,Z4087,Z1359,Z1359⟩,(R u71 Z2004 71),(R u117 Z2742 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z2927 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z878,Z3880,Z878,Z878⟩,(R Z1502 u32 32),Z2255⟩,⟨⟨(R u1 Z373 1),(R u96 Z3303 96),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1051 u69 69),Z3959,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u96 Z1636 96),Z2393⟩,⟨⟨Z527,Z3477,Z527,Z527⟩,⟨(R u57 Z1235 57),Z4031,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1880,Z2541⟩,⟨⟨(R u7 Z691 7),Z3707,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1389,Z4116,Z1389,Z1389⟩,(R Z2062 u100 100),(R u117 Z2782 117)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z3117 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z919,Z3904,Z919,Z919⟩,Z1525,(R Z2301 u46 46)⟩,⟨⟨Z425,Z3324,Z425,Z425⟩,⟨(R u70 Z1102 70),Z3977,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1687 u113 113),Z2418⟩,⟨⟨Z568,Z3550,Z568,Z568⟩,⟨Z1286,Z4049,Z1286,Z1286⟩,(R u6 Z1924 6),Z2606⟩,⟨⟨(R u71 Z729 71),Z3741,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u96 Z1413 96),Z4134,(R u96 Z1413 96),(R u96 Z1413 96)⟩,(R u121 Z2102 121),Z2811⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3208 u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z951,Z3922,Z951,Z951⟩,(R u96 Z1564 96),Z2356⟩,⟨⟨Z463,Z3378,Z463,Z463⟩,⟨(R u71 Z1146 71),Z3995,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1742 u100 100),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨Z610,Z3593,Z610,Z610⟩,⟨(R Z1320 u122 122),Z4068,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1968 7),(R u52 Z2655 52)⟩,⟨⟨Z778,Z3789,Z778,Z778⟩,⟨Z1440,Z4154,Z1440,Z1440⟩,Z2154,(R u117 Z2844 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2850,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z795 1),Z3823,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1450,Z4163,Z1450,Z1450⟩,(R Z2166 u122 122)⟩,⟨⟨(R u7 Z287 7),(R (R Z3232 u59 59) u64 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u52 Z967 52),Z3927,(R u52 Z967 52),(R u52 Z967 52)⟩,(R u96 Z1570 96),Z2361⟩,⟨⟨Z472,Z3386,Z472,Z472⟩,⟨(R u71 Z1155 71),Z4000,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1748,Z2462⟩,⟨⟨Z619,Z3603,Z619,Z619⟩,⟨Z1334,Z4074,Z1334,Z1334⟩,(R u7 Z1977 7),(R u52 Z2660 52)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2901,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z850,Z3862,Z850,Z850⟩,(R Z1478 u125 125),Z2205⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3291,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1006,Z3946,Z1006,Z1006⟩,(R u96 Z1621 96),Z2381⟩,⟨⟨Z507,Z3439,Z507,Z507⟩,⟨(R u96 Z1207 96),Z4018,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R u52 Z1802 52),Z2483⟩,⟨⟨(R u70 Z667 70),Z3656,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1371 u123 123),(R Z4104 u100 100),(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z2022,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3052,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z889,Z3885,Z889,Z889⟩,(R u96 Z1511 96),Z2265⟩,⟨⟨(R u65 Z399 65),(R u96 Z3308 96),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1076 6),Z3964,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1644 1),Z2399⟩,⟨⟨(R Z551 u44 44),Z3500,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u121 Z1255 121),Z4037,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1889,Z2551⟩,⟨⟨(R u7 Z701 7),Z3715,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u96 Z1402 96),Z4122,(R u96 Z1402 96),(R u96 Z1402 96)⟩,(R u57 Z2074 57),(R u117 Z2787 117)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3180 u58 58) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z928,Z3909,Z928,Z928⟩,Z1546,Z2307⟩,⟨⟨Z440,Z3333,Z440,Z440⟩,⟨(R u7 Z1118 7),Z3982,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1704,Z2424⟩,⟨⟨Z577,Z3570,Z577,Z577⟩,⟨(R Z1294 u58 58),Z4055,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1944 70),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨Z743,Z3760,Z743,Z743⟩,⟨(R u96 Z1418 96),Z4140,(R u96 Z1418 96),(R u96 Z1418 96)⟩,Z2112,(R Z2829 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2862,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z808 1),Z3829,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1455,Z4167,Z1455,Z1455⟩,Z2170⟩,⟨⟨(R u7 Z295 7),(R (R Z3236 u59 59) u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z979,Z3933,Z979,Z979⟩,Z1575,Z2366⟩,⟨⟨Z480,Z3413,Z480,Z480⟩,⟨Z1167,Z4004,Z1167,Z1167⟩,Z1763,Z2466⟩,⟨⟨(R Z628 u69 69),Z3613,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1345 u59 59),Z4079,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z1993 71),(R u52 Z2664 52)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2909,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z860,Z3873,Z860,Z860⟩,Z1486,(R Z2219 u123 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3296,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1032,Z3950,Z1032,Z1032⟩,(R u96 Z1627 96),Z2385⟩,⟨⟨Z516,Z3446,Z516,Z516⟩,⟨(R u57 Z1223 57),Z4023,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u52 Z1811 52),Z2487⟩,⟨⟨(R u70 Z674 70),Z3666,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1375,(R Z4109 u100 100),Z1375,Z1375⟩,Z2034,Z2767⟩⟩,⟨⟨⟨Z141,(R (R (R Z3100 u116 116) u122 122) u123 123),Z141,Z141⟩,⟨Z897,Z3897,Z897,Z897⟩,Z1516,(R Z2273 u100 100)⟩,⟨⟨(R u65 Z408 65),Z3317,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1089 70),Z3968,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1656 1),Z2410⟩,⟨⟨Z555,Z3509,Z555,Z555⟩,⟨(R u121 Z1261 121),Z4041,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1900 u69 69),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨(R u71 Z714 71),Z3721,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u96 Z1406 96),Z4126,(R u96 Z1406 96),(R u96 Z1406 96)⟩,(R u57 Z2081 57),Z2792⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R Z3184 u46 46) u58 58) u64 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z935,(R Z3915 u100 100),Z935,Z935⟩,Z1552,Z2315⟩,⟨⟨Z450,Z3341,Z450,Z450⟩,⟨(R u7 Z1126 7),Z3986,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1716,Z2430⟩,⟨⟨Z590,Z3577,Z590,Z590⟩,⟨Z1303,Z4060,Z1303,Z1303⟩,(R u70 Z1950 70),(R u52 Z2648 52)⟩,⟨⟨(R Z763 u32 32),Z3767,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨Z1425,Z4145,Z1425,Z1425⟩,(R (R Z2141 u44 44) u58 58),(R u117 Z2836 117)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2887,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z824 65),Z3837,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1460,(R Z2192 u44 44)⟩,⟨⟨(R u71 Z302 71),Z3247,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z998,Z3937,Z998,Z998⟩,Z1586,Z2371⟩,⟨⟨Z493,Z3424,Z493,Z493⟩,⟨(R Z1189 u32 32),Z4010,(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1784,Z2471⟩,⟨⟨(R u6 Z638 6),Z3635,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1350,Z4083,Z1350,Z1350⟩,(R u71 Z2000 71),(R u117 Z2729 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z2924 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z873,Z3877,Z873,Z873⟩,Z1491,Z2250⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u96 Z3300 96),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u117 Z1043 117),(R Z3956 u100 100),(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u96 Z1631 96),Z2389⟩,⟨⟨Z524,Z3471,Z524,Z524⟩,⟨(R u57 Z1231 57),Z4028,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1852,(R u57 Z2502 57)⟩,⟨⟨Z682,Z3692,Z682,Z682⟩,⟨Z1383,Z4113,Z1383,Z1383⟩,Z2051,(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R u57 Z3106 57),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z907,Z3901,Z907,Z907⟩,(R u96 Z1520 96),(R Z2297 u46 46)⟩,⟨⟨Z417,Z3321,Z417,Z417⟩,⟨(R u70 Z1097 70),Z3974,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1675 65),Z2414⟩,⟨⟨Z563,Z3524,Z563,Z563⟩,⟨Z1275,Z4046,Z1275,Z1275⟩,(R u6 Z1915 6),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u71 Z723 71),Z3735,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1410,Z4131,Z1410,Z1410⟩,(R u121 Z2096 121),Z2797⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3205 u122 122) u125 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z945,Z3919,Z945,Z945⟩,(R u96 Z1561 96),(R Z2326 u125 125)⟩,⟨⟨Z457,Z3373,Z457,Z457⟩,⟨(R u71 Z1139 71),(R Z3992 u100 100),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1727,Z2434⟩,⟨⟨(R Z602 u5 5),Z3583,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1317 u122 122),(R Z4065 u100 100),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1962 7),(R u52 Z2652 52)⟩,⟨⟨Z772,Z3778,Z772,Z772⟩,⟨Z1431,Z4150,Z1431,Z1431⟩,Z2145,Z2840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2894,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z835 65),Z3858,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1468,(R Z2196 u59 59)⟩,⟨⟨(R u71 Z310 71),(R (R Z3260 u123 123) u125 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1002 u116 116),Z3942,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R u96 Z1617 96),Z2377⟩,⟨⟨Z501,Z3432,Z501,Z501⟩,⟨(R u96 Z1198 96),Z4014,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R Z1795 u100 100),Z2476⟩,⟨⟨(R u6 Z650 6),Z3651,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1360,Z4088,Z1360,Z1360⟩,Z2005,(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z2928 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z880,Z3881,Z880,Z880⟩,(R Z1505 u32 32),Z2256⟩,⟨⟨(R u1 Z376 1),Z3304,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1057,Z3960,Z1057,Z1057⟩,(R u96 Z1637 96),Z2394⟩,⟨⟨Z528,Z3483,Z528,Z528⟩,⟨(R u121 Z1246 121),Z4032,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u117 Z1881 117),(R u52 Z2544 52)⟩,⟨⟨(R u7 Z694 7),Z3708,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1390,Z4117,Z1390,Z1390⟩,Z2064,(R u117 Z2783 117)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u57 Z3118 57),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z921,Z3905,Z921,Z921⟩,Z1526,Z2302⟩,⟨⟨Z431,Z3325,Z431,Z431⟩,⟨(R u70 Z1103 70),Z3978,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1693,Z2419⟩,⟨⟨Z571,Z3563,Z571,Z571⟩,⟨Z1290,(R Z4051 u100 100),Z1290,Z1290⟩,(R u70 Z1935 70),Z2613⟩,⟨⟨(R u71 Z730 71),Z3756,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u96 Z1414 96),Z4136,(R u96 Z1414 96),(R u96 Z1414 96)⟩,(R u121 Z2104 121),Z2814⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3209 u122 122) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z954,Z3923,Z954,Z954⟩,(R u96 Z1565 96),Z2357⟩,⟨⟨Z466,Z3380,Z466,Z466⟩,⟨(R u71 Z1148 71),Z3996,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1743 u100 100),(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨Z612,Z3595,Z612,Z612⟩,⟨(R Z1321 u122 122),Z4069,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1971 7),(R u52 Z2656 52)⟩,⟨⟨(R u96 Z781 96),Z3811,(R u96 Z781 96),(R u96 Z781 96)⟩,⟨Z1442,Z4155,Z1442,Z1442⟩,Z2156,(R u117 Z2845 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2857,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z798 1),Z3824,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1451,Z4164,Z1451,Z1451⟩,(R Z2167 u122 122)⟩,⟨⟨(R u7 Z292 7),(R (R Z3233 u59 59) u64 64),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u52 Z969 52),Z3928,(R u52 Z969 52),(R u52 Z969 52)⟩,Z1571,Z2362⟩,⟨⟨Z474,Z3388,Z474,Z474⟩,⟨(R u71 Z1156 71),Z4001,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1751,Z2463⟩,⟨⟨Z622,Z3606,Z622,Z622⟩,⟨Z1336,Z4075,Z1336,Z1336⟩,(R u7 Z1978 7),(R u52 Z2661 52)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z2906 u116 116),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z854,Z3863,Z854,Z854⟩,(R Z1479 u125 125),Z2209⟩,⟨⟨Z315,Z3292,Z315,Z315⟩,⟨Z1009,Z3947,Z1009,Z1009⟩,(R u96 Z1622 96),Z2382⟩,⟨⟨Z510,Z3441,Z510,Z510⟩,⟨Z1212,(R Z4020 u100 100),Z1212,Z1212⟩,Z1803,Z2484⟩,⟨⟨(R u70 Z668 70),Z3661,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1372 u123 123),(R Z4105 u100 100),(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z2025,Z2753⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z892,Z3886,Z892,Z892⟩,Z1512,Z2268⟩,⟨⟨(R u65 Z402 65),(R u96 Z3309 96),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1077 6),Z3965,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1647 1),Z2401⟩,⟨⟨(R Z552 u44 44),Z3501,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u121 Z1257 121),Z4038,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u117 Z1890 117),(R u52 Z2557 52)⟩,⟨⟨(R u7 Z703 7),Z3716,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1403,Z4123,Z1403,Z1403⟩,(R u57 Z2076 57),(R u117 Z2788 117)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R Z3181 u46 46) u58 58) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z929,Z3910,Z929,Z929⟩,Z1547,Z2309⟩,⟨⟨Z442,Z3335,Z442,Z442⟩,⟨(R u7 Z1120 7),Z3983,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1707,Z2425⟩,⟨⟨Z578,Z3572,Z578,Z578⟩,⟨(R Z1295 u58 58),Z4056,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1946 70),(R (R Z2643 u113 113) u116 116)⟩,⟨⟨Z746,Z3761,Z746,Z746⟩,⟨(R u96 Z1419 96),Z4141,(R u96 Z1419 96),(R u96 Z1419 96)⟩,Z2117,(R u117 Z2833 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u52 Z2865 52),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z811 1),Z3830,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1456,Z2183⟩,⟨⟨(R u7 Z296 7),(R Z3237 u59 59),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z980,Z3934,Z980,Z980⟩,Z1576,Z2367⟩,⟨⟨Z481,Z3415,Z481,Z481⟩,⟨Z1176,Z4007,Z1176,Z1176⟩,Z1769,Z2467⟩,⟨⟨(R Z632 u69 69),Z3620,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R Z1346 u59 59),Z4080,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z1994 71),(R u52 Z2665 52)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2910 u116 116),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z863,Z3874,Z863,Z863⟩,Z1487,(R Z2220 u123 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u96 Z3297 96),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u117 Z1034 117),Z3951,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u96 Z1628 96),Z2386⟩,⟨⟨Z519,Z3454,Z519,Z519⟩,⟨(R u57 Z1225 57),Z4024,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1812,(R u57 Z2490 57)⟩,⟨⟨(R u70 Z676 70),Z3670,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1377,(R Z4110 u100 100),Z1377,Z1377⟩,Z2035,Z2768⟩⟩,⟨⟨⟨Z161,(R (R Z3101 u122 122) u123 123),Z161,Z161⟩,⟨Z898,Z3898,Z898,Z898⟩,Z1517,(R Z2274 u100 100)⟩,⟨⟨(R u65 Z409 65),Z3318,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1091 70),Z3971,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1659 1),Z2411⟩,⟨⟨Z556,Z3512,Z556,Z556⟩,⟨Z1263,Z4042,Z1263,Z1263⟩,Z1905,(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨(R u71 Z717 71),Z3722,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u96 Z1407 96),Z4128,(R u96 Z1407 96),(R u96 Z1407 96)⟩,(R u57 Z2083 57),Z2793⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3198,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z937,(R Z3916 u100 100),Z937,Z937⟩,Z1553,Z2320⟩,⟨⟨Z451,Z3351,Z451,Z451⟩,⟨(R u7 Z1127 7),Z3987,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1718,Z2431⟩,⟨⟨Z596,Z3578,Z596,Z596⟩,⟨Z1306,Z4061,Z1306,Z1306⟩,(R u70 Z1951 70),(R u52 Z2649 52)⟩,⟨⟨(R u96 Z768 96),Z3769,(R u96 Z768 96),(R u96 Z768 96)⟩,⟨Z1428,Z4146,Z1428,Z1428⟩,(R (R Z2142 u46 46) u58 58),Z2837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2888,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z826 65),Z3840,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1462,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R u71 Z303 71),Z3257,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z999 u116 116),Z3938,(R Z999 u116 116),(R Z999 u116 116)⟩,(R u96 Z1614 96),Z2372⟩,⟨⟨Z495,Z3425,Z495,Z495⟩,⟨(R u96 Z1191 96),Z4011,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1786,Z2472⟩,⟨⟨(R u6 Z641 6),Z3641,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1353,Z4084,Z1353,Z1353⟩,(R u71 Z2002 71),(R u117 Z2730 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z2925 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z875,Z3878,Z875,Z875⟩,Z1499,Z2252⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3301,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u117 Z1045 117),Z3957,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u96 Z1634 96),Z2390⟩,⟨⟨Z525,Z3472,Z525,Z525⟩,⟨(R u57 Z1232 57),Z4029,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R (R Z1875 u5 5) u53 53),(R u57 Z2503 57)⟩,⟨⟨Z686,Z3696,Z686,Z686⟩,⟨Z1384,Z4114,Z1384,Z1384⟩,(R Z2059 u100 100),(R u117 Z2780 117)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R u57 Z3111 57),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z913,Z3902,Z913,Z913⟩,(R u96 Z1522 96),(R Z2299 u46 46)⟩,⟨⟨Z421,Z3322,Z421,Z421⟩,⟨(R u70 Z1099 70),Z3975,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1679 65),Z2415⟩,⟨⟨Z564,Z3531,Z564,Z564⟩,⟨Z1281,Z4047,Z1281,Z1281⟩,(R u6 Z1918 6),Z2594⟩,⟨⟨(R u71 Z726 71),Z3737,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1411,Z4132,Z1411,Z1411⟩,(R u121 Z2098 121),Z2805⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3206 u122 122) u125 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z947,Z3920,Z947,Z947⟩,(R u96 Z1562 96),(R Z2327 u125 125)⟩,⟨⟨Z459,Z3375,Z459,Z459⟩,⟨(R u71 Z1142 71),Z3993,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1736,Z2435⟩,⟨⟨Z607,Z3589,Z607,Z607⟩,⟨(R Z1318 u122 122),Z4066,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1965 7),(R u52 Z2653 52)⟩,⟨⟨(R u96 Z775 96),Z3786,(R u96 Z775 96),(R u96 Z775 96)⟩,⟨Z1434,Z4151,Z1434,Z1434⟩,Z2148,Z2841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2895,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z840 u113 113),Z3859,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1471,Z2198⟩,⟨⟨(R u71 Z311 71),(R Z3261 u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1003 u116 116),Z3943,(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R u96 Z1618 96),Z2378⟩,⟨⟨Z503,Z3433,Z503,Z503⟩,⟨(R u96 Z1200 96),Z4015,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R Z1797 u100 100),Z2477⟩,⟨⟨(R Z656 u46 46),Z3652,(R Z656 u46 46),(R Z656 u46 46)⟩,⟨Z1362,Z4089,Z1362,Z1362⟩,Z2011,(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z882,Z3882,Z882,Z882⟩,(R u96 Z1508 96),Z2259⟩,⟨⟨(R u1 Z379 1),(R u96 Z3305 96),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1063 6),Z3961,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u96 Z1638 96),Z2395⟩,⟨⟨Z533,Z3488,Z533,Z533⟩,⟨(R u121 Z1249 121),Z4033,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1883,(R u52 Z2545 52)⟩,⟨⟨(R u7 Z695 7),Z3710,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1391,Z4119,Z1391,Z1391⟩,(R u57 Z2067 57),(R u117 Z2784 117)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u57 Z3124 57),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z922,Z3906,Z922,Z922⟩,Z1532,Z2303⟩,⟨⟨Z433,Z3327,Z433,Z433⟩,⟨Z1105,Z3979,Z1105,Z1105⟩,Z1695,Z2420⟩,⟨⟨Z574,Z3564,Z574,Z574⟩,⟨(R Z1291 u58 58),Z4052,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1938 70),(R Z2620 u59 59)⟩,⟨⟨(R u71 Z732 71),Z3757,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1415,Z4137,Z1415,Z1415⟩,(R u121 Z2106 121),Z2815⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3210 u122 122),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u52 Z955 52),Z3924,(R u52 Z955 52),(R u52 Z955 52)⟩,(R u96 Z1566 96),Z2358⟩,⟨⟨Z468,Z3382,Z468,Z468⟩,⟨(R u71 Z1150 71),Z3997,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1744,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨Z613,Z3596,Z613,Z613⟩,⟨Z1322,Z4070,Z1322,Z1322⟩,(R u7 Z1973 7),(R u52 Z2657 52)⟩,⟨⟨(R u96 Z784 96),Z3816,(R u96 Z784 96),(R u96 Z784 96)⟩,⟨Z1444,Z4156,Z1444,Z1444⟩,Z2158,(R u117 Z2846 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2859,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z802 1),Z3825,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1453,Z4165,Z1453,Z1453⟩,(R Z2168 u122 122)⟩,⟨⟨(R u7 Z293 7),(R (R Z3234 u59 59) u64 64),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z972,Z3931,Z972,Z972⟩,Z1572,Z2363⟩,⟨⟨Z477,Z3390,Z477,Z477⟩,⟨Z1158,Z4002,Z1158,Z1158⟩,Z1754,Z2464⟩,⟨⟨Z625,Z3610,Z625,Z625⟩,⟨Z1339,Z4076,Z1339,Z1339⟩,(R u71 Z1988 71),(R u52 Z2662 52)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2907 u116 116),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z856,Z3866,Z856,Z856⟩,(R Z1480 u125 125),Z2214⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u96 Z3294 96),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1025 u5 5),Z3948,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u96 Z1624 96),Z2383⟩,⟨⟨Z512,Z3443,Z512,Z512⟩,⟨Z1216,Z4021,Z1216,Z1216⟩,(R u52 Z1805 52),Z2485⟩,⟨⟨(R u70 Z670 70),Z3663,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1373 u123 123),(R Z4106 u100 100),(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2028,Z2764⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3097,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z894,Z3895,Z894,Z894⟩,Z1513,(R Z2270 u100 100)⟩,⟨⟨(R u65 Z403 65),(R u96 Z3310 96),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1079,Z3966,Z1079,Z1079⟩,(R u1 Z1650 1),Z2404⟩,⟨⟨(R Z553 u44 44),Z3503,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u121 Z1258 121),Z4039,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u117 Z1892 117),(R Z2566 u58 58)⟩,⟨⟨(R u7 Z704 7),Z3718,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1404,Z4124,Z1404,Z1404⟩,(R u57 Z2078 57),Z2790⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3182 u46 46) u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z931,Z3911,Z931,Z931⟩,Z1549,Z2311⟩,⟨⟨Z443,Z3337,Z443,Z443⟩,⟨(R u7 Z1122 7),Z3984,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1710,Z2427⟩,⟨⟨Z579,Z3574,Z579,Z579⟩,⟨Z1296,Z4057,Z1296,Z1296⟩,(R u70 Z1947 70),(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨Z752,Z3762,Z752,Z752⟩,⟨(R u96 Z1420 96),Z4143,(R u96 Z1420 96),(R u96 Z1420 96)⟩,(R (R (R Z2138 u44 44) u46 46) u58 58),(R u117 Z2834 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u52 Z2866 52),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z814,Z3833,Z814,Z814⟩,Z1457,Z2185⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3245,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z983,Z3935,Z983,Z983⟩,Z1578,Z2368⟩,⟨⟨Z484,Z3417,Z484,Z484⟩,⟨(R Z1184 u32 32),Z4008,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1772,Z2468⟩,⟨⟨Z633,Z3632,Z633,Z633⟩,⟨(R Z1347 u59 59),Z4081,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z1997 71),(R u52 Z2666 52)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2911 u116 116),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z868,Z3875,Z868,Z868⟩,Z1488,(R Z2221 u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3298,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u117 Z1037 117),Z3952,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R u96 Z1629 96),Z2387⟩,⟨⟨Z521,Z3469,Z521,Z521⟩,⟨(R u57 Z1226 57),Z4025,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u52 Z1815 52),(R u57 Z2496 57)⟩,⟨⟨(R u70 Z677 70),Z3689,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1378,(R Z4111 u100 100),Z1378,Z1378⟩,Z2040,Z2770⟩⟩,⟨⟨⟨Z163,(R (R (R Z3102 u116 116) u122 122) u123 123),Z163,Z163⟩,⟨Z900,Z3899,Z900,Z900⟩,(R u96 Z1518 96),(R Z2275 u100 100)⟩,⟨⟨(R u65 Z411 65),Z3319,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1093 70),Z3972,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1670 65),Z2412⟩,⟨⟨Z560,Z3519,Z560,Z560⟩,⟨Z1269,Z4044,Z1269,Z1269⟩,(R u6 Z1909 6),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨(R u71 Z720 71),Z3724,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u96 Z1408 96),Z4129,(R u96 Z1408 96),(R u96 Z1408 96)⟩,Z2086,Z2794⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3200,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z939,Z3917,Z939,Z939⟩,(R Z1555 u32 32),(R Z2323 u125 125)⟩,⟨⟨Z453,Z3353,Z453,Z453⟩,⟨(R u7 Z1129 7),Z3988,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1724,Z2432⟩,⟨⟨Z599,Z3579,Z599,Z599⟩,⟨Z1309,Z4062,Z1309,Z1309⟩,Z1952,(R u52 Z2650 52)⟩,⟨⟨Z769,Z3774,Z769,Z769⟩,⟨Z1429,Z4147,Z1429,Z1429⟩,(R (R (R Z2143 u44 44) u46 46) u58 58),Z2838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2889,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z830 65),Z3841,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1465,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R u71 Z308 71),(R (R Z3258 u123 123) u125 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1000 u116 116),Z3939,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R u96 Z1615 96),Z2374⟩,⟨⟨Z496,Z3427,Z496,Z496⟩,⟨(R u96 Z1194 96),Z4012,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1789,Z2473⟩,⟨⟨(R u6 Z644 6),Z3642,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1356,Z4086,Z1356,Z1356⟩,(R u71 Z2003 71),(R u117 Z2736 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z2926 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z876,Z3879,Z876,Z876⟩,Z1500,Z2253⟩,⟨⟨(R u1 Z370 1),Z3302,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u117 Z1048 117),Z3958,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R u96 Z1635 96),Z2392⟩,⟨⟨Z526,Z3473,Z526,Z526⟩,⟨(R u57 Z1234 57),Z4030,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1879,(R Z2511 u53 53)⟩,⟨⟨(R u7 Z688 7),Z3703,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1385,Z4115,Z1385,Z1385⟩,(R Z2060 u100 100),(R u117 Z2781 117)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u57 Z3112 57),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z916,Z3903,Z916,Z916⟩,(R u96 Z1523 96),(R Z2300 u46 46)⟩,⟨⟨Z424,Z3323,Z424,Z424⟩,⟨(R u70 Z1100 70),Z3976,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1681 65),Z2416⟩,⟨⟨Z566,Z3545,Z566,Z566⟩,⟨Z1283,Z4048,Z1283,Z1283⟩,(R u6 Z1921 6),(R u52 Z2600 52)⟩,⟨⟨(R u71 Z727 71),Z3739,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u96 Z1412 96),Z4133,(R u96 Z1412 96),(R u96 Z1412 96)⟩,(R u121 Z2100 121),Z2806⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3207 u122 122) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z950,Z3921,Z950,Z950⟩,(R u96 Z1563 96),(R Z2328 u125 125)⟩,⟨⟨Z460,Z3376,Z460,Z460⟩,⟨(R u71 Z1144 71),Z3994,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1741 u100 100),Z2444⟩,⟨⟨Z609,Z3591,Z609,Z609⟩,⟨(R Z1319 u122 122),Z4067,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1967 7),(R u52 Z2654 52)⟩,⟨⟨(R u96 Z777 96),Z3787,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨Z1436,Z4152,Z1436,Z1436⟩,Z2150,(R u117 Z2843 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2899,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z845,Z3860,Z845,Z845⟩,(R Z1476 u125 125),Z2201⟩,⟨⟨(R u71 Z312 71),(R Z3262 u123 123),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1004,Z3944,Z1004,Z1004⟩,(R u96 Z1619 96),Z2379⟩,⟨⟨Z504,Z3434,Z504,Z504⟩,⟨Z1202,Z4016,Z1202,Z1202⟩,Z1798,Z2479⟩,⟨⟨(R u70 Z661 70),Z3653,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1365,(R Z4102 u100 100),Z1365,Z1365⟩,Z2016,(R (R u117 Z2750 117) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z2944 121),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z884,Z3883,Z884,Z884⟩,(R u96 Z1509 96),Z2261⟩,⟨⟨(R u1 Z383 1),(R u96 Z3306 96),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1067 6),Z3962,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u96 Z1639 96),Z2396⟩,⟨⟨(R Z549 u44 44),Z3489,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u121 Z1251 121),Z4034,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u117 Z1884 117),Z2547⟩,⟨⟨(R u7 Z697 7),Z3712,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1395,Z4120,Z1395,Z1395⟩,(R u57 Z2070 57),(R u117 Z2785 117)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3158,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z925,Z3907,Z925,Z925⟩,Z1534,Z2304⟩,⟨⟨Z434,Z3328,Z434,Z434⟩,⟨Z1110,Z3980,Z1110,Z1110⟩,Z1698,Z2421⟩,⟨⟨Z575,Z3566,Z575,Z575⟩,⟨(R Z1292 u58 58),Z4053,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1940 70),Z2639⟩,⟨⟨Z735,Z3758,Z735,Z735⟩,⟨Z1416,Z4138,Z1416,Z1416⟩,(R u121 Z2107 121),Z2823⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3211,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u52 Z964 52),Z3925,(R u52 Z964 52),(R u52 Z964 52)⟩,(R u96 Z1567 96),Z2359⟩,⟨⟨Z469,Z3384,Z469,Z469⟩,⟨(R u71 Z1152 71),Z3998,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1745 u100 100),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z616,Z3598,Z616,Z616⟩,⟨Z1328,Z4071,Z1328,Z1328⟩,(R u7 Z1974 7),(R u52 Z2658 52)⟩,⟨⟨Z787,Z3817,Z787,Z787⟩,⟨Z1445,Z4157,Z1445,Z1445⟩,Z2161,(R u117 Z2847 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470377 ok2470377)
