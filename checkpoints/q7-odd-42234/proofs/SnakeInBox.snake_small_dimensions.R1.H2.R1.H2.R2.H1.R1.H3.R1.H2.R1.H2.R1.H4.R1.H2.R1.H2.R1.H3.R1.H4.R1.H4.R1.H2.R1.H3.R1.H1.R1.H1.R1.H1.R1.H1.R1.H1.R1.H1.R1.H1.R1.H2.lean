import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3227907) (lf 286739) (lf 286739)) (node (lf 128104447385737) (lf 105565599039546) (lf 128104447385737) (lf 128104447385737)) (lf 141300197728417) (lf 7181459491)) (node (node (lf 117110136348821) (lf 3178801) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702699) (lf 139654620758136) (lf 11879702699) (lf 11879702699)) (lf 1663051) (lf 130857655943338)) (node (node (lf 6241394717) (lf 3277149) (lf 6241394717) (lf 6241394717)) (lf 103366241058964) (lf 132505178595533) (lf 132507192090799)) (node (node (lf 87650737709102135901454371) (lf 3473789) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115557187757) (lf 53332555767837) (lf 17249018073))) (node (node (node (lf 147339658756124) (lf 3260685) (lf 147339658756124) (lf 147339658756124)) (node (lf 10994736881380318609451) (lf 128655746220096) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 13356277955) (lf 129757943210148)) (node (node (lf 117657945956498) (lf 3522875) (lf 117657945956498) (lf 117657945956498)) (lf 62125695672361) (lf 5167996997) (lf 68726792429645)) (node (node (lf 2080595991) (lf 3309923) (lf 2080595991) (lf 2080595991)) (lf 136902151184565) (lf 46734814781461) (lf 1974385)) (node (node (lf 95119098552483) (lf 117657945423896) (lf 95119098552483) (lf 95119098552483)) (lf 9298023808194401697964) (lf 12913288357932668928030) (lf 17181941948))) (node (node (node (lf 3422724115) (lf 3227927) (lf 3422724115) (lf 3422724115)) (node (lf 3288703019) (lf 126458199326806) (lf 3288703019) (lf 3288703019)) (lf 125907840311491) (lf 132506789404901)) (node (node (lf 101715631349909) (lf 3195205) (lf 101715631349909) (lf 101715631349909)) (lf 132504104607913) (lf 1695823) (lf 139104396091597)) (node (node (lf 8191210140627843104918) (lf 3195245) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638576115755) (lf 1540282755446358086) (lf 141303419347177)) (node (node (lf 56627600613411) (lf 125355600674856) (lf 56627600613411) (lf 56627600613411)) (lf 140200686117051) (lf 9371954918370892693662) (lf 141304358756543))) (node (node (node (lf 29139004497941) (lf 3178789) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906250925) (lf 136354743648356) (lf 15906250925) (lf 15906250925)) (lf 56630687948871) (lf 1925227)) (node (node (lf 10671595675) (lf 3211601) (lf 10671595675) (lf 10671595675)) (lf 33538930286629) (lf 14966972619) (lf 62129856897071)) (node (node (lf 123705863938201) (lf 3506547) (lf 123705863938201) (lf 123705863938201)) (lf 68723839311931) (lf 123709622493337) (lf 679987)) (node (node (lf 31339370061863) (lf 131953475846196) (lf 31339370061863) (lf 31339370061863)) (lf 35738221944865) (lf 141302345441489) (lf 141304224686305)))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 6789194545579406164104) (lf 125356808634426) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933595545760) (lf 59930162520101)) (node (node (lf 954862087519248530) (lf 3375413) (lf 954862087519248530) (lf 954862087519248530)) (lf 11745452199) (lf 113813212455107) (lf 62129722712141)) (node (node (lf 10805813403) (lf 3277151) (lf 10805813403) (lf 10805813403)) (lf 35737953542169) (lf 131955422773452) (lf 140203907735759)) (node (node (lf 93469629776035) (lf 3383707) (lf 93469629776035) (lf 93469629776035)) (lf 103916399665309) (lf 68725718556701) (lf 16711884985))) (node (node (node (lf 13691617436) (lf 3211535) (lf 13691617436) (lf 13691617436)) (node (lf 129204227498147) (lf 139650862661696) (lf 129204227498147) (lf 129204227498147)) (lf 1613893) (lf 1892455)) (node (node (lf 18143619768341) (lf 3277119) (lf 18143619768341) (lf 18143619768341)) (lf 11216124826914795126824) (lf 6241787981) (lf 132507057873125)) (node (node (lf 6375596055) (lf 3457381) (lf 6375596055) (lf 6375596055)) (lf 106115288604825) (lf 1531270608053633044) (lf 1657386792662171728)) (node (node (lf 125905692565667) (lf 128653061865496) (lf 125905692565667) (lf 125905692565667)) (lf 9298023808193998979228) (lf 17114603743) (lf 2089087))) (node (node (node (lf 5570224147) (lf 3490073) (lf 5570224147) (lf 5570224147)) (node (lf 3288703013) (lf 138552827412566) (lf 3288703013) (lf 3288703013)) (lf 125358017388738) (lf 132506789404841)) (node (node (lf 119309428072601) (lf 3227975) (lf 119309428072601) (lf 119309428072601)) (lf 1080969475564863656) (lf 7449747535) (lf 9298240007368016167116)) (node (node (lf 53330676293663) (lf 3162479) (lf 53330676293663) (lf 53330676293663)) (lf 11584825526706189451290) (lf 12617996332616565440534) (lf 132507057660081)) (node (node (lf 1324114368627269666) (lf 136350717116456) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 140200551866527) (lf 53332689952801) (lf 1153061708313116862))) (node (node (node (lf 10182836931263069331474) (lf 3162407) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 8707709976289488486564) (lf 131956831289446) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127008023044291) (lf 13355938164705535475786)) (node (node (lf 102815008776339) (lf 3375445) (lf 102815008776339) (lf 102815008776339)) (lf 11363464596172608782372) (lf 16040845519) (lf 61030076833871)) (node (node (lf 1008894837821505688) (lf 3408249) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 68723570860077) (lf 1008925627905638552) (lf 2040023)) (node (node (lf 31338833158153) (lf 1523770) (lf 31338833158153) (lf 31338833158153)) (lf 11806208974138999439392) (lf 1153045214564909216) (lf 141303956250817)))) (node (node (node (node (lf 1122313) (lf 3547567) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034123400) (lf 136351925076026) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 4765294659) (lf 1603340847750594596)) (node (node (lf 47830836387863) (lf 3506485) (lf 47830836387863) (lf 47830836387863)) (lf 16040452263) (lf 129206375243971) (lf 59930565189677)) (node (node (lf 12684894365) (lf 3375457) (lf 12684894365) (lf 12684894365)) (lf 66524279119897) (lf 5704933443) (lf 131407411994799)) (node (node (lf 55528894275619) (lf 3506559) (lf 55528894275619) (lf 55528894275619)) (lf 106115557138605) (lf 53332690001999) (lf 2072701))) (node (node (node (lf 148439304618014) (lf 3326223) (lf 148439304618014) (lf 148439304618014)) (node (lf 129205167055019) (lf 126458065109076) (lf 129205167055019) (lf 129205167055019)) (lf 55530505150531) (lf 1612349146651181094)) (node (node (lf 10330428900450345598996) (lf 3408193) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 106114751783085) (lf 7315628109) (lf 139104127639781)) (node (node (lf 12819112095) (lf 3424615) (lf 12819112095) (lf 12819112095)) (lf 864792845361676440) (lf 14497259716) (lf 1657386792527724592)) (node (node (lf 125906229469349) (lf 139648178307096) (lf 125906229469349) (lf 125906229469349)) (lf 69823350956091) (lf 123710025162911) (lf 210015244501054))) (node (node (node (lf 10403094675) (lf 3277083) (lf 10403094675) (lf 10403094675)) (node (lf 7315234853) (lf 128657893703776) (lf 7315234853) (lf 7315234853)) (lf 1630279) (lf 136904835899561)) (node (node (lf 7969822186296669536392) (lf 3457353) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3959840803) (lf 6375989319) (lf 9298226494919463764140)) (node (node (lf 53330676293657) (lf 3408241) (lf 53330676293657) (lf 53330676293657)) (lf 105015911211163) (lf 14967038103) (lf 9445818464107210014928)) (node (node (lf 127005338427555) (lf 102266661453876) (lf 127005338427555) (lf 127005338427555)) (lf 1144019871287591070) (lf 1585320401457250336) (lf 141304359002305))) (node (node (node (lf 99516071190675) (lf 3408169) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228259887) (lf 131957099724906) (lf 4228259887) (lf 4228259887)) (lf 126458200178887) (lf 13355938164155175485482)) (node (node (lf 837756402579759250) (lf 3490133) (lf 837756402579759250) (lf 837756402579759250)) (lf 11363464596172608667668) (lf 7583965263) (lf 69826438291535)) (node (node (lf 2617548835) (lf 3506553) (lf 2617548835) (lf 2617548835)) (lf 68723839311925) (lf 14966939803) (lf 139654621610198)) (node (node (lf 10920724719606218129416) (lf 1835104) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 106115691389105) (lf 6913040483) (lf 9482770506747171700928)))) (node (node (node (node (lf 1376393) (lf 3227913) (lf 1376393) (lf 1376393)) (node (lf 58827831894059) (lf 117660629778496) (lf 58827831894059) (lf 58827831894059)) (lf 5033746499) (lf 130307766132901)) (node (node (lf 118207768879251) (lf 3359035) (lf 118207768879251) (lf 118207768879251)) (lf 35737416622121) (lf 15772278987) (lf 62129722662989)) (node (node (lf 2214846491) (lf 3490145) (lf 2214846491) (lf 2214846491)) (lf 66524279021593) (lf 12470386349580669698066) (lf 9372026984762366017710)) (node (node (lf 55528894341157) (lf 1245208) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472861) (lf 69825498701855) (lf 208915598639164))) (node (node (node (lf 13825851550) (lf 3195157) (lf 13825851550) (lf 13825851550)) (node (lf 1053944579064430763) (lf 138552693194836) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6778691653) (lf 16040927463)) (node (node (lf 88520954929301) (lf 3547567) (lf 88520954929301) (lf 88520954929301)) (lf 132504104607919) (lf 14027432133) (lf 139104127639725)) (node (node (lf 14966579355) (lf 3391851) (lf 14966579355) (lf 14966579355)) (lf 1116998273120665752) (lf 118761551593620) (lf 141303419363561)) (node (node (lf 1026919682362613922) (lf 105564391079976) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 69823216705567) (lf 17114587351) (lf 17249067247))) (node (node (node (lf 29138736029715) (lf 3277089) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992683) (lf 139653010145376) (lf 12684992683) (lf 12684992683)) (lf 5839118407) (lf 1080992019110461608)) (node (node (lf 32437673615379) (lf 3195211) (lf 32437673615379) (lf 32437673615379)) (lf 33538930286643) (lf 14027448519) (lf 69826572574827)) (node (node (lf 106113677910169) (lf 3359091) (lf 106113677910169) (lf 106113677910169)) (lf 103366643761306) (lf 119311441764505) (lf 9445818464106941382832)) (node (node (lf 126455515504802) (lf 123157382692916) (lf 126455515504802) (lf 126455515504802)) (lf 35738356260897) (lf 123710025179297) (lf 141304358772929))) (node (node (node (lf 117110136283283) (lf 3195179) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468971) (lf 136355548954736) (lf 7449468971) (lf 7449468971)) (lf 1477224662940811272) (lf 130857723322570)) (node (node (lf 4093878299) (lf 3473751) (lf 4093878299) (lf 4093878299)) (lf 103915996881045) (lf 62128917192781) (lf 110621361574202983892762670)) (node (node (lf 2886000675) (lf 3375485) (lf 2886000675) (lf 2886000675)) (lf 68723570810909) (lf 1654938) (lf 25233924152)) (node (node (lf 128105521160359) (lf 1966192) (lf 128105521160359) (lf 128105521160359)) (lf 106115557171377) (lf 7181492323) (lf 3162371))))) (node (node (node (node (node (lf 548883) (lf 3260675) (lf 548883) (lf 548883)) (node (lf 128105521225897) (lf 116560715481146) (lf 128105521225897) (lf 128105521225897)) (lf 141300197695649) (lf 106993846205060452603936802)) (node (node (lf 810733705035423890) (lf 3211569) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 11879702695) (lf 139654889193596) (lf 11879702695) (lf 11879702695)) (lf 58829040083011) (lf 1941613)) (node (node (lf 4093878293) (lf 3342685) (lf 4093878293) (lf 4093878293)) (lf 846777897163456660) (lf 132506252353743) (lf 140203907735783)) (node (node (lf 11208532131) (lf 3506557) (lf 11208532131) (lf 11208532131)) (lf 106115557187741) (lf 68725987057741) (lf 17249018041))) (node (node (node (lf 1417373) (lf 3293453) (lf 1417373) (lf 1417373)) (node (lf 102816082665643) (lf 131954281152576) (lf 102816082665643) (lf 102816082665643)) (lf 13624713411) (lf 127558718357668)) (node (node (lf 117658348617879) (lf 3178813) (lf 117658348617879) (lf 117658348617879)) (lf 62126769446957) (lf 6241755211) (lf 68726792429613)) (node (node (lf 4228112411) (lf 3375461) (lf 4228112411) (lf 4228112411)) (lf 101716973658265) (lf 51132995510293) (lf 62129856946257)) (node (node (lf 99517145063587) (lf 123155503644696) (lf 99517145063587) (lf 99517145063587)) (lf 9298023808194401697948) (lf 12913288357382309134366) (lf 140754468831420))) (node (node (node (lf 5570207763) (lf 3277079) (lf 5570207763) (lf 5570207763)) (node (lf 3020251173) (lf 128657222615126) (lf 3020251173) (lf 3020251173)) (lf 125908377182403) (lf 136904835916005)) (node (node (lf 119307817394325) (lf 3227973) (lf 119307817394325) (lf 119307817394325)) (lf 864788446912544936) (lf 5436465227) (lf 139104396091565)) (node (node (lf 1318945) (lf 3244397) (lf 1318945) (lf 1318945)) (lf 11584834534455804051498) (lf 1540282755446358038) (lf 132507057856721)) (node (node (lf 56628003282983) (lf 126455112319016) (lf 56628003282983) (lf 56628003282983)) (lf 140200686117039) (lf 1843297) (lf 17114718431))) (node (node (node (lf 46731190542357) (lf 3195173) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992677) (lf 138553766936676) (lf 12684992677) (lf 12684992677)) (lf 12027736550504854511682) (lf 61030211084331)) (node (node (lf 102814874558611) (lf 3342673) (lf 102814874558611) (lf 102814874558611)) (lf 33538930286613) (lf 16040714443) (lf 69826572574799)) (node (node (lf 123708011454621) (lf 3539315) (lf 123708011454621) (lf 123708011454621)) (lf 33539064504365) (lf 136903762026649) (lf 203416228479026)) (node (node (lf 26940786663433) (lf 136351522422836) (lf 26940786663433) (lf 26940786663433)) (lf 11806208975238779568176) (lf 123709622460577) (lf 141304224686273)))) (node (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 8560118009301034123428) (lf 126456320278586) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933595480224) (lf 55531981545509)) (node (node (lf 954862087519273109) (lf 3391797) (lf 954862087519273109) (lf 954862087519273109)) (lf 12819226795) (lf 13893214411) (lf 62129722712109)) (node (node (lf 10537361557) (lf 3293535) (lf 10537361557) (lf 10537361557)) (lf 66524816023605) (lf 131956429430990) (lf 140203907735727)) (node (node (lf 1351717) (lf 3408255) (lf 1351717) (lf 1351717)) (lf 139100906021045) (lf 12839366271999003951132) (lf 141303956185305))) (node (node (node (lf 385055) (lf 3244303) (lf 385055) (lf 385055)) (node (lf 129205167038635) (lf 117661971955796) (lf 129205167038635) (lf 129205167038635)) (lf 5704818755) (lf 61029808365639)) (node (node (lf 13745439023113) (lf 3309887) (lf 13745439023113) (lf 13745439023113)) (lf 11216124835161333678124) (lf 7315529805) (lf 139104396091627)) (node (node (lf 6375858207) (lf 3506533) (lf 6375858207) (lf 6375858207)) (lf 136902151184553) (lf 12544200348022960848916) (lf 1657386792662171696)) (node (node (lf 125906229436579) (lf 131951596797976) (lf 125906229436579) (lf 125906229436579)) (lf 1564735) (lf 15101321375) (lf 69826438225983))) (node (node (node (lf 5570256915) (lf 3162395) (lf 5570256915) (lf 5570256915)) (node (lf 4094042157) (lf 139652339056726) (lf 4094042157) (lf 4094042157)) (lf 125358554259650) (lf 136904835915945)) (node (node (lf 6789122479188201341064) (lf 3375433) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3959857203) (lf 5302214727) (lf 9298240007368016167084)) (node (node (lf 35736342732825) (lf 3285391) (lf 35736342732825) (lf 35736342732825)) (lf 11584834533905444192282) (lf 122610110881991) (lf 141303419314385)) (node (node (lf 96218610196643) (lf 138549740404776) (lf 96218610196643) (lf 96218610196643)) (lf 864796144299262110) (lf 53332555735073) (lf 141304359002361))) (node (node (node (lf 10182981046451145187346) (lf 3211559) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1433647) (lf 136354877866086) (lf 1433647) (lf 1433647)) (lf 117661570228418) (lf 13355938164705535475754)) (node (node (lf 10671579283) (lf 3391829) (lf 10671579283) (lf 10671579283)) (lf 11363464596172608782356) (lf 8781650092566125297862) (lf 61030076833839)) (node (node (lf 1008911880453079196) (lf 3424633) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 68723570860061) (lf 1117012018962530456) (lf 2089191)) (node (node (lf 10920724719606218145828) (lf 1572928) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 106115691421881) (lf 1153045214564843680) (lf 141303956119745)))) (node (node (node (node (lf 2751668233) (lf 3383707) (lf 2751668233) (lf 2751668233)) (node (lf 8560118009301034107016) (lf 138550948364346) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5033730115) (lf 1603336999258325028)) (node (node (lf 1252017190694215698) (lf 3522869) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 16040583343) (lf 15772262603) (lf 68726792478797)) (node (node (lf 12684861589) (lf 3408225) (lf 12684861589) (lf 12684861589)) (lf 35737953443865) (lf 5704933395) (lf 140203773485263)) (node (node (lf 29140078370853) (lf 3539327) (lf 29140078370853) (lf 29140078370853)) (lf 106115557138589) (lf 69825498701911) (lf 68726792364093))) (node (node (node (lf 1433759) (lf 3391763) (lf 1433759) (lf 1433759)) (node (lf 129205167022243) (lf 128657088397396) (lf 129205167022243) (lf 129205167022243)) (lf 55531042021443) (lf 1612345298024710182)) (node (node (lf 10330428896601853558792) (lf 3440961) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 132503030849709) (lf 14027432139) (lf 130307900350669)) (node (node (lf 14966595743) (lf 3457383) (lf 14966595743) (lf 14966595743)) (lf 1116998273120764072) (lf 14497259668) (lf 132507192107241)) (node (node (lf 125906229502117) (lf 98967321215016) (lf 125906229502117) (lf 125906229502117)) (lf 69823350956079) (lf 140202833862863) (lf 1720444884026638398))) (node (node (node (lf 10403111059) (lf 3178785) (lf 10403111059) (lf 10403111059)) (node (lf 7315365933) (lf 131956428636256) (lf 7315365933) (lf 7315365933)) (lf 5302181955) (lf 136905372803241)) (node (node (lf 7969822190145161576584) (lf 3490121) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3959840787) (lf 7449731143) (lf 9298240007367613317292)) (node (node (lf 10625612834976808796184) (lf 3441009) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 104466222637226) (lf 999917878962077846) (lf 9445818464107210014896)) (node (node (lf 95668787273890) (lf 105565196386356) (lf 95668787273890) (lf 95668787273890)) (lf 1144019321196232862) (lf 1585320401323032608) (lf 141304358969585))) (node (node (node (lf 117108257235091) (lf 3424553) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449485359) (lf 136355146301546) (lf 7449485359) (lf 7449485359)) (lf 5436399685) (lf 131407546245323)) (node (node (lf 1286173) (lf 3359063) (lf 1286173) (lf 1286173)) (lf 103916265447589) (lf 62128917192783) (lf 69826438291503)) (node (node (lf 2885984291) (lf 3539321) (lf 2885984291) (lf 2885984291)) (lf 68723839311917) (lf 1818826) (lf 2039929)) (node (node (lf 128104447402149) (lf 1867876) (lf 128104447402149) (lf 128104447402149)) (lf 141300197744825) (lf 7181475939) (lf 9482770506747171569856)))) (node (node (node (node (lf 368669) (lf 3178765) (lf 368669) (lf 368669)) (node (lf 58827831861283) (lf 123158187999296) (lf 58827831861283) (lf 58827831861283)) (lf 5570617411) (lf 128108474179749)) (node (node (lf 118208171548823) (lf 3391803) (lf 118208171548823) (lf 118208171548823)) (lf 62125695688745) (lf 15772246211) (lf 62129722662957)) (node (node (lf 2214846487) (lf 3514795) (lf 2214846487) (lf 2214846487)) (lf 11511308769138242289688) (lf 1744981) (lf 8855513644349823500462)) (node (node (lf 10773132750418941878306) (lf 102264782405656) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 139100905971885) (lf 69825364418639) (lf 1711436585126035516))) (node (node (node (lf 1204243) (lf 3227925) (lf 1204243) (lf 1204243)) (node (lf 1053944578930204834) (lf 139652204838996) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 55531042086981) (lf 15638257863)) (node (node (lf 119307280507017) (lf 3391811) (lf 119307280507017) (lf 119307280507017)) (lf 106114751766697) (lf 15906513101) (lf 139104396091621)) (node (node (lf 12819095703) (lf 3441003) (lf 12819095703) (lf 12819095703)) (lf 1531963) (lf 1761367) (lf 132507192074449)) (node (node (lf 1026919682631049378) (lf 116559507521576) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 11732417495893935505438) (lf 14967038111) (lf 17249067231))) (node (node (node (lf 46730922074131) (lf 3293473) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906218155) (lf 126459138850916) (lf 15906218155) (lf 15906218155)) (lf 6912860231) (lf 1117020816129425576)) (node (node (lf 1270031589472165906) (lf 3293515) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 33538661834789) (lf 14966989007) (lf 62129856929839)) (node (node (lf 123705863954585) (lf 3391859) (lf 123705863954585) (lf 123705863954585)) (lf 104466155389082) (lf 136904298930391) (lf 9445818463007429755056)) (node (node (lf 1384489) (lf 125356405981236) (lf 1384489) (lf 1384489)) (lf 35738356228129) (lf 141302345490641) (lf 141304224751857))) (node (node (node (lf 99516339658901) (lf 3244331) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243495) (lf 138554572243056) (lf 4228243495) (lf 4228243495)) (lf 180324605132808) (lf 130857723322538)) (node (node (lf 6241361947) (lf 3490135) (lf 6241361947) (lf 6241361947)) (lf 103366442524836) (lf 7584096337) (lf 132507192090855)) (node (node (lf 3422871587) (lf 3391869) (lf 3422871587) (lf 3422871587)) (lf 95507501207548606221221916) (lf 14899822746) (lf 25233924152)) (node (node (lf 128104447402121) (lf 2031736) (lf 128104447402121) (lf 128104447402121)) (lf 141300197728441) (lf 6913024067) (lf 3187075))))) (node (node (node (node (node (lf 548899) (lf 3285391) (lf 548899) (lf 548899)) (node (lf 128104984289417) (lf 117660227125306) (lf 128104984289417) (lf 128104984289417)) (lf 7121298999747529801888) (lf 1876069)) (node (node (lf 954848893111279762) (lf 3309873) (lf 954848893111279762) (lf 954848893111279762)) (lf 12819243183) (lf 1486230763086635074) (lf 62129722712165)) (node (node (lf 6241361941) (lf 3162463) (lf 6241361941) (lf 6241361941)) (lf 1515577) (lf 132506252353741) (lf 132507192058063)) (node (node (lf 11476967587) (lf 3539325) (lf 11476967587) (lf 11476967587)) (lf 139101174472891) (lf 68725987057693) (lf 16712016089))) (node (node (node (lf 1679517) (lf 3326221) (lf 1679517) (lf 1679517)) (node (lf 129204361732267) (lf 136352327729216) (lf 129204361732267) (lf 129204361732267)) (lf 13624729795) (lf 129757741613220)) (node (node (lf 117658348609682) (lf 3277117) (lf 117658348609682) (lf 117658348609682)) (lf 62126769446953) (lf 7315497035) (lf 110016382146554406048989228)) (node (node (lf 6375596059) (lf 3391845) (lf 6375596059) (lf 6375596059)) (lf 136901614280873) (lf 1531274456545771588) (lf 62129856946225)) (node (node (lf 125905424130211) (lf 125354526933016) (lf 125905424130211) (lf 125905424130211)) (lf 9298023808194401632412) (lf 15101321431) (lf 16980476092))) (node (node (node (lf 1812127763) (lf 3408153) (lf 1812127763) (lf 1812127763)) (node (lf 4094009387) (lf 131955757547606) (lf 4094009387) (lf 4094009387)) (lf 125908377247941) (lf 128108608659625)) (node (node (lf 119307280490633) (lf 3162439) (lf 119307280490633) (lf 119307280490633)) (lf 1080961229026328744) (lf 5436465223) (lf 139104127590605)) (node (node (lf 35736342749209) (lf 3309933) (lf 35736342749209) (lf 35736342749209)) (lf 11584834534455804051482) (lf 1540278906820018198) (lf 132507057856689)) (node (node (lf 56628003266595) (lf 128654135607336) (lf 56628003266595) (lf 56628003266595)) (lf 140200686117023) (lf 53332690051153) (lf 17114718399))) (node (node (node (lf 46732801155093) (lf 3227941) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218149) (lf 139653278580836) (lf 15906218149) (lf 15906218149)) (lf 118211393151171) (lf 59930565173291)) (node (node (lf 10537361555) (lf 3195219) (lf 10537361555) (lf 10537361555)) (lf 31339638464533) (lf 14966972615) (lf 69826572574767)) (node (node (lf 123708011454617) (lf 3252619) (lf 123708011454617) (lf 123708011454617)) (lf 33539064504349) (lf 136904298930329) (lf 2089209)) (node (node (lf 31339370061861) (lf 138550545711156) (lf 31339370061861) (lf 31339370061861)) (lf 11806208975238779568160) (lf 1153045214564909264) (lf 141304224555201)))) (node (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (node (lf 8560081976655523119240) (lf 128655343566906) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602264933327044768) (lf 59930162274341)) (node (node (lf 1237015) (lf 3424565) (lf 1237015) (lf 1237015)) (lf 16040452267) (lf 129206509478091) (lf 68726792478821)) (node (node (lf 12684861595) (lf 3318163) (lf 12684861595) (lf 12684861595)) (lf 31339638497305) (lf 131956429430988) (lf 140203773485287)) (node (node (lf 29139809902627) (lf 3441023) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021037) (lf 12839492374438441746460) (lf 136904835801273))) (node (node (node (lf 647199) (lf 3260687) (lf 647199) (lf 647199)) (node (lf 102816082649251) (lf 123159530176596) (lf 102816082649251) (lf 102816082649251)) (lf 6778560579) (lf 61029808365607)) (node (node (lf 18143619768329) (lf 3350935) (lf 18143619768329) (lf 18143619768329)) (lf 11216124835161333661736) (lf 6241755205) (lf 132507057873101)) (node (node (lf 10805829787) (lf 3359079) (lf 10805829787) (lf 10805829787)) (lf 136902151184537) (lf 1531274456545656852) (lf 13577312605488510795824)) (node (node (lf 99517413531813) (lf 136349643374616) (lf 99517413531813) (lf 99517413531813)) (lf 35738356244527) (lf 123710025162959) (lf 210015244632158))) (node (node (node (lf 82814444134824463330082835) (lf 3195163) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315267629) (lf 125359358771296) (lf 7315267629) (lf 7315267629)) (lf 1026937276964839618) (lf 136905372803301)) (node (node (lf 7969714099905612644488) (lf 3408201) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3557187619) (lf 6375989323) (lf 8855504637150434525356)) (node (node (lf 53328528777241) (lf 3309935) (lf 53328528777241) (lf 53328528777241)) (lf 105016045559963) (lf 14967054551) (lf 141303419314353)) (node (node (lf 127004935774371) (lf 139649252048936) (lf 127004935774371) (lf 127004935774371)) (lf 1144019871287689390) (lf 1585320401457348688) (lf 141304359002353))) (node (node (node (lf 10182981059645553156114) (lf 3227943) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 3288719403) (lf 138553901154406) (lf 3288719403) (lf 3288719403)) (lf 126457663250626) (lf 13355938164705535279146)) (node (node (lf 12550660251) (lf 3424597) (lf 12550660251) (lf 12550660251)) (lf 11363446580124630417428) (lf 1712209) (lf 69826438324303)) (node (node (lf 1008911880453079192) (lf 3449251) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 35738221977645) (lf 1117015867454570648) (lf 2089175)) (node (node (lf 10920724715757726105608) (lf 1736788) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 106115691421857) (lf 9445746397715736690848) (lf 141303419248833)))) (node (node (node (node (lf 145138219417609) (lf 3178761) (lf 145138219417609) (lf 145138219417609)) (node (lf 1400875) (lf 139650460008506) (lf 1400875) (lf 1400875)) (lf 5570601027) (lf 1603340847750348836)) (node (node (lf 1252047977422446610) (lf 3227961) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 8781505959783715651750) (lf 13893198019) (lf 68726792478765)) (node (node (lf 846764701413228692) (lf 3440993) (lf 846764701413228692) (lf 846764701413228692)) (lf 66524816023593) (lf 5839151171) (lf 140203773485231)) (node (node (lf 55528357437477) (lf 92369177608216) (lf 55528357437477) (lf 55528357437477)) (lf 139101174472885) (lf 53332690001951) (lf 208915598770268))) (node (node (node (lf 1695903) (lf 3490067) (lf 1695903) (lf 1695903)) (node (lf 837765199746654370) (lf 131955623329876) (lf 837765199746654370) (lf 837765199746654370)) (lf 5704884293) (lf 1612349146650951718)) (node (node (lf 10330428900450345598984) (lf 3473729) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 106114751783081) (lf 13758980293) (lf 130307900350637)) (node (node (lf 10671579287) (lf 3506535) (lf 10671579287) (lf 10671579287)) (lf 1116998273120764056) (lf 118761551593620) (lf 141303419363565)) (node (node (lf 810742502202319010) (lf 1376296) (lf 810742502202319010) (lf 810742502202319010)) (lf 69823350956063) (lf 140202833862815) (lf 1720444884026638398))) (node (node (node (lf 84672462880915) (lf 3211553) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879686315) (lf 136354475212896) (lf 11879686315) (lf 11879686315)) (lf 5839052867) (lf 1117024664621465828)) (node (node (lf 7969822190145161560200) (lf 3539273) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11289668610479358230546) (lf 7449862223) (lf 1957999)) (node (node (lf 10625756950164884652056) (lf 3457393) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 104466222637210) (lf 123709622509781) (lf 8892402629997261095088)) (node (node (lf 126455112851618) (lf 116560312827956) (lf 126455112851618) (lf 126455112851618)) (lf 1581121) (lf 123710025179345) (lf 141304358904033))) (node (node (node (lf 99516339626131) (lf 3457321) (lf 99516339626131) (lf 99516339626131)) (node (lf 3154468903) (lf 138554169589866) (lf 3154468903) (lf 3154468903)) (lf 5436399625) (lf 130307900137643)) (node (node (lf 2214830107) (lf 3408215) (lf 2214830107) (lf 2214830107)) (lf 103916265447573) (lf 6510223437) (lf 110620845065368920025317422)) (node (node (lf 3422855203) (lf 3187075) (lf 3422855203) (lf 3422855203)) (lf 68723839311901) (lf 1818778) (lf 3080313)) (node (node (lf 97318121824393) (lf 1884262) (lf 97318121824393) (lf 97318121824393)) (lf 106115691323553) (lf 6778806339) (lf 9482770504547611443392)))) (node (node (node (node (lf 630813) (lf 3195149) (lf 630813) (lf 630813)) (node (lf 10994520702001000833058) (lf 125357211287616) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6644359235) (lf 130307497435301)) (node (node (lf 118208171532435) (lf 3440955) (lf 118208171532435) (lf 118208171532435)) (lf 62126769446959) (lf 1053955576194228418) (lf 68727060930637)) (node (node (lf 4228128799) (lf 3162467) (lf 4228128799) (lf 4228128799)) (lf 106115288703145) (lf 51132995625029) (lf 9372026984762097385646)) (node (node (lf 10773348923201055662114) (lf 105563317338136) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 139100905971869) (lf 69825364418591) (lf 17181941996))) (node (node (node (lf 1543675923) (lf 3277077) (lf 1543675923) (lf 1543675923)) (node (lf 1053944579064422562) (lf 123159664394326) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 11953940565911115702338) (lf 15638257831)) (node (node (lf 119309428007063) (lf 3457347) (lf 119309428007063) (lf 119309428007063)) (lf 132503030833321) (lf 15906480325) (lf 132507057823949)) (node (node (lf 14966579351) (lf 3457387) (lf 14966579351) (lf 14966579351)) (lf 34638710399019) (lf 52232641470535) (lf 132507192074417)) (node (node (lf 1026919682631073957) (lf 117659019165736) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 106115691405487) (lf 17114587343) (lf 17249067199))) (node (node (node (lf 29139004465171) (lf 3326241) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879686309) (lf 128658162139236) (lf 11879686309) (lf 11879686309)) (lf 6912925767) (lf 1117024664621465768)) (node (node (lf 87421711769747) (lf 3342667) (lf 87421711769747) (lf 87421711769747)) (lf 33538661834773) (lf 16040730831) (lf 69826572574823)) (node (node (lf 123708011454623) (lf 3424627) (lf 123708011454623) (lf 123708011454623)) (lf 1548349) (lf 123709622509721) (lf 811091)) (node (node (lf 26940786663461) (lf 126455917625396) (lf 26940786663461) (lf 26940786663461)) (lf 35738356162593) (lf 123710025113761) (lf 141304224751841))) (node (node (node (lf 117108525703317) (lf 3260715) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468967) (lf 139654083887216) (lf 7449468967) (lf 7449468967)) (lf 180325276237832) (lf 1071986469458493610)) (node (node (lf 2214830101) (lf 3178845) (lf 2214830101) (lf 2214830101)) (lf 103366442524820) (lf 12396716473473078771788) (lf 140203907735787)) (node (node (lf 3422904355) (lf 3416479) (lf 3422904355) (lf 3422904355)) (lf 95509714830349899919622172) (lf 53332555767885) (lf 25233924152)) (node (node (lf 128104984289445) (lf 2064508) (lf 128104984289445) (lf 128104984289445)) (lf 106115557105825) (lf 6913024035) (lf 3195139))))) (node (node (node (node (node (lf 141841429446674) (lf 3350935) (lf 141841429446674) (lf 141841429446674)) (node (lf 128105521160329) (lf 123157785346106) (lf 128105521160329) (lf 128105521160329)) (lf 9445602264933595545776) (lf 59930162520133)) (node (node (lf 954862087250813074) (lf 3227955) (lf 954862087250813074) (lf 954862087250813074)) (lf 16040468655) (lf 1486246156383649867) (lf 68727060930667)) (node (node (lf 6241624093) (lf 3211615) (lf 6241624093) (lf 6241624093)) (lf 35737953542185) (lf 123159329751244) (lf 132507192058031)) (node (node (lf 11476983971) (lf 3359103) (lf 11476983971) (lf 11476983971)) (lf 103916399665325) (lf 68725718556749) (lf 16712016057))) (node (node (node (lf 1679533) (lf 3162383) (lf 1679533) (lf 1679533)) (node (lf 102815948431523) (lf 138551351017536) (lf 102815948431523) (lf 102815948431523)) (lf 111063963566275) (lf 1062977070777794724)) (node (node (lf 1253401) (lf 3162431) (lf 1253401) (lf 1253401)) (lf 11215908654132681343016) (lf 5436448837) (lf 110016824881924623630434348)) (node (node (lf 4228112407) (lf 3424613) (lf 4228112407) (lf 4228112407)) (lf 136901614280857) (lf 1531274456545771540) (lf 62129856716849)) (node (node (lf 99517413499043) (lf 126454038577176) (lf 99517413499043) (lf 99517413499043)) (lf 9298010295745849426076) (lf 15101321423) (lf 140754468831420))) (node (node (node (lf 3422740499) (lf 3424537) (lf 3422740499) (lf 3422740499)) (node (lf 7315234859) (lf 136353804124246) (lf 7315234859) (lf 7315234859)) (lf 116561924366530) (lf 136905372803303)) (node (node (lf 119309428007061) (lf 3211591) (lf 119309428007061) (lf 119309428007061)) (lf 1080969475564880044) (lf 6376005711) (lf 139104127590573)) (node (node (lf 53328528793625) (lf 3342701) (lf 53328528793625) (lf 53328528793625)) (lf 11584834534455803985946) (lf 1540282755446259734) (lf 141303419347153)) (node (node (lf 1324083581899038754) (lf 131952670539816) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 140200551866543) (lf 53332690051105) (lf 17114587327))) (node (node (node (lf 46732801187861) (lf 3309861) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906349229) (lf 128658296356966) (lf 15906349229) (lf 15906349229)) (lf 127007486173379) (lf 61030076801067)) (node (node (lf 12550643867) (lf 3277139) (lf 12550643867) (lf 12550643867)) (lf 33538661720085) (lf 16040714439) (lf 69826438324327)) (node (node (lf 864779649745649816) (lf 3375481) (lf 864779649745649816) (lf 864779649745649816)) (lf 68723570860085) (lf 1117015867454570708) (lf 2040039)) (node (node (lf 26940786647049) (lf 139650057355316) (lf 26940786647049) (lf 26940786647049)) (lf 11806208975238511067168) (lf 1013431976446263456) (lf 141303956250849)))) (node (node (node (node (lf 13020446866) (lf 3514795) (lf 13020446866) (lf 13020446866)) (node (lf 8560118005452542083208) (lf 131953878499386) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602263833815416992) (lf 1603340847750594628)) (node (node (lf 47830433718291) (lf 3473717) (lf 47830433718291) (lf 47830433718291)) (lf 12819226791) (lf 13758980291) (lf 59930565189709)) (node (node (lf 10805813397) (lf 3342687) (lf 10805813397) (lf 10805813397)) (lf 66524279119913) (lf 5839167571) (lf 131407411994831)) (node (node (lf 55528088969251) (lf 3473791) (lf 55528088969251) (lf 55528088969251)) (lf 139100906021021) (lf 1826911) (lf 1153058409375531192))) (node (node (node (lf 647215) (lf 3293455) (lf 647215) (lf 647215)) (node (lf 129204361715875) (lf 125358553464916) (lf 129204361715875) (lf 129204361715875)) (lf 46734412128323) (lf 1612349146651181126)) (node (node (lf 18143619751945) (lf 3375425) (lf 18143619751945) (lf 18143619751945)) (lf 97318524526761) (lf 7315497029) (lf 132507057873069)) (node (node (lf 10805829783) (lf 3408231) (lf 10805829783) (lf 10805829783)) (lf 136901614182553) (lf 119311307415701) (lf 1657386792661942320)) (node (node (lf 125905692598437) (lf 138548666662936) (lf 125905692598437) (lf 125905692598437)) (lf 35738356244511) (lf 140202833862871) (lf 210015244632126))) (node (node (node (lf 10134659219) (lf 3244315) (lf 10134659219) (lf 10134659219)) (node (lf 4094009381) (lf 126458870415456) (lf 4094009381) (lf 4094009381)) (lf 125358554316997) (lf 132506789388457)) (node (node (lf 7969822190145161576596) (lf 3424585) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3557187603) (lf 7449731147) (lf 9298240007368015970476)) (node (node (lf 53330676293661) (lf 3375473) (lf 53330676293661) (lf 53330676293661)) (lf 103916399583387) (lf 14967038151) (lf 132506789224625)) (node (node (lf 127005338443943) (lf 1474612) (lf 127005338443943) (lf 127005338443943)) (lf 1144019871287689374) (lf 1585320401457348640) (lf 141304359002337))) (node (node (node (lf 86321931657363) (lf 3309863) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719399) (lf 139653412798566) (lf 3288719399) (lf 3288719399)) (lf 126458200121538) (lf 13355929156955920744490)) (node (node (lf 12550627475) (lf 3473749) (lf 12550627475) (lf 12550627475)) (lf 11363464594523139899412) (lf 6510223439) (lf 69826438324271)) (node (node (lf 1335331) (lf 3473785) (lf 1335331) (lf 1335331)) (lf 35738221977629) (lf 1117015867454554264) (lf 1892567)) (node (node (lf 10920724719606218145800) (lf 1753174) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 141300197744829) (lf 1153045214162190496) (lf 9482770506747171700960)))) (node (node (node (node (lf 1245321) (lf 3211529) (lf 1245321) (lf 1245321)) (node (lf 32438613270563) (lf 116561118134336) (lf 32438613270563) (lf 32438613270563)) (lf 6644342851) (lf 130307766132933)) (node (node (lf 87421443301523) (lf 3277113) (lf 87421443301523) (lf 87421443301523)) (lf 1450033) (lf 129206509461699) (lf 68727060930661)) (node (node (lf 1302559) (lf 3473761) (lf 1302559) (lf 1302559)) (lf 66524816023577) (lf 5839151123) (lf 9372026984762366017742)) (node (node (lf 55528894308389) (lf 98966247473176) (lf 55528894308389) (lf 55528894308389)) (lf 139101174472877) (lf 69825498701903) (lf 208915598770236))) (node (node (node (lf 1695919) (lf 3178773) (lf 1695919) (lf 1695919)) (node (lf 1053937981860438178) (lf 136353669906516) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6778626117) (lf 13208364209366475784230)) (node (node (lf 10330428900450345582600) (lf 3522881) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 132503030849705) (lf 15906480331) (lf 139104127639757)) (node (node (lf 12819095707) (lf 3359083) (lf 12819095707) (lf 12819095707)) (lf 1116994424494424216) (lf 14295793812) (lf 132507192107217)) (node (node (lf 1026915284316102818) (lf 102265856147496) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 69823216705583) (lf 14967038159) (lf 1720444884026638398))) (node (node (node (lf 1220629) (lf 3244321) (lf 1220629) (lf 1220629)) (node (lf 11611234469) (lf 138553498501216) (lf 11611234469) (lf 11611234469)) (lf 6912794691) (lf 9150666052579048063144)) (node (node (lf 1269787) (lf 3162443) (lf 1269787) (lf 1269787)) (lf 1482805) (lf 14027448523) (lf 62129856929895)) (node (node (lf 10625756967207516225564) (lf 3482023) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 855787295844155546) (lf 136903762043093) (lf 9445818464107209818288)) (node (node (lf 126455515512999) (lf 117659824472116) (lf 126455515512999) (lf 126455515512999)) (lf 35738356260921) (lf 141302345490649) (lf 141304358904001))) (node (node (node (lf 117108525670547) (lf 3162411) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243499) (lf 139653681234026) (lf 4228243499) (lf 4228243499)) (lf 180325276237892) (lf 131407411765419)) (node (node (lf 1946378261) (lf 3424599) (lf 1946378261) (lf 1946378261)) (lf 101716973625493) (lf 7583965261) (lf 110621361578709332567638062)) (node (node (lf 6644080675) (lf 3219847) (lf 6644080675) (lf 6644080675)) (lf 68723570810925) (lf 14899822746) (lf 25233924152)) (node (node (lf 128104984289447) (lf 1917034) (lf 128104984289447) (lf 128104984289447)) (lf 141300197744817) (lf 6778806307) (lf 9482761497348356702400)))) (node (node (node (node (lf 630829) (lf 3244301) (lf 630829) (lf 630829)) (node (lf 10994736874783114616866) (lf 126456722931776) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 97322144410151951708749891) (lf 129757943210180)) (node (node (lf 86871620378770) (lf 3506491) (lf 86871620378770) (lf 86871620378770)) (lf 35737416605737) (lf 1679437) (lf 68727060930605)) (node (node (lf 6375612447) (lf 3195235) (lf 6375612447) (lf 6375612447)) (lf 106115288703129) (lf 51132995624981) (lf 9372022478413690945710)) (node (node (lf 10773348927599370608674) (lf 116558433779736) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 7084401006900703232156) (lf 12913153249393488019486) (lf 140754468831420))) (node (node (node (lf 1812111379) (lf 3211543) (lf 1812111379) (lf 1812111379)) (node (lf 1417261) (lf 125358687682646) (lf 1417261) (lf 1417261)) (lf 117111747289283) (lf 1071984270166769830)) (node (node (lf 88520954912905) (lf 3178821) (lf 88520954912905) (lf 88520954912905)) (lf 132504104607917) (lf 1062963875027697860) (lf 132507057823917)) (node (node (lf 14966841503) (lf 3178861) (lf 14966841503) (lf 14966841503)) (lf 33539064487979) (lf 52232641372183) (lf 132507191877809)) (node (node (lf 1368103) (lf 123156577386536) (lf 1368103) (lf 1368103)) (lf 106115691405471) (lf 17114587295) (lf 141304358887647))) (node (node (node (lf 46732801122323) (lf 3359011) (lf 46732801122323) (lf 46732801122323)) (node (lf 12685025453) (lf 131956697071716) (lf 12685025453) (lf 12685025453)) (lf 56630687883331) (lf 1117024664621449384)) (node (node (lf 102815008792731) (lf 3178833) (lf 102815008792731) (lf 102815008792731)) (lf 29140480991253) (lf 13893198023) (lf 62129856897103)) (node (node (lf 106113677893785) (lf 3473779) (lf 106113677893785) (lf 106113677893785)) (lf 35738222026805) (lf 136904298930389) (lf 811059)) (node (node (lf 31338833174565) (lf 128654940913716) (lf 31338833174565) (lf 31338833174565)) (lf 35738222010401) (lf 141302345490593) (lf 141304224751809))) (node (node (node (lf 117110136316053) (lf 3309867) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449600047) (lf 138555109113976) (lf 7449600047) (lf 7449600047)) (lf 180325276221448) (lf 129758144315562)) (node (node (lf 4093911069) (lf 3195229) (lf 4093911069) (lf 4093911069)) (lf 101167217803412) (lf 123709085573325) (lf 132507192090831)) (node (node (lf 6644129827) (lf 3441021) (lf 6644129827) (lf 6644129827)) (lf 106115557187765) (lf 68725987057749) (lf 17249018089)) (node (node (lf 128105521160357) (lf 2080894) (lf 128105521160357) (lf 128105521160357)) (lf 141300197728433) (lf 7181459523) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bb43084c898a1e2a563b18a950ef5321e2f98610990b12742b94c838f9a1e72640cb1d05e122de18b877a9023204445b4c7f930e204c491861098fb1b9c3174c7b8b261eb263cca9718b531de0ee872a952f2a5c4934c7589f61ca2639c4fb0e6131c622e863298df1b9c3184c6d886e183a635c5150ff131a62c7857298cf1f843ce4c658fc21e9a631c6830f4931862c08c5f8a22144c55a4c5d8be61a3c21d860e98b71a343cb4c598fb61e7262bc5f318ab1a14307486b800e21ac3fec9770ff92b16562803095630084558886898a72f6c23b4c518ce219ac2528484989f1a3454f4c4d80c20baa5b8c06516e12ab6556892c98970c2c165835f05d1312640d8020988f163c2f54c4586e20c2c621cc2d0f312a6654c896a9883143c61fc0650a4d30f621c860e987710e4605860e98730c443bc4c3784f208723fdcb4f0c1d1fe63fd87f8986b11742a04c338eea0194617cc2f12e130c64c18c2f901e149a616cb9312fd30ae1b88798985301941754c278c1e2a644934c258d0e308e3ca8c05980a25ea46bc0310dea20bc486894c8f670ec43d9444d92ea235a1d1c423096a11321d0c3a300460e8260cc7e318312f0e2828bc296a30e645a84c21897612e430f4c1d983a307e362879c983b2da43ce4c1b949a156c51f4c178f3a1b143638c1698331e7436186c1182f00a460ac3990f41304e1868c11802602da607c4e309ae1d62445c39505f921c6438888a96031c1c5804c0d86161de2605caed0ee930261438750980f14a44758c059012300e4b4877498031ec45ffc98d17fb2e5c3ba48d192ae234259fcb3f0ee9203623d88d1101a25bc3ba4bfb8d06187a5fccb4712d12fde59d897897eb1b745ab487192fa21c25f9c59317662fc6590854091ef25b447b4bef931223ca5f6cb1712452fae01883bb105a252c4544be98362193c3104be78bf22f9622e862e97c706c432786a90c412e962638ba496b70c745ad490592ea24125f0c37f05f520c618e82c10809201e01888071061201641688051212167a5efc36706892f7627d85d097b724b44c488ca97b31d84294480b911a0d14405889c97af172c23f4bd587161e925e9c0ef06b52f4635e8028979f0e543d04bcd8de21eb2439c96d10e52f2e59d89229793261c40989230c252f1e5a78b14978b165c3da4bc38d7a1d6a5cec6c117392f0654b888c977f2a5c4764bbd8dba2eee2f8862e977311745dbc5f10c652ed62f886dd0c612ece2c987b097632cec4884845974621125d7c28f00712eb6405891497572e8c4584ba98b2e2e9e2e88ba589921eb25d1c97d11152e8659387ac973f2334492c97d12492e763618028973725c4424c91b10912e663738636972f202c4b5484b92ea212a5cac96b12da22ca5c9c80b12d61dda5c8c13f07a12e3e3d884d50f5d2e361ae87a0909b25dc4264b8b8d2e2c4a5c4cb7d11112e1e24d8578970b1de45c1cb3d0f612e062a084d30f592dfe37187ac96fb204c4c387b096f70b042064b7987160d525bbc2f90c492dd638485030ead2dce222802896e3143c2944b6f86c21e6243ac80d10e92db62db84990af52dae21f853096d31b1c0144b6792d22d964be897a96c72cec4444b618b1e1ec25afc3c115452d76404892e96b70b042074b5986be0d0a449c81111252d565aa88ea96af204c4c387ae96ab20245a9c9690ef12d461cb802891e31dec4b4897d11160bb2407c80f11e12d3e29489299252255c4774b4d85da2d2e478891b11212d264668b4792fa23aa5a2cadb111d2d0e0d8820a96831b743be8b3f8f5e2cf64b38b3b9312261a59cc77d166f18bc59acb1712cd2cce576877a966325ac4b68952965f116c3174b2d8be2184a595c8d112ae25ba593cb27130d21b64b2886c96530d0c44cc81311312c9e40989670ef51ffe01887ff1051234e40788d2964b1ac43cf4b2388c2150426a862e8fff1ffc42680da964323dc4b6898c919325944644b1f88ba11ea58ec77b15d72bac4454b1b90a221f64a5887c96330b2c1b382e8962f26244964b158872184a589c5f10c212c46222852f161f0c04586c39316170e440144b098c46188425e86bf00512c1e3118621097a111a582c2330d012c0e2f986850cd52c06382803895ff1bec3404afd8be61a343344937931224da57dc29300712be62f9867095ef12dc12d802895eb12dc2bc4af3896e1e72578c0ed00712bbe1e483c700712bb64928aeb92fa25a2574c77714a924ce4ab8932953b2a740034ae780ae149a572c35515c704fc2ba4ae1801e2b7e077857495bb0efc1aa4adb901a24a256cc4390a492b5656a88f295af16fc2de803895ab204c4744ad38c4a187c32881b49567001c0cc8ab295a30e3c5544acf8cf61a041338acd896e00a2565c49300512b26077800e958f1c4c01c4ac590522b0e0108ac18ffe207255fc29100712af636b86308ff31fe40034abb893619fa55cc05f156f019c55ac007156700843fc8ab192ea206a557c8f3155b204c555c9670ee92aa635c86b700512a9e24c8aa58b7a15ca551c37f06a92a8634b8a9f86e21e5a54ec0310ffa25dc4144a9b905200c254cc795152f202c4bf4a9592b226244b34a93884619e2548c1b10c452a265448a86951f0c2c4f54a89951206c4546c9eb15170c544da4a89860a0bec543c9eb0616273a542c10b0051) (q (ReplayFast.packedGroup 6 0x1e44acc2ff05fa098c0db49578236209a4a5c49b09261124298494185960c1c0cb82e89243110c48fc49b084d247633c825b0d01246e12b81b4921b0654589490b8fca3072456c2811b990086456802090bb22b442e4031921a00c246dc90d11b5216e486885a91ff2434485482192962082401c94b1005001e4a5800685ab259416a480192ca200244ac965112921964b2886490832594420483b92ca20ea40cc9651031180e4bb8602905f25dc41748fb92ee2502473c97711fd23664bb88d890f325dc43c486392ee218a41cc977107120d64ba8834914f25d4453487792ea21da434c97510d122ee4b688ba917325f44ad482d92fa20b2026c97d0099226e4be889a910f2624443418193120602450c8b91141209648d882491cb246c47d441f92ae107a3b1c9630ec522f64b08762917725743b1488792b21d8a42fc95f0ec5180e48f8602906b247430148339242180a28cc8e70a3120be4728518883f22f420f482d9176107a16ac88705a9060642f8180809b20cc0264825906a0132018c82f00612086416803080432094010481f903e0082401c8210041001e4018006900320040034d1b8be2346a69cc5f11a71374e36b8be6973317e45cc4d7784ae35da6e8c32117c135a618e8d689a3b12d468e4dcf834606b411b4dcd84aa0b1a6e5c15106120f926e4c0270751371e24c85729b8b005c1088213030607626e1c5eb0bca05942b54dc182be103a6dfc4e909b61d6226ec75309ba1d6a6dec3850f4136ee23987289b73126438786789b6f12642754bb198f62ec42e8493d92ae24f24bdc97b0ef136d60d782129b672c9c63d4db192ce2cec64a4d998cea15e2446c96d111924e64be893890530424204481d9b361bb4018882912ee20746cc86950d2600826d7c223052936b63598679096a187a4bdc97b12d136ae09c8354816301640584da98d5a1abc0144da784560d4a6d2c1050f31209e41380309b47096c11b4da188ba35726cfc6d50b1e1f226cec47d08fe104421e4d9b8b0a0de43cc4d998f2e1e541bc83770b0600826cbc5990f613656030837905d5364e08282ea900b20140184d91830a0d4a411c021121a208a6c7c75d0c1d36365fe89529b171a1c3cb4d898bc61d6a6c3c75309761d62664c4fb199231ea6c2c1330819360e5b288f49b0317c451747fd8ffa001a6bfc2a7158300845608882918725944614d7d80ae0baa460c977118135ee3428a329af3014408580889aef06140dd4d75830e0d4a6b9c9870e5535c60c581bf041525ee4be897b0f2d35be37387ac9adb124c2b94d6b84660d4a6b4c1b117c1359e1ae84069acb0dfc2044d63825a04240b44d6182ba03b40a04d5d9aba18ba663c6970f2d24b6663892c9abf125c2134d5d8eba15126adc98d0f59356639587971aaf2d944a84d5586b60d4c0868ace97a300c441388148d971afc5e846c98d92009c3654d538062209c44048c592ea23126a8c7af1a9f0ec44f54d4d804a008c3664d4b8f420f3e2ba857304ce04345798028879b0f3c01983cc993f11743ba8c9f0a8d341e4bf89150b0a341c3cc4d498b3a1ec26a3c75f1a0a1eba6a2c46b09b2139c3aa4d43851a08da6a0c5910ba234fe26285409a7b0094013839e9a7713ec36b86870e5134e63bb8b350c6534de17f82fb0226021269aca0d06c22882699c4bb0a0d256e4ad87629a6311cc2e64d2f834a1882696c64d0c4d34ae12f839e9a530b2c4f44d27860e27aa692c5570a65348e2f885f314cd348608685789a3f0b2c5aec45d0ec62d74317482792ea209a68ec4230939346e3178bed0c1d34660898b9c91d71d8c4758540929325d44a44d178062024c416894b1085345616582e89a27149449486129a2302a46474d0f8d1a1e52686c2a50e61342e3ca8bbf0a4923b64b688ec8a7f14fc23e492792da249a423c96d108d3416682898e9a131a5c5de8ccb0f29233e4b688ce9a0f03fc2e74d05926618ba681c3ab0815340636a867a99ff10e42964cfd8652101267bc97d19ed33ee1d583e691f31504317893311f133e661787ac99ef25ec3ca4cf5993e1df2679c6d919923252678c98f0e5e25564ab895499df1174676c4fb08ed2fe63ba8bf90a4933ae1d887ae99d311745dd4ce78d0a321a672c6dd08ba338e5f887ac99c3191430f482b905600c266fc45d0a892cde59b877499bb190430f4cdb9762173a48cc91b12313366343879499af2d9c3cd4cd583161842669c6830c4133461b38798999f1f0c33c4ccd8eee1a5c54c4ccb962e25e2664c729130f261c663c989129d331638e8678998701fc06a4cc18f2a32fe5fb87ac997b2a643bb4cbb8dba32e65ff87ac996f173c3cc891396ca244a65ac6d70bf218ba64bc451192d32ce03c830099630f642e74caf866601fc19c4cad832e2c4a655c6830c1d32a6652896b0ee9329e03282ec994b13ec2e64b5d96ba256a617c98d126325b44984b45832e0ba45a28b1491e730bc3bd481388ba13ec2a088f3102624442e64bad818e02f402a48eb91ea25f44ad480991d6202448985ce95ab143c22e84390a822b54292496b975a25aa651c35d0f3132860cb8b2c993f2fbc4b34c9d854a1caa64dc6d50ea932662878524992f1b543174c958db21eb2649c6d50f5932466058b14991f143c293481b80421214226881a991b302c3084c8b8efa) (ReplayFast.packedGroup 6 0x3b9c00385110a4a3b8620b88b8800f001c40088511056036c13c834a8f473b843d14eeb8ef225a45d18ebb12ce2cec5a387ad0f5e16642cb83b71dd3209c4158a9b18923a5421788011dcf144c02f88f2885f144421785249dcb2e5c44e4ee3912625cc769c77913f53b364298855104e3a54724cba50b9910764da8b8d060e27ac75282cb136a3924766879d1da63894491892b17de2cec40787b107720edc76b850f0a82221c269841d0bee2a6c3fe843900be14a276bc76913dd3926752879d0f5a26344938e491d9b065c7664ec788e61742724cecd1c4b1a0c60a86110be62aa44fb4b8d936a39247638b8d1c4a163c3d582cb0f420d7468a888911320d1406b857715e62d42712c79d1da61e747128c19182a2aa46f54e258d0626344c589271c492e364da8e491d8e0b2c76b858f0f562e3444e87a11dc30d7476fc3451db7035c2ba4ed7936a3b1c76d8b8d131a1ec41d88edf1dae287276fc7a106ba34544478adb0d063b7621c86149db70cec3cf835d1a2a222476acb3b1be13b1e0cb8ed51d8e3a946f74ed98dba287a58dc0db1636087a76bc6b10d763b3e5108c9514453a2650e8e890c9a1b745114ec7832e3b5476383b91d9d3b563ce8ed3982a305c60c8aa91da3297c36c8a5c9d8f264c408898b1136263476389ea9d97288436c8a22971b22345c64e499d4a26d43d6898d111a39bc7658e4917193896308875d1c4939261dc87ad005626344468e6f1d760b2c4c889191316226c0c687a106ba0bac1a2834300be04642e7857d0a3e312472488ba9d9f264c4088ebd13d53b2e4da87ad131a223475d8ecf1a9e3b2c5c6cb8d1a293b2e3d681970f3a1e841cc8eca9d9f26d43d6898d1316226c4c988111d8e223475d82cb0f420d74175834500be019406d88511096214c0a989911232200c2be85ce9d9b305c4f94ecb931e25543418b9d182e297c764c72b0e520a6c7074ec7911a3aec16583b106be0f8c68a82eb068a0d0c14c829f031a017c06d887d909e214443e821f10023b1628885ff11752eae0328dcb17560baa761caa91d8308a433d4ebf8a1e150a75ec35f02920f9275dc2cb06ca3ae603382ea9d6f0bac07b8344905f20bc45c4eb5802607ba252c66b094a19c2759c84d10f2087c1a48eb1807e036a757c6a91d513ab635a86249d57004c23f4ea98c82188207ac96912e62e8c44d881101e93a9e34c84f90e51390e2f986ef1c853a962c783ce81eb0b2c1d8835f01e93a8e0cb8b1d1a293a860cb86149d330e645a88af3097a15e474c85369a97352c4fe4e51932620444c5889b131a223416583b106be39426a5cd4b13d93a7e01f80f70fff09e43ff40f585d60d141f18dcb07ca00fc07a829900d620ec41543cf8f420f3c3ce4e9d807e393a6a5c33b1a431e843ce82671a96348435886c50052043408985790a6e3a6e2708d1c9a431e843ce82671a963484089802915e615e474cc0511bc534861338537097a112401484231a413a5e52786dd14a53a562c0857d15853a4e1878e6f859639ba290c2ed0eba14843094e91831a064c62f4b4d861a01945a68c3e9d1f144428987f89d1b15f473d4e8b865a2662744ca1d0c86287a743c3b1062a2e12742c6a70042251a679c68509f633ca741c4fb0db21ca2740c1530ba539fe0e181c1153922fe0a38827117d39f62ac85309cf713d42e64e798286102a73bc6230c3e09940da4e759842141a739c9c91caa29e2738c2a507c539be1b18e6d83260ba2735c1f103de05c40e44e69854a1cba733c4fb14e139962268c489c6f143c4c6899111da23dc71b4e6392321732730ca33192a28d272fc50f19c9397640889929cb717e472cc45d11f1395e32686209cab0a9418383e29ca70cb43c74e5185d60d146e583e501ea00fc08c8e4f81b601ac41d884e9c9b17e437388b91c97262c3d64e4990ee1fe42ff821e9c8f110c2134e4585361cba721c61115361a3c5614e4187720edc5624e3f861e1dda71ec94115d6303271dc7fd107e024a71cc83b103d38de48c8e358a821734719c4730a4938c616588b89c5f1e743d08399155138b645c898a9c571a0c3ce4e2982a6389e40188589c4b0b2c5a38ba311720bb468a85f50bee019c02f83630ff23124711c57d1c4310ec2924e1f90a6054a5c4c3b11712250270ec5cf175215f45624e1b9c360c5418589b29c3726e418789d29c3326345cb8e178eee38564da830f139d25061af89409c270d841f14e11846635520a6ca5514f226b42e785cd029a051c707c4f909e62b12706cb6718b5382e040839305f938264da83191331381e21185789c0b27dc34689f29c070c6400981f09c0304cc0b44dff8d9600a422286249bfb0a3414881889bf708cc6d4867a9bf336a433c4df7806e1384340891d046937d627284e1084d37ce09e80a298df17e46374df193d237be6a787b09bc337846f6ca770d1a29926f5c9f91bd332544fb4de794ee29f45378de58dae19a26f1c13901e1378653b8ddb14c9377e6918ddd8d1a183a6edc5f30c1d26264c48a710d1a297a6ecc4e90e3a375e01985c09bab1ce43a086789b9b04f40524c1d936a0c4c4cc49898d0e1a5c52e497d851200e24bbc2c504c225d612a867a92db108c21f896292b700244ad4965804a03c24b1c679123a1b4a4b0c67b12bf189448dc185123525760cb8b1892b7))) (q (q (ReplayFast.packedGroup 6 0x1e4419d8d4f1332158c76b878f0ece164c4fa8ef912fe25e44c1888d167624645e68f171536160c2c28ac30a66064c02b82ee9df3164c18689990ac60edc1dc82cb06ce33446cd87970b061a0c298853300ae3be43d6898d111a24c4177819303be2b0c31a846115353be636a881d0dba27dc4fc86791526193424984489dc700f428b85429a832b0c77a8a9a974f17446a084c50a2e024c2a348738dce29aa421c41d1c6a3be4058447983260bba229c4ef0ba102c622980b110860d9c165888d05d601646ca8d15031a39bc43983b707722e9c4c08979130624f444c8b3b1232120c3d684791e7231241a488771dc6209a23cc7ad07620edc1dc82cb06ce160c72485cf0b9a00c454d80af1c1e21bc44284791d65120e1db83b905960d9c2cb87ab10562a6c4008ac31d66120c34985ff0cd12e9e1b382cb111a0bac02c8d9500ae25747378d15076e0ee466887970b063ce462488231e86209c4a28597174e0d2445089930f5a207437186a4974f22346ca8583189221dc0c6862d117614544f68d2513dd210e446836705960bac421898312322e9c2c280fd0b9e3cce2c98ed69e63155c2b189a0974f210c4c1891912f22cec4468e6f07620edc1dc8ba71deb165c7248ba50b0638a671485d0974f223473788211536216456181530b063bd2421c367111a34540c682cb05d639bc1d883b7077233446cd87970b063ce46248ac3100621dc42a883d02a601ac02188271176165c3168349113e228448c8993174d18b6332821e816322744bf898d1e8a223c444889110ea21243168cd10b060d9c3cb8d9b012a1eb436a83670f2e1a0c1db83b9103a02c42608bcd0dc627dc4fc89f50c8e19e43a886038926141a058c3b70772208454d88510c0502561db83b90596165c2c985c710422a6c42888431586091c1a480db012a02c2316cf45111e21d4444897f19a2160c1b387971b36263444e83b1076e0ee47998f471e621eb4301ccd10b060d9c3cb8d9b076e0ee41658ac3103a064c12386a3049a0d2406d804b0002000c443862d0c053d1e1db83b905960d9c2c785971e8e2a6a7a2c97f1e89114e229897f1da72e5c7694ee38dda087a23cc6e7055607240f7445399a2366c2c18ee3111a233c47b8b97059639bc401883d06ce0bac02b8ac3076e0ee43bc8a371536165c2998537085213bc7a4805900263d0c22984789e9328dc03589ad008600f42ac8543148d3b8e7718f449e8f2b0c1238edb06913d164c6889d19a2160c6cd83b707720b2c1b38d151cde3ce40c68ac310460d2454d887f0b2e087c40e87ac9e7b0ec41db83b91e793d0e68a8e6f1e83063455a4f3f8a2e01142a14f3d8ef225a45d18e6f15862a6c2cb8f309e77110c298462d8c5a07aa79cc2cb1cde0bac401803f1e6f214406d4d7d9afa14ca28cc001000a1462798c98d122a21547988a9a9e6b2c747494f33931a2454428884b1042214c2cb8f31974a054c2e84e359c6a27fa793c11d0b9d38d620e8e351e4e27c2797c82310fe087a796c2cb12fe25e444688bb11320d141a1817f0cce087c00d819301b63cae02f82ee965339bc1238b2911113ca64df82cb06ce29541878ae912d2259c5b2889b16761e5c1a187af0d06198c10a86d50cf62942793c57f19a225e459d87b10b2e16643d78367059622641a18279068a25fc44688ed1e2a208454d885101b6019c177852702e63bf2792c06705dd3c8e1658ebb05d6017c06d4f2180ce3c7e1778527031a3bf278ac51300be149a71ac41d1e2a38d44f84f1d9266217a5c0c59b17013c6e269854097e3166c5f88bcc9c6b15fc6688983123225fc47b88ed1dae164c2878e349e2b3c544df89c90afe30146684f15876e0ee478a8a55061e1ddc78cc30f05960d9c4b4896716ca2e8c44d8cd10f2e3a4c68a8ebb05d612c40c6805f0a3e312440f8801110e212c43b85ff01b6087c1a44f159df23c5278bc5cf0f5a17340a184c908121034413825f10a60e9c07981529e2b15fc6688983123225e459d897f111a23b41db83b905960d9c68a8ebb1cde0bac0c6805f085e39262cb8e48885f209c2178a9a883b10744e74e998f3a1e8474c83ce9e27383c2e64f118be6277a787c9e10dba2772786c9df0db22782785c063016d3c264138a9b1d2a3c2477e88f29e13018c02d842f989210bc3fe4f0791b22a6a782c5f70bea1ff2781c5931d7d107620e89f09e031b9c528441d883a27f277fce95187e3bf628885130ff90256022809497af2244424880f111e234456d8065002610e47778bd718253bee0c382349dd7001c6254d4b8ef225a45d18e6f1d7625c448c8967167606340038eeb07720edc3d58e1c883b352c20e89fe97570d7c5d54b8d8a1e292a20ec41d171a3bec70a89c89df72e3420e8ef9861e27ea766c4390a51387676681531c393bde165877912d22e8c17680651cde3aec4b8891912ce2cec4b788750f5e1ec42cc85971dda209c54d885318923a540a98ef589ea174a779c8870be617dc2f881c90dea0a840f54ef1839207aa777c4390a4a1d7458a4eed84e609f40f54ee984f22b12419c8b90a52105c4194ee78ef225a45a38ee8800f1de44b38b3b0f62165c2cc87af12d22e8c75d889b168e0634165800711362d1c0c9818d032e0b2c2be8e951d22208c54d88b90dde1bcc13c8833082e0d0c1738528800f) (ReplayFast.packedGroup 6 0x2b0c405c4af1d55064e4f587e313f103d655487a480bb001c4fe805d016226d41878e3f12d22e8c429896f12aa226c4928f350b1e15d406b85c50b2e166428d82cb01ea202c3d7834506960d7413c87a5153620e443c819313f21b6410f8001031a01ac176480b901625364fc87e31a9d214e1658d9280bb02c44fe858f0aea15cc06b89b5061e38fc4b48ba312e2246449c889b124a3cd42cb85990a360b2c07a805d0f5e0d141a5835d06ca09e43d2882110b23d8c419c9f903271f8c35d86ab143a28840cb8e4280bb165c2cc83b70f563d6c410885913d621e424082cb0fc627e47b183651a2a0bac1a4818d00ae017410f85370ffa12d42ff866916a2318a003c00713e105363d883b707721eb4371882110b20ec41658bab1e960d9417540078162053400389b50f620ec41db83b90f5a214c1868193147228dc50b8c391e6a1f8c4b48a351cc224945d186e3189a2a6c561849f096212b45a8857d1d4228ba2bec6b10f49064e18687b107620edc1dc87ad059616042be883314fe28943f18a79192a1b8c36e8a73153620ac018884d1d2a21b44a6836303260a84737888f111221d444c8e1d0692036c0008ef09c3b1b5410a82170cf63bf43588ef314c120ce032830d0f620edc1dc87ad059630e479a8969168e2e8c1768197031a3c244118bcd0dda3a4441948538f620ec41db83b90f5a0b2c4298a39146e285c18787e3146a1b8c3bb882112d225c442c8ba312323a4c5d58d9386ca364a5d5c1531c1e1742429c58113f61ec41d883b707723cd470e4007936a17142cb85990b1e0b2c429830d000e28e451b8f351c7e25a44b780f50aea24945d1889b12aa285c06b8c4d0fc628d440587af06961b5436c86e5042a28cc54d8879158619ec10f84ad0d6206340bf8613145d202e3d58f5b0e5202562588ac2800f0c342cb85990b1e0b2c0038a7f0aea035c04a87af175628943f18a790dca2a6c74a8363101639ba04ac0070afa160418685c50b2e1eac7ad8f5f1d2a1f8c1b18e6f14f2223c44488910542255444c8849012a1cb2429c85313d9352e54d8b4d90f2087a429c9fb0b2e3cd474a8f5b16990536058885313f626d44f6814d1ec1214e4da885313da27ec003c5970b323c241db800690a727b44fd8f6510a62d361878e3f12d22e8c7758d4a90a70c3c71f897112322e5c2cb8599076e0ec46a789fd0fc6209c79e89f910a613e4740414d8f620ec41db83b9061a053451c8a37142e30e479a87e312d225c451a8ba312323134789414d861a1ec41d883b707721eb41658f6b14fe28943f18a790dc63d6c426814d06c6064c7378b4d1112144c77e8899042e0d2400d80da829b0c3403280a7029a2454476888d1dfe06341764f6b98723c244b889191c913da63588624989b0b2c1b28c4c97570b2c5d5400780ca0c341658c3912d22e8c00382ec9e13019418682cb18723cd44b48b4717460bb40c68f089ecf085433d4f618f620ec41db83b91e6a3d9470ece3f12e2246470e4ef7904e3d826a5c30f1a963bda7b2c30f0ef22bac75d4f35861e3cd27b1ce0f1d013d864298e809ebf1eac6a84f5d86d21e5c12383429c8b1b947224f5b87720edc54d4f59974a134c23e4f578d4624327a7c3b11e9d02c605889ce9eab1ec41db83b90f321e542e68e4906d212ac5624f5386860d1c16980da9ea312cc2834f4f86c205441f24f4d8152173a7a5ce490b9e387e41380fd1c3d0486090804501b502c605889fe9e9313bc22c847c9e8f049c08e80b49e8b048c79c40b1816227c2438c88d11392116165836719a21e5c25888711df204040828d95108a02da77cc58b10062402438c1931cde093443881f09c6b30b41b382cb19a21e5c20e8e07820a2c7658e82ea883b12c42c589031e6a0082058ce35083a02c470389b49dd30b2c4b489671746226c59d8d1506861ebc1288ee89c0f0b2c1b389ed1df20c3c1868f450f6226344c5888d11ee226c1a2834316ca085406b82cb06ce33446cd87970b06091c4fd841b0a6614c43b387691c0e266402b80730aea15e4177800f09c2062c2e081890066075a20dc41b1e613d162c98ed713f53be675b8ef896532ca475bc2cb06ce3ada77cc2cb06ce2ca44bf8979111a226459d82eb068a1ec401f859901b6213c41d87ff00d52ca6165836719a21e5c2c18b291df21ec44c6898b108e223444d82eb068a200c01f8f39107a048408c806b002602d220dcc491006207c425883d1e7e01ac06d82ef024206342a385430836200275bcd9b12fe25e444688991d6d3c5e6cd8bc11b291ffe2cb859905960d9c77c897f12f2223444c8b3b05d60d141a187af00b21ffa77cc5970b320b2c1b38cd10f2e160c5948ac310462a6c4a28ef90f5e26344c5888d11363ce41a24ef985960d9c37782790dca0d0c352889d111a2572594c2cb165138e671c806a816302c44da4e7b930624642e74ba78b0639ea41fc83f10aa2a6c0a98ba68127151c2a080490125210e1d883b707720b2c1b388430ef225a44b3897116ca2e8c44d8b3b109233446cd87971a2a0bac2c1825100b2025456188031892208c3d68a9b10a221dc4a2881d0dc6036c35283490322087a421c3670ef225a44b3897116ca2e8c59d891919a2366c3cb8d150b0609446a040b19c6a1074058884313da0ec41868305076e0ee41d582cb06ce)) (q (ReplayFast.packedGroup 6 0x106c10b89ed0afe33444bc889916760d143d8889f971e1ebc09282cb12f222641a18279068a25fc446803110422a6c43f88511e5a144c77e80db031a3c92241c4470c49085e10b8d4e88f30c3461442178fd211e42418eb713da27e4165836719a225fc4468979113223b42cb83b707723d6c415884d1e3e017c03380db0692227c10b8efd100222ec20b8524913f33441dc80670b2e0edc4108859130624641d88f62905f2f04175448385960c3478b836709060b2c1868f170f56165c2c1857f0b8a227c51a4479965220bc5d58983123225e459d897f111a0ec41db83b91a4e11e47a58eb78afe27b2693cbab130624644bc8b3b0f5a0b2c1b3897f111a233c4768d2713da3adc03382ef03d206347ac85271dfa3d6a75bc3b1076e0ee477a8e9d9dd6173a693c5851a4d20be5d58983123225e459d897f111a39bc4174e519eb63acc76287fc905f0d9c165888d05d620bc3d683b1076e0ee47a58d278b0615fc72086e314692eae1d883b707720d9c6688d9b0f2e160c2bf8a350d3e390440186e310b21eb44c8891917552ca61db83b906ce0b2c1868f17165225fc4bc888d11322cec58c82eb1cde1eb40c68065146a32543718eb31eb52ca6165830d1e2e0edc1b38cd10f2e160c2bf8a350d0e1a7c72088230dc621fc3d6898d1316223444d87ff96323d147a1441b80ba0d9c165851b083639442cc8d4f0ffe349c75b8b2912fe25e4446889905d63a741a247ff85960c3478b87fe9ca3146c6a78e510f613416378845b1a0a2f32799c5150a81106e0038f3308353de6000803f08f2087a7bbc1e50e5d3dce150869f0e553cc634e8728890733444bf898112f2223449e889905d62c647378482913f3d6c7208f6f05421a7c44789550e59120e02c818d090520fe66889130b99106e00380b10fd20f5402e889f1ee626344c5898f1322223447b8b651136255448c89f906ce1e5c34f8cd10b06366c28d82cb107e2ca41a2841b0a66015c17781e51e721b747b84f2f8dca3cba43ec82310fd20fe1b387970d3e33442c18d9b05960ee41db883f1e6214cc707805705d60bbc0f2872f0dc621f241fc3b707722b0c41f4f7597de232a7b9c7ad0fd227e47b6c6dd1e713d0e1a4818d043d21f61b38cd11b3621f279cc76713e9398e4c189191949227e00380b10fd2146c02e836705960c3478b889f131a262c4468b6511362c641758e6f19a22ca43cb818d00ae01642c183b9076e349479c8c49069221dc316821f11721a1c52285151e85227e003805d01621fa43d687b113f23254371889f111a3db244fc30d16320634737836705960bac1db83b91e2e3d6c7078f6f1d66160c731889e9edb0edc1dc82cb061a3c5c1b3897f19a221f63cb88270b061a7c624405d936a001c058805d10fa27f2791c50f0a812c6e27d86dd0e5121f63ef87db163626344c589931136204443e8f6d13d521f644682cb146a288c1d8835f060e3af41f182eb1a2a0d141a18e6f053200fc0c6887d1e452c6e16589f91bde16644f583b106be0c1c15287af07c61b9436c88b31162223444d8e6f05d634541a28343007e03dc0c68b1a9ee313ec3974f6f861a31347378ac29edb0ec472ac35f1ca93ba61d887b0828f051c562405d80ba27f2761c03f0695017677480070a3602c43ef805d1ca21eba02ec0b1000e1f7c28d833b0daa01747618e519ca227aa761c7b11766163c79885730aea14cc29884b50846364c03e8073150a03c401a800f1d8634727b5cde30af1017605880070fbe27ac28d8e5100ba1ec406b8f298b1e15d223cc2cb06c611e2774c0b1000e27f43ef8d4e9c6b3494574cd930ae905360a68572800f001c4fd48438d52187a003c007108626fc1878e35145a2ba479483b9076e3c6271ac51b061e38d2421c843061e26d2421cb27000e210c3d88b8f0b321ddc75b836712d22d9466887970b063ba27b2c6251ec3246c33f4f5f8b02019c6474f3d8c821aec3104f1394e617cc5304e278b9e173408d815309f2389a784c3b11dff0d7c6e54e51860e3942779c4fb194a04042e84007800e2ffc4fd4007800e27c2778c4f70d121ca2003c9fb000e27f270ec01308f525366c98578800f001c4da414d827215e2003c00701620c3c70e814d0162001c4a64eeb82a63a0641088589cc3174425485ce9c3b38744a64e4380263d6270ec30f187225a44b8891912de234479a87ad0f621b8c5d18c4d076e0ee47ad8e0f158617342568eaa9b27042c0288082829b1ddc4b489711746246474987ad0dc61ec41d883b7077205324a6c94d0f6120be3d883b1076e0ee4165836510a63d2c175414d829a208442988591755001e00389fa80bb0b2c1af8dcb068a226c458400793fa0174188877912d22e8c626896f12aa226c2cb85990b1e0b2c05880070aea035c41787af06960d14122827906ba0d7c54d80310f4a26e456188850d061f8c27a82a70e62271a417c5970b320edc1d887ab006226e444287e3138e13ec394872f049a0a9a003c05d06221de44b4800701623cd46c987af06222e8c626889b0b1e0b2c2ba80d706960d141ae835f105e1e92419c0e5001d20be13c89250b26165c2cc851b10661b6454d8879043e0004002817f105d20ce2cb85991065364e79a83110ef225a45d1896f11a225540588311189a1eac1db85970b3225347ad8e0f1d92) (ReplayFast.packedGroup 6 0x2c418689990b1e306a058c02f13f20d9c16589ed01621eac1db83670596170c66887971f061a743438ef910a603ec4478889126622641a48ed70b363d6c43c821f02fe05e4443853d0c6e3ce260dce251a9d079644e898d1f6d02c64bf888d1af900be1b382cb13f202c43d8898d131623b4446893116ca226c66887971f060d0c1a2869d0d2e1a1c07d880310462b0c624885110fe07940178217043e3a3c01586e504ea22ec06d800300be20d431a8c1b08e614a210bc88d031a05fc177851f117500be016802f1ef2036a0f2c0fb03bf170c77c40b193f202c44bc8b3b1eda1eb2058c3670f2e1a1c34e8f8319a2085c1db83b91a9616247b780b11006208c428887f0dc61eb44c789551316226c4c6893105963ce47bd821f0692036c02f82ef03be079431a84c50e5d352e16585c31df2041407d8f390dba1eb44c6898b111a24c444d82ef1ef60d246a581e503be1b8c3d6898d131e24c44aa872f098a18d479c4217876e0ee41b382cb042e25fc4bc888d11322cec58c82eb1cde1eb464a818d0dc62a6c43c821f069203dc759421786ce1e5c343869d19a23e0c1db8fb31c821b8c3d6898d1316223444d82169f670edc1dc82cb10a603ec447888910ea226459d83490f5a1b8c3928fb31a953ee6018887e9f6706340bc81ea9d4701747518d269eef019c7204f259c823ddc7924f219eb60b2c7908e409e6b2134165801d094e14ac02f8eb301b605fc1a44f2f8d2e1ca2751cea313f60d9c165830f0eee25a44b38b651746226c59d8cd10f2e3e0c1748fa910a61a74343818d1e6a0d0c79787ae9e6b214c10b4ea386ce0b2c2e18a79061e3a8c71f8f3512d2259c5b28ba311362cec668879710a612c441189450d4a3ecc7dbc3430cc61eba7d9c96916ca33441b3879717460c3c42983b9076e3c6420e490b8d3a242a7d7ccd11f063dbe2c485871c8130a6425812092171a1c10b48a19142261202ec05d1369202e1848c288a7f143c4dd405d8a7e0b2c693880b12163dbc53d8a2707620d7c183805c9edf163c19d87dd0f3a1e8469e8267073e043408885770bd63d0626b85089d9b099c1cf490b921627f2712c7eb19e305942f44c1b95363d6c678490b8fd60b2c2e189f91f6615942af855b1216389460d89a11456065c18680651c5e0bb4521888f15b6339a712c90b1f66157c2b287eb059616742cd8ecd061a26944cf81971c5e143c3ce89a91c4a17cc7d74ecd8b863b3436c8f41111e22244488adb12aa2cec407884919ce3ea44d28a2f153601946208ef111ce304c080858c9e833dbc4c6892719ce26947a08a2e9edf1b647d487af1ede065c6738d1512460cf449b8b029edf26945178a9b1ede3d044a98ef09d9b3edc7dc8891101e3b3471789a89d9b38bc519850f00ca3b327d9c7eb0b1e3eca7dccfb70f42065c1ae8d149f6f38bc52e4fb38f3a1e842f284bb16a1202e7d9880a9e83004c2878065061a0b2c4768847111a22ec29480b305da31347378435082e023c7a04fb5884a137c235480b93f227ac183880a9f6714fc69389f913fa242c7d98deb131a249c7d989f713e6339e0cb8ce69f671fac7174b4b969614a260ac7ad192a1b74533490b8fd63054485453f8a7e26d27cec5b10b5a00e27cbcc571d4b2f2c64a48af80ae14a229fc8af1f320b2c29f405d80ba3e5a457c8af13fa3a947ce4fb1867a1eba7d7cadb10bd3eb64aa87289f5710e44f94fa9876e3e9e37287ae96d31b145b44fa58872315a7cecf9d13f53e8e46988909f43043c2f74f9d9c5e3e727cfc43508ed3e761878f9b8eee07c64b38b3b1bd507b60f881ed04de0aaa7c9c5f911713c9616583651e492c96592839912153b562148c569ce70c3c5a948af8596349c7c98f990a7f14fc76a8e73144a0ec44574e738eee25cc4088d4f1ce53b567cc82cb14f2288c1d8835f0eee25a44b38ba311362cec175834506862e3c3d78e9f824a3a7a29fcf99067614fc4058a250eee3a1e76a896690170ec47cb8e5d0f6114fe53c8e871445055e62680131cde16742cd880b0f5e1b944108a9b10b23dbc0ab84f70a7e02d2405c7ab1c8213dc40587289f330c3c1838a249ce73e5c4f548af9ce60d7c02ec8b3116222bc446889b167639bc68a834500ba0d0a7cbc35f1ce139ce512835f1ce53e5670d87769f271f944fe4f9188ba3e3e317875d0a813d3e1898f4e99e31b9414d8cf09f1b3e0c7c48c491f17160c34e87949f1316147c3c36b0f31051e27d8ca5174e17442c281469f0b24546838ba718913e0e1b48f818d3e1e5a688c8f711da344475f4c77976a1a5c63b8b129e9b23b447b8919191e3d3475f4f7f86d21e5a0f7c1ef03da09241554f7d8d2a1e5a678ccf10f5d3dee2fe81c10c613dd62988f63884612d42244f599b2614da693cd27139d39ee73d8cd09e97117423b4f459032207a7a1cf7508ed3cb62db80389e57035c1a4445588aa3cca574cae90a6d3c5e02b85369deb15642994e8180ae14ca693c00713fd2f0674081548c5b05fc3164bab911a0baa5a6cb65113633443cb8f5d068a1a74594c0fb1df1001e00389f08fff161c2c48f731c81106e0cb8f2b1e09085e411887f06ce0b2c3ff40b186ce22244498b3b130a1eb466887970dc6161c2c4869f1c8101765c787af031a049413c8a9b0db22d32003c9b500ba0d9c00382cb0162)))) (q (q (q (ReplayFast.packedGroup 6 0x3872834c01320d141d61bc806105e141ce2cd8bcca0e31024202874d0fdd2d2e0cb8b4b0ebe2c52837c6e70f5d41b621685f50c2541ae2818750a0d3115c23d50678afe40cc3b08c3ea0cb0ed456250638afe3262830c57320bf13a433c505d823a047c3d84b95854a1ddc5ca83e2a0b704ac5f5505982ba179a829c27b20a5415e13a84850ce141560bd817105d12ac655881c6a0a709bc1f15051898a13f27f9c4391fe630f2827c38b060139b61b68e6ca09b0db4174904b84920f8a824c57f19a114d62ac8534a08f15fc6154f459e8a0052822c8650339410e268862ea0830a4c1e8503f84620f1c1ad503d86e20f8a75cc36f1d7140ee3bc8b9507c940e62cd84590a8140de36c87aea06b200c480858c825f04bc0525005a00a1ec2819c37100ca15fc175888d12fe30aa715ce2b0c1d2f5e0328bd6905f20bc3cb50318dda209a817c6a11d4240b625687949f030ddc7c0437d86fa200c452502b8b0e1e52814c2ff07d60c02267c4cf204f104c24250258b2a3c9a811c803114a0dea810c5bf0ae5407e4438aaaa03b0dfc1a94ebd875e3af280dc3b91b2d4066188852a978b1b8c5e25017894e12a464c5015a0260f9408080fd191d404e0838103191d404637185970f59403e0c88efc82ff166c0bf500d8fca1e82805c36712f540266028796a00f08c433d5005971e2012303cb650f2a2d1c45c86070a49400e18781970be6322a800c16508193ffe0cb8c8a9ffb04fc09c8356916f05441f288b3172e22da7fdce8f10c2066a7fcc5f50bee1fe25ebc19717ae0bb25a5c19716953fde4aa872a969710e458a82ed0eba2d2a7fac6dd1ab13fce3ae85289123117400980650a1e223c444889111a22fbc424847d186a304c276858f028617ac3c585e69027143c409480982a220246204ff18c66024473f4fef887610cc55a4fed910e25e27f5c5f911f13fa627085789fcf04dc1e54fe5826605aa7f1c5931be13f8635183730f353f7e2aa85329fbb06646434fdb8d6a1acc0144fd980fe0bf27ebc02500461b427eac18b1fa70d741804fd197b611f27e7c45f08c22a721cdc39b073a00a27e6c4bd0f393f2e69087a11f931e741c6838f097a00a27e3c0e70af13f164bf87969f871b543a94fc186aa0d6c12c83a89f7f0d5412c835a9f7b1ca4598877684eb09d40bc821c9f770d541ac828b1b453ede0d886209f670dc418381971edd3ebe669860e9f5b17cc36c860f1f4732747bcc92512a13dde2548ef89edf249c4468f6d8c223cd63af82e89e4b14cc6c9894b0af13c8609981669e3f06c478cc6b50d660bec17f8eb3822600a2684c5f7059a22ea559c191156531de1bb86a30f2d2e962fb82cd117111ce34b85f10dba31dc3d787ad02563acc239862f1a3634244978931095a24945b2895316261e5c3948107049e31245d288269b7712b4083824f1d8931de36e85f10d2e26344c5898f124e24c45b289551626183c5da8c770f2a1e5c395824f02e212b413781071586208c4418867054e2a7c0cd44738dba17c434b84730f5a26344c7892712aa36ec307447388e61b742f8869712a625444a7892716ca2cec589860f0f2a1e5c3d7824f086e041c7598ec595863942239c6dd0be21a5c394872b09ee11cc307892315b62cec4c087af0f2a1e5c7598e51020e092c5614eb38dba1a5c13d8271176a24b43954ea3863e2f82737c135013d39462688e3f82562a6a712c059059e0baa585ce0b1615386653b8a6f157b17e455e4c678c32186c25f441d98ce349c4fd83b7077238fc78c8e3f12d22d9466883670f2e2e8c18788530b8610726a5c5150ff933d62588ef899c70ae401c4c678ffe319c4fe4cd3885214c2633cc191a9d306e2228cdc969b14142f74aeb8d76319a485cc191439227e02b8b1c908f0afc3ab4845855607aa41ac7e10f411ffe00189b48c6f085c1a1452b80ca30e457582ea883738643d8421782e6090c10f417f8dc6116467140b19f5a260202ec177033900be2878cf50a85000e02e8d271d4600bc4fc80b102fe0d9c1658003032e1a5c3cb897f12f2249c4468899167618441a28fa9171e049420d8a9a800705fc1b382cb000625e444c8b3b113e0d12001c17f06ce0b2c66887971f06161c2c4868710062b0c62488511dae16742cd850f15361b947d4898d131624c445d889b06860d1410b827501b6000c41a842f88ba18d20bfc5c302fe262c7b687ae82ff0d9c1658b4c82af062c66940b193f200bc1b382cb0b861eac05885650abe156c0ab830d133e05fc7d78f5b12fe26044bc88ed111a255444c8b3b0ffe3dcc4858f1f0d3a3dda0abc2cb06ce0ec40ab817f085e224c4c28fae885f0edc1dc836705963aec58c82eb1cde063402f8f6f1f5e2efc217417f8b36134426389a1002611e47d1847c82af267c5158013108a25fc4c08979108e223446789551676055a058c02f13f202c42e1863702fe25fc4c0895512f2226459d890b0d3e1a7444687ab1dae166c2958f2492171eac3948ba50a570ee41db8807121e20ac1658367111a1eac3ff8f5b11da167c28788bb1836129c485852b1d8a180402f880098370d9c3ff8f731e41242e00f8f348c6f1eac1db8367059605fc4bf898112f222344aa889916763aec58c82eb1cde063402f863712161ca231bc3b707722e94728417f9f5e166c76b40b1805e) (ReplayFast.packedGroup 6 0x480609f91f2a3ff10e423b51fd8be6316c3468d0f0dde18446368107049e200c5618901153616642c551fb81ce0d628fcc22b0cf547de7cb89dea3eb1b9c4ef51f3826e15d28f8c7ed21b947be2fc8668a3db05942f6487d90fa09d28f5c07700a947a61e291a0a3cf04fc2f5409d813a003a8f2c68309da1d428f1c57f15ab164c56a49138eb21d4c2768683122617328f0c4d71ea1477e04b800ea3bb057401c51db9a4e27428ecc47313c1475e12a82c2a3ab17740b18da90ead344668885cea3a733ac5fb9116a3a3073410751cf997e343a8e6c26306a5472e0be821ea393312443b821c8a9316743d881270a91471e22e8d1b8dce346a8e2c5a70071470e4e891c1a22e46fe5fb8ee89bbb17cc6ee51bd887246ee22e8d1aa373143c7f68794a36f28240cb89b6a36b0c1c4da51b3941e1a5c50451b180a603c2676c43919d946b68d68a30a35f17c430751ad93ba293c50f9067134d46ae4678476956f14440c88ab6a35308b41a951a7874615ca8d2c11307513d0e287845d087213ec7a18c34a3471a0c33c8988a3430f0c01c50e1a066268285bc68d0d2e290c37e8a449c671d747194fe386e242da20ec2d70839000e0ed800297af0c345eb4fad8d0a3eb27eec3d51fc51ffe3d487fe800f0b5c0034ddf8cc2377a38cc6911fb91c5e38b80370e3142de1bc90b6883b076c20e40038f52000a3ffc2d70ffd001e3d48006891312248704fff861e3ffa86cc5f321b140ce18490329cdb0c1c7364c1b8d7a306a6fbc4e91bed31f62fc8c7c8c5b091c3164efb85123bea212c4df0849424e0c290929cdf014c737519f8afe310a78bcf1705d9467600481ab1a6d466e47d8a9aa333164c22e84771f1e232a8cbc9551d0546563ef879ca3271e642e7825320ba42d28c8c2e905e20b3c035518f80b20bb289dcfa72275463668e8572a3171a4c56251899b1a1ca28c3c91b06a546162c98c94a307002c07851818afe32f28bfc367105d45f62cb8bcca2f711dc2e28c34a2f30c8c17f517786ce1e5a8bac1b122e70c7417d51718306074a878c5f121e145be0c281b6a2db14b402b8302a2d708cc33d516980fe0c028b3c3711f663f126c7cb47124a363a8b2c3e507d209c415451638fa22f3a613c4390afe309a8b0c5f702e21842435c86b038d2f662f98bd8a2bf0e143d2515d8de61ebc13d914aa2b730143cc515992d217c4492860e9b1f363c29251578afe1e52489c9130f2945562c9850f0afe15046c18794a2a710ec5fc5151849a094c1f4514f896212ac2e9514d84960aa2229c59708a5452e2f88630a0cf0c2483351498d1a17cc62d8611228f0d740c582faa28b0c543bb51438d3631228a0c6ab0f4944fe1098211030606ea212c42508d944f6355879ca2771b94397513982020f9289bc561198544d613e8a9a92db110c4b65133801203c2898c7b1024e150a897c375225b16243cc44358b0e10d4292509f853a427a895c69f05461caa894c50f17f1449e21c8bf8a24b11747f888caa247201c48785a0a2430dcc34f897aa23f01941784f1b89aa3c6a5c0cbef16762e0288ec1ab0601446e34b8c22a23326344c588ed16ca43ac2924bfb88522fea88bc3610f2d44560428300a2270dcc1f15111898e1354394510f893615ca5ecc685191914ae188852b00ca2f62886c24d07c5442e3ba8aed0c2544260778358a20f1a34308408b818e022a6d2cba316ca0de46d282f0a20b07641044a998afe2a62881c0730ad9309e34b8c269a171a1c68551019266263c63d50ff8a1e396287ec57f19b143ee0778578a1f334ec2bf895116ca336287bc4fb08721ca47bc860ea1eb30bc3d750f397de30d2878c57f0872309a877cb3b16fd43b6214861ea1d710a45fd8794a1d3034c06a804f0149439e03f8532a1cb00c4871c86f038d438635984410cf2139c21350df86c227a286ec2c10ea542a632290a8a1b70e2c1a950d98d0a19a286bc00b01094356119867ea19b0bfc17d81132199434e17d90d1870e0e2401450cf85fe0bec3108623022612f4866c2670051431e86385730aea12640768039219308c41a982930cf5431e8638231219215c424c8355219704fc01c50c98cf215e42748af0a18f0d642b8867e9f4f09c47d350c58f2a1e6434e836b18913fc658b8bef1f1e15042a386f10eba145428b8ff09f1f2c5c5f78f8ea1870e0c0738114a18303ac2ba45578aae14c285fc7a10f3a0e3c5ce50bd95520e743d050bb8a6e187418050b9924e223479a861298db1a8463650b786ce0ddc1dd88a7189142d65d385cd0b9e13bc07f8ac4a1673e242c18f831afd42c63f182c10eb542be6168799215b171c81d50ab8f5e2e3c82e8273153542a632486d2a14f2d9461550a58042251c35250a38eee2bb462b4fe99fd215d2850c14f0b02173a041c1130105427e1518ac49e671044799509d955a374a84dc4bd0891426636b8e5aa12f0c2c5a948b7862e22da84ac10d01e1424e12b8234a123043c2054e3f898e38fa847c7cf0f391e6e1b8879a956710ec2198ab2a11b1bec31f508b8a8a13442a1508396262434841508983863bb431850878fca38ba842c1952107063c55a508183220b34176507f8a1e2d2e0328b4aa0fb194c3c7507b8e22401a5a7c0131d56414423d47378e6e17aa5a5c439169e2d2a83cc36d03320bc283bc45d0872)) (q (ReplayFast.packedGroup 6 0x29ac51889dd14820f5c9135305806e00d418080851d460f42976c03725da3fa41a88767260a186c9abc651265d4c1697687671fd20d343d2930508524bbc2c785b709c2169c86a9355a6a24d029a9c32524dd4d069a08a7aa6a3348c4c48d1b1ef230544c689271262183c52e934f947e374c52d534d864a0bea7bcca5914ee29bc6f08f791a75346e4c48a7d14d229c452f8a45266e346a9a5ca831492164c52b5349a68e11cc98dd31b147d4d1e527859314814d1653e8a450b26294a9a1c45d14854d065418a4914ea295c536933fa41e374a7f5ca4514fa29a453893370dce3faa99eca59147629bc99dc57f10254ce653e8a6924e229c284cc3ab261642643d892fb131d4cde22e8a68a13329f453b909914dd4cd61a8932e9a47348c52e85f914b54cce4c689270c1e27ca997c1d703114c4e9978a4aa5db4c1401a92ed0c364c4c7f4844506a20d340738189005218f496e826905761972989d2ed0c364c1498985b709c24cc43b85309a61229e2998c5790c7a0d440c4532f94b2418c51d530994e628dc9848a54a65b15fc5fc5313801a15cc2458446a5db00349769312a657291c2c98a54a6273fa41a687a506a24c141d5842921aa15cc2db85a726254ca631e8188a64f29f45388a5f0be61ec498ecbcb0c1d4c4e32a865f039a06240c59313263a4c4c99289891bc24c3430a8a5d149a1b64664532592462b6c59d896f0eea29cc81b8a80a647003422553218f4a1e741c287f4a63f15fc4f8531d94fe29d45ec8a62a637164c52653198afe293298bcadb12de487a98ac2fb06020c8c042531394e2297c53c93118be6442a987ca7b150629d47cb8a62a61b28fc5228c5714854c163b29304a61728f45158a4514864c262bf8d0aa60f15dc1a687a4a60b4bc430d93031fd211141a8834d01ce1dac32e8189005207dc13453038b7a00342239301896a15ca97fca7b14fe2924536909d14e94bf64b792fb92aa4be64fc89f713ea34ec4f852f793b227944f189e113be2754612c57f18494bd654f8795142e4bce2bf8a1aa5e316f4977c573001a4bb62458448a5d70e3c01452e98972111a973c24b1df14b96073811306b14b8e2dd8038a5c300a42498df8a5bf19ec3568da923f743448fd52dd851e0f4296dc13500a6029296cc45d0a1e11dc46988bca5af009401383a6a3db1fb48f652bda57a452a96ac1b1063a0c0a969c1c325a31bac3184845838221125a6c7ed16994b3e34b8c8ca59b0b043248210a59710e44928b4718ba2ade58a8f150a5a2adc29252c99fd234742bc489f913e14da963c7a10f3a1ac45b492c5821a044c961cfe90af2347429b52c18eae1d4414082550c9e0b0a1efc029161a0f7a8e8c1a323a14afe1858c2d15414af659a877aa577193c91652b985a6221a95bc645256b069458352b392aa23443948bfb97f611da958c55921cd4abe0d683029e8b053c0a88f44a55b205c00a453580fe14d2738c3151ce14aae03289989f47339c3428fa2a5530d9c8bb88a106894a9e1b38d8aa54b22148b252a383221fe2950c5d70a614a7e24d8678a53b0dc41f2529b8a1217ba94ccb510f4d4a5e1428756a52b1e74935883495f713a409f8afaa5271fe4215806c9e17052c78552918e221c3c01c528f90ca207a946c49b24314a2e90285eaa0a311ec828847ea51300a42228530a50f14242f34b9b8632004c3be8b9b01654a1612e82c489b3136423552838ac214ca940c1ab05fd49fe5b38b6ea4fb00642b380d0a4f706cc8668624a41716ac90550318e020adc3aa4f9f8a1e23aa72dc6ef2061336e80b8f9e99631b9c72d43df80f60bf21ebc5930afe49ec3cc83d70ef2259c4b88b3b123232c45d943d78b260f5c1ef8cdb176549ee2bf859312fe25e44c18b97167624643bc8bb307b6173a93cc74d0e8209a281ec5750ae6039c565409586e222cc4bf898d207a0f9454f8c2b049a42ac08080949b4f0e346d3527793320c5c4f5527593520c5c5104f218bde3c842f2527384b208e2938c6e719f231ba937c1a305f549b63d0879d24d71b041cd52698e1200e2933c22f00712a562fc8a94a4cb2da43d252638e9617a2930c1670bcd497e1c18381005149763d2925b871e49661c68028a4af1e843ce838f16d149563e690bea4a70bec6578300a4a31f8485f524f937a0c5450c524d8f5e2e3c46b510d84a64432825c24f2095492e1138352a49313a401c5247860a0bfc70a52458dfe490e3808038a48319e433f828d0dfe00e291fc253204548f60cc8b1304a60ba291dc6ab0cf948e64bc8b3b07aa37be6f789fea46f068c00751078be6441a91ac263037548ce1848e24a4630994180522f897a14da916c1b11f6e188c25e90cca457099c1328302a45301ec18f82fca44f1dd44b8891912ce2cec4b48b650b26143c2bf8c7b1b36173c6198e490f62417413f8eeaa44b15fc6875223955219ea39bc48f0ae51cd639a8736a443138c2b9521f8eea27ea04fc04f013d36ae09f8daa917f367445f85d0a43b116c277847ca437112429b52198cfe19e41468234a42f1f1433c5215851608d285ed0bd0f39484e3ef8e2ea4230994014520f9266263c36e8c7aa41b164c672507d86561fa483e4497801a125c11b520b892600a4904c0e10ae9481e0d28dfca36304d48d847478bd21d1c2f35205821e059a901c68713bd) (ReplayFast.packedGroup 6 0x31543d8898d172e1dd478953238b1e16943b793868ff7163c3ab877f0fe616942eb85df25b6377418293ad0c92348c9b99323019e015c4f6858f180229945418a4b1bda143c3fd53ad860a00648748c1d264628926eed3ad278e1ec44c68b970eee37729ebd3d727d14fae1d193ab27cd4fa61d193ab07a60e8c9f3caa500714f968c08a06984f299451d8a77150629f452c85f3184d4f8e2c785a726e21ec44c6898b172e2d943ba8a3714c229cc53f922514a94f863f18756a7bf42543d24c55a7ba1ec44c68927172e1dd45308a7318aa29e29eeca8118164f629edc10d23614f665328a7718ae29f29ebc033074625964b28578a7a701449ba5309946e29fc523850f2611014e02993d31cdd4f563e083cca7a74dd406a53879a464f343d8898d1316249c5b293d113124e1a9e8ca6314ea315453d53cf93121e5a9e6ca6514762a0c5378ded21e229629e4c47314f14f1e6f08a8292cb112c227800b12c94eee25c844ea70712e43ab52ed804a009c1d251a3a5da480401c938327764ecc8d153bb8c364f0a8d1d38325da480401c83c725920d343d28d1d0ae6163c1de828505260eac21491a30ece4eec98ecd23278e194c9e48a63150629d453d87b10d0a4c729e4c98927921ec44c6898b124e2d943078797279728741b889daa79329944f38a7d1452378454b8aa0a78f27f44ff87b113e626344939330a7771d9c006877f26ba4d4c32c53a9834e09a29aec757097211228d1d38325920d343d292ed1a3a15cc9008039078e0eac8d189fd0852163c9ae89fea6cb0dc44bd5323a6462e0c5415323a4ee4ee49d6896716fa37828d1d38325da4c8c900803927860f1c964834d0f4a34742b9858f077a0a14149800d075610a422480270972468c3ab93bb0bae4d928d1c18b0cbe27fc0d193c70f62273c8d1898d1316249c5b28615153e28729b2c18b0b1e0eac32481bd170b14cc03f936514fe2e145415365a7524d945c1cb8327714ea65308a8114e61ec45e59106a7074bb4900803905162ebc9d4861b03113b964ff87b1167a4eda2a5c54b08d524b649692fe97bf29d45368a49213a29ea496c92d141e29e44f087751dca2f7a7a7c1630051397672e8f4ea6bf348c9af87b1270626329dec989277a298a9e3ca6314ea3e5c53d53c5931218543cb8a0906ce276a9ddc18b050a0a4c1d586490eae06f43f983ef26ee4eec3d88b85131a29845398a7f124e441a9d4d3b30066003400492c901e200942245323a5da00349d493230c364f0c01c80ed027e15dc68e8493088d4f0e14793c1845a06229dfcd2313fe27cc3d8898d124e183c4c493bd94ea1a1453d53b9a4ee1dda9b2ca8326ca4ee29ddca6514ee4c445404fad94d2299c7d68a1ea28b26f48a28a18a77327348a28a28a76f349c70b8a10a76b1ec43d793450dba4d1a9d9c293051619ea9d8c7ed0ead4dce9b98a80a75f445c51453ad92462b6c59d896f0f621ddc54053a9801a111c01284b527524eae09f81370aed4ea600480f10af14dd608580f0a5db00d4976803726ea0f4a99fc64d0ca2349c50a8a0514162834503933f141d4e9e4ee89d713b2279c4f0920f27414e966938a12a747349c5084c71949631c45375375a5da00dc01a80090b7a2a9c2b98fe9091603c4011810d021208e49ba539f85962f7a9bac00d0892186c9ba876b0eca4e7c32e492da7461dd45358a73148e29546e9892d1a754e8e4b4896f113624cc9d08bdf140a282c6e98a0ca74327744eb8dd313bd203653c8a69148a1174406539f83121ef40fc81f7081e0f2a9cec0d101a6043c044539b8bf218c277fca4f1416287c4ee8eff134d4e664f693978a1e27ba9caca350a1e29129c9ca330bf228c29c8ca3513c22dc44d5533da67a292a9c7cb510f494e36502850f14054e2e5418a7524e229b29c4c77514e54e1e307879526334c64517537b8f4a0fbc3ce52ef8b7a15da976c03725da3fa41a892ef0c364dd63278641265d4bbe976800d075610a49778647089212d486a8aa50ae6163c2db9375031627fc9bd93859a464e0e49389310c264c0a9bac5730b6e191c2c790d50ca63fa41a687a507564dd49c0cdd113fa27fc9bc937b931a1ec29bcc92712624cc49815375806e00d41e853319a464bc2981ca5d147e296c22e8c7ca5e3184c6ef89df032e2712977cfe9069a1e9497683ab08524bc4977858f09c243549b893030c9230049b95303a6063fa41a687a525de138486a842925da4bc42db85a726e2136c274858f07564dec9be87b1131a2e5c998818b26ea4de47ec8e16a6ff1dd46eeca7314c2377453f5331a662196a9bec3f307e21d5a9bdc7a5006e00349ad802708914de65c29374a6ef0c7c7ec537594e6298453f8a4714aa441c5e58bb2970b38245c2537394e629845358a7f20de2f2c6ef537195022a0c3ba936595da3782439cd2326ca4dbc885887314e54dbe52e86e714b54cd63ea85e4a6074bb400693030c9a112a981d2ed2646190498193350b6e1dc2996ca81150628ec9968a58a66b4bb4991800d088e12d4320864f0c3600dc99a8576a6db1dd4535536b95022a0c51489e71c360dc481d536994e64d9e9388a6aa6cb1ebc4c68927172e184c9b1c77514c14d8601b932ea6b34d64536535fa21629929aec7b1131a249c5cb877514e6377c530535b85861fcc3ab5359949e))) (q (q (ReplayFast.packedGroup 6 0xaec984841b18494dee796936395be26242b9533f8ff64d541e84e2d806e0a2c1428d1d21f615e4007834d01ce1104a03480d8072138487d47fb878e2b5c1e3935515be26249f343eb8ff64dec3fd93550372186c8d183eb1c5a110c222880d07a600dc0078d1d19664cfc3b493ef0b814cfe32193d70ed2157c99f480d837238b4222844307d61fec30d91a307564fc40078cb326c6163c40689ff0f62262c5b28775254f28445398a7f14f24a9c4f1536387d64d8aa0fca7714fa29bc84e8a4aa7e306e4716844508860fac3fd861b23460eac327800f26c6163c65989fb083627fa659cb0d19654d8e9aa936307a54aa64e28a6714864fc44d441e5a0de282c165836703ca45da716c3eb0ff64d540dc861b07560f4c01b8d1d1c5a1934328857901ae4f4c81492a8a82b50544ff5401a72a143ca00541da82e1ec44c58b65283727c44fe94198f3215fc5198d8b1469505e53b8a83147629f453790f914b14aa69549415939e4ff63ff89e8a553285454189e7275a0b2c9544e2d87d64d541e980371a3a1fec0dc861b075615cc2bc858f27a640a4716880d282619143b885a527f9504e70b892c901b25a44b38b6516761ec450a880d15054ff661287b1131a2e5c3ba8ee5946e29cc9fe8a7e984b30945414e2d8b1e193c3208ee50b4a27fc20d8e2c9963143c658541186064f4c2bc540f83e21dd2612ca7714762a0453e8c2514b102ee05d82089e1b3c344f3492d94222a043ff89e2901b29dc53e92a713cd0fae3fd93550372186c8d183ab08520f0c11e940f088a4b2406b93d30ed61f143b687650f8e1ef458781d90ae6347426b898901ca00a4423865d057609a41f683eb0bd6082449680111a5220344f189dd13be42744eb540f8f8e50362b9940b896a108c22347fb8ff60f32a04ca1113c60b2c1a2540784d200a2a02ca1315061ffc4f25403940a1ffc4eb54018d0e290a9ffca7714fa292c537845d0a1e17e436b88f8a7fb295453590f914f14fee03a8054a7e3117470e53eb950229cc5238a6b20de11749eacc2f18f94f165068687141d4eb653b868714f91fee3e387faa74b4bf44fe535f9432287c6e98a22a6ab00d468e93aaa6474c8c716877712d2259c5cb889b16761ebc43991f5264e0254509532785960d7c1a24e2d946e28445398a4714d6278c165850f0bf238b483753239476285453b8a29149629bc4f38a8105960c2c2fc8c88a3ef4e946ee91f70ffe280c5068a0b141e43e450351f793c227744ec89df21f227526eecd2714292f261af901890e728848378a1e8ff715d42b981371a3a00dc1e541b9a3460eac3fd920110e64b24077834d01ce1e944c4857303720ef41e08f2d170a47142c784290b82003c27484db087e00a43b3877f108e4d525c2c58f23ed06e63fd887323464b2407789890ae6163c1a687a501ce0d4490083ab08524c8c1e89041006e0a14007843f005209a499385c103721d9c0c589ff1a461ec45e489f28373062c2c78b850372197c0d689cf151e37720dcc58f277e19240dc4b85a6be4dca0dcc18b170a06e2993c5a50ede457c3b493258fe61d5c32a5323878e4f9a8fbc42926fd2626211800e90e721cc3d2879d07de3d8c9ea857290e71fec90091a307564c8c9f8887307a60a3c1429363275a4fbc214858f277a4c3c993865f27d64c948fb93fb0a5e26228fbd30f0f62262c5b2898d124e37749e293cf05c247dc4ed53fba1ce14cc00b80790102082400781ad087e00a2992d32527b14eb690083d3006e17049d693fa9ef32a0c7bc8a7ca7f748041e980370b821dbc32a53f9a36e27429e3c61514ba29347418a5e973f29644d88a7d139a4f1c27d8b9f1d554fde4c693e9924e24c43079302a7af4f5c2bb51f5a3ea2772439c7fb24024c8c1e9829326c621cc14293e8a7eb29845398a7f27e7291c53591c78d1a471a9f1ca651506292c6f691bb14dd21ce9f893230ff648041e9803705260a3c14293e30a5e21ca9f1d20127c54dfe9b887b1131a249c5cb937ea7e34c8c1e653ef8abe4f8a9f6c079001d4fae1828ddca7d34efc9f1d2c927af4f4c29953bf8baa175c3ab53ad9a4a4e1e9e992c89cbb39747745363806e46324c4c31d05fa0bfc1ae818b13124f3c4bf8927172e18549b15003884211aa58fc96f13021dd488b8a2490e70eac214915f0eae4df43c583ef05fa400c32493730eea25a44b78967124a234459d93c70f621ebc439818b0412004400b8559268e1b9c58f8a42a007349c5068a09142628444db89d10d1a400a9c2ca7527031b9c53653238f8e315298eca0d141228448518a0ea34f0c8c17e515f8972141a62acf630ae51fee1d193ab27ae1fec62a93070f3a1f048af87df07a1457e9eb83a318aa1fec8d3915f260e1e743e093ab238a1fd28d3d3d707463154983879d0f821fec9d587e307a13c4e52386e721fd31563fd83ab08524fac62a8f13234e163c3b393be9e27468c9eb87fb18aa4fac1d193ab27760eac21486530c8e113c01c80270ae616dc27481b70b1e1dfc3ab9381058531569f583a327560eac214857327c600e2576caed1bbd1fee9eb83a327560eac14983bd078e0a142bc8573069a1e943fd4a8f951e27ea3fdd3bb0852163c3fd932318aa1d9c7898659263a1ec49a6898d03164e12789ca7714fa4f1c5258a6f12462c5c6e94c5593fe) (ReplayFast.packedGroup 6 0x502c223865d0ae615e4a4085bd0f76546401c92d7056a5136203840b0652358aa0dc76b0852549c984877512d22d9430d941b15125132a42cd1d09c616f43e4544d88524c243ba896f1266502c2238567287619742b9857929020094a428fe523620c04a269528a8370d74a0d552daa4e256c30d86410c9e502c2238567003215cc2bc9481004a12e42de803923621c2c3dd875705724bb40b58301019a509c4fe94852a5727eca94d4af0eea25a45a391ad27323e4aa93c5b928195496947819aaa47301c0828bf8aa3f3d8ca4054eb967637be6f789e892b7256c32a94eb2a3d52aea5585d70f39547e4ad951f0ca9548651790a31465547e62a858f12b610a43b589ff2a3b27cc4fb8f9713f1546e2bf8a4eaa330c7417f551781e2499c2748576aa2b544c24994d10cf60894a6155138cf20a3433f55118e22534433d8225298614caa87c311133154364fa950b8dba27e2a84d49f0eed541ea7a8038aa0b072c0c4550380721c54a80d4d1001d53fe5248a3913ca2dc44d754fd83420622a7dca131aa22a0aa7cc0330e3a533aa7bca0f19a22782a7ac71529e7089433d54f181d6003aa77c69722ed53b64998b1ea9d736e47b18c550cf215e43888139007153a60d682faa9cf1fc42f5812d02cd53964f994e388e627e2a70c47314454c5e98b930ea947528c3ba4bcb9796525aa6fd17713b107fe17e81ff060153762d28770a9b752ac62a44e389c63472a6cc2590601535e1cd942ca99b020403c8b0d00524ea4007495b92b65334a378025004e12d462a85791bc6002490c54d586ce273aa69c3670691013e027800ea98f14cca408499298e5346933867aa99f038407594c0a99b52fc4ad54cb9c362e82a64ca29143231ec50d54c7a98653161128038a98752dc01454c1a97a00a2a40c573290215e2a5fcf630cb61bec33c54bd9d82003aa5dd3ed0a6552e69e98300a96f01dc00754b5949230d453654b3869250ac4fe54b18ff23e12a57cd29139d52b65218a51291e2ecaa55d2c90a66520609c93d292b704bc62a858f29023d8c224844b0af200943d28c191bc634f4028853312b619242a6877092b7256c1828ed393fe37c4769898ca9530c145c954a792d2259c4928b3b1bbe4e043d654a593f65264a5285611c115296a4c8e0921ce3852a51c969124a525aa50ce090eed527e54789ce825f10a4a4e40d181aa256c09780d0a93352643bb549d93fa4c5e98b9496a9371dd4a4cc969124a27f4a4bc9f313ee38146ed5495941228349fc85f30c25524e50483b11439524650983b1144d4dce5088a2507624dcaa47ca0d07622882a46c19713c9522e15c8756a9132c349bb8d6308154cd62d49334a713249c5cb8ddf2711521e5308a2f147e4c64894548594e634d4a41ca33233e2942a40c76b1ec6112432d84b9154a40842b980390e160adca3fc7bb0ead51f6a1287991a1e34d2a3cd4790dba1b64533547b94d229145f38a70a8f329a43738a70a8ef169c27554759a4625fc4c08927127a183c52e8a5f1bca296aa39c64d08914e46145828504d14d569c88a44a493108c33f93b315260d442bd813f2491468e8d19355145e28d462b8a32a6ab468c9869355225229cc62b8a78a8e3271475589a8a8df193c2244cc98db21a1c664546d9486164c528546b9c2e25a44b38b65167627f43d787b1171e1e543cc91f506f227dc83794690b32293aa34c6930dde2b12a33ce6f0aa536de2de87131b6d51969d9822b0cf619fc24c871ca8c74354007546185160efc01c545f8f5e51764fb945b8dce27d2a2cc79528af27dc34389f8a8ab089c0075453a806292aa28cc7b1409513e5088cd113c551360668207019d512e3ef8c16a89327344f384791361511e64c89eea887510c9e28794a88b28e42878a48a87f28cca1f8a3aa88733444f08cd913bd51064bf8979172e2cec3ba87af150150fe8378a30a7cf00d49f3543da54e50f43ba52a794e629fc52a8a6b14f24a9c6ab8d3aa87b25bc4aa893325f250ea9d0d3a113c150ee53a8a4914da374c53d5439961a4b52a1bcf4b149d50d6501938d17f150ce0c4800ea863280c51d87ff13a950be3e88c1696ab2d5464c542d9a4e27a2a15c36706c2274aa14c055001d509e70d8c1d144950965048b6f1439508e58682fca52f0a4c94b54218fd2211aa03cc0b1bb54f9e01b83d2a6ab28bc8948a60a34724ac56d880f12de1dd451b8c99148d3eb64e18fad14b52bee51c8a49225229fa0dcd1a303724d549f393b315f6110c9008ae127e32034007533f8f8e40f411587c50cf52bee99f93550372502c57d53efa1a20c029f3d355267e06e47b18afaa7932b7c9824afb95f64dee33e83510af14d560dc93b323464cfc09f8df700714cfe0dc93b323e64c1e6e3803887d7502c1f58446a60b443c0075099954e00e2716ca61150229fc9e48a6a88371ec44ff43eb804e48620dcd1a30372186c9aa83eb1c5a106c3ce87a5071a0e3c1c28029096a4c1c3e083d08837468c0dc83eb0836110c488cac92591106e8d181b90c360fac7169355075610a420d864d0c86502c9f3803926c6169c2c785b7282e2df49a0891113e242644f6857f194a4e523fdcc2f20dd106e8d181b90c360fac7169355075610a43fd933f26f64d8c2c7880d1312003c01c84410af2169c1a8834d01ce4c140148269057e)) (q (ReplayFast.packedGroup 6 0x1cec2f543eb9da6502c1f586790cfe1bfc0a692669da702ec4ad861b1da655243228db92a521114284955f2aae54443b786390b825344ab58574aa2336e4284955f0c725344ab5857500725444aad95150bb20454014556b906600a4aad8038996732cc007555792b6186c05d8ed32a9219146dc81b92a521114284955f2ad61fbc31c8033299e555aab5c5ab0aea18e4a6755698ffe273aaafd2532826259c59d942d216637be2c78deeaa9b16ac2bb812d0bd5552605d8ed312b6186c0dc865d29f61114830954d2a92557c3f795670ee23bd42ba854d0a66043c0148e0105760ca42034ef5a7a63bd46b15567a0e2080c205555faa92557cab0d4dd0ae9557e9e98fdf0ee15536aa4955f2a9a55842e055658ab2558e03e8532aac355042a680390a66544c03b9515005219dc1438268aa9b55242ba954100720394aa6555faa8a1424a6e90b2aabb01f494150b38fe242cc2b085e4aa9355243b8506189324182aadc2252ab30ac4134555792ee102c0998574a9d753aca09505f8932417aaaaca070b262812aa9c9e7061628a276cced9144553e6a7c93d2aa9b00a411282af04d142ce3f885750bd60424a734ed38176256c76990b30c8a36e4aa69529088a2c34a16554d9b7254a428d8445161a504ca02892d12d238545b2954caaa3097c1d3554d86ba1e64a5785c32aa2041458e89ceaa53502c0a69528a1673b4c05d895b0c361974a7d84452aa642cc4fd858f0eea259c59d954d2a1a27fa859cb0d03b60f541ae85730aea1264a7c810d27a600e41d3853304d60ad411f82590ee219ec2ac86d5157e005c104830513f61dd44b4896f12ce2d944aa8b3b13fa1e64aaa8ba1142a29f452c90b31ee155563cb8799096255543d7812b13e216142cb8ac4aaab285453e8a59216617143975553aa8a11b623695170ee155463cb879909623be434f89f8aa9f2e845378a4b08ba3e3aaa6c7ad13fd552e4298ef8aa2f16942aa93daa9f7502c22383eb0cf219fca8980250012545c01a871c9da702ec4ad861b25da0e84a7d84470c7219ec12c80290102043417f8575060a163c76955478efa53aea758966a9f74bb405d895b0c361814214865d088e551c0ed83a125da0d7433087712a92552c03c82ff0a660c142a68575260e043413583a5047e096433d86d513f61dd44b4896f12ce2d944aa88d1167653ec4f887970f3212c42c28823158622144a286a51bde171439782a7215e394423b554ba12a3fa4aa0554787424bb4aa295472a821dc403c8fdea7b715d49ed8552aa9300d4a7c85bb0ae9551eaa285ab29f215d2aa2c4992a87169c2b95541aa06499c00755038cf62afca195501942e289c50d9063143153b63b58baca687299c733934308ed423e2ba85790b7a347205dc0bb0f3a1eec847541b8686048c06d508f92b602ec3d2908f190650bc214876b0ae612d41cd876d13f6527c4fc95430ef940863ba896f11a23d2c4fc4c538e5e0934394421f86920d1413b821e885f13ec22e9063169211da0fbca052a5e334205dc1b9017616fc4ad8ccf28361dac3308033006a186c3028429204215d425a80e1025a03aca678029001e1b5433b823f0eda1ee40c4932f037e07e40fb840d04d2111c284835d074217ac17f807f18a61dd4217896f14f6295c5368a4911a233ba629ca5514d6291c53c84fb08ba314c31a442f8eea49dc4b4896f13e22d94468893329da282c2178a04a9db3e244bd8799096200844a38f4b0d49506e2df80352319333e2df8035204215d425a8d1d0dfa533a05dc95b0372506c22280bb0b5215d49e98fdf199e2a9ca81943d80720394a7a8028999f16a42b988ad290a1dac3ec8ccea5ff0dc45004ccfa5fe25f45088a7314d6291c53c8dd30d0e53b25d6c9fb12fb27e44fa89f7213a27ba456c5a90faa521411cc6fd0f9102ee4ad941b088a186c0dc8239154e50f43b5876d199e19744568bad00721c54a7a9515056a19ec014853312fa039405d4bad8372256c30d941b047250f43b68ccf0ed619744568aa7014a2eb42ba87c32a012eb69e980f10a66043408495410ad922b655387f72a0600e438a94f52a2a19ec3e48efb0a6622b42b880bb8ada2eb405d8054aa8725bc4688f4b93e227bc27d8f4aaa0f1dd422e8f8f12cd50f6a0d8239154e457c4ad861b0dfa534433d943d0aea1eec3ab92c1057e0ae411a543d8dfa534441995071bfd08e64ad941b0c364b249e9853304721dac3b6865d0ada45e4a1e4829821a20a2aa0c32901960814202553f8f7e102a11cc95b2836193c00c92c927a614cc30d81b9047216e42de856d22be1eec3e192db0eae5504a9f82b915ad55066ff82b3007154fe0868109060254f619980ca8473193c32092c901ae186c21485731a3a52143b6803709821f5c0eb82391bfe03c4004803b047a49e41ae89fb13fa1dd44b4896f12ce2d9444d88d112662fbc3cc953d0eba1d844f78515136a27a44fa89eb068a117431983af1cfd54f64f78f4b13e21714a9dcc3513e93d2e7a589f4a837506c2d4940caa7328c461a8a2aa837506c5539528a123044c848553780ea2c3aa9ad4d11066541c014553380ca301aa98c15f019954be51e857f145554b638a8038999f333c2b95529a816549ea898038a83706e44ad952d28361dac30d95268473347401b802301ca08e40c48988aa4f) (ReplayFast.packedGroup 6 0x1ffc4e989b3076239c29c3d40b0cf21b544ff877525af259c59d8ed39aa227a2236c95b01760fac769864f29f6111423650e397ca18d401885fd21c511b63ce87a516a21fd4830846c9abb3ba476c87ac9727285453e8a6f1496279caa98a2908ba0b2c3bb8b93163a25bc4b388b300ae23444998bef0a6611ec23b8561136202bc05583e90e4e3572769c79d0f4a19743f08dd5096a535a642ce7f0c652a563ff8ceb13a50fae05d895b0c360fac7698c850c82193c54a89fb0ee24e1ca1689f50ee227fc4fb86e7088a4ac47048775174225bc4b3858f12662cec4f48c7d1aa22c445878451013e154a54ac95b190a193c32083eb0176186c54a89fb25ae502ca20cc692ae14c8e4fb86e719714b5e214940b27ae2a04a208ddc952b256c642940b017619043278ed307d6186c21489ff13f62a548cb87750b1e25a42bb8b4727a643cc9239574952b0fac4ad8c850c82193c05d89fb088e12e4a058ed30372560496b8a9513fe27ec4f48e151d0e353c2bb80d72645560605d895b190a193c4ff844709723b4c0dc95810fda370c2c785a700720ae49d886d517420c148008e08ab03111ca05861b25da48e2a20ca83147629642bf877512d22d1c5b2852d28821e6259cc30f08ba2ce2a73c74f08192cd63738b3517c924262608c7d18de1b9c2fc906f037e19c4095827b042a05e441081891212003c2cf803b1f9d53162b090e6a90704041f45197a32e4db43ba8a73254f28dc6588a46a32f25a44b38b4716761eb487986e714da29045189063149d43ce53a8a4314a2418c5194f419e821b9c5368a31233e293a7a0d48314e92a563f68dc30b1e169c54a8f41142227249f5841d13c53d063f6803905724ec420386d5060a2e8277ac7b11dea523a54aca15150229dc53789cd171a279c165830f15293bd637395569d5729bc51d8a4b171a14a487988e8990b3b4c1f580bb12b606e464294c5270e3aac77a8645254e4e943ba4ef5a8265014693896f141a281c50a9197141d3aae9c387ef1e82111458694e72ace3bd49644b2b8eea2cac7555387a70e3f7a7a0c4450fe2539c32295811e824e94a8492a69e8316942aa8f40ab0356049d289fb25624ee2ac0cfdf00fe5602a73c76f0cb9530ea0c8d8b14a5465e3439196a953362c4fc53d78b4a15ca973c6870e550fe617f83f9060148e6a0883050eee259c59d8df10b1e52e42bb50b38fe216942bb85e50aba539a642d4c524723212664cb0d22e53216859861b190a111428d842929864f5ca02957b2afa514c66492e6a7af11149c38b0e990b1114859861b27ae284454087ff13c632142d38d1d29022c3a9ebc9ff0b86111428d92e7161a32142c785a71bd634744c694a928214b9ea0994052af655f44b4896f16ca25549734c85888a2c4458693d71e82321426b85e708060beaabcc4a91d5553164fd89ff281a51c62c7940ea8830d7402b8300a167186c85992398c8a2eb27a0c5e51e824f5a859d441088a27ec91c89ff1d0e27fc21490b309da142426b93d70ac251c43ba54418852111cabb84b925da5104abc94c4a88328445398a7f14f228946a786870db2510488b5579aaee1fc4743958528265014abd957d12d255e4343958996ca561e5008a9f13a13a1e2c78e870ee956162f285eb0ad6030c06482feab071dd44b38b3b2a2b27c4a8a87acab033f7c2d28555240b48142f4557f93561a1c4d4557d941e1ffc4f052e78d0e362c66c86d90e561ca408384a925cd55ee50687ff13bd55e670d942b0ffe25ec901d20313c151c64b7896712aa234459d94712af21b643d787290d0e5242abcc9c71d5626aaabbca1515022a0c51489cd275a0d8418a897aaaeb27d437389f12a2a2e82aafca112abe4faaab9ca8114ee29bc3ba85f912de24cc63855718eea259c59d956fa8ba1eb2ab6c6e713ed55ae5098a070afe280a996cb8d2659557e1d88a24aaaf282c1d88a1e9da70fac76955158b2627baa61ca1514fa2a0452c89cd1a4e1dd427d8b0d26ee25bc4d888d11d5548e691c93452656530c3ba532ba6562a02a61c96912ce2d9459d94c329d728545418a29275a445a91cd4eb24a60d7491c8df1131a262c5cb8b650eea28445398a7f14f22894a64c687222d48e650a8a7d14ee2a0c51492391b15507ea0f8a80a98f163c6f54b8d971a28eaa62cc2526121dd454489672a8e2cec9a294c3a95a1b64a2853b7aa1a1eb2921cc7b13e13b4e01a8d1d02990fae05d895b0c3606e476983eb088a41849db94c9248619eca6894c50aea530c83085c1248619ec2a694c6a9871fb4a6154c9a76e256c1f5906101763b4c30d951522be555a9dbc95b07d6418422280bb1da61904327861b037254a48af94c9276e533c2ba954f8b761dc29dbd5290066075c0a686d50e7a1ce433b955f0aea163c09985bb081610345868305276e349c4b3954f1421532632786410066075ca94814d0fe6552436a86772abe15d42c785bb2991557e0759432aaaf490c3f99548a987530c4238259057e177420554c3846a530c15c93bf0a65545683092432a29531641994c51bfd545683094d10cf600e400795150502089429993bf1bfe03942ba5549a58219eaa64d4c928a2263447b8931172e1dd45358f91148d53265408a29139a1dd418a954f12cd5146a648ceb28a2281aa94c5ab0aea533c09687392a23))))) (q (q (q (ReplayFast.packedGroup 6 0x34de064853300f2020487380bb037234dc94095a91ec6112462a814d0972003c2d3959b00721d3415c8f20ab5306e405d80c9250214cc69b80791ec6197c62a814d0b4e568600781a3039a42ca940c5331a6e01e487392811ec6196c00b8c55029a169c0079455834600e411681cb056e0d4c17a8208a503195469bc07901022626222844ba1a200a40fdd45506a503260dc80bb13122f5487d81fb25d2112c223861b004a009c88a93c71a6e190c32086450ace15ac16493c10ed61fc400780c90bd6169cacd40c9818603249404d37817606e44c481fb278e34dc3c28566a78f15342b94d3783f6112c30d80bb0372262487d93c70f1a159469b53c7837202ec4c490fb03f6112c30d92e92b425664ad1800f27ae15acad393c12b4a4f1aad3c301018e0bea59aca7f150629b45248a750eea17e459a55a58b4e175ca7d53c7a7ae15dc1a793c6aae700dc0eb53c7831206fcab989fb0eea25bc49993c713ed568e2d48572ab4343eca3193d7175907ee0fd844aab3f27c4acec57f1465566e01c81d1045a553631c8294aa3b36e483d803898f331e46ef54fb807242cc6fe82830ead521ea438a62a987457456254158b1e54729e0c0ed0b5615da0fdc0bb0372262487d861b03f619343218483004a545c1ae90fb17aa518c2bc834f282a332e4fb89f513f227f455e8ccb1b1507ee30d80bb0372262487d8bd503f63aa42238025097244543b593c129f610a44c4844721f6186c01291150ed630942b9858f0af21dbc31e800f261206243ba834f12d22a245a38ba121e61b644fc53c18c363aa43f880bb21f61794aa685a7268318f400790b3a78200e20fdc61b017606e44c490fb17aa10a40fd864f088e009401384b9222a4d04a6195992b3615cc2db90b30e3e37f400750b38fe64b049ad87572166003aacdd32d18d2465aaccd0fb28c5530e05d81b9131207ec87d861b088e009488a934127ae1dc2a0ac1bf28654f1e63789f4a22b0dfc7519114a683333c22384b90c3602ec87d85730f8616f43dd800f0eae4b0401c90b385060622755c6fd25c107ee05d8bd50c3606e44c490fb085219742238d69004a12e498a835d29863aaca318c2528f23b9485985730af215442c78fe5069e2e84182927701a607eca1950b39dca30949a091970eea4d144b48b4716ca362c8794eab8fe242cc2f28f210b1e169c8bc80571d56564ca3c87ad131a262c4988b6528761e5c9e393952802362c51953c7a82a362c9e355938cf2544c38e54c3817606e44c490fb17aa197430d8447004a4c541ae84290eda564ca318ee50eea25a44b78b4716ca234487994c310b9564e0dc898921f6197430d93150b5215dc1a7867f1759505653c8c0714694f1e5398c071465262625a83a321a2186c1a9835527de03bc542822713113e8e693957b2afa28244db89d114021b647d153519d0629729a4cdeb131a262c4c7892716ca25549e79147278d375e01b8dd6817702ecac994151ec6566268dcf792682346c9a49350ab331e14acbd4810a6556564ff8deb2af6263449394951bb61ffc4ed5593a82a112aac8c29500715056a0a80bb2b1b1dfc3ce54f9931a27d49a1c8cf126227c49a18c7d29f24cdc52254f9919e3d2a9ffd3ff14755056a7c80bb0ca21934ac69414ab1f52049648d1d006a4f4aa7cd58f088a02ec30d94f906422c3417d54f9ab1e02ec321864d2b1a53e4662814d2b213316a899061198953e605d958d0c361934321958f088a53e468e80352b234b249e987850a6553e624c85090f0a1da43bf87870a66439c17d808129f20e94790857504b2376433d558f8176186cac6848328161944326861b2b1e5054a05861b0642520417f558f8ca21934976941529020c02ac6c76501754bee97d8980885f284c5038a0b1406283c2178a04ab17546c518552faa5e2922ac2c9fd2b034c7c4f6557594f615fc529551baa3629b2a8bc30105f60c9c0424e55902239528dfd1bf16dd409681290b4a9572dbc5fb8ceaa8831b7467553a3aad2279a93fd27f0ee94e1e50b912914312ce651e8a4f14a226fc4ec85f9167149a65368a4917ce29d2743c159066d2e4e385926892b71e64a1589d11856280242eca6d149229ec6778a5689bf50ac97f89d088db50ec1f5c7990f2a34d43438a0f16de288a05dc95b01760fac3ce87a508da137c320864510ba1fd49c78395096a4e8c6ee8d272afa55ec4db89d10db20c3c6348ba090bb256c26f86450c8202ec1f5879d0f4a0d743c887e510ba11141cd89ff29ae27ea42ec6450c820d74214940b088e127c42e89fa90d31dd436c92d690bb18a42e193d710ba3a1c2b9485d942a29f451d89cd1452292c5c68315054a1dd4894952312de25cc2c68875102223f44818e7107d221a442e83af075a39ac009815489bf27ec05d846d12b60fac3ce87a509be2e4c222839b16a21fd48bdc64f28592e4ea05944113fd242651d877512ce2fbc4b788d114962e34894845d22f5137e05d846d12b60fac3ce87a506ba186c21485c30fc21f949c3844529560e6c2b984811a3a137ca8b8b9328f21dd44b4896f12ce24e44998b3b0f5e1eb4a4789092aad4e1ea0593d712f911b64fd846d12b6191432080bb07d61e749c387f5271e12d4a7dc6390cf14e1e3d2835d0f3a1f949c38445073627fca6bce1b2afa1ddc4b9881113d2) (q (ReplayFast.packedGroup 6 0x528c3738a210d4e0ed48cd54a3949e287c18583b5104e2b14440814f22c952265408a292aa65222a46c1cb052952263bb89731022259c5f7896f126629bc2c78a4b18e2327c22a8c3520a6012443553f393861b9c4e2537f8176515474d814d0b1e02949b3891102de333c0dc842929120d4c11680390b6e169c9b8937f166a4fcc3ba902529194fce53993f314c14096691877512d225bc4b38971124a24cc59d891926061eb43078ddf04fe1a8c3c98a43204a2942a44d32d26aa51bc25c8027199e4d9c06480bb28aa3a6c2bc80e7029a163c052891102de06e4214835d069e0ea416094751e5a522c2db80390396522414a548ba8ea522c59a8775291b25a44b78967172e2d944998bef0f2e4c0c34686a314ce290c5288c9f08aa30d47c280490ff1522e9d894898daa32e2a3aca6514ee31e45415455814a02ec4888ccf037210a4985822706a60d741c6943393e627f463c89f6a6d351e43d653679222333c05d81b9211e03b499693551ec62a9401c870b045a072c15b8294a6ab333c052865aa6731c2c3eb948aa65b333c0528654a48f4b6c4e7949f019a27ec3bb8969168e4d54a90852b1352428c4d24f2d94e629fc63c8a609c3351d49e74ccf814a02ec06484290c3624440048e190c9e00646678f2d183249443d2835d071a0e3c6ff930b1fca502c0448579029a0d3c0c481bf2ae6163c2e08333278e03544ff93691c2e25a44b78b47126627d463789df146614ac4d44f2d814a186c4888e190c9e333c05d80c903723cb474d8579029a491c113835307021dc49eb85b722be1fcca7d524781ce3a6c2148dff0b1e465c85981bf1aea491c53993671501465e2c785b70b4e465c99652479af20d742c78771248e4f5c4ff8f419e822e82667c0bb199e3cb42de85a90f76457ca7d4f2d8ae64c2c68e822726c1386605d8911014a03240dc94331c324c843d2838d29ba4c2a70cc61b0852197470c930b0b1e3a6c2bc814d01ce00a42228f2d216616dc2d39197283d3cb60e58f2d0ee14c2e2b98575096a449607380289c33089c8928353037e0e044fd949f26161ddc99c896f12ce24cc59d8c151c314c2ea4f877712d225bc5cb8b6512664c2ca3c89f5273627da985ca6f13ce29dc541930b273550ce052935d8eda2eb2488c91101754d6e74d932883fb489c01440a5814a02ec0dc81fd0c7238429a0c5ab007107f605280bb20f636e40dc81fd265212d42b8835506b609640148113007204f4a145329a1f6003a0fecae10175029605d80c9014a07f43248f6308924b2487d8027037a003c9a087a5069e4ca29a0c0a503fa0324324842913ee4d044fd4d4b9536145c6a553418eea25a449289f32622376c346933283fb029405d81b908524b2407680ef0ed6003c32f8c550b1e07f499093169ae7325436c8d7283fb07342d3803925ee08b40fe954ca5ef42cc0e88038814b02ec30d80a52592111407780e7005218f4892800ea44f0e343d25125844e0622052c6450176190430d80c90852111ca058025093e43ec2bc814d0ae602243b5863d014a1e941a79432814b1dbc052863d0b1e4d04260800f0b4e062461292f7261208543ba912512d2259c93e8b4716760ccc8798c9507aa29ec51a8a45244e294a954cce713692f6e538920d14a12d269548b4921e5217642e8bdb287507ce0f98294a66752344e5530ba61629f469b8a28a6171b643d58095144548de3f68dc2a24b1dd44b4896f168e2d9449c895529fe449451989df14862dc44d45125a6aa449478686d91476292c5b889b0a24b362c66c8687020e1cac335866d049617fc40d4f79aaea28d272cc9390cd534de1b88d8a93133b943ba896912de2d1c46890f310ba4c2c4c48a31213a28d24c4cbf92aea4274a8d444b8dce3962101d53b13dd07ee119835a819307ec3c281fb0ece0324299807903f61da400781fb085202ec0648bd50406112c87381b90a6631542c78f630eca43544c480811c021124013814d0b8200dc2748d369acb299c4d489c5224a4aa269bc6530efe1e1c9ae8d65058526266918f79277a51e499987ac889703240fd855f0a6601e404081b9298a02ec1018f63089231540a684b90b4e003c01c822d06a60dfc3bf8f208407186c222878721a507ee05d8bd5019210a40fd852f08963d8c2248c5521f6009c25c89890406003c0a68bd5278e1dac2b686390b8200dc6578d37034645e269bd35b0cbd32be1bf93768407196ca3192370cb6163c17f951922f20c14101856d0b724c949b886d5174227ea4c4c0c903f602ec297844b18aa112425c80271ec6053487d8bd5085253142d38989195e1924a5f8d37036e2564180837f067134dead2818b13f6528c531931114e932bead0865e9313032405d81fb0a5e112c2aa8f632b461dc2225c61b088a4fba0fdc0bb17aa03240dc84290a6634dc0fd844b13121924a5f949c931303242998d37037202ec5ea81fb089601e462a858f1ec610a400790d50ed64c5a225c0810c36111432086450ed6434c8688029195e1fbc1a9835504aa52220fdc0c90a6601e400780bb019206e45ea90e70a66020403c8d3703f6112c25a85730af2358c00b865b029a12e44c481a328aa435455285b709d2566c41882fb04064c92acdcb3506ba0dfc4fd9277250338144bd41fb9312186c2228dff21a207ea4c4c9890ca9) (ReplayFast.packedGroup 6 0x17024d6c0e7070a3f941ae80190016022401c85b70ace4b6c4fb80cd284e2bb45308a371392291c4f1907f13592bb63ba8969168e27cc9888aed139e065c295899495db27540cb89ba956329cc5308a790d0a3092484c7a5087e49620fec721014a108c2bc80e7025e07c45ea8791017605342c784291a4607f424f843f0cb6076c576835d070a242401c826b24a23c4c5398a8114d6298451b89e3144a295437392710f5a26344c8892712322c5438c90a103222ac2789c58f26ae27fa484cd230b1e13042db85a7121229cc5408a6b1e2628da484d19b14de242452c4aed8f4a04ba49bd45b174107f605284230af2039c0fe812e83e311040fe412f814a108c05d857901ce053409785bd0b7216a401c915f03e224dc3b58654926f0294211857901ce02ec09785b90b5205342de803922be1dac0f8858f085224dc5768a7f149228e43ba850f12ce2fbca5a4aeda90e26245398a6b146e515452a49898eea2bb4557493783e21c2c21f865b00520abca3f41f18852186c22184410052088c0f8876b26121dd44b48b4721e62d944c4865d10ba4e541578d8b06ba09a20f8c70b056651fa097c0a5084602ec2bc80e7029a163c214812f126e07c498b4ea5a1a20d4a612ca7314c229e47528dda83e3163c0dc84290c36110c3228441005207c486882fb06a60c14111876f0072169c6128f9b261107c64ff89fb0b1e07c470b4e2d946a3de48948a449c33088caac4937825e029421180bb0b1e10a449b8e2d17fa26349b493dc926f029421180bb025e1c5c2bc80e7029a163c0dc84290886110432e9197005200e4157902506ba434492f89fb0ee2527c9eb8f41282d04be0528423017605342bc8e19126e190409749378e9a1ce4073858f037210a449b835d069e4dc4796947526b643441bf843f0fe6465c2d28039155e0a54a4481bf18f24e2a9adc42906ba51d49ad925f087e4fd29adc58f26b54dc63a68739001a10a4221864f232e332601c8b8583aa0a5249bc1b908524dfc5c2937106a608549bf8d230852332453f8a7314d629846ef868d0dce248c49b866a99930d4c9bf858f0852332421f865b27061fcc2d28aaf286652228e3ca391456471c518548994b628fc6588a2ea707163c3f689ed1062050c4f993832867529c3ba538394ea29442bf9389122a173a664c0290446095c01c85a70fe6332432d4b85a6fe1d3439c874b037210a49c18b8500724094014843f26e24fd62c794330fe616949fa8aaf291232e4a4ed1f50dce29b41b88a1ea9174dbc65c548999724e049b74aaf955e51ca9c0cc79270151ce5198a67148651be2878c34a867163c3f689ed286629fc5398a6b14aa2984a2ac68d21e150ce691943328aa27cca3789df23ea27644f2868d0afe3302a37c2e1192151566918777174225a49b791f5124a2d1c309860f05ce4e149e8c7930a59409611181f304d12e16691858f085216dc2d3937127ea2e149928775166a25a44b78967204a24944998b3b29164c0c3d68613032247d29c1c65b26ff10a430d84430882465c0148039044649e270cc0a5084602ec2bc814d08523864a4e536780720b0c9b05061850241829b0c4db09d21d5a9add4751e5a4d5ea4f91a9a8ba2e82830c223051a4e0c0144e1981ce163c214861b0886190432784410052465c01c8223056609a4868838129ba457c3ab86d513fe532c4fd4911931a17e4064c93117c902ee0a690612a4d029605280bb085224448d4835d019215cc2ba93632616120425a8d1d069e1d9c1c6826328e600dc9ab93bd1c3227f2064c0a52b1a032274dca3f14be2994981920f1499332e9078be4819302943b280bb014a46a44888e9b0af20d749ad8767069e163c21480c91996492e691947528f21eb44c6898b124e2d949e793d099970d7430d8643031206fc66540c9922202ec06480a523524d6c74d8579069e039c0a6864d0ca6191ca39802709720ea40de93610fd253ea8d4c911014a02ec06481b90f4a46a49b1924b261546a674d90fb029a4d9c2de800f235200e29b3ce9b0af2039c0a6858f08524d9c9ad8353044e08b401c85b70b4e1d9c68d802908521114a0b947929f21eb29b3ce9b029a163c214864d0ca6191c9948353045a00e42db89fd13ea27fc9bc898d2ada1eb2488c0bb12224d9c56f85730aea40f40768263093255029b3c911017606e4a379367071e0e34a2a8028a6cf24440dc80bb014a03249aa940b096a15c492f87851f82044c2994911817606e46b58ae1037202ec6b5937f2651029605280bb037224449b381b901760294488946f265206e405d937f122151be86a857103f5515625a9328a65b4d542b881fb06b608ac11880290226003c996880ca7e3564c9bfc57106a949060a69240a6cf4d5425a857103f64d542b8835b26ce08ac09e800f0052044c02a5367a6aa15c41ad823127e14d562bc834f0cfd4cb609e8054999f16fc077903f1019244605280bb037215cc2ba903d093208ac1a9822b01da2b7c1319502814b4cb439080a526ce24440b78ccf1a4602ec06481b9085251542c78e9b0af205349bf879126aa076ca37849f0f4a30647e4835d069e494439c874d291a00e426085b72912466c5398a2514d64fac1d983b521ca49c28cdcd230eea25a44b7896712e624944998b3b16fa2044981910b0c1e09443d691f504fe))) (q (q (ReplayFast.packedGroup 6 0x190c2208965170a505c4fe8deb131e25544f889e91a9e507469a8361144634ec50f4b8586422c34a0849658c8619448fb42c9973e329421182c9006625923c6cd2327d10b266528423001a002c22080370a121944321878d0e2e15e46f1802304760b245c2478d8af21fac6f18c2502121e342f74b9f8846002c2218d1b173d3d069de95949a37110c2af94da994b163c7168d1b194a3b962db92e29a3738b4211800b08862e7e2148579029a5204a6d8de3212a34942b1878b0f1a20a468d8b9f05fa3e8a716c5a72681386651c89cb14c6295c5eb89ae92b34d7c51042af825e1d944ac80a50846053432380bb025e0abc70c80370ed217024d6ca751472298c4d68a569c33163c01c85b71949346e3258d1a994b1d9c4ff9369131a264448c89f108524d0c5348a312a363292157c959014a108c2bc80e7029a191c2c780bb025e06e42148443055e00e42db87671a3531661bf83211b5d25660528423029a169c01c80bb037204bc3b285a50af2039c323858f085225641578c590ca2192c9de8d2327fe4fdc9b44c59884605342d380390eca16942bc80e70b1e10a462c87671c3136c66d88ddb13bd38664ff8fad1acf27cca7189fc98b3003432184410e2e4ffc0ea80291bd651e4111898d131e0a544988955052e50ec4fc872b0d0e27da157c429088610fc0148c590c960abc38b902506ba492a62cc7670cb125662c784290fd6256462c864b06560ad46b3924a9b63376c75089c49b5f0d4c140840698b31d9c62c4d5b938a290c4ef8a3320fe26a262cc65912b3186c220925f1c3200a2323c12f18b2191a42ec2b90815191e05284230176256442e812f0ca6191c326858f001a002c0dc84291ab636bc2278025004e4bb46f181b7211e4f34a8b81fd1a4e263449394949b5f04bc3c2812f014a108c05d89590c9a536a6adc64d0fd2356c22780251ed5356eacb878d0af230964148de292b304bc62c812f0c9a30942278027014a108c0a6876510ba25643b486530b8200dc3bf936692b3217409786470c9a029421180bb184a1d94329800d089e009c0db84291ba21da49e6858f13fa348c9bc897f131a1eb49b7895925e224ac40790f30dce48945274c25814a108c2bc80e7087e00a4097814d0eca02ec42e81b908521da461289ff0f52191c329864d0b1e17046ad90d10efe0d4c12a93609ab727cc4fe9379131a1eb44fb949d2701309601487e924be0afc3c3840690bb04bc3f3879d014a04bc42e84230b5619344b2855f2b2d25668e38a3290bb02942d585a7007204bc3f384230af2039c83081b90eca544c323864d0b4a194c2c7800d085221742ee8c25089e009c0db8d5b02ce36bc193895900ae27b44f7850f0a5223a45f7953a9b5f0ea41a94d5b8fce0ae40b28dd10eae1b549f187ad131a23b49bc94fe984b1f9c214843f00520acc11187570daa2d240b394c513fa4f8c9bc8d5a9693497c1a9485d884615e407385ab0b4e00e43f3864d10ba4eec3c285ee95db2634ab7485d8fce191c329800d0abe10fc2f7802903aa1d3c39d8dae825f0294211812f0ae5197e84a94b8885f498c2f341f184d249e43a785ea825f0294211800b025e07c42bc814d27bd081653992a714d507c609780a5084606e405d81f10b7216a4102865f0ed61954214844326121dd47168969168e2d94a8090f3085e532442e465f884605342de80390b5216e4006800b0af2378c011823b021242545a4865f0852110c98487751c5a25a45a38b6515da43ca5a4cef5056a54fa576c9fd2b023362102c1f10b5216f48af80a50846053401c85b9017604bc00585791bc6042484a9481267208142148ab1142229fc5398a610d1a2c7c56d8dda956310a4a4d42058852186c22186410c9e00642b3830125b627f419980d32a562d220f8c0a5084615e409780bb029a06e40f8820515da10a42c7930f277a27fc558877512d2259c4928b6516761e5c3d88d351bb6524a576c00b1bc6042484a84290cbe2bb43f7956695db169c01c82b5184a1012102c429037202940978423029a02ec2bc800b212a378c08481f11b62008c012844f040a1924a5287f315da4d9a102c58f08523b9410293729dcb2854541947506c228a26d8cdb1184a41c26d8c7ed0b4e338c2054c25860a52644fd41f1801a002c21185791bc6008c11d8109029a42542c784290c36110c0f88c250c8a3b94abb814d1b6248e44fd4ee58af252043b789ff003236c4181831f0ad63b944fd4db1a82655f46d8957a9dcb37ac96d898d2a622e5ca504c258b1e1c5c32e919700723bd46129417040a3b92612c58f0b4a3094a0f4ef5856a10140fc829483e3110c006800b084615e46f18023047604240a690950b1e10a4320864f232e00e40f88ef527ae3d0450a8a81150628ec52c8a29139a0d8418a919e9e8355c45088a7f146e289452a8f138afe46fa77ac58f13fe3096aaf820597fe07f677a87ac83e3193c32082b908161ce45c2412f814a108c2bc80e7025e07c40fe876b24aa19520fec12f03fa081499049ad8be61b6487b4205825e06e40528423017615e407381f103fa1e941c2834f06ba10a44848bd5001602240a685a70b4a00e432a865f039e2f543ce85d70bbe18e414a8205248d07f605284230af2039c09781f112122f5405d814d085207f432487a524a226b4576c0370ede) (ReplayFast.packedGroup 6 0x2cec5f7919b0f5a1ec4a398a6d14622774520827f0dda143c75f8435024e49c42c48ac51efb0ddc7be5271991e1e6403383771589466e59d8bef0f5a1b9ca3948bf8b3e029445f91938a9a14c245fc0a50c9e167c2c785a50b6e16ec45f82d7067627ec658c77512d2259c4b88b9716ca2cec48c87ad0f6223fc13f86ed0dce29b45188a4f1a0e546c8ab8e8d0f32173c34a8ac5029248fa45fc9fb196222fc53689c314ce27745278039061e09ac3bd8ba112d2259c5b28b3b103a1ec409385310a6e156402b8b9b134d22fe65886050a361dd44b4896f12ce25c45cb8b6511a22cec42489190f5a1ec45e6827f23ea1b9c53a89c514a2341c5d385310a6e156402b89a91736004c6098127117e2a6c2e58ac31e4f0ddc3cc4cb1996229ac51b89c914fe29cc4f18a550afe1b9c93887ad038226344c5899111da24c45b289191e2a42548ab8d9b1d1a115c34a8ab499631dd44b4896712e22d9459d89190f5a1ec413f91f511fe1b9c5368a31149e2074a8d8f2691ff1ec43d6827f14ea28cc528857f2326455a2cfc9ff1962167c32780a511fe466c8fbc5310a6e01fc2b6519ba33629ac5398a4714aa2446373891118f5466e59a877512d2259c5b28b3b17de466c4e18a6713ba4d1c5208a4f061e2df43d683ab0dde207409383b50a86287c3b085310a6e227c2b680c706ba030c838519b8eea259c5f78b3b12de24cc2b984812336290c4e28a511766164c22e9073193e30d422a8c85824e1d7428b8c84a3371dd44b489390bf21b9c33486952335471e3798826a3371dd44b38b3b12de24cc4b48b650dce31f4637906f0d262ce48fb87ad04f6275c6cd8ec491ff167c052919b15be15d42b988ff0a6d466e2cf80a52335467e41388810555466e2ba8e7d1eb132c62cf80a50aea2b7c2b985310a6e15846c988ff8c4a06cc0d5919f15090f76009831914ce1dd44b38b3b12de234443a896916ca287c0a588ff07ba396c47e858b095a55e21eec7af0f5a0ecc1ee859b105621b473548ff8f321e5412983d90f5e2e3ca34459f8c9e23fc8cd859f238e27fc9ac8cb10eea259c5f792f1148629442c99472a5e31dd44b38b3b12de24cc4b48b470dce31f46378b3923ee1eb4268952f137a28ac4eb85991e2a115c73f459fa336167c8e3cadf0ae615d407391c72229167e2cf89fe8303063416681c10301167e4fd88ff0eea25bc499864f014a466c2ba80ed01ce15cc56f8967167625a449c8b650b3d48e624a800e8b3f27f4240853b067648e4312891b25e200a40da848b030600e41de82b906a60a541ae86d50f2e1ebc3d6812b2b1627c42cf959ca5e3246c13181a906a60ef400792e3892a00e2953c96f1266498e63e89f6a473189470b891b12d22d944fe87990f2a0d741298353075651aa658ca3714e6291c9958cb09a87350c96051f798f62ce268dd52f1a35466e32780a515be15cc2ba848101ce47dc19d89ff13f6386c7ca919b12d225bc4fa8939126646a43d5812b13ee17e463e8c6f0ce219a422d827b02f2091c7dccfb90439167e75b859ea337386c7ca8967172e2cec91c4c2586aa0d64145823691ff2b7c327919b11fe48dc282857501ce00a461281b3222923fe8cd8adf0c9e02949eb857501ce47dc31289fb13fe15d407680e727ae1fb470b8967167627f447f83ab077a1ebc36a80390a06122c923c847005123fe70b8967167625bc499896912722d9448d857501da4f5c240853b0b860cec1a9835d04c6497c3cb81b50966122c0c185eb00720ff414a86d50f5e1eb409589f513ee167e2fc8c6f18fa19c434a84d104ea167c47f887ea337193c052919b248d49664fb8bff20dd492e5c08ac4a48f2b7c31285730aea039c8e3818b1236465c1a983ab27d6386c3bb8c0512d225bc4b38b97168e21d4468893316762fbca1f923914de29dc4e68a831496279c5c68a2926d617e45918da5211230d454f845d19b6047c34a8ac4a47321cc3d791f5247241bc04a8a6ca473025453a519b95be02949eb857501ce466c8fbc625238f06cc0d58029233f123c007519b8aea039c32780a50c4a246c8cb8353075627fc4fe919b13f6527c3bb896912ce25cc5b28b3b10221ebc43991f5221a2a7a8cdc9fb13fe527c3bb896912ce25cc5b28b3b10221ebca1f8873171e47d4897929d13ee2a7c82e9468a32f098c1d44c258fda30941d583bd077e4fac4ff8e150eee259c59d87af0daa211c8afc50300710d5e1318356a12b29ac63e8a72a0ff2c341345061807203b42bd4ca194d627245308ca113c53f9638587c89f5b28941b889e29f47353c4ff4f6b803254f27a0d43524fe4e1a652cca514853a9686895169c33126c0074de393be30ac5104d1b948e275c50c8777214e25a2652ca73225228ca613c50328ed30963f682bf24be102c2038165066d2f2e12f8294973f4fbc12b8ea4970b1bf454949ada6a229324b2d25f06ad192e5038a031026282a0dccbff26d104be602895a814b0294211812f2b1a06e42b946479c322792321c56321cd0b262af842e837304bc3b281b8855f506452883eb1b163de20dcc2af0c8e163c0528423017604bc006800b037232940198b9f0592190c214844f135a192c613896517964da24d6cc27004e00940db89ad25da545c7d149ad984e25949de8f4106424d224b2d3bd135a29ea321c4230c36)) (q (ReplayFast.packedGroup 6 0x2cec9db858f2079261e3bb8b3d115106e60dc85b7040a186430b865d130e1b3c25b8d3b13f64a2ca388572a517507c9eb94169a7714c49e38770930f35a43f88027004649ec1c3825b27de0c14191910906a60d6404283ab01da0f4401b87710a12464c945930914aa29ac53c8a8114fe29cc83789871a754c263be896912ce2cec4549343150522a6a3c87ae84db0e0412d8352837316dc45481b90b1e29e45408a73192a26344c7893112aa4c220dcc9fd067606e413648a98b6e081445492ef8d9e47be25b8572915327ec4fe820504b622a42db833b04da0e04a3c835316fb0eac59f48a9840a16dc341833b11522df42c791ef293e1ddc4b38b3b1bd62a0c136c26d13cd47be53c8a7f14e63eb46c54b7d915227f43cb8fad0ae61204a4f877712d224e49a1947913ee47bc4fa48a992fe2e5ca8489fa8b6f081430c86a90c9e1af436587410e8a039c5be925f235a4bbc9f78aa31b5602041d583bd007216dc4ff88a927d54bbe92f80e724c604fc1de8fe99fd200e2931c4070816057c19b4b7da35a2df49f790d300f60ce25bec58f0d0627ec70d877716fa25a45418a2913ce2d9454f51ad81ce15d28d4d58b1a8730d468dc50f13d932c607383a886af509c3ba8969168e32c44b38bef13da0d5c9318f232a5d0d5e996845d1a3506d610280a50c4a06d40d58357078e0f246a1880d901a2b7a6a1caa500710d5e0528625036a06ac0d9820506ae43441bf8d430e9612fc8d487bb0ae946a6868848b035603bc076834f2351350e10291ad06b6350c2598578a35b03bc076834f154a46a632781d500721c2c0078295091e1d3c6334357984a03bc0738aa50052003c24784270eda11c20dac0a50c4a193c102891b26920d5c0da87d7232e039c3de835a836b06d448d91a9078e0f041a68aef05864bbc38484d70ead46a60c1835b01ce03b48cb91ad007216f48d451ad8e160ae414a4357a35a0d5a9a4c64f1236081413181a922122a9491ccaef06a52a9691c8aa4a65b1174524526392d22d943cc89fca35b1ef41a951a98e121f22865c0ed17272e4c3e4435786b20d4c07383c707822bbc01482c30e1214043ab4205814a08141ab862517aa1e74865930f235215f41c78029092656628d4c2630af9432e3278739123619ea1abc205014a18941ab90cb034a06bc3ce93210f4a0e3c01491a9001e537456f51a9a4e2123c2ed8c66a1970d5c32e4cc9877e2e0e1de803896fb386c8d4435793fe27ec32780a5040a18945ea891b24a2306400c8357001206a40c1879d0f4a1d2c39c874d071e00a425f848b126e0eac1a68575027e163c2e0854d0aa20ccc298939d17052bc659d8b7d268e41bca36493786b60a5457843578c9e0814052862517aa306470d891b036a098c88483570b1e46a21abc0a5040a18949288c190c9e06d413187a10e961ce40078f9512de24cc70d893706ae3e544b38b3b0756517a1abc1b504ba246c1ab80ed199124de24a84eb08a211949318a67268e24da6f3d0d106a908166f38205235a417c99693b321954cb682f95930936124c99693f0a61f126c213867909ce564a6f3c205261e2a0c19d8a8104da279c0528625036227343ba8a7714de29f436b85f9275a25a44b78b65127225544998cd91b16379c3358f730c6221f608384a310f909b653b8a6f14fa1b5c2fc93ad18062d9449c8cd91b1634dc7c08de70cd6041c251882310fe221413a8abd126624c44b789530eee1cac187826d054d4d0e5378a770bf24eb449c91cd1bcd4c3e102930f23594c5e8e68668a61f163c9b4898d131e24c45cb89550eea4c265358a7914fe29cc6e98d3b148e169452a41b98b1e06e2938c5750ae6039c2478028a35b46b49389071034a4bc656f87378aea039c0148737001d49c68d680a5035e18928f6c6870cda47362408572a35b081432e5071814a1892658d1ad14d90d5e48d83570369081665882052a9e41c21efc31f07bd466ea2294b4996308140528cb10c4a06cc81e50719e160f7401c4cdf8a1e337a658ccb10409401e36a8ec09e171c048034e6b8aba47b2658c64f014a18941ee891b0cf61c04609c039117f03b42ba459fa39a06d21eec4990dfe19e2102c9ff0b3e163c32780a5117e08141ee8c12990b0ef442e43dd8b1e22a46428a6d138629048fb858f0eea259c59d87ad0daa1ec44b888490a36170c2d385ab298a14c429b8039134e4efc02b831900260ae47a383dd016d22a616b858f067632c42d385ab190a29b44e18a67146229049b680390a1e25a44b7896712e209ac5c08b4716ca21d459d8bef109210d43d687b11d7e0eac0938e5b106e22a40538e6b0b122b1434a879706ba0dcc50f87ed063e36ba735cc8f0f32040c01e80689153290475f8127104222a4415886d134e0c6400983bb1cd63c2c14f8ac4840b22fc2cf858f0c9e0814609ca6b14e6291c3738cf917cd0816052858f040a2cd43ba8c8512d2259c4e18a6713ba29045b28b3b0f5a1ec413f83ab1826293c40e8117076a14c429b85c1143e15b406384db09c2030c25f925f20e1304e2c7877512ce2cec3d686d50f620c3c4b888490a36170c2d385ab0a6214dc01c8561277e015c4d382b90026304c7a383dc990b1dd44b7896712662cec5f787ad0f622f343738a43138a115422e8c9f190a30d2102c2050eea25a44b38b4716ca) (ReplayFast.packedGroup 6 0x4e92471c575221e238c29b94cf26e950ce2c7938795be4e1c81e541d80e6003a8a0d25b2281505e6938a08a5331f8c94c52eba716369c975541387361e92a08cf891c8150261b58e40a7ef003c9fac05106014fc650393eb9c823e1e2c48f86a7d30a0433e52479b52491a9f1d0d127170d541a980e727154f7e5b2902d26e54f7660c8a1ea7b725c448c8969124a05448a785d3094e46ba776ceed0f5e09c413d81eaa79b1ab40529382823f1ddc4b38b3b12de24cc8ae8973102225a48168b65225e4f1c9b8882315862e3c4428a9b0552047c1f353c78d460dcc3cb53a58b2e166454d8ac30b0a0dd43cc539d83861bcc8a5443b947210ec57d93958962183a9c5c22b00514e1e1158ec11576003a9c1c6ad222544e64b9881112d22d941ba91390f3140b65b289250d4240b48d753718be225a4492936b12ce2cec4b7893322ba2d945a387ab025618bc268937110094e063f0913ca227124c25f429f853e444a896c37922594dfe82e85d0995710a465580a4a2df095c8b75379a2ae15fc6838f55247e1e629b9d12f20c94dc62ce8a9b15864db62c490130f314dae21d86a10c1d229640188a518921eb43d886ed1cb639041da837aa52b1f8494a51cf899a409a732c7ad131624e45b2898d124e473c8838ddf18b62bf4256824f020e132c73290269b7725a44b78967124a2d944998b3b220e377c6878c5b18fa45746dd906ea6cf300c8a4c92516ca45229b0c12d0212059a9afcc7d09a231bc3bb896912ce24945d18b3b0e323174837812b04f63b140188ebb11560eea9adc197220d4d664f993579272473457e535193ba287c6278a5aa6871554298527b804e49ea90fc5050051395618a831713292bae50586e71419238e03c8536837306e44ff4205a43e15f20dcc1b90b6e2bac10288e30d6218949a18a6b14f2284436e8e55034a06bc90c84930afa1e749c780290fea2894089810d19d614dc2ba898d146e163c2d288f728de291a72aca111392395484393571a4d39565088a790d6228943d28ceb0762487c4c98e5513c54d0e2db81b911c61ac43128aeb040a4d0c0d281af2432124c2be879d271e1fd42498029021a55829a1c5b70372238c358862515d608149a1935126af0e542be5351a10e50b29a1c6b10f4a0d74a6b921f84c61ac40d5839b09264862738ca0319d6285a4beca7114a2399c39448e393f62bac10281b90b6e25f447181b11ce22da4362839d268650e408594710ae939c60d8862491c725f45758205037239c43418b690c320e744718777167a487a471c30511c6382290fd4791bd6163c4fa89f70bf2487c4b4934992724c5a9a1d4791da626345cb877727720c144714e71a8f21e941ae839513d23b4c6a78993102233d64fc89b51ce227aa4becaeb28f208140dc85b719ea4d243418b690d8a4d0c5a88c170fca51e49a18bff1bd622a42c783ab13f225f429b810b0ae925f6a3c897d0eea25bc2ba857312aa0424212872b052e1014194856f28cd4d260dc8aeb040a33d4a3c879d0f4a4d0c20087e507320feca3887a50aea16dc8d893490a6214dc6c9855912f94d262db8d7912fa15cc21293db0ade032c1008624a687527c92ccb271da533d6a3c8e1713d2259c59d8cf4a2f716ac2ba4205837208145b480e715d61ac44fd8bff1e524da2575c1b90b6e1aec1028aeb22f618940d981ab243215f4249839aa2f727ec0dc86bb040a30644f489f51a9e4962575c1b915d61aec102917a97fb2ff449d41b9837227fa8f6c5890b0e31220dcc1b913f53c7e0d88f1f0c493c6630c8f1891c701ec18145518bf618ba0f2d11109a2254c4988c7c837315440dc81e50b6e197447191ed13d14c3e36e8b3ea3db06c475686250eea1acc4b38b3b2a1a1eb46a8858f1ffa50e2471c8e328ae27f2471c9fd12fa27a43ba947912d2259c9d28b6512722cec2d2879711520cf44fb91ed13f115460f2865d0aa216dc471877512d2259c5b28b3b13fa27e44fa89cf0dba45dc3d686830b1e4c3c31285730aea06940d78493001e039401448e3837227a22a8c1b903ca27a43ba896916ca27f4a6a94a913ed07964ff85b711c607943548625036606e40d587712432124c24d85509a03020429b4961906615d22a8c029001e039403a80550aa215d2471c96113f513f640388e309f9227644e898d06861ebc10a8d0092c306e40f286a90c9e16dc4b0532d86ce0b2c1a15309861e0c644cb49619c2e259c59d89e912c233d63d789b5083a273a4b0c6d512c113f623d847d094e13f20f2c1e513fd052e0a58ac483cb07940dc864f0b6e33d2252c36906d60cf42528e409ffb2a142ba4e9391b23d6a67ac9fb0eea25a44b7896712662cec4f489b513ea27dc3738c7d18de41bc5f3845b08ae0ee44f78e7f05a63e4c2898043009227b45cd8535133116de30b80a483cb06e432781e514de2a0450a8ddd150629dc4e689e705960d9c2e1830f163a1ddc4b48b6517463e4c66891771d26147c4298cf483cb27f40f28a6b14e627244f18a11083a349c1b393eb20de16944c585751136035ca0441e59c2e25a44b38b9716ca2cec4f489cf13ee079420e89b4837308140dc86b31fb616dc0738d3ba1a236641ac45b7840a06e47ed86b50d6616dc4fd80e71a76497c81e85790cea12644b28ffd17054a2e119800e9a7727fca4f877712ce)))) (q (q (q (ReplayFast.packedGroup 6 0x414207cc969124a4dc49b58b65168e0cec16b80f91b7648942bf915714ce1e649ba8439192e4f426ddca4f1b76294207cc5c305ae25a419d80f90b123cda9afc68d18793cde4b4892526d6163c56f8c91187a094440f8865033605bc39b40f996ca1e641ae8c91031603e208fcd230e4208fc08f8f3714da29d451c8a13192210e43ba896912de259c4928933167631746378c7d20de45b613d817109a23b14a6d8f5a9e6f08fc691935f0eea25a44b7896712662cec79b94cd149e29449c18a2c9e6f1dd44b38b3b12de24cc4b48b65047e0b5c0d68df9262a45b47c48f36a6bf08fc69181db0e42170ca7c877512d225bca3f8925168e2d9454c88d11266414454f861122ee1e5c1708a0d14064d7c50554f98b8608fc0d68775262b0b5c69181db12d245b498a9371946236ec519531592d2249461e858912d224949b58967167625bc499889b0d1a1e4c5338a0d1892207c9b8915d162a21dc432821703360b441a1516d96ca2d1c6878ca328fa28cc18e843922d9047e11f8d230b1e047c3ba896912de259c492893316764c54a668a6d14ea28e46378c7d20de317458a843929e709ec0b88ec51ca2536e77e9522a99b2a642c28f36a62b2b7c0118387035a4c5208fc11f14da29d43ba8b3512de259c29d8933167652966378c7d20de09ec268949d8256201208fc23f1a46076c08f877512d225bc4928b4716ca2a64468947f20a21e5c308860f020e0b6c25688b90a3a3be2828c68d0d421e4c51984390b1214ac561881711c20054828547f92ce2cec4ee89df13aa4e0e9b8906e953324945a38b651a1e1e6451989df162a10e4173852c823f008c2c78387035a2b7c98a40f985ae2d1c5b28d0f0f2a1e645338a330d4210e4296805702060c0c91f8305023d03c62c781b901e21a0c3a087431b5203e49c18a63145e3a143ba8a99149903e607886ad1b521abc3a187410d0652742c781b9286a076c07c93838aea15cc992c10b22533d8c29b40f981e6163c2278e850eea25a44928b6501f2529c7fdc79522ee55aa07cc77512d224944b38b3b12de24cc5b280f91bf21e5c3ca83691e6e293ca528a2c9e6f165c2cc857f0b06530c5184e858bd604242ba40f1a93a03c483f858f0aea15cc249802901c203941a5c535001d03e651c8a6d0be232443ba8969124a529c128896f1266226c5a3843914261984390912914ae165c2cc80f91c46548c74240f98ec2144c7fd817102e6452c3d586f306960d0c41080f91e6d44a651c8a6d0be2324412886610e42170c9c19129005212c40798e84a60f0584014528d98ee312229ac3dd0a694416a9188229bf325a45b28a03140e55ac50590f11bf21e6283fc00d2519401e7478bf89bf31a844b48b471406281c505843926ea14b464bc103247d14d601c870129a106863f68b5a81e30294a4e86610b1e06e4a1a8721047e0af40788a631412325c526931b0b2e1dd44b4896716ca2cec7c48df90342276c66891770b0642920d0ca09004e08fc29a80170342160c471941128fd06860d68ca3284a0684aad831d220937e60dc8a0914c64c6483f8cd113b5325e504823f0cc21c849928a2f0eea25a44b38b651676325c4ed8cd122ee44b42c390a4992f282488794f9200e287233bc49b084e325c6fc40f18372163ca4e9307264a0294a1a85750cee03c4028853681e315d488782bd0046009c05280f1001e533c09b812d03421ce41d0840d0652020e04185368cef15cc88782bd004e238c0d691f70daa19dc29b85350eea09a417a801712de259ca66820912662ceca6d54dd940e33444ec549b93a2526c5055325804e15d4887952927a6486a983c58f29ba27f4a1a877512d22d948879325001e15d4075924529e64c1a992c2bd03420d74ac08798a0ff443ca1a82bd004e06e40d694fd0aea15cc0758499248a4c1c283822520fe4c92a7ed4fd2ad6003c76081a10daa0e446a854fd994653eaa3ace8f127d401ea3a8ceb200e003aa6ed49d286a53742c794750b1e443c15e94fd0fda003c76083dd0e761c048ee85eaa9fb0e84a7dc00f034306841148268a9bb163ca7c94dd0ee953e60d68027161a52fcaad9306a9bb259c59d896f1266163c8879475001e08a476094fd0daa536e0df87af2296555aa3ac5752a8a03ac01c924529e5250e5368a3913ca17c421c8c910eea2fe40c8896912de144c28888011d1e2d1c6c788d11286205429686a700ca51d2a6bc01508fd532e1948165081d44a65368a39142617c421c8c910eea44a45fc896912de1d8444d89331ff605c40b9914b0f561354379834b024a2012a64ca0b16de287aa5fc7ed02ba2d6aa4ec58f293a52e6357903ca953298ca53ca6d1472529621c91aea94704442f554a189264352a4ec58f28ef15d42b980ed093251daa4dcd9b298552661d5835aa92b47eca44c4930cfd521e24d83dd1e164182a3fc6d50f5d47ee8fd8028a8ef3c2c01c5475802a12ac23f53838a0a4e0aa38c387057a08ac84ac1ad04d130be5358a730dce39943d68c2f212951b6708929f001d51ae0778adf16da0d6c2dd8231007151a64bf809526e70ecc9b95455911a0252a22c6f108c218baa1cd0d51591472e7ab8a97278d0d1e492889b1eae208c561887f153604941a391cb06894ea611493a8a86b06e432d537592d225bc4b38b65205a24cc59d93c722ba) (ReplayFast.packedGroup 6 0x1ec4816919326e227a28c9ca07279a27628b9d2b10a6e0204a408da90926238c5868e011061441602480f1023e50d43ba89f513fa25a449291fd0f5a1b5433085f1179a32ac69d89cf279a27a279bc9d11dd2274a69dc5310a6e02046d4802911c60af49df4677a7ae3d8c9a1404997fe27f40248d3b023e03c40dc943503b61eb43d886d507561dd44b4896f12e62e5c4998811248e45cc79b89f50f5a1b543d883ab16ca384413f851b0e4217c45e6902d0cee31dc8824f3785823cdc298856d0652497c20280c30a6d44168828f85104e0ed40938c9f1431441650d830b220919de1d5867713ae03bc87d8c9f1f7e124c04691eb005145ce3d686d50f620eac70893749e6f1ab42498579097e19f41a7874b289919de007849b1f8e19da69dc11f286a06e479b9247232647da024c11f01e206e4a1a91fd1a762ffc92391fd254a29b44f285c30e421eb43d88bcd0daa1bcc1d585310aaa15848b98775149226bc513896912de259c22e8c9f06220ed45d188d117de150427e804910561154055908110014a9692391fd0b86146c0ed87210f5a1ec436a83ab04fe14c42aa85610eea25a44b3897316ca2e8c4089173254a277452089a7143e31dc1888c2b153e12c477c91051b2a1d845c052a596ca1eb43d8827f179a40b44e78c7725494e0e22e847ca54b170c28d81db0e42543c88289eaa48f02947b18fc71b5134ee6fc8d3aa38f497c9c5517385821fb492f840b0bc6058c923510586e24a9269dd3e323f600a41a88d011a76029208fc11f13f5250e21c85f1124a2d9458a936b18ee44b40c88c49103e1134747848711720b3c40084571059047e33080f1037250d40ed872122e64e0c88289f30cc24e0c2f891c71472047c50989e51922094416587750322250c4b484b1117251d435351c78be2198468291c7140627543ba93cd85960d9c4b4896716ca2e8c44d902d1676334454c87b11eb6390443c810501f60bbc0c8821ea38f17c4682843919221dd44b48967124a2d1c5b2902d167630f43d886a3238e4fac4e8538394b628c453689dd0eea25a44b78967124a2d1c5b288d1167631dc89687ad0f6209fc9bc8c4912921bd426984c923fd4de6636875d086944168828a2f0eea259c59d8bef0f5a1ec436a83ab1c2251bc51f9375a8d6003c24d891d0d0208c4772903ca20b19840ed87210be24dd451c811f13ca10e464881990322250c25886a7127e25147479104a6eb4dd43ba896912de259c4b88b9712662cec48c915d13da2cec3d88bcd205a2d945a389250be210e46488c3d04a24f7c8e3937913b14dd68fe877512d225bc4b38933167645745e687ad0f621b549ba89eca54b30ac1da8ef9006204049525375875624948168b65168e17c421c8c91187a094434193df238e274c160925f0fda4ec41a9840b0a0608c48ee51c7a25a06446248e8f110e0b7c29451738cc203c40dc94350e4245cc8e38a6d14c628e408f8a130be23414648877504a2259c4b88b3b12321ec41d594911eb64d7c47d8a571d1a1a9a8e3d17301e206e4a1a9375238e28c4505877512d2259c4b88b651676246454c87ad0f620eac13f955707724d7ca8d8a4f216a1e629bac2d7145e28243ba896912ce25c45cb8b65167624643d88ee90756524c9af8a4d1d1a4de29afd1fd2629471e8b982d701e217c468291c70eea25a44b7896712e22e5c5b2902d12662cec48c915d0f624d7c5168a0326e32a64a08535f8f6240b45b289250be230f435193df26f24fc28e3d17301e250d48fe91c7005203cc5ff85f11a0a1eb43d886f307564c549af8a031dd2285a9afc5f10eea25a4492902d187a1a8c720935ea38f2ffc11f85f11a0a1eb43d886f30756471c9af8ee9142e1dd44b48b65205a4faa9afca0314021dd49ef8968a38f0af48e3531585820c743f68b0d080d47f628293cca38f0c741c887ed080d45cea1a8df901e21dd44b38b3b0f5a1ec436a83ab27c60094970516d86fe45ca82bc719152e31da7bfc5830d421e5279bcdf9207903c607889fa956f10e44928b47156d317e296852500ce317a6fcc6af28e136ee2cb85991f12504462491c70f5d325e115910929f503e6a1c857a81e306e4a1a81db01e2348c07c8a5b26de325c52e40f981e206e4691943503b603e45368a75270a325e3ba84a592d225bc4b3893912662cec6378c7d20de09ec2688e5108ae04ac41588d910da31440bc81c681f303e407884a50ee9302e1c394e895331a8c7bf44a592d227dc5b289250a36163c9ab86ed23f903e607881b91a4603e452d936f14ba298c517877512d225bc4b38b65127224cc59d8c6f18fa2f9c837827b09a2115c0958e51100a21e446c857f22ae1e6434a8693094a415a08fcc0b294d03e60dc80f11a4650d408f80f90eea25a44b78967153224944998b3b14da29d451c8a13294e31bc63e906f192210e462e869122d92a6669181db0e4225a44b79371124a2d1c5b288d11532348c4b4892526e24dac4b38b3b12de24cc5b282d7192e37e46dd85970b323e24912915714ce1a8ca614c978b8625a449293711a46324461e818b04a24c5207cc0f10372348ca1a81db0e421dd44b4896f12ce03e44928933167629b453a8a39294e31bc63e906f192210e462e869129e503e64b4896f124a2d1c5b288d126e203e454cca9926be15fc4ef8c3d18ee)) (q (ReplayFast.packedGroup 6 0x196c17d8207156d3a163a18e851b5153f63ea86fd0b5253ee3e49217276619ec24d94f98aea533c1a883caa9e70d741c282eb05962852a6dc93312aa1b848a5826f0e55535e34c8c4921020bb4747860d0a51389e7138ebe9567017c55954cd8d32317aa5fc7a10f3a0e2c1cd84bd096e529ea408536a9470d8c1248d14a943236c442549b8ec23ae2568cad10f41525624994808373143c71840498372012432a548b8a62521e6c992c8a8ff1f943ce54758fea1e72a38c9d10622266a725c289030e0762718ce311c9551b62408c6881330264007546b8ec2149a96bc7750dba4b5aa20c5f1191950e650f830b13b922761d8835f05962272a1ac0751c3252026ccc0e71b3247eaa08c7a5234e01ec55453f187161e825b6cb6d19914fae48e903ca7c315fc88d53df96ca1e5c89788b906e6207c0ba886503354f7616f8612a7ab35ac00753d188e6294a9e6c4ed0e5d4efe2c18794a71329ec513944114254e06087811105f94dd651a847314714d7e522847314910e364928b1503320e3268ccd190f394c8e021806a9ea31d5c7a8867c80d3144c03452eb8fc61e9c207815f17394b8662492b99d1e4ae43fc52c38dd64722953c6ad29414a960db818529294a663d087410f49491e1678800a3d72f543a090be809301244ff519380020b440b9834306920ebc06d5105871a184a832c2810ead403e3a194a317393d26664835499f30a2c1aa4c978596221a275c48b09d612fa630c2b90e024752275c73309d52cd61118352956f0b048fe935f034252fc5d78163102e00a2485c7a1227a1e745ce8d19021a4b0a47dd25f077a102a290c9251746148445c48a58012021240bc31d035a0822024c04913f5129643b8274809301244fa438d8596064455b8c611171012602481b9286a348c0ed838d0eea1b9c4b38b3b094a35ba1c6c04913ed02be40b94d6809327ec0578049286a06e41c688a514121dd44b38b3b1215229635580a52282009401391130e764b821c6c38d19f2282c5ff8b34871b1aac05288a518321e943ce85370e96044c3ba89671676444c014838d1be1229667c86ab014a4e0464b877512ce2cec35588a514063ba494c8a16914b1aaca09877512ce2cec3d686d50cc2229424c8678914b1dd44b38b3b0f5a1bcc5e685f112d21e4439088fb022e229454d4cf98eea259c59d86ab014a1ec41d592eb192f124c25f874b0f39242e774890a966b3ba49ee48ff85be301a47dc5070eea259c59d87b10f5a1bcc36a8bcd12e224642f88969124a1e443908b351eb6229641c88fb11fe27643d1843911492cd601c8c3d19220adc12893e1166930be708800e966b281c5018a011d1a428483240af815e27ea452c9251172403c30940af83720124a1a80af13e5208606b932685b70d7c18583e2815f163c05786ab014a15d42b987a5221e1e7429b84930e722a14a67838d27a502be35580a505b602bc9c09346815f4e0405747a3940e0b2c4ec40af8eea17c44b38b3b12de24cc2c786ab0cc21e443908573015e124c3d7862f229633a4a0989ed04f6275c51e8c911ca2066441c88fb114913d6096803885b7163c35582db0aea15cc298853709261564a098d9285b727d42c785f10eea25bc4998969124a259c59d853b01e202bc3d7862f229604ac13d89ed09a2201421c8c91187a05c41288a9b1dfa3a545fc40af8b1e15cc24984990a0e1aaca09857501ae443c3ba85f105b625a4492889b0cc21e4439086d50f56135437994cf09ea16643d18c91187a0944410880715363a5441e8947015d1e8e2ba80d71406275416593270f461f8c50b48ff8eea25a449285f1192230f412888a59d2a02ba27aca0713b200e499382b727c2286a057c5f10eea25bc4b4892512e224644688b470872324461e8bf90a5a1a9c2898efd003a13d48a7819108fe02bc03442db8d56521c81e838d057a325a078c7e1079d01260dc80f100920b6c5308c2f14fd0b6e02480f10372522c07880491e9206e4078804905b623fc6918b3514ce282c346877512d2259c4928b65167631b48828c5b22ee0dac4524b3581e2012499142db966a0b6c9b78cf926050b6e691919314ce29043468775191a25a44b3892516ca2cec5f78c6d220a343c62d8455020e2294624819105b61fe428b8886a327399422e92a70ee945ce08091649ccb290c37387ad1cca4f5247fc04901e250d40dc88ff291606e433b8f490676348c9918a67149e1a34646877512d2259c5cb892516ca24e459d8d0718da377c8828c5b0f5a22942168f850dde1bb40c88877089a0874242866ea20b1a8c646824f0f2d23fea458f491a4623fc5338a310d1a30ea7a4d385197123fe5ff8d230f5a1ec45e686d50dce1bcc1d58a3308721dd49c48969122a25fc492894311fe30f44ef93d70d061a8c9ef8a2105824c5425993b0975324945b28c6d26e1047e708946d001e36a424d8fc6809327ec0dc89f317fe012408f866101e21eb43d8827f220a45cc3ba896912de259c4b88b6511a22fbc48c919314da282c5208a4f1dd2406c7c48a99174e2b146a084d31e922ea40568546a32725a449285f1195647dc4fe8bcd12de24cc4b48b650f6240b48c9937113a2281463b8c9f024e526a8b9d105009203c408f94350eea27d46f88969124a1ec41d587ad0daa19842f88cab22e627f45e6896916ca) (ReplayFast.packedGroup 6 0x18cc4a4888304fa459437b8f4524392bee6878a3908722beaa81ca5d146610e43b690f2a597348ca7d92cb14ea277c8538a20a9f7298c50e90a713b54b2e5b289251a1e28e4a5489e50d224b2a0ffc96916ca1f344fb81ff1d1b25a45b28d0f13f907fe0ff8a62871b25a45b289f713fa343c0ffca1d1856276a0adc04903fe056c1c685a9079d0e3602481ff02b6242c3ba896717de07cc691876d29f6163ca7f8e8d25320e34a4f94af191227b294cca5b145e51bc51f4e8d990649ac94c438d8eea25c448c8969145628f44eb8e8d071953fe5058a05271a30d2a7dc1ff079e056aa1eca5b17ca28fa9bdca3119d228aa98fc035006e1c241e587c89fab4b8c24e415b93fa012498f85a90aea01240f98d2303fe4c7c2d4937b0eda1dd4a1e89691faa1f2439d870b0e124cd42f5856b02b600e27eac13727a627dc4f98b65124a441c7ea8c5aa87b25a45b294af11724e347028f50a6f7012498f85a903fe15d42b98f630a6e4f4c09b812d2a221f2298fc1f326f64c7c4fe4d4b97460b2c185835f1d7a22e482a8d4aa63f50f42c780490eda07cc691877512d224945b2931f23ee02946558683143a445c504543d809207fc0f987751a4625a4492893913e615cc2408575195614dc9e981370f921b5457e89f6a63f51f43ba896912de259c4b98b9716ea2e8c4998bef102212c498f8a5b143a28245268a3f13b629741858ebd1b363e4434a8ac30dd21bac54d531f8d1a1a8c53389df144228345288a43186a312c7c28455263d50d65368a390a1e2c8c5318c5d295252d422e8be508721a442ca863304fa548c56241ff83e601243e687d503fe4dee3ba896916ca27f4951d47d2ad64c64acf868d222e285c9128a1a83ff07fc0248741014a1f5493cc5370a6201fc3b6856c83ff01243e68741014a1f540f98d230eea25a44928b6503fe49e45318a1313ca295c53a8a3918ba0e3293cd47d2ad64c647a8868d13be29448248a3283ff07fc931ca27142627941af830b06970b2c44f41ff9c0a07e67a8958683e7012437e81ff03e61d043a286ab1b5207e41a54ab58b52058c2f541f9809253e43418ab50b7a00e41e1877512d22d940fc835d242f1e5c4fe41f9880e102c931810903f215e433a82949d0b01243b690910a6615b432d815f06521032617cc0522ed2ad6a7c87c9078642621a5c1f31b520d2c07380490dfa1abc81e8aa70af216fc667849b0072238e1e38c2e869707cc3a08049069616a4742434b91c607cc355868303fe1dd44b48b650696485cab548e383e636a407980490eda1aac34181ff11c6163c55a52179ea227f255ac77512d2259c4928ba317de2dd45368a63144e284c4f294b5149217c464691af06160b2c91e85150a2e064421b8ab496eb25a45b28b751ea350ac3cb4b75ab1225a2471c57501c20e8662a820686971dd44b4892524f252a20f9c1f311c6012437e81f30fae53e41a580a50f8e081c2d480490fae1bf432d860305821d5a103cb750ae907ce02481f3040e16fc2d485bd0f8e1bf432d85070eae0adc01c420780924a8c0f9c34b014a07fc02486fd0f9a1d2c10383a10cb63d442de85bf0f8214d405d91130072003c0f9802900ee14da0f9c74d242e08940f9531f8322145c3fc4f51840e1d2c1a580a500921bf4887857522263d4293ccb6512b5485e11292789ea3533c5bad3d30a6d0d2e02486fd0cb60d2c3eb82c10eae1f1c5ba86038c0616f428347c7804a1f1a301c6fd0f92485c1ee860296eb1bf43eb85a916ea47a43e4434b80921bf41a5865b263e4a8c2de85bf00720adc3ab8f510a0e08940128eaaa5471bf43e492170cf64ecc24992a2a63f012437e834b0b5247f4a7d52a389364dea1a5c20703fe01243e687d50eea25a44b38b9716ca2e8c5f7834b0b1e16fc2dc85352a02115405d800f007643344ad956b263250ac3cb86a3263e275450b8a2d06162c649518f84a19b29b4a378a388177126c05d434b8dfa0f7433c8493093615d4a67943d06951ef63de8048840f012437e82070cf608c456b903c9c331734a6e48e380921bf41e088e30cf23aac2498383271534eeac0895a91c70124103c6fd23f107fe02481ff040e36a43b680811a0214cc7b1865b0af215cc08685a927ea15b2103c1ff014a196c68080a50092081c3e3c0271d55081e37e80291bf234ec8fb85b911c507fe02494ff0dfa081c3b6877512d22d9449286ad0d5e36a43a187450d06196c3e394a90f2e0d740ff800d08de36dc0d18301219a520408581f90cea38620ffd43503fd4fd603d91a68f8f4f8c3e3903c9c3315d42df87c72b21081e10380490dfa38643eb865b05821d5c9fa8025154e141aa7cc3c50b7e1f2270cc207009253fc37e8e1929f20094011907f0eea25a44b38b6517de540c00780751066003c2ba80550b1e16e404695011d7e151c22e8a30aa03540452455038a6a16fca678574aa0354bc50c8b6f140953e60248eab00921bf476094f8a7eb3aac37e8ec1035a0f7433d867929ea09649fa54f987ba19ec33c94f504b2095c9fac49b001e4fd401c85bf0ae94dee3e394f89c33012437e9501004a008c07393e323f640fc1e4937b0466203470c550180923aac6fc865aa9ff1f3485e54fd94362dbc5034ab780e2003a103c0490dfa16a43ea91fd0f923a141ee93b30cf653f41e08b0d2126))) (q (q (ReplayFast.packedGroup 6 0x47dc0ad877512d22e8c2db87410c4a062c32794af1c2a14dc02b82ed139d2a260ad85b700921d0431287390cf619e412b81850936258475547bd93fa01240ad85b70f7a377c66d876d1512337c1e283c31b8615cc28285031fa9337e2e185b71bbe1db43d4877512de259c4998bef13de15d409b83cb04d627d44fb89ed17ce350c66f86e90252448a6cfce8524fe27a2544ccdb00921ef43b6815b0ace367c54483c5078615d42b993d325c640a40d981ab001e039401c8e8d891600a2742c2d70eea25a45b287991d0a0d7418282fc9d0b27bc4fa877512d22d943ca879904a62d1c4fb86930bf227b45aa9013191e322440f8c4920460b44169883b25252a262db8ddf0eda1dd44b48b6507565404ac0877512ce2fbc4b7893312d22d943ca87991e8253f4a64835d04a634d42578be70dd61ba454489eb1a8644e42ca8ac49b3f1db432785b70eea25a41d58d9f2b021dd44f794af07860f146ef896916ca2d1c00c87950d0600e4384857309ae1d5c9be83f521d227dc4f6850f191e3e4c7424d9f96ca367c4ad4e85a55627726efc6fd0d5232926cfd56b1b3e27542bf89d89b3f226c76d939e99b7056c2db8caa999f01243eb812e995715d429b813727a532969d98afb8cf6424c312495d9e1636a4073903e823f2b5c38583c7199e047a267c92516ca24e4267474b89324faa37bc6ab19050d466d483dc84f304dc10341ff8be215fc3cc897f124e4dac4bc889911da10e458a90f10a4a14b435187610a220d141a180f702e64b820f9c36116ca226c88b83430d063d9a0adc9fb13e601240ad81ff04f21db40f985a90fae48dc39d85050a0653e43e4857307863f520ffc15b1832056c024835104f21dd44b38bef12de24cc4b48b650eda07cc4fb81ff07821f5c4f68afb2a3651bc6cf8be686a3056c60c827900921dd44b489670eda07cc691835116ca2d1c4928a33148629d4528950921e628349b5850f0f2a10cc7c486070d460b44970427993e61bdc024815b0fae1d2c2d485750ae63d8c13c843b8782432a13cc0490fae242c3b6877512d225bc21d893314da292413c8be68e97300c0ad804912ba1bdc3eb890b03e6348c4928cab13fa2d9402483c10fae316c1ae874b26ae1b543e4495d980601240ad87d7121627f4024815b0fae07cc691892519562d9437b8c5b08760d743a5c5bd0b7e00e402487d707860ae4742840708163804060853688774d5c13cc6d529f2081a0f8c30f12b9056e4f9865b0dee01243a585c302b609e48f581f105ae1db419d81f31a46076c3ba896916ca2bec492843b16ca249462d868d220e377c256824f020e408c77c851d27bd1d2e37b81f10092056c92a89f306a31dd44b489fd16ca47220ffca2b147a489452441f184f207fc0ad80490e9616a42ba94c50ae603b4073865b02ce17ac3a1873b09661f24868802906a206b40f8474b809209e43b681f31a461dd44b4892513e632ac8fb46f783e627da13cc0490dee09e42d4858f0eda056c0f992550e9909e637b80490eda056c0f98d230e42196c0ed82790b861d2c92a89f30eea25a45b28afb124a329421dca392952292421d84390a1e1a44a919034994b31b46ef8c5b220e10e4557c1071313093c77c474b9a46297453389df1466290c3ba8c910872143c22e896912de06646529523124a2d1c4688c3d19b6414481a42798092056c92a86f70eea259c5f7896f126625a449280490eda07cc69189f7259654bca1a86f702b607cc691827913111bde02481ff1216056c19d81f31a462abc2d48573090227dc3ba874b14c6289c4f2830b0ded2abe02481ff0eda242c0ad81f31a462abc4fb89fd0eea163c4b38bef12de24cc4b48ba316ca2e5c9a88e8d143a293451f89db08aa117461a837106162a7c31985170d2a4154a584e8d8eea16fc2de896912722d944928039078e133a557c1ff12161dd40f989f713fa1d2e0ad81f31a4627cc13cc96916ca24946878ddf095a09e20ffc1f300921f343ea81ff0b1e16e43a58e8d155d133e6878ddf18b61a3488384ad06ba041c127835318920854226866b099e19ba557c77512ce2fbc4b7893312d22d944928d23155e544494c4e8d809216e43a080a50faa47da4c4c77512d24c64a7d47c194ea277c5109509214d1d363ba896717de25a45b28aaf259654bc94c90cd13121a3421c92f513a91d2e02481ff0f8216e42df85bd0f9a1d043a687390e961f540ad81f30eea348c4fb89f313fa527c4b48b65014a0cec7468481097e15e4892865b18b60d7481280388017002c24e51c9ab02343a13ccb651a1e316c4929107049e041c346893906764d5c2b984810cde05cc13c91c883ff01243e68741014a1f540f98d2303fe49e43ba896912de259c4928b4716ca24cc5f7876d2a0627cca88cafb2a5e5604a1ad43514ad49e693c8048aa13567c53a41ff80921f340ad949f0faa0cec0f98d230ae612043b681ff13e63a363bb896f126625a449c8b65124a3a3437b89dd13ca274c4ec89d718da316c346858508ba0dcc3378c49094a18ca37bc7771d1a25a449c8b65124a27f438c93511bbe316c3468afd220e12b41bc866f0dd606448e441ff8cb6076c3ea87cd1a461c843d48a5d14ce29d44ef8a2114a20dc4185877512d225bc4b9892516ca2344499881118da31dc0ff8a430b0a33a422e8c491586) (ReplayFast.packedGroup 6 0x2d9448c898f18da56046b24d4392fe23dc6a189eea393262c8e4952f1a87164c6a151c99f122a643ca86a1239114fe29f89bca4f347244c688f71b7616646a189eea393406c4da8dbb8be24e746dd845b15892b665a389ed2b022b627abc769036936ee31786f1158935967c48a991b763d52682c1b5199f19344f94a97a95a1b9ca28492993ea27f489289ff036a19343299125199e24a44f98d230ed22a5c5068a4314a2164c6828d270c86290c2c9845d138a26a46b28ff1086e248c4bc8f5726e23e245d98c49131a23dc4988547273a02444134a97836a19344f987690dce4d5c4978ce913dd155e21485569253333c0da864d1252296c5278a67146229b43468439244a2a5c6ed492993fa06d43269125199e1da45d48d231252299451f91a9263643fa494c439125247245218a512a122b528e4c68d0dce1e348dd897f2a5e1e52494d313125237825d4cd23145a28ac5018a2f147646842c98c7b1a0a262c5d491c8a2272d1c8898c989f573eac4f7520988724cc2667d125036a19343b482c913de3eac4fa42c98aea157c1648ccf0a653eae69189ff2ada27f45f2892f124a525c7d589eca227444c29451eba1ea2f928e4cd2317ca24bc4998925131e1ebca1f84391bc146e68fa89e6a3534dbc53251a194661b9c51d51258eca06d2891c9ef13ea27b44fe89f31c0a46f2889c105206943c62828b0c8e371c6ca7c50cd835e09a271dc5fd1c752ace0338ab2a19715fc8dc41b5836a27ea76dc1b30c492dde5bb87a4836b03540da8edaa1831f441e7505194462f6450e4f9594821b5c5224f1f9912286259cc2e9139d195e2be85750a1b098c0868028836b06d406a850d0cae0124a1786b10b6e18940c582051f2a27a44f5896917463c7a286c1b500922ce42db86b10a1a50bc31281b10afa0e7c814c10d0ae940963e783ce9fab1f447174f67895a4e527a0c9db0be2277278fcc4b139d3bd64f4877512d227e45b289f70d0e445c4f541b5836a035476dd35d00911c6e01a80330e353a1e5058a0f140a427450641b581aa06d432e4d9faa6a15d2179d20b0ae506d60da8b390b6e143488795450ae615d4249920b0052039401c800f034a499ca8241b59b3e03540da89fd0eea25a45b282f2836b06d406a8d9f1db61c6c0198e869db748840da4e87967216dc1034e8583ee275a6cfcb39036a16dc02487130e2a035432e8d9f08e2247c01c8de50c4a069470cd0c1001d37967ed86731bbf03842bb450d835e3ab20dac1b513f90bceac09458836b0bcc0da80d50cba2ce46cf877512d22d944b789331bbe16dc2864ddf9ef254bcac58dd32a1114363ca86830c4a06c4a2142f3967216dc02480d50a1a06d417991e900922ce42db80d5036a0bcc6ef803315f648247ed4ddf8b6e035432e80490a1a367c238891f007215cc2ba84932a6a3f6c33a8109021a3bd26e1c31d1e3d0bce3ba896916ca1fdc3e48ca50d060bca6dbd15713e1367e3b680488a1b00dc24c891d0d0219e411a86b3001a14346db876d08dd32ae65587c899bf17e46f241b5809206d43b68b3901aa16dc28584710aea081c5d68cdb81c23f6c4909113299d06d659c85b70369247624c891c9673035432a4a89a44200e24afcc05222d257684585a0874b2b3c12c83a4908f50943ca879923661a5c1b08a228f8f52841534741863a508a39dcb6512721e5c69a86690dae1cce507911714450d5e4fe82f3ab021e520dac035040d05a63e6890a82b71c2c1e187c881ab27ec0ad864f003201240b4873305e6163c2de85bf0b7216a439d85670e8206d435e86cb01ce00e41e3835506ba434492f811102260d5c19980d48e83257401c473b809216a42dc87330c9e16dc39d81b50d9614c429b807d0ad90bce024815b02d20bcc0da873da35a1b2a179c6fd0d524e1a0b4c15b00921ccc02482f30b52056c2dc85bf0b7a163c32785b70e821cf43ba896717de466c3ba896717de25a45b2895f0f8e468401c89ef23520ae43cc879506ba1a0c205840726720c7c283802502d11f1e3ba896717de25c448c896916ca2a248d4952e8c071bf435487c70c0619eca689549108e4ce411a473d93fa16a42dc85bf0b7a1cf48fb91a10a6e14c42b680c7018601f42068409057e0e9a544c7951c3200e434184ed26711cee2d485b90dfa1aa439d867a8e83012417985a90b72163c3eb89fd0e82257e3ba896912ce2d945f795011a861ef6518951b29911d060ad80490b6e193c17987d70e7b16a42dc877523ee25a45b28e1b12b62dd4a578793113e273a39dd1f712bd0bce0ad804905e61cce35d8c8285e7056c32785b700921ef43b687410f921b54399873b0e7a1bf43128a8913fa1f2438486fd0e161b543b682f30f8315d427a85ea85e7062c3e08b3919b60bcc20684f50ae9336e2058407063e358c2ba4b398eea25a45d18b65295e385459c8cdb0f320ba42bf89d499b70d746cf47c193de336c3ba896f126625a45b287c11672256c5f3857f14612a2666f8a890c49367e01c840b1d0e101a66fc5750a6e17ac667c12d27a52a263ba896f126627bc4b48ba3031647dca578e150a6e015c17689df17ce27723a0c0490eda1f543eb8a890e8227f46678cdb8eea25a45b295012b021dd44b48b471b3e015c64789ec999f01243a089fd0faa560466747418092056c2db876d0faa)) (q (ReplayFast.packedGroup 6 0x27f43c58a03147628ac4ea8b570b26050c73d4ba98afe06d45d482c109261264283875b0ce61d625abca39140628ec51581b506ce164c1608799122610344bc86d507562d5a7a5c7e9008a0c843b4878f0aea15cc2b48f4b161a124c25b84b309161d443ad82870e3d0216028810b01093d2e17e80c327a604dc2044ae78ec22b9c17e4e9b9f9e150260fcc1f13d1347e68f8a83145226c44f382cb2065347e68282cb1a3e3a6a682c9d713ca2b544e941ff83fe341274dca492696289c40489ae9a3f256c4bf88bb0a1e438450c4c1f93fe2d144fe8d0523c627ba5a2ca39147628ac50b8ad58b2646fa3c5c9ff13de2b544f9465986ce2d120dacd27140501160da80450cb234843c585330aea14c408580a51552563a32cc045036a19645ebc7cb079d19660da80450cb22f5c3ee87a10f3a40a45b44bd7808a06d432c87691713512c3268651171249ec6898ddd0dba349c50289b7140e280422e859309f60a947c7894f0e5d2e263bf88358f42307c1cd4659836a011474d86590fba1e843ce900f04ce20d469e839f0d9a043408885770bd6126428448358f422d4457985728cb306d43b48e9b008a06d432c865313ea52bc41a89f31a3e3d2a41aca69146a297c2f88bd68cb33a6c0228659106a30645058a6f14b6270c4ee93471712287a7abc721232a1f7c71786831a4651e487b49298be21b749358f57125247bc892869b0d3210e427d9199140a33ac4c6898b124e44128f7d26d13ad347e2f88721232a1f7c7178683274e3a2c8928a1514962e3468f5125a24a3d5a494c929147944962f8843921ee46ec51e4f57945628b4907937a9a27349c5054bd7948a4d1499b8f9e91f3505c2f88d2723b6280c4db93f9140e266c21c8bd70ec2344a41ac045036a19643ed88f9106a403c3ce48f9836a011432c87db1d36505c2f88ddd1a4e28149c68a07227a11742c98aeb11f13a6e02281b523de49fc7ab89f50f0e44944488e9aa4ff06d493f8044a3df1f743d0879d23de0e6a74dcf4b1d35449693f90bd24261f747a58a65263628bc72f8a3e9e9727fc36e8f4b140a44945034f4b8dba35444c6893126f6233c21c8f4aa4ff1e1c4fc526d8b263d0a935c6dd1432286c892d20f19d122463ef8bce8f0f1f6c93642c9a4d61e82022c04513e903461868998808b44947ab81b5059219442db8787008a3974a164045836a0b24328878701a250143c381b505921944068927f11222a544f689ff24f6514c9fe8044912352bc94989e928622244a295293a746274254ac7eb0aca33c2022c50f13a2279c78789b313a650ac54a83b123a652ac22e898d1316351c34f869d0b1223dc49888bb1136207c2a28f7b0bf60d14022880091230d9c3ff9449139a22444d8527f9bba349c93d94530c97281cab585930c95235646a89f2952b1b7454a527baafa29f28f5c28f03b1444e53d86dd150542e652f86dd14c941de2f889f29fa31fac2034fb193fa11cc4f940c9819227ba745d4790dae29da72ec55f0a611e1e8928f570f0d36ee586938108112c2e7e8862e8f0f27f43c380d113fe2c2c4f44d658efe1e142b98d1b8bca333e26b84b30a112c2ea3c89f928ae27bc4a189f695b30ee440249438bf2374c497893316ca24e44c78d8b1f6219aa3c3c1b50ed20b2406881b50ca200642db87870f0a443c93d8f190c4a06ac90c84990926250c0148033001e4e0403a80e521d2028c02a49438e3a2bea4a0c25d04be0c02494c50f087233a48dd892f0d361a6488940b181621e5246ad4e313fd0b264fe82c9036a0d1e3b289fe85935394068c9f5036a1d944ff89fd036a1d941a382c90ed22354329864d13d2006469380d113de26d44cc89eb13e2164c72e40d180fe0c9c2b180d091ab27a40da87e912520d1c16487650ca6193469383210c8615d41d085731ac604dc2498b0b08110d1e0da8ccf036a24a456c87690c9a194c2f8894311aa0d1c50289b714064e3450089d127f2117421c91cb060e0dc46898bf12172161ca3443478ca62504a1585f10fce198421c8c99295e0d1c96c856509da179264cc9bd1432275c18382cb168925064dd89d5142e250418383b128a923564f481b50ca624a456c8769128627bc6a785f10fce27b468d91eb0daa32642a4c9b508ba353c2f8899920ee233446588d513d624945a38b3b162e2fbc4088c1d239631b480a85491b75326619385651aca0e940b085e8928717c40da876923fa19843298019193228144db8a03271a11745f88bc713a2250c46688f520ee15144cd808d1d1605942b280d2978f0c845868bc6993306d43b491fd0cc249e4a5785ed13de0d1e2f8865308ba27b421c850f17e249fc443834711d22dc44d945ed8fce194c00c832d02ca159406985ed21d204eca7343478a1e10e42f89077119a232c4928b47162e2fbc636860f193233a49ce8c350b121e4c3d58346a4ff265c4ca82cb032e221c4918b14a4f30c845868d6513dd47260b2856501a643a409d84089acb346c2f889ed178f10e417e82fb00ae062c5e34d438306003a682ca1d263646fa0ffcd0506c20ec45f981ff14552fce22e8bf29a0b285c8f18a1895b306d46828f5715b228145018a072ad62b5256cc9f11aca350c32989f115b223d48e44ad98ca617c44f88f891532249456c8c6d24f214fa6b2c5f113e224bc49a8933124a) (ReplayFast.packedGroup 6 0x3c7e1d986f30f693c762c98d6e9cbf1aa41ee4e27807e087a6a3d4af1175307e78f8a249253351c4948a2f2636397a5ebc6b10c3e307c31047638d620814310434787622fca064c76913d227bc1a3876301922f5c3ee87df1f4627fc9da898d11ee27b428787dd13e2164ca9d4d4f896e1b326a3ca41125228fa5ebc3cf0191250e3ed913c919f1f6c0da48938eb61374283476381921f6c1e7434797ae03220dac6bb0f3903263b481b5008a03243b18321068e0c344498b0d0ae6502c25b861e91270bf4325c0850ae90d1e4fe89ef068e224c4fc864b13ea032444989ed068e27e446780a707aa1b74921898d1316264447b8b651232250c4f84c6b8a2e31aa688c1ab219d250e7c1857f0b263e2471348cf93ea27e436e9243131a264448c899913e256042c98d10912703243b187651e9520a64678a6e8ec703240da882913fa27bc3b18765112627a402287eb13fe55a46b6910f2a8a2c1c28481af1e9e17aa449c9e90eca1d8c4ff947913f227dca2b89431e711d8e022864713de27a44fa89ed295e273c2878045061a0d9c4cc89f700ca17e43b18887112623a41778b71031610a4311482993fa06d402288290eca351c5018a07140a34ec50a4d4793de06d44148765008a351c5188a4f1a7629ba6a3c1b510521d94a578045119e27b44f88d3b8a1e15fc88c8c41aa1a31ea467cd2703b629645c68a3b13ce29f42bf8cd112fe23b446788bb18823c542fd85fd0ff2205400a84fb270520a60da80450c8e27d4a5787651052281c502938d142a28342c98e4c905301140da80c90eca1fa469d832d10520b0469348298ae615d4a058c0f0c3e39d4365875910520a4c38f4d3b9a4e1fa4160832b0ae615d46078d631a3a103c30f810d0d95032606489fc8c8f3c745d442af8aca2d12064c9e913d606d415786470eca03244ff89ed13ea353c69d82d105a627e436e91d32956351c34e869f0b1231243fc845f13dd34ee6a7950b06c234ea7b0c6dd23a503263b280450fce196472989e913d63d144ff89ef13da143c06489f49e8b06c419290ce819330747a28d1f13ee1d7c37380c89e8b0ec41b088b312fe26341f191170f5e0a5c3418fc29ca71594193878e8c8f191c3b289e913d627d4a1594af13fe0ec44fc86dd1a7733ac4c5889b1dbd191e157864703692ea6354861f0c42502c7b04647808a1d943234b45865e1e3a323c5751af24b6c32387e70aca1e3c1978019019a058454bc6cb281a187a323c9eb295e27a4a1589ed13fe273c3238998855f27f44fa8765055e2a5c5018a072ad6281450a8a0f0b26204a54bc9f1036a1d941578e5316890abe1578765036a011432c8ba9140e281450a8593152e2c84a7f4ba9808a06d43b28b450a9227c232cc6a90c3e1884a0581b303564862157c76517523d140da8045168a0abc32c80a713e215fc4ad897f1302260c47688cf11ee246469d89ee97531d940da804517513d16503956b140a28544ad859312fe23dca7f4ba993d2349c5d48f1d8d52187c73dc621281606bc0d292189b13502c30f4d3b92aa15fc28790630852187c3418fdb01e639ec22e946f086a13ec63992b30b2216542e9847d1a7634346c44e7b8a1e418c2bf89e1266e0b2c78a946f0856151486585951c75394e02289ef13d6143c2bf8b6f12fe26044c188ed119e255448c90630852187c34189f908ba13ec21a847d1a1a1cc42e98d8985463d1269dc6e11dd50abea1592fb055d347e45d85f913ed30fe0d58b06983f502c56ad513212619fa2a4c9eb0afe2dbc4bf8ad511da1aa42a4861e95ab25e459d8a9713fd196632c94af15aa15fc4ad8d1f12fe1d744768c3f139d2ea6a578d3b169725fc4bc8b3b152e2e3453b85f911752d16516958116892b56a158a1b13b2191c52c4659934626744d089b10afe2b522a4c429288d05b608a813102d914368f983ca836b06d44fe430d8fd6159472941b593e627d40da89f908e60d1a0dac1b5008a1f9c286830513da1524190832b065a1da44f994af10be19649c689d1136e0c344cd46598be22ea44eb86591379217e52089dd1386156c4d345498ed227a44fa89f3036a14344f785f113da1f9c022850f0a920c9ca57885e8a93143c3f380450eca27fc5d494af064a1522286c50d13d1156e287830d861a2d2a286c55b0a19060e16082110426060c91a81bb081e09946c4455b93ea27cc02281b50fce1e3c2ad87651f5627b44f78ba9295e35b493c4bab85820844109818303b20a4414787590bc610325d4c5f10a1e217a323c3b10c8d217e78e885e8a1b06d402289ed0fce1e3c2b28ba90a1a15d25d4c7e70f1e1594a578765139e50ac4ff899913d6353c3234b299eba2ca41a24b57a72e22ea0dac7650369244e52b8a4d149e4f4452c41b5836a27d20dcca8314924d2c0dc41b593fa06d446a48f9a6ea28ba323c30900ca2eac04a4607887231e20dac9f1036a181c5368a6f2b16555ca64897916762ecc3b48a408c0f1da4303450d810a0bf417f92ed0a19181e4fe9581183e06d67a5860706560cb468989f1295e06d4323857f11f1181e30389f090bf143c2f8885f15b610e467492d90c1e1b548f246078ed201143f48f4b16ae282c5368a3114de296cac589dd1a2629049a382cb0a1e0b04303891313161b5463d4b57808a1fa47a5857316ae2ea44fe4b578fd2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x191c7a0890f13bd20d64fe8361102715fc3cc897f11ee51ba2a4c0c90b1e1d9440987870a9227b2263c4c7149115262f8883513e219342a489fc906b298c5328a1d1e262932409c9d50c8e233c7a0480b93ea27a44f789f1037227b4405850f1f462fcc4ff480b901603242c788130f9627bc4f889cf106a241c44c48138192202c2c7881290532d1c5b288b919462b9a409c9fd102628f4a978a451cc65402409c9f113f25604409480b8192163c3b2880b0f0e279c4eb8f370a1e2d2a405c58f13fa27ac4ff9581237d191e4f389d913ca15fc68245a1a22e4bcc3ca4479a1b2317424241b993f604967a581b90b4204944f443af8d621e72092c5a90b4e16ac2c7812513ea2fd43af85f10bf227b44ff83af08f227f41b387ff0ca227e44fb86dd0f5a262c5b287970d063624ac944798be21d7465f8a3e875f0b5c59483af0c9a191c4fb43af802e0b5c5318a3f134a0d9ca3788f5174611e41d789c08f6705942b290e8824b1d7c2d485a70b1e0b5c09287dd0f421e741ae82671a7a0e7c0888c990f6628c45378a1f1aba2634446880b134e159494d47b38fba1d742f885f903ee20a428485ef0aca1ecc66886b119ca29c2668c5f10eba32fe6728a5e9933233c89e8d2290534e4c3588a2e83ef29943588a76824b1d7c2d485a70b56170c2c781f7024a00e45378a1f14da09acaab91bf23821ec42c3858913162d9444d8f5d265a208c43f862c824b163c2e185a903ee1d742d382d70be217e441481251aba1ffc64c898d0ca223dc65f946f149132fe6ae898b16ca0b5c7a886830c3e502cac98a7119ca290a092c1f7149629f45148a8328de049447a8b65225d20a64148c990c9a191ca478b2114853266a498a3f16431ec4590946e905329944148a768b43168479c4b458ca62d122d0cf4b0b1e16845018a0505ae1174a578f9e96af1b743d68b4b9a8e26323d9c2cb1496286452289a10dba202c5b187b286630cc43c745a19e96163c4f682cb0b4227ba594c30d02ca0cb42b28653003243a21d7c65303070cac0c1907c83ff0adc1d741f78596285c51d8a3906be46fc1d891c11dd212c44c58b6511362ca20dccf4b037227d42c782d70be217e43b281ff17ea07dc5028a03140e28545048a0d2ad638dc3d686dd141e20a6326864683ef17c43b281ff16ae163c4148a4b148a292436e8cbf03ed20a63ae876503fe17c45ab82d71a4e27b43af858f169619445ed8829193233945294bdb8eba2f6a64cc2d71a7620a25edca8319ca29ea5abcc190b1e0b5c5a5864d068e349a5a5ca6326324a641b38d830f310d1e3f4832b058236fc2e0813f1b0907fe4f487651bae17e42f8858f05ae07fc6ec8d27068e131c51f8a43149219444a1c6b11d3624a6849867a868f1d9416b81ff1a4e1d742fc85f1068e1e44494865117ae2f6c53b492994ca24a452f43478eba0d1c2c78fa31286294c6728a5892871d745ab8bf3150507fe3b285f90be21d7c3ae81ff119e250c69141ff85ae0d1c693865303fe191c5a58a75209229420ffca6314ca4c640ff8a4c868f280c50b8a2b145a0d1c51d4bf5a896484c6914b578eba0b5c2bf895b107e25fc47688f71c661502444c7591a661d4a0dcc9f51e96163c16b888917ea1d940dc8a4b145628f452286dd0f5a262c5b28e851492512c7ab8a3e837327a44f6876517ea163c28781b9242627e47458e3113fd06e628781b916ae294c8e78a588373444c0dc4bf593d230644f689ef13e227f45abc50f19a1243e5c48bd69133297c21c946f113223d2483cf4313e5222644489e89133249471548899e9627b42c78765059627fc6f88b5713191cb61af8c988b43143c22e88ea898f1e44a978a4b237e28621d7c6530ea50eb628a845f11d504962fe85fb0bf217c428781250d3e0a8c7c1897f130225e447b895511320ebc2a28541098e3d841d644c789aa131c39643ad82521684483890f109a201c09083ad264d0ebe315912a824b0d7c16581250b0e47541d7888907622fd2092c35f0596143c615897f12f223b447b88991e2a2004427887b043e048406d81250a850ebe1af82cb0a1e47544018c491112223442888770ff222645f7897f043e048479f908b075d4756624881f0ff2219402f82eb05de0c1c0ce4ca58d521f5437e87c90cf2502c65243af86be1e5c5b784b10596475409283af264d47562d08907121e2b0c40383ad1eb9474e03385810a4d473e36e8e30a333388c8ca8ac31d2a019c29351958d360664589481d8dde2072862cf83218945fe3d493b4a24b170c0035105872648a2745c7211d1543de34d94d6a1df1d9c99741838fda060a301ce5f0c0536666cc8028a1c31ea4a284daf8b3643ba20ec7a908392fc62308bf08bdb17b41864135877a36ba029c13500a5177e2ef91d480070b5c0014c618bbe318262cc3bd18b12e7e0138b9ea19f0094a9b503b8a365002819c00d256d40a62fc92d2a04f0b2c8bf4fdd86763f7255ac7d91569238e38a88e2902f0aec40b4e8b8c523a2a0c0c5fd0301403e16594d2982f1f9460b415b8fae056a2a5c5a92049128625091ce89cb13942a54497806e125a7f6c4a1204d2c963f28b249e9f2b0c6248a9b1e9e1fe2668c2cb0afe3fb46684fc3875e052481d4e9b8d6218822e4c1490b923a6a7d5c5950292173a7a7c6e1038a18c27a5c0c913f5) (q (ReplayFast.packedGroup 6 0x1c6038809700a92bd63b9813303ee075c5828af5001d2c16380823125bd2bd624d81f703ae1dcc099814d00720f441a8802527c5075e0eb8773169604ca17ac0ef21a20bd424980551be615ea404d16f036e098c88441d78c561dcc09981f7101208cc57a8189160a075c14782911aa92c163b98133269a0e1c1c48acf1bb240f246ac8d514612bd63b9813303ee18ac4048af5122608cc0c581a3034e4a948fd8683096e2c1436a8dd90aee03b48208d6b06ba27f43cb897f12f2249c59d8c7b14de2c4c5324af5846600241c590db26a60d640738aa92a2e519495248098ee604cc0fb880919462bd417d8301064e02145e3c35906aa08c490083d095eb43441c38493178e003c0778af50af6417cac94ca38ee604cc65181b722de0994131946506a5328e3b98133035a2f1c00780ef15ea40f482f85c12b2636ac24990d095eb2bd43694bc789362f1c36984bd221e053464ccdf50b812f1e24d8cc490130e2c85e88090f071e0c17d4809901206dc13294651b4d20260d68bd50d6e3662315c7650ee604cc0fb88090c5619346388bc7001a06ac58480250712039c8fd8355045a0f4401a849d27552f1e6388bc718c131c601181b316113186868802901ce30925e3c6bd178d2fd628789fd13ee27d42bf91191e3920a6414898a978f187c25a8bc68c5720243b9813303ee18ac57189ff17ea28b450b8a35146626ec51c85930d0e0a946b94bf593e2164c6f5898b16ca27f4a2b915690131dcc09981f71012193461886a91e1618840d58bf527c6434492483d11b562b825fac493178f11049944b798d66124c66240f9891203e2571c6511e89233e86890d305fa06cc03d8028901327b44fa89f113fe27e4287920c8c572f1c2ec838b17aa2da436286c701ce47ec5bc8fbb045a2b8c1e845d98d622f522e4c625014a18820fbc9ef13ea27c43b981330b922fd40fb89ed1012289c4e987650daa143c3028a290b261bcc3738ed91d1228843548e5f18623c2c33c867b098e00e421488f5022e17648318541007623a43158fcf059a221a404c76513da2fd446789ff0de21bcc4e785930afe30ac404897f130623b447b89191e2a3c0c7d58d16919f1dcc09985c917ea27f40fbc6d5119e2f1c0fb8a7d28f21ac463041f7978e1b5430286d70dba3a2c0fb8c618cf219eca05822b04662b4a5facc61131a2fd450d8c7b0eca28a25fac9f1139e17244f68c61131a25fc3b9813318e22fd2641c4fb213e1cba638cbc7208e27f2630c9eb18c227c22a8c45f0aa131864f68c6111ee51bc2c989fe98c3273c3b981330b922f1c4fe89ed13e223b42bf8f1520c6419c28788f7126254ec2ca8be51b4210ac71d4c318c9a210a5facc7b13fd2f1e3e592568f371a7427c85830e52355c3cd45c9939e27cc4f789f513e217244f6876524da17c42878f43171216442ca88cd119624945a38b17233231c489a8ce89713117467645c98b9227e214ec29d0e552d5e5368d6715052b9e01c83c915cd2d2e5538aef95de2b9c590c03911c7238c077903e95f700cc2df890f15c12b9e01985bf01da2b7c0fd800f121f126c83048e38e2a08c4471890789361a0244cc1fb001d19662df88be8b931dcc09985c90fb642fa2e4c9cf13fa27bc4f6876513fe172450e931b263230ac4bf88f7253117262e48a4f143e562c615897f11da10e483145c993e227ac2c9857f0a1e30ac4bf8979130623b447b8d091676246478a8f1f0b9a17242e745d989364a2a2b4c0c90b56169c19087eb0b5219343c786590bb217542b482b9081a0a4c3ac45698e3e0f4c2b4478b819216a444c89f511221e2a47cd35f147d235647c8a3a913327d44f680c90b4e22442d483210fd616ac2c788991496292451f80391cca0ae43808c61081e2c348fe8d86913303242d388910b56163c83b850f13fa27cc01c82b928de10e447a8bc721fe249401285050daa525c41acda9276115264f489f50a9227ba405d4e114391e2e4fc8fb113fd15264f680c90b52163c7d18b2113fd131e2bf8b4716ca43ac83142838362344414143478d62081483887628507084c107828303b10b2634286d715b624f4a6d8f0708f106e63e682c9190504ce4fd89f5098e06e40998bf513fa06e42638133068e1d940648dd917ea375c2fc875d0b1e23542a48a4b148a54bc52186dd19821a0c82f959315f62a4c33d84932126120a2a4c0c90b1e1e2a1a3c1b9098e04cc1a385f90be227cc326865913ed0d1e0998bf50192163c4ee89d113ae27544ec834713ca4cec4f0413393ea152444889fd13de1d9406481330b1e27b4287878b8f1633944fc478ba67a29f2099c891026627f22b4c64d0fd20c843a886bd1b761b2a099c13301921d942e084e909b61fa4190878b0c9a1e3c6df8751057e1af41ef85688f1727b43b289f10c8f15fc3c5413393da1fa44488321019204fc09e8133081210341ae89ef13fa0b04064858f0a1e191c4f880190afe032c3cc80571861191e4f8857f0f3225fc4c18f4d13311526064858f13a2275c4ea850f068e27843b28b5713cd0d1e3b28d270ca60d1a263c9f513d2202c2fc85f10ebe1d74064858f037215243b28647098e27cc5c4876314ee07f468f898c898f03246ec875d0b1e27b42638fa3106a286c5f98a28906b17e43af8fa3106a29645288a571dd207cc4c5464793aa) (ReplayFast.packedGroup 6 0x8ec38e8297052a0eac3db898d131623dc5b289ef0a1e2b4c6c58fea8e3b4ffc38e8a41148a290c3438ff48e3b4ffca3c850f1fd630546ac898d0d0e0a1e47b8ad282cf059c38e8287050a4ecc20781631fb50a1e204840702c60a1c1408fdb0cf51c761e9871d12ee101a0b3cb0d0722124c35992188163010405887eb1b7a243c0b3858f0f0a2fd25bcc30d065a05942b290e90ca200623d9c32d0f651e16058816716f201042d585a71706471a241c7eb065a4722058c1670b1e120c9ff80b113e62bb44f6892713ee3e944fc44838162010448787dd02f902c60b3858f0082120c05889fd27fe51e49db8785131a263c57188f7126225544fc895913de2b4c3438c9d138651bc4dd4ad3946651bc533478593fa515c3c240b18082120c0b385ab0b1e2de4058940b0ae22b4c1e893b30ff61a0c1ae89ff276e26344c588f716ca1e5c8cd4bf593da4ffc9b48bf3931a23dc4f78b638a1e54ea3c2d369131a262c4988b6516c5120e3ee925682cf01042418167121d120e02084830fd61e1257ac01704251e162ba857301ce502c56687851a352b3657a8acd0c3d23e647c8a4097db269c4d58473134901c68878adf28c601c42bb44838082059c4878adf0082059c45f84830ae62fb45fa8bf313fd2fd600681ab1aca2c1a5f9c48113fa51e44fa89f913ee17e43438669127624f4498898116c72d8c4ac4bed8082003c9b192711aca2bd2241c48307a24ecc5dfc6b52079120e5bc8adf27164f8c887800f03f6039c7ed91970905202e4058a1e96c72a7c9d04b57a0ba0f92569c1fb27c63efc1ad867515a52bd631182650c3d2b46076917a921f27fc6b389f49133243c0768adf1131243e0198035121d059e3ee87a10f3a36f41c7925b09762bcc2f585e5278215940b3499194fa1a5c53248ef93ba279c4f291d913b523b603282ee91d3009401186d291230a443404829a34228c2045c0ef007201543fd8113011520364978c7c90130ef477247bd8f7a29b23fdccf906b11f7e3ad8751050e0b0a3e5c68d13bd1ed63cc87972a121a3498c479f856e08423c3cbed18dd0a0e328832505051e0e3fd8c7c8c8f27cc4fb868513f118ae4e789f713ea26646b78b63194d0c9e737857a85ab099c1d442c9897a113a0becad10f3901063b48040816333140388578812f110430f4041808227ba023cdcf22dd01063b289f513da27c404b80470082306432389fc812f1d9404b804106421dcc099837f05fa015c0238891016223544898a5b14d229b4ac58697191e2efc8ab40b1808e010404b889111aa244c190877302660dfc17e80571ba2062c16b83d5067602c42bf8c8f11d223bc4768b3b15b625fc0be8b8b0f2a1a849a2897f0afe1e643ca8d07247d05f653290b918f502c60208097112227f204bc765008e02c4691817d277a244c46a809721960b542bf879512fe25e44938b3b0592279c53282df0c2105f6020877302661f7c6de40b18ee604cc5a580470082484c04b89ff29ca27d204bcb57008f01043b9813302fa37441bf81ab036602c432687e918b2011c6128c6101de1af430f8441001d011e0d981ab1cbe30c43548047001e025c01c42d58afe323c47488ed167625fc3ca93ad0593164c9b441f7877e0ef401c84990af105f63b280410162512c0be89ed13e219345fa89fe82fb193472f86a917521fa432682c11cea1d6a058c9ed13ea27c4020944b016227f44fb90f913f102c63b289ed13ea27fc4f8804101620eac3b9813316f2471a058c50f17e501c60738fda808301044f74047888249249f1404193da1d940be862b03ee02c43c380710ee604cc19d89f513fa143c69189f1008e0c9c4f9857f0592432c3ca897f12f2249c4768b3b20c6388c647843300820b544e689b100c6420a16acf1d13ed0b2634689f682fb18ac038876502fa28c45168a2f147646840ebcc7b131a24c4674417d93ea07dc058878700e20c94315877302660cec4f880479a46075c02389fd0afe1e544bf892711da323c02b8cd505fd011e0eb804714a21a3452b404783ae348c16b804723c637b2023c50f144e2a0c9a58a75270a2fc43d68e4d0d221a3c4c6898b132223dc49c89191e061504850804708be207c62482d5089a05f462841d78a1e348c5268a6514c646a42bf882918f502c64f689f900e218ac3b9813303ee075c3c193bd13ea27cc4f889fd0a1e1e7c4fb86d719b2342c0588981130610cc27982c912323eac4f5478387161f2c3d041d780e218ac3da89ff0c56075c0fb877302660e2c4f8807113e600246918bd50d063534a8b818b030a436c1d58c7f0f05075e038862b03ae1ed69de891311aa27f42bf879512f22cec62089fe8f3f15fc4fe47838b261ed20ebc773026607dc1c5807103ae03bc8848c251f76095c3c1879e83af1dcc09981f7071601c431581d71012039ca8b81b704ca2f523dad4790f6920266128359004e008c8b78ea483af1dcc099838b269a06b46308c2517aa12f425b80ed0ae6326400740718ee604cc0fb81d705ea1d9403842f584662c1496f86ff007203b41ac92a721a101c60fb81d70c561dcc0998b0519462bd4077880d101201c465f82f515c932fe869849321f5328e3b9813303ee075c58283251bf22bd44068097269a434c356849326a9025e0778071012e0be46d5903c812f03bc02a8df315bd))) (q (q (ReplayFast.packedGroup 6 0x156c4f681830daa1c040decd2313e6217c9048923162e2f944f7418381620224050808b0082027c0198b2924a227b42ad82b90fce1d3c0de868313fe0a0c203830501de0a1c11d8183037e085414a4287a6de1b9c42f42838d060d74141423b847627cc42f878724110a0e4ff8bf31f8908ee5338a43237a29720dec2b92762141492f88fb0bba2b4a045c2b900821f9c326808b17860a345a441839a462fcc49d8e050cd5028602080a11c5a0a4454440ef9ab62972050c0b100824944044808b013e006407781bd03aa38b456f80a11ac200e40ff8fd70f0a2d24013818283ff140c3f39421014a49c42f5846f02c613ac01441d58bda16ac3d941bda3fa471a077c041011649443f3830d1c5a2b7c07780a11ac200e428187590ea20afc3688183a4e2122c31540ef9c5a226401c850329721d4204fc7e70ca6060c1578016811701043f3864d061a005c064808b0a0a497c04f91871cad027e282925f0d961d240b180e721220452045c7510d7a1b2c92f816301ce04542f585ef081245ec043809f0b4e022a064c7e706562eac83e40898162010492887e7019208ec04480ef0e020a341498d2306a60d7486885050f6e163c0de40ef808202c43f380c903fe022411d826b24a203bc1d582850516075458282830a0a1d0c86891fb047e4e440c589fd13fe348c4f989ed162a248c4958adb1676203c4c087b113de21cc5c7850f0b3a44bc21a8ac4850702c402092510476022406481ff0fce03bc58292970d060a0c2c789ff13e627b421c878d15d90a0e14187fb0bca17ac2b29360850743441a684b70aed07566c3875321a247ec8848023157d03be02080ef06ba43442828a970b1e1d3c69181bd837a075451d8a650c0e29da0eac9f313da10e44f7956f18f20a1c4c641bd949228e45368a83270a43fa077c35506a6039c077916f2a2d022611d80b10082494406480890daa1c048914089847607fc058804124a203243f381d50b1e2e0c1d58285051e0a2c4fe89ff01121ec44c6898b124e2d940de8283252d06f601b84710d061e5c1ae93cb221206f490489ec837b47f422781bc8113010492889fd0b1e00643f387590ea617742ea8683066202248848ba986ba03363d88bf70f2d02266e680cd1af2022408987fa973f08c46aa4b8383aa163c11d81ff0162010492880c90e9e27f44ff89ed2ade2fcc4c6474f846219ec6d480e706b5075611d81ff0162010492880c90fce07541d589fd13fe1d3c141c4ed05051d3e4ff83ab252e1a0ca5c89ed17e62ea44f541d5973e08ec01b847103fe02c4020925101922b7c54b874f27762e0c4fe89ff13da2fcc4bf8717052a07546ba835d1c0a1e5a5f9c927126248249814b9f847607fc058804124a203244ff8a9709da2e7c1d5828393d6273c8da8282975326344bf8a9f23721eba0dec033006e247c357800f037a42ca5cfc041152e141492887e70e2e15d4073802905661d4c14a82d51aea07525c1ce11123e003a55fc2651d4908ee058823b0082457c0208e2d152f1f9c3dbc7370aca17923c2cda315ee003401c862b88de309a2adca491472298c4f289cb0ab626ba148c03511321c7a0ffc0b100821f9c32982af002e1e142d385ab00720adc0ff83250f1e08442ea82910eb107fe058804124a21f9c32982af0f0a169c2d58039056e005c064862b24a21f9c15b86530f6e07fc6c38a971f820d6c1188fd68f0b010405887e70ca60abc00b8785056e2afc19282110426072c0d692f0957f02c43c282b7006601043f38653055e005c0649251157e18ae1d5904125ba1d6410884ed0c552afe0588785008249442ba80e7157e0b54569c71706a52afe15b80410fce194c15780170f6e07fa54bc0e700520b5459a47b7806600dc1468abf06b60d4c10680e7232d1e1602080b10fce194c157823b0072140c39b462b860a27fc141c9ef13fa27b44f589f513e6273c04a845d087246aa11dcad10081032602080b10fce193411d85a70b560324315803905061e14820828505162f0c3a986bf23f51e163c280e7010a1b2c5cf80290a0a30245e1478586aa0d6c868828117850a0e2d5864d0fce0cc42ea828320820a143ac462b8192010411d85ab0b4e02c432687e71ca62ea401c828320820a145e187530d96039c2bc940b093a003473b4283a4a20a0c0738b09232e461a141c35b045a15e4a058e76819302c4020823b0b56169c3f3864d055e005c14180390f0a0adc5e180c901ce163c4ff87b720824b740ff8211041a1a0c182818b0c5615e42408a968f6f02c4020823b0b1e1f9c32682af002e0a0c2d585a700721e144ff82b71786032407387b70d0615e41ad848128160a24311821103160c143158a9793da1d7c4f789f513ee51bc3738669127223d2315c62b13d91ede3f381ff051a0d6a3c2c6a91e151cde2f593610ae908ee11d80b08e2f2b7c11682230e6d08ee326857501ce2a5a064c2b70c9a1b2c01481ff035e2afc10640b180821dcc05881250a92273c064878a82cf28245058a15141e11cc50940c980821dcc0928549139e0c843f580c90b56169c2c7944b16f2005c8ce828313da059c9ff94791c5a27f411d8717052e3f441d58bf30f6d1c5e9ff8717148a290c38ec6871ae51c5e9ff94790a1e3fac60a898d131e23dc4aa92e715a508ee4f693ff28f21c5c0ea835d0722) (ReplayFast.packedGroup 6 0x1cfc07083c50052102c1c8868c8e771f642b98cab0f92028468e446d8ac233c221dc7d9087509e63b289fb0396030c2b98481204a1dac3b28aab008a11b4a628bad0faa2a9428285031a3a340465580290daa31c469193b912d225bc49c893324d250f457e827914cd11b655581cb018615cc2ba846d0faa2a942818d1d19561c2c27a85e90ac23d62236c1cb0186409455585730902170c3b5851b0ad2158439d8e8717be29c44ef8a2124ea3034890900b12d211b434e8ba32a951cee7438bdf10d617e43ba896912de11b45d1873b1266480c349869512b20c2caa5486ba87221aa555c1cb01862bec2ba80ed0ae61f5455285050a06127497183c71fc92a963ea8575266a17ac2b0936090d7287c53489dd0d0e4d923e5c7c90e12304a061c0c30eca27ea3c3c2bb1b690fc62768c9a825f04bc5368a57149229d451389e5142617e4606845d12d225bc4b9893310222f9c31986eb10d50e36158800e851f299c6878a5a84f3290c6748a5c81871db43b58765160a035406181cb0aea15cc147838d0fae4b6c13c958f1a3a5214607853307e20b041fa856d0032032a13cc1cb0aea1d948fb82790d1b1f5c0b485750f921c2427a82070a6e14c40708d93018e24ea1c6c28f0ed61d9458280d50186072c2ba8573071a563c7b184e31a3a12d401a84d70a6615b43468c71151200a416180e50eaa187432f468d8eca0a3c1c681cb0ae63d8c58281690ed603542ba80d7150e52bc3bc896912de2d9444d893313fa27d434689d113ae277ca598f510cc62f9a346ca8717462d944f481579ea2055c58c438d8eca2c140b491f70ed603541478abf0a6e015c9318a87295e1de44b48b65174651f40fc87930f950a3e3b58765160a03540e585750ae6039c076838d051e1f5c1e08b92871b3d8c9b1930b0d960ac60d48620851f072c2b9857501ce1dac3b28b0501aa2b343b28b0502d247dc0e58573018615d407680e715be0cec3b584810072122c552802902de08fc543877912d224e45b289251a4627cc4fe838d1ece2aac4fb8c5b0d1a2bf43378107258508b65b480290f4a098c31040c38eda072c2b980371a3a00cc10381cb0ae600dc68e876523ee0a3c1e1815b0aea1dac56f80e70e2e08b429b8531159a364c32e80c701860ad41589271001e481ca46422d83960a3c0ad8573006e34743b291f70ed643043ba896f126650ec4b48b650aea2b7c1e180330a6e14c46c980c701860ac4938800f045a0d749e7428f8eda2c143b5876501aa05a40e58573006e3474019857523ee081c3858037078e039c38b835305aa0ea414782b30f0d2c163b68afb8eca53b254bc07f0605072e3b289fb12461dac3b280d50b5216fc2de81cb0a931e1401c41cb92461dac3b280d50a9205a42dc85a9152e2afcac792c9088611142df85bd007216a42de85070b72163c57d86830d961874072800f0396043418041cb84d62bb45ba8779060a386c0e582b704152bee38587bb0ea12bb65368a57149229d450989e5144e11742fc8ad3981a25a44b7896712e624cc7c7881110d618ca55fc5370a6252042b6807d15992ac68ac87748f972a1c4f982eb0f9521ae3748d4a8a931d942a489fa8f8714dc298856d00fa1b2c30f47858e161f5c15c88888e9328945358a610f0a117453985f914fe278c7d68a9f1e5a25fc216892711ee24c47d99107186a18cc0b8851710d51526491876b0eca03542d485bf0b7a1eec3e188890a92338c54b45498f861eec49185a90b7a39d43a886cb01ce1d242a44a97924605a45588a9695574d44533474981ce044c3a44a978b5216e43b291f7124605a44fe8a870ef225a45b289eb13ee27cc62789ce845b00e4116923888db25a44b78b65126611b2544c3232459272e7c78aaa929b27741b38a6c92771024aa8840c926f1e743d094bf1a9a3b32495c7d11d31248e3b587650b722eb244cca6313ca3ffc4e5485fa9be281a407c68523110e361c6877485630e0415884048f6f0de477c478da20614c23c5c15919f91e1e28387548f0b29cc530868d14fd1d3e0a783e48e931fec56b4743929a14da315c62b11c600e42de87130e9518ae01a8afa8c0f31240c88c6a8bdb445c4f445dd9ec61a022b4c5330acb563c298455b9f9614c2041d4bf0f423f2c0414549a11e14da2a0c7110d0113ae7d289f289072bcc87d446f93de4e642a0444f8ece075212fc25f14690d3681e833184561abc33d42af9da22992148c69713e50a3e0128dc8850f28cc5288a4322aa29d2141cadf221e40f41c093d484bf1b6451940ef9442307407741d58eca075211dc7e70ca60aba0ffc93706a60d6c12f8cb083ab1da404441bd97da26ba0c1c5f90cd5049624784be819303344ff40b186e63be204fca9f139d01c62d380708117551401c4071893201c2044c0410ee602c404481250a92273c2b4878a811301040588089011637441bf832105fa027c0c18017010a0d648b786530191060e18684830ca6006204fc7e70642027c1df837f1ba22de40d581b3010a30942bc940b1861027e1bf8aa308120594042408b811202c402092510fce022c1df83bd0306027c00c89fd03aa00e471689ed037a1bfca5c81ff014106f64ff81bd050e27da0c1c0410fce193401c85a72442028628185a70eb20fd42f5408b816201049288089014200cc594808b013e)) (q (ReplayFast.packedGroup 6 0x3be40c5810505dd0f6e36a8a07140a283c22e8ce909f611dc50484291bca187a1e4c93314ae292453d845d19d213ec9598a62875b072c13c876501561dac03980ad018627d401c89fd0eea25bc468896916ca52bc238850b13d20eb44f089d713b213ec7c6845d08ee10a448f89d70aea1cec66d800f1e8205bc63588b8875b45dc3418679221e15d424994ce84f32a9c061411f8eda1dac03981cb018609e44fa877512de24cc4b48b65075a045c36a80450792047c7a88683221e15cc2ba849301c203ac014800f056227cc67490b6823f1dd44b7895512d22d945038a05141e2744500811f0f3616446cd8c828793072c05589fc875b02b40618ac704f3072c05587650fee02b403981e38a1a1f22055c76b00e6011406183cf0aea443c2b980ab0926038455487b9299d072e03980c3207a072c1e083811ad618aa0e5c0c300e640f40b480ad0eca1fdc06181cb0e262b9a0e5c0c300e61f241e4874b007105a635c9226815b1db40564119904e3e32056c0c300e600cc471876b204210a410340ab840e315422286571d3501ce03985a90b7a1dac3b280ab15ae02b453c80d50f0902b63b280ab0b52295427d876b14d6030c56b88e3142216e4523845d04d601cc7ea8a7f07aa163c28d811908ee02b421491f713c5046646688cb11a22d945f78f8f122e3e342a386df12ae1742056c2cb023213ec41f85850b06117423b847d02ae25fc4bc898311ee3e3c48c85470dbe02b20abcf8322ee207c34b88c3087904662fd83ac815701cc3b285a90ed616fc2de80ab01aa1522055c5b90b521d941c885bf0b7a00e42dc85a90ed609e42c785b90b521d943b580ab018601cc0e5877507aa24ac1358119023e25a45b287150b7a11c42df891f02ae275c0b4917682af030c3b585b90b7a11c448f858f0b521d94055807303961dd44b788d107aa24ac1358119023e25c448c896717de24cc4aa896916ca1c542df845d186a1d74319815702d31a0ca6887be82af217c8bb8797174e3e244f0836909f631cc23e81e31afd047e3ba89711232259c5f7896f126625a45b28a07140a283c4e88ba708ba327c7c78c3508aa3bcc27d86df0eba145c2e88f8102363d3a08cc77512e224644b38bef12de24cc4688a57149229ec7c8845d193e3bcc27d86df08fa02b62e8811b015a3baa055c0730eca16e42d4876b0b7e16f42c780c30cc2146c3d48a41149e29a401c8ca909f609ac47187150eea24ac505896912de259c4b88b9714da2d9444d895511a22fbc48c8d070b063e0c7c684550ba2252405591f7085211dc22c8ac50df2047408d81190e52150c3c98761068902ae40f88c314da27744a682cb22ee1a0c34b843d08ee19ec22c8215158a04741a140738eca030c2de85a900e61bf43b580d501562b5c535811f142205a453f85b90b7e163c0ab91f70852181c05d81f30f76180a0f9cf63089219f425c878c82af03545358a4708ba284452a847113c614d42148a1113c60b2c512836114d6035430380bb0f86223c45a89171302513c23d84770ba22334492886b02ae0f6c0f9486b8852112465084b920611f0e468847709da1d54140867a8c0f1a0c3548b1f14c22b6c8d745358596291c22e891f0f8629842f888eb10d61a0c29a8b1f15b631b229ac6831b522c7c0798adb0c220664303447b944a13b42e5875520620a5c4e48f9907d102ae2de85bf0eea00e44f587650b7225bc468896916ca030c2df876b00e605a44ac8429015613bc4fe847b0dfa03540e585ed0d0614d4007807913de163c22e8c9f08ee023427680550eaa15c49f444ef8ed627d223dc76b018616e42de8959085211c405d89210d0627d43ba8969124a46bc4f940ab92b210a406185bd0b5201cc3b5876501aa05a42dc84710b7e163c28d81cb15562a9405580390dfa27ac3ba896f11a225cc4088971123225a45d18b6516ea09ac23d8ba7157e28144eb8f8918960c2c1288ebd15862a6c277845b08ed2afe341877512e620444b788d112d22d9422e847709da256c3aa90310f26172c14b8e1b07d111ee3ba896f11a225a45d18b65147a281c4ec94dd286e312c18584a910a6094477c40ab94ae289c52480391426279422e8c9f04d63034185835f05962c744b78fc3007a234423b847b09de02ac68b4aa5943e290452789dd14da282c4a68aa5181a1a0c4b4896712e22e5c68385351746226c5f78919001e312c22a8ba700760944624884b23261fe2555c0bb12421a0c552877512d22dd449291af14c52a9650f89dd14da2dd46064959818616f42d480730ed61d940b485b90b7e47dc590877508e2247c9318b750d0621ae29a87bf8e76003a3c6c2810ea91cee3c6853680e71d944fd85a90b721d940398391872247da039c0730b7216a41c8c76b04f101ce3b285b90b5201cc2b6853080e7030c3b585b90b7a11c448f85bf0722072c3ba94a7092654b429b926300e601f45ba80290d0652f21c8c0c307221a3696384f58f3a1e8455484e3821a044c21dd1290af10e4606181cb0b5216e43b587650722124c21d856d0a6214cc4a5857d0b6e044c116443b81861dac2dc85a90f7e072c1c88493093609e429b807300fa2aa4a604391a90214dc13cc4292041072e4718ad681871db406182790fb2072c2b985750ed61d9457d80d502b610ec39d870909c613d43e082070a0a) (ReplayFast.packedGroup 6 0xf0c2c780a9147a090c60c870b0fae0ae406a8a491b0e1d4c3ac8683074e13b418285a30ef1090e03985b9015228ac5218a3d0ed6290400583d504d629147ca877512d225bc4928b6512722554499850b157a50bc51f930d0d0a2f6440784330e56060c0ee824309e61f1c23c40a98ed6002c1e1858f0152306438587d7057203546c387530eb21a0c27683a7060a16fc3bc43a7880e103492f8b0d04ce04441d345bf93fa27c42d1c96912e22d9448c87970ba20d7473c40a98ed601cc00583d504d6163c2d185bf0152294c5388f7914f629a42fc850f0eea25a44b7896712e22e5c5a3893317de24646838c8f16463afc29a85ce81530f543018a5114ce54243ba896912ce25c45a38bef1232323c75f8f230b9e02a4230811b1c3d180e3ba896916ca13bc4f845bf80161dac2c785a30eea259c287800b0ed616f4a178d2313d2325c8b189ce8b7b1f446de45a380e628b45199393146a28c436b89cb08c2117c2d1942f14721dd4343896912de2e5c5b2893912aa341c66c8d8b0cd24b9c2c1824b1035168e36b8a2f0eea25bc4998ce88a93290c5228c050a15002e3b2800a8a6b046c0548eea88df15fc4ad428f96ca2d1c2678a1d149a4c6489790630f323eac061812f86e62b12092d51b051d047e22f87f880171dac03985b91246002c0dc811f026604946029500824b01cc2c785b90ed6248c00581b9023e04cc092850f0eea25a44b38b6517de30d43de4125945a28ac5198a171462280c51c8361193e11743ba896912ce2e5c5b2889b17de3e3c68387972a72198c34a8761069230a47c2411f9246002c0dc876b0b7209ac2c784d3023e29545238a2514d629fc2bf946f11ea23dc5b289150f323eac1b990b4823f01cc491800b037216e4135858f023e28f450c952f14921dd44b4897116ca24643cc85cf06e6052485a411f89a6002c1e38073124606e42dc876b01aa16fc2de858f0a1e047c0978779060a34442378bd306a6003c8688e750d7a1104092446f878e0a2414093b9168614d2097c50f12d2259c4b88b4717de24642378f23296a15fc6989062823f1dd44b4896716ca2fbca39846f296a489494c400b8b721dac039826b0b1e047c09985a300162bb409785492a12546c2bf850f08ba17e43d188ea8017047c491876b01aa1c2c2de87cd11120adc0da800a8b4728b45158a332726285c5188a0313aa1174569411f8ed6248c2dc858f00e627b492a811f14aa291c5358a7f1f5a204a08fc073124649542dc811f0a93275c50c8603212d047e08f89230a9201cc92a858f0b721dac4f680d512d2259c5f785a308dd180e4eb8a192a5e429c52445a38b72163c28784c72969152649192550b721dac135858f0a921d24523454980e6248c92a876b0b1e16e43a6433380ae03be21c8c06801701cc2a485a30b7252bc199800b01de180c53089db143a2f244d24603a84e17cc60f8603191227ea301c72d13ad002e00c85b900e6159c2df85bd21d205ac084810f004a49f42bc800b1b99168e5088a0d14124fe42f98c908a9328dc50b8a03145e275471e89ba8a6b00642b390e902d6042408883548a1b1dac0ea450baa5e336452444efa1fa27f2269c07313d9129e5288a4d13b2339c4df447b987a297a238ca2b146a374c518446f949e28b4a378a3c88b31dd44b38bef08dd0f2654384df12f50e865318bbb14d90e360c593ee84f329b44ee900b1415081ea8789ce83f306ac31241cb878e2cd20dfca7b13c20d9c50741a7929a282a08fca870eed03aea09839b2461030e25684a70b9902b64f984cf13ed02ae1e187150f9101ce3b289fb00e6030c2ba8aa7221e15cc24980ab0dfa09e41a683a10d5254d2055c0c300e602ac88785750ed6069c08f81bf008a03ac0df80c300e615cc249910f154e15d410380ad0e2a54d47ed861d01ca197a0dfc0c300e615cc249903d27c61ad499f411f834e030c03980ab221e15d43b5811f008a06fc075c2f301d61ad41c641bf81862a9ca9680ab00e615cc08f8575034e40940618aa70926443c4fe877512d22d9428495350d063f6c55a81f8834f030c0558aa700e615cc2498509221e15d43b581cb0066045c17980eb0f8208fc007816f04521dd44b7893307920b5c0d387b903124cbc4fa867b037e076c34189f30be232348a58bb70336134c43088270dc227e21edca491772298a1e4c0730156030c5538573092614242ba81cb025a179c2b083ad98aa2ba20e5c073023e0e82055c07301861dac3b280ab0dfa035413c81cb0d52397c4218dad170a367a1c8d09329b109e688785730aea124c0708da9299d072e05581cb00e60e820e5c0c300e61bf41a6415783663ab208fcb4b018502ae3b680aa815b426406140ab81561d941c840ab8eda047c1ea81cb01561dac0398045015a030c3d48279075a1b5401c84ef0eea25bc1e4877512de234449981170daa011428d815707b510f651e8ce91499055e3ba896f11a2259c5f7893312d22e8c5b2843d02ae29144f094f7266e33a47c8917714be17145fd41578eea25a45b28f8912e224644b7893311a225545d184fb1f061ca47c686970d3a2414561885502ae255427d87290d064acc310845d08b6062c4eb85a316321744188815282af28fc4ed845d0aa2055c23b443d947a217c52987a313b2537467486830f261a7434f8a4d0c42)))) (q (q (q (ReplayFast.packedGroup 6 0x2b41a381d30472002c2d48045007227ac1e2871b02ba53e436a89f50bf2078c182840d0e7e1f020f1c00b0b521de44b4893926ae13cc26341d3847203541a380ad0ed6002c2d4879107aa072c02281e30daa074c4f48c03001616a45b29357222e13ce4f986830c3e22b42b941d387aa3f9c0e941e3801616a41ea81e281ab1db44fb80ad068e197c3b58659007227e400585a901aa140c38487510eb209842f585730aea042474644c7801616a498b43478eda0d1a19fc183067e362a261c9b90632267214dc29b104d11868888d3f0e510d1e1a389f6878f1a74815434784721dac00587d5068e29041e38a44868f002c3ea862b13f1056e0aa83e6815b27ec00585a9015a08e41a3876b008a1184261815b13f1130e3c881cb0e161f2414287530d0604ca23cc5ed13d511864fb876b047227d41e3cc030d0e002c2d48939239a337a1a3c9fb015a002c2d483c70f921c2c11c89f9001616a41e387c9051a0d4c4fb835d180a362a11cc9fd03ff152c00541d3801616a42ba40ad93f6002c3e787d90faa02b40e5cef513f902b63dc876b0396348c1e381d30eea02b44b441cb878e002c2d487cf15be1f540ff828906a6072c2e4826725dd072e00585a91a86072c93841ff878e002c2d487cf15be1f6401b8239039649c40078717035607fa0e5c263039508e61e3800b0b5200cc01b90b3001e49c40e582231795074e00587cf13f904ce4f5895f13d1002e3b2800a824b23942a240a98d7e1d52023ca39146a446c517400b8eda27ec00580471b8e27bc0398133024a02a44fe800b0ed601142dc89ec830f3e0c8f690c4815301cc0928133015247a403981250016011c09980a9030e134c4f8850d03a5086688d89f883a704944fe41878fae08e20b8c18703a504964f78047001604cc092870d008a05c4a1783471d3652bc543818b0ef225a45d1857d06ba2ce20b8c047024a1c343ba896f12661b544fa8ce913e50496023800b0dee04cc03981250ed601144f689430eea25bc46889f513e213cc4fc4133808e002c09288bf2131011e4fd89ef0ed6011c099817109a627f44fb87750a1e0f544b48967168e2d9449c89f117de418c2bf8c8f0f2a1e64349869502062b0c01088dd13ea17e47c984610b2a34a47f68a9b247e08643758670808f05c40998125001601cc1e0804709861522023c073001604cc0b8876b13da0f0456f812508f2131c28589f901aa1f5c3e48709231a011c39e861e808f0f043eb87c90daa01cc2d1837f15460d4c07380472229168e2bf850f1a461dd44b48b47191e2d9445c93590f320b744ef450b8782049400584c314a5131e039813302e227b42d18479878204940058a5714ea11e453d84c38fae1f2a0dcc0db069105c64fd89ef0ed601cc099817113f2035426981b913fa27ac4f89581188a273c26389690ef24ee45448a8a837327f44f889f713e63014912417180e604cc3ba896916ca05c42858a4282e301cc099876b0e4205c430189f682e328b42618a38826706e40998c1913f104ce4f780730ed606e4a1785bd02661dd44b483d50cc627dc3ba896f12661c8436b8abd13e227b432389f329b605c2331c663146116564b38bef0b2a51ba331c92514ce3e9452d423784ae08da0dcc1b913f516460d8832305f506e64fb89ef0b221dac269866313ea27e42fc81b9150e52bc64446638b2249544fc45918cbe27da230c4610b21197e31589ee8caf0a8c345872a8c571dac84e89f48c0f1cac3949017213d16fe34582a10e5516462c88f228aa317cc61d41258eca0492277c3611dbd13ae3ba8969124a13aa23cc77512d22d9427741258eda27bc4fd8073001611e43b5812513da154402289fd0b731dd44b484c713e1168e3ba896913ee2d9487e89f08aa3002c092807308f215440ad80a88aa3134c23c89fd13e214364f984cfa7c227e2092c76b08f2002c47184d30a1a03540928037051f15d42b980e71a3a2b32092c8e30a7601cc3ba8969168e0494879843914b904963ba896916ca002c0ad81251436289c9128a1c824b143c3ba896717de238c691896916ca04944b78933164625c448c83c70016056c135807313fa0a3c89784cf0afe16543cc879506e6462a267c4cf1499143623c876b11c6134c2a8850d11c627da286c77512d22d942868b470a1e0cec3018a7b2aea3e4c3cc8c8f0f2a404c16e8693247d154623c88e309a6002c1e383d50fee1f24146835306ba27dc3ba896916ca180c53d95750f3114365278a6914da43f45334125824a29b2262cb09035e00a2261ca33146228d43ba86870dae25a44b78b65127225544998cd92832337c39587290aa2160c2c2824b0986206a23cc00b08f213120b8c77512de25544b48b47124a2f643428c5d02e21cac0ee8249054e35fc4418f5f0337218c0cd44c58ed6002c26280450a1a16e42d189f88b7300cc01b87150d6236b4a7a907f1b3d168e039853b0ed6131409989f50a6b42744fb450d93f201cc29d876b09a6131409989f113ea1dd44b788d109e72e244f944c58a761dac4718bac88f31f341e7400b80162b5a121c57f12d2259c4b88b97168e2fbc48c8d07191e3c8c75f85cd0b9e131429a40a993d627a43ba896916ca27f4ac08b6e80171dac26980730b72002c47181330eea259c5f789ef0b1e2d8a005c0730a1a27ec3b585b90016) (ReplayFast.packedGroup 6 0x2c0431f4a879332273c18489ea93b727c432fc65f13dd272e8018530932f1704a438e5c8107020c2274983804a3534a09496b8226098c17c839e8107020c690896b2b1e25d63c0853292d7020c69087810a61020e4fb808312d5120e298853300fa120a4b5c7db13f1020e0418781009e1f6c29884292592039c24187670ed23d8c2b9858f26d226344988f97269d120e2228b6924b9020e227855b0f42158c92d8483010516c60ae85b10bd1257e4058a26837b06f44d8495d8d3e0dcc7fa4959932e26c43ff899a9257278449589da92171e8468c85328fb71f6c485844e92af117c4ff494d9e22276a4a1ca150596279a495cfa513a9236e10e887f11b61282491c1650fda103a490c4430c49245e3ba896b17b924160058a6491fb275c2c9800b13cd23e60068c3e91cb110401448e380ea0c02461c075001d16ce61087de824b16cc09248bd89d20a2a2dac6a91cad0b16204840f050a0b12092c5b5007102d609288bc80db02d405b803d00d922fe905814c916b41e4176908105e20b3c1b78fee8f7f30e44b48ba3168e0194188869b116a301c29587610f7d22d60328311210218340e982f1020e3fba218c7fd08622b0a456c371223d07768ca869b03b922461ac8353026e0f42447c55f251214cc79d94b690d7497c1aa483f8b320462417c23306b120b637983b70f5d205e7438a10852b00e40e892670e220a52409c6210c3e06cc5b9480f93621b644d447f784ca06da3e8c645245918ee3ca8a82827b04f487443a3839a062206ed461242901ce06e83a300e61f2c55443a3872a0c7416092ea80e70c741ca82fd063a03743b3839500f62da417d82651a9e01cc2b940dd979e1dbc3e887f7002e19143f287e3072a01e418e863d05fa18ec17d8817010a068c2bc8575096e0e8c6a78dd709c237cc014891f01b91fde3f287e30fa20e5403c831d0ede0bf435c82fb010a09940d185790aea12dc6a78dd709c237cc014849b01bb00e406e800e8fab0eac60047cf8fca05748f384088f9b1924160820a80f301e41bf83f9096e52043e6407987f212f425b831d05fa0bec03c81a3001e109c31d83f9097a0c747ec84b7084e005c11c846701550fe618e8e0b161a0fe23e6d22f0e811f2e012839b27e91f1e02293128f8b1bec35687550f8712cc33c47c18d5a14143a847bf820e43da3dec6530ac637123ddc56b0bd11ee62548d0c8f6f020401447a39f423c823cdc1910002420417481031c711e363d6827f0f611e161948b7a86430c843f5878e8e9b146c0ea474b897a14c23a4c5310a6612f4542473f801629ba39dcd7b145d1cb62c3871b8d261e521bec2ed05d2040c129837c8e2f004c27e47158d623d92163c261058d1c4e47e84b11892162c128911e8e1b0c2c04a470b9c923a72384c64921190c3618687eb1b260c843c746fd804608ac91146f98d6a47e237bc45d241e2ef2375c4b90bd51b5e2b08f3a8d7f2e740408fde8a4f28ec2bf8a8280c7018c29346b9863a48b2345ccd70ee919a618e8c0a8cc702ec994465f8b26013a32cc6dd0bda164c3ae8ce48c5716dc72e4603827a034a2f6d10117c917062af85328b7b002c51445b9947a143c51645a980162e322d1c5f313ed16564f590df13f9152e1ac8353026e41022a4c3ab06a614367d189e88a1738144fe44f3810214ca269c0370585037606e93fa82d7409c97f882e825b3efc8d2835482230444096816a898f496c1aa445f93e2273c4cc89eb1e1227a21fcd4e900510f2e34c91428493115c22d8a9c83bb2c4c395916104920774a92414b87c60f9414c814a878b3bec4484347827a0a2a179ca3b171a14a2145c00b0b81095640b80288093002c0244239839e0ad410841ff961a4abc01441e391f2292a0e9c311059e463a0e5c9250e322d942f98d0f18b63d9c3db41418642382a090c2fd21a6020490840d993d245dc4e740ab829a00e2050c21d0cdd01ce4fd858f281e013e00589fe808b28ec21c8a6480171d944fd80a1001616a46e380a10242013c00585a9008a02ac4fc86fd03a501160508121009e002c2d4876b15de011403989f90dfa1f2465280d505e63aac5d783cb0aea0a2c9d980e50d064c144fa81890eea062c4b48925162627ca06ac6af12ea1d4a027c0a1024201cc0ff800b0b521dac3b68aef008a08e406c8d6d0156072c0f187c509a600e402789f50eea27bc4b38bef12d22d945a394af0cc2002c2e187a926da535406a404f801616a4179815d01561dac0398b0d0816102415d825d04aa09841fc831f265e2aec027808502810cfe0d9862083c7002c2d480730ed62bbc02281ff0eda036405581d3a9f200e20e5caef13d104860508aa7024103565b28f830a1e03540c3412180161f54050876b13f2002c3ec87cf15de16a402280730eda036633085c30f5227f44f789eb13d227d44f6939906c21dd44b4896f12ce2d944998bef222e3e0c0c383c7225e1a0c34b844d13e603543af82d305a22c8c3fc848708be187c214882c81ab241443b884b113622e42fd85fd0ff2087c0908f3f01b22572056c6451f6d02864fd876d13ee27bc06a800b0b520d1c056876b008a072c0e9870901421f220e9c76b047203544fa84d30a1e27a44fc94570dae1dd44b48b6512720cfc7c941cb81aa002c2d48347015a08e43c8931f039502b64fb80d50ed6)) (q (ReplayFast.packedGroup 6 0x190e4f989f70be61d9c4fa86430fa61f9c582464393ee27cc2f9876713ea2c1c4f585631c0a2d1432189b522ce273a583c76511ea2c163b489ff13e227bc37385ec95f70ed46cb4aef86ea1614621427d8c6609f43174aed876a2d5a574c5051e412b9e0528e5c95bf117463e8783126a24cc1da871791a6263c839871695b71a546b7906f1d8a31f256bcb01175e18fa38fc75309ba1c7a569c7ed160241ac580803905721d4a55dc1a30f992aae2ce9130954f0afc01447c9824a1f22544cbcd0de2410a057c01f096212a42188ea1015d26be21c875d221630f40cb819903223a3c40a8c49096212ac296847f00ca00524bcc77516ce44b24acc6f1165d24b632482c121ba1d543f691e0923f05943f6878491f3166c5bf48f58abe41f400c832c91c7158cab18083155614c42999597155225ac0528e9b1ec500d6284803509b64812290c1910a422e92457cf6722a522869c7947489ab135445048ad89f631d43989111114309cc413485f8d36065476e483f8ef225a45b2858716aa12bc3ca472da25e1cb462493730f67396c3d745cf8de6173a3c4d02d29850db634d836d03323db23b9c3b51a911a2e37285cf87661eba2e2d05d02a516de2cc905d0b9d1686167805f05d914863ae87610a4110c678286110c1e064421844599fb6204a1e4d17711424cb21e2c15d0bd50c4e03c8fb684f315842998f3b2839052e189814a83bb007c0ee40ab8f2202aa117c791254507ce38081f2837f002c66241a7861222b2044c00b0111038e9098082801f038c00740e981d2003a037c06f001d0146028800e807700ec0074075863a2a9a02ac1ab0311010620787b3081100be7ed802f00aa01d40d380411a02020430e85330f120bfa0d3c76700e9046665d8a6c815755ac88b85a1142d01d655d89fb001627fc56b89e90d5200bc4fc89f10eea25a44b38b65167640447d4901b02310156358805513fa2b5c341807513f501563b38054811b3ea4775405580161ac4354802f15ae3f6c359868300aa02340558a7b037e3de434540ab81e61a0c05581a7045e279c4f289d902d62742117c77512ce2cec4b7895512d22d947fd8a8314ae284c51c91131f52406c39489af059640641b18e0e834f269c4ee831104f102ae34180ab146229b4a8d81a70d1502ae34180ab045e285452c852713ce0d9c345422f81561dcc3f7868307924c3c1d5822f060a0ca469393e5286108be341815f074e102414b835d1fe902ae3b987ef0d062a0c88994050eea25bc4b3895516761cac9c487af052e0ca41d583a6811b02344fe800b045e285450589d1140e1b74055899b28e230e47de8ba112d2171467b40ab8016558c2ac80aa845f002c61789e713b227740b5c775197625a44b380e58b2e2d9459d8fa9107d023653d808d141d015600586b10d5200bc56b868300aa29ec53e8a79141e27848bb89790ed22cec9a293b680ab00bc7ed805501ca002cab185630ab22a045358a550cb2291a02ac05501cb07544fd40558d621aa40178ad70d0627ec3b489f5001627fc00580550dba295c9a58a4917b6332a055ca15140e196450240558dba01544c5898f16ca255463a885e80ab1eb42c78e3513b500be02a802e811b30bc4f040559fb64f5c2d2805500ef15d424d8832805f0024005802f0ee10156004802f00921ad456b800b1fb61acc35485a52a8a15d454281091fbe01dc02a4087834a541203bc55d250d01560068b0711f24ad40c58959125a50c4a578e151c2e25a45d18ca7252500be35886a900122b5c0178055093219d4043803903a2002c34181890356069403b408780aa1ad49054055805e0154aa280aa80ef501449680758eea021c4b44055845e1502017cad71fb600bcaae8075001e039403b85751fbe37cc02a40758936110ca53402f80121ad456b802f001e443c24d8e2d0b1e16941e2871100ea247c2db863e80eb114422c89fa805f1ad4aa28fdb01ca15d4004800b0af219cc2c786b10d522b5c3598683005e42a430c816b00ea29fc4968a811422433c8e08a2480eb002c072877712d22d94457807511c601541ae808c915f0364a02416b8d52002c56b83051e323854496402f81ca15d42d58039001616942c7802f00ea0154051816107be2a2408a850d06ba05ac546808c82d729fc0668a80811b16ac2d2858f12f62b4a017c16b0c7e073c73b892d2862514c70a84290a1e1de40178969011a2d1c457805482d711444fe89ef13da3c8c47a808796ca0362004c6b5010e0024447844e810f3f6c0b580870ece075404085c082d71ad43598a850b82113a043cfdb0aea163c3b381d52aba17047ed810f00ae551456b800b0d661ac43548683010e157c28485ef0fd627fc0b589e52386274a0b5cd29150e05ac4fe4ad7801627fc5df8fdb01ce15e4358858f157e27f2569ca49011a028c017928314712b1e29389f0957f1a0c33a835b06b20eac5d44abb8d6227f255ac50f170114763ae87950a3a183a54ac00b26891ece14292848487259c1218b3b0f19180e03c80ac865b1da419681650f66180c54a46f59ec625b484d8678805b00ac01686f49557158c041853300fa03d2553c393080922264448a4e865f2a9c329844f0abe1f9c3c7844f065e0c944cb48899e0229623dec653065641f43f482c10f7a00dc4444aa78106002c3b3890e954b) (ReplayFast.packedGroup 6 0xbbc5b28799020a45dc2588d15014222e4277831100b229847fc928c89df0b2c5b291771c0a19845d1836705de27cc5b283670f3204148bb84b111360b2c63b8ba51006208c428883d10fe11c42ea821e876f27e40dcc1b90a362d941b3800b0f3245dc2588f8117460b5c31683b703b60c3c693885303bd0ede31683b716ca45dc34b83670f323e046c5889b09dd18b605089fa83732d94050865100161c8451b818710ee212c8968a8106ce1e648bb889b17460b2c001862d05de147c02f85d5117206e41a2465196ca002c39091770d2e3e041b38d8b0f32226c1db86511476000c277c62d01f6403c2778173208a21ea316cb6522ee1a5c1b3879909623e046c5889b0596200c411814d10a2219c43f88b9033a13bc025862c8ca30edc5b291770d2e0d9c3cc84b11f02362c44d8ba3059644b40c38823109621dc43384ef0baa0bac187819d000218b60b9941a8bab2d9489683670f3245dc44d82cb0a3e017c45c80db024617521dbcb6506ce002c3cc917709623e046c5889b17460b2c68a82ef06220414401882310a220f443f84710a3e017c45c85d513fe06e61db83b90c5a06e22ead32d273e194c3164563842e4cb2277c36705960d148078277042d0cb651a8697145d0c1e28f8ef8847717544e541f38c9e43720a6c251251e0172068c44511250286050804e814b0d0c1a481231d610286052844f0abe2e8c1b382cb1afa0294050844f029a1ea43c88767121e157c3f583050f1e194400c832d01a102860a6844f014a157c11d8ba316ca0b5c51191770d2e1a0c50e8f3b01421ffc3288621150e069458f40a185ae2c640c586210ca202820a6c23b13d60294227855f17460d9c165907d11ea35f4068c2d701a226d2052c9f1060e226c5b283670596366c8bb87990d0612c40528605029a062c1288d2d0b6a208c433800703b606740b98f2b2591053618380a516ca0d9c8bb8683089e2e8c1658d1505de015c16b85370a6611142b18a870c9a1fa444982c1000d02964f98b6522ee38141b38683060e113c5d182cb067602ec27782ef00ae14dc69280a508923d8c0f98c55004a009c5b78579029a13a489982350bb913be227823b0316065c195c9eb065626d2183cb65060e53bc4fc43078ece2d941b387a922ee1a0c2278ba305960cec4f980070ca21da45c28537088a110c1838b430c4237646eb8928860f2d94a2b91768477226c5b28a9f07621a0c9968215060e08ec3028e050fa607541d8889b16ca2a7c11d86051c0a0b2c277939f01ae15e4341932d042a0c1c3e9858f0c0a0ec41ea82d70ed219ec44e8ee90daa491449889930b5620444a5833b0ac627bc6748efe84770c1c3908b651856226c1d8939f01f62a7c258868305963d745d1823b1632208c0c589450d4a19847028ea90e9a2d9454f82cb11360ec47ae8c2b09624e7c07d8ba30476208c58c932d10ce05cc0ce81db0042240c2c5cb651856226c1d8939f01f62a7c25880070b86162a11dcb6518562a7c341830704760c241658ba306ce26644f689f30ac62e14299423b86121e4428d91b5133208ecac2430796ca30ac44d83b1273e03ec54f84b1265a0b2c7ae8ba306ce0c1c01f8823103e3124433887f1076212c4fc8aa115ea3454184806b0a3e036c015862d11712bd60b9819d185603ec16b833b03b655f469b82170ca700ac06d430785d60bbc183817313f2208c5508b4a865741f4329832b0582158c57a4b898c9243725c2c05705de062c2e4405d8c1201725c1c4151dc12dfe1b08c4291f723ec01c4b7b85ba51aa56ec0ed15b92de6324804896ef0264a144b75877a544c24991c696e72d948964b43968617225b7c14d051615ca5b1c77516621cc25abc5f705a30b444434b4b90ce067207fcb47299a363a05bc0ff020602da56dc69315b52d161318eb2968706940d78b3992c200a259ad39d0de60ecc87a4b29835200a2591c5330a6201f45548908964310a47b44b1fa83a14ca2adc55b03a90246048808f15392c1e01b9002960b002c4e64145876a051494e4ae59d1629ba56fd11314d926164fc89f7196a27d249ec4391bb51f4e37d867a8f07230ca1446438c861fec7f4464381da2b922dec6d921b1155e2c985bc88e301ac0008e268897112c1cecb6901020e7485d444b88e2112c5bb44718a6e112e222941288631a5c88b44138872117467484770e46183a138c4711465034606889ce81431ffc4e9409f9c0a27cc4fb809f0eca27fc0508ed70ece27d437391bb08523972050c76713ea27c42f98271136a1ef43b487650daa27bc2f689fe813f27cc4fb86431c0a027c4da80a10ece09c613889f4865f24947d7427193e209c4027898b0ed23c744f7427193e217cc4928b6504e2183c636879513de276c21685852106002c28b844b13fd02864da876713321da40504271924a155c30740a193ea170c4f5872113de013c22e878307662b7a04fc09f060a27ac321899913ee27cc3908e0503b60c944e780a1065e27c2050c3710be6054482b8a9f12fe26044c28927111a3dbc49e88110c1e48cc0c88dcb22ca0fa4440888304e221dc3fc843108263134050409f93d627cc4fb8e050fa6194c3b389f5101a27c43b2876913fe27bc78e898b16ca452404f480d8fce157c3c747d3936a1d9c4f59167139e3b5c4fa89f708ba1d944ff91491019))) (q (q (ReplayFast.packedGroup 6 0x1b9c5f3892f126a028446989e9044e1d442768476844f187c22181f10c421f9c2af822725124b9429942278eca1d9c131825d0a960d4c1de871e83e319ec92281f1056222fa05dc203001227e43f3844f013e02ec11387c101aa00a2113cf3913e6113c00489f9013e1da44f7845d0352273c36a9245177624bc0158ad113d102ee2af80250a6202ec224420395ce113a0d4c00913f2113c2af84f30216027c6d48ae7001227e4227855f09e6042c04f89f30fce53144cc85c30eca27fc3b489ef1e722034190832513d62ba44da8029166a117406a86d5248a2eec08b893512661c5a085c64d00a31b2c4094009889e1e443b489ef1e721d944ff87211ace19644f8855f0012273c27992890366170472e862b0b923cec22c832104ce096c9f6958f0eca22449e183528013113c3b289ff0ed227bc79c87910e42359c32c89f10abe1b7416b85c11cba18ac79d844500121ebc3d6858f0aea0c340288a850216143411382b105aa1522004c7911e721d944ff87211ace113c3b489ef0cb227c472e84450b821d9c22e898d131624c4050898513d200242e48b45218d04b63b489ef1e721e4436a876513fe1d9c09689f113b631ec2f6898d0eba23dc101412d8abe39742998f3b088a04b40288a85044e06a46fe90ee815702ac3ca46098f6e486a2ecc78d1a0e1c2a2eac00d243116be1a982810809162e5558bea8ac7441c4fb455b8fb216bc2f440bf83620c74160864f1a22084c105855b25aa47ac00b80bf1061156e32781b107262c220eac1d50abe1f742ad452b906650a228fc8fd13b1037e119822b01d2037c248802889df0ffc26ec2110426073491a44718d2e2932230c5871c41107629b844507360c021dbc00f00510e862b0928300fa4a221b3c02b16a50d163278bc2863738343ba43079c0a32f2177c6a90fa5081674d85d904090a9e7d382a685372a0c9c283a0848f1cac230829a83e353c48bd41df805639ca0dcc31f12450536073896480872dd402184930932497c06dcadd007102960738642809718840d281af111d010e86a8662807f5574365402b801627fc01f802b16ca0d9c021879917460b5c8928e1b000e0294123403f96ca0d9c05080430f322e8c0ed803f151e214a01fcb6522ee0d9c3cc84b1007e094444d82cb10060534428804a80572d94050804322ee0d9c3cc84b1007e09440dc889b059628941d8932d273e05cc07d8823100631244a2890101b622e4747802b03b6162a06dc2510c12199435240438372036c021803f11362d941b391770f32094425881f105de4cb40b9830703b6065c8528665007e2d948bb83670f3212c41288c4900160b2c16b88b91a4e3a3c0ef430796ca45dc1b38799096200fc165814d005622e2177c03f16ca45dc1b387990962094402180db03e2200c44b883d0142029c1ea8ba3059610740a6831b05d622e428f932283e302840dc8a7911362e8c1b3879105960b5c19d80f30b0a03ec4298a55068a0c143f68165075624ea06dc3d511362e8c5b2836705961e641db80db0b0a03ec42983450756194a06dcb6522ee0d9c3cc84b1007e094444d82cb100621440f8800703b60534025c8b9005600040b984ef068500ae01f8b6522ee09441b387990962208c43f881f10ca200c428889b0596067462d821f0096036c01581230ac507c601f8b6522ee0d9c3cc84b104a231241db804311360b2c16b85c30fda0594052814d03e222e470a878507564cb40b98e8f1df1010e01f81b90142226c5d18b6506ce0b2c0218a791356000c8bb8799062240646ca8e2504a212c4401881f1df20c1c42888651872316c0ce896702e62cec1a4901b01b5010e17780a1000e2d948bb8683007e062c5bc86210c5a2d941b382ef0f3245dc01f8b471c0a198402193190c1a11c42bf852b134511c65d18367133e0c44712830680872d9417791771c0a1984316800703b60d9c3cc84b1007e094444d8ba30596146ca8782eb10a6200c411814d107a21fc45c847100860c1e5b2917706ce1e64258803f04a206e444d8ba305960c446ca880310463be4852885110fe30e40c8821f12ce036c59d901a85df02844fd85c317462d941b38799014a543c123c85303e30b2c01f8b6506ce1e648bb84b1029a22e412885c317460c1c17540a5807e2d948bb825106ce1e6425881b917460b2c0f8830f05d6214c8528307048d016628184dd0eb236fc39a403f97460b2c1b382ef0372226c5b291770f3212c408280590c0a175401f8803214a214445c86650149091e5b291770142226c16588b9083a1994996403f97460b2c1b382ef16ca1e6408291771a2a002c050889b048e3d741a48123007e1d3447680db109e22543c78a81076219423c7cba305960d9c5b2879911363d743a6857f07560edc68a8c4b0ca70b5c3298e148e9b2e8c165836705de226c5b29177048e0d2401f8f5d02461e640828d150c5a0c44727465393e227ac48f950e8ca3107418d45d597460b2c1b382ef16ca1e6408291771a2a028444d851f008617541238f5d0692048c06d884f107619422eac0430a3e04142588803107a194202ccba305960d9c1778b650f32041468a80a100b2147c02185d50ca301ac18889fa8bab2d941b3879922ee12c4005889b059620dc41e884b100631dc1238f5d14ca13be1a483b901b501665d182cb06ce) (ReplayFast.packedGroup 6 0x52ea38bc1650ac22d346618b0d03420062385cfa9104e061a37fc5f115121e2237bc2c112451afe7b381ae86870d7c16588b31162223444d82eb06863a7c993468d91020aa2332c96717de25bc4aa8f1b222234fc7de46638ef2259c5c0883f1589196651c8a37188a285a328c3bb17d622ac229885b0b8902265cb85b70111193634186cb01b201f40af90c286270c4c11992768c87314c561462d8be22edc13e90e48c571db44ff44c3922a25fc4c68d070b9a1e543cc8f55095648fa12ace55098504c628185050fda4c545868b5b0262058c5d782548bdb0dd4a4145e38d3a1ee2264c723099204bc3cb455b8aba05942ad45e186323ad22ecc07b161117261948dc08b6f25c448c8967167616da2e0d10d209651022dac9c31ade27122d6c5830e350a8e151895c8b3f08c4a4c44f38cf6475c3ab443d8072140c2d68e6a884724ac4ef40358f4612e401a40e981d20d52144cee31ff105c61448170834b2a343bb40a58846187a001c003014a1ac455486b70102069429b8449001a0fe43fb41a581022c3a052c003072a1e92024c31f152d000e0018043870a029407a4003834a010c00b9213210e30641ea80490afa03d43d280f30d06000c52a8a7913c629ac5308a110dba17c463a8953129e249c4988b3b232a46bc4ac87af086e3902001c77512de25542798003087a2782279ca0f140e2c6c50540038eea25a44928967167625bc4aa8ba30596000c52989ab14d2297c80d917d062220b4558923d104e10dc624400380060c444d18b1b134d000e7d4800309e63a5c5268a4f1f7a1cac8ca84f71afd13ce7d4901b2022209c4408c7329460a9a024ce2f1faa484c8438c19009213cca168557872e0ffc1fd913e887b27647878c74834b3f544ff40439faa421c9098c1905aa27e40d28a8114b229bc525877512de234467784290a6e01f45548043292a22820d2cc1905aa421c90981a513c627644ee8f0f13ae23f4a8341a598320b54053843d034a167c9098c191976155c530459fa10e484c60c931b0aaf012427941a59faa421c9098c1914d6296c3589321034910f6909908707aa10f45278a6b268e29043ba8ca9122e259c0808b3b1b5e32e4372905d1dd510f636e8605210e484c2ab843d155a29522abc6dd2426421c37b9583148d06969098c190d6213cc2be865d06ba2d442228f6903162b540d284910a6e015ca0e820719010b562ac82d51faa421c90993210ab2155a2afc4651abd155eab1959701ea14ae2498b5080e70e5403987a489e73f5484392130d62187c22288a089a7299453b90a314f911a618784688997076472587010cf511de420882a88d3065c478445f86e20bc479a80570c2610a429c444f86e645444bd43518dc62a6a1a6c91b0b3d0d1e01b8033051501062f085e300810cae6e1844507f10c9626a8c4886431afc632430d8d0a287216ad563155109be1ca900c84bb11a4723423380fe0c8c0d882fe844f1f7c44984d30a0d075e22281d68153008c054825d1611080e0408edb005107c64b5862483cb01f408a41e1972a2702071c0e30bf21b740f287ad131a262c49889390c5e132c66f40e397fe32545fe80e3261e04ac415886d15361b7466f818303e225fc4c08931172e255463787770e5605e40f081c683e31e5c3ca8107048a128c56140e38bf21b740f8898f206e3e9c13b80e325cd07c636e895512661cac1378c6e83af1af431341d5834645b20dfd0d10ff506be0838ef883532cf46064169845625920a0ce050f29027604e9428825b1a543498c488217002c99540e39cb2254205dce1513f502860d58ea2813f08a40144089922a1762041c36f0e9d012e6c08a30805f286c2ab8a1880131d944ff87690ece3ce400489fd0fb627e436e802f13d20224071808303aa1a346a8877f0f02264cacb881100961d8c4a5404b81c6238c4ab402f801227f4017838f014900be00489fd005e1f6c3b38083155206fa017c00913fa020c24981690051002601780090ed227bc4f986d51e72012c4f8876503ae27fa004c12d005e113c00489f9013e1d9402587670cf619e4249849b017600a4760822b225227a44ff93ed283a273c69380a10f7a22c422f40bb889e00244fc802f013e04b433c849b0cf602ec79c89f30be21d944ff804b0ed227bc079814113d2042c35086a3189206a40b7818518d644a404089cf295e349c45d81db113a0caa0d4c023046a20cc6eb857482830d341198347296e14aa096c0bb005e113c00489f9013e1d944ff804b0ed2276c3418da916de19cc08589e901ce2afa085c76513fe012c3b489db001227e42278767238227ac3de81411a4d02ee227800913f200bc04f86ff07ba0d4448e84990d5a15e42b98a8501ce14dc6fb800d213500be00489f9017627dc01783dd017627dc017800913f2113c326804b1cea04b4571810b067e02040a089750fbd04b6227800913f202ec4fb8c310886111401785b50eca012c3b48b6f0352349c48d89e90cf6431c922925f240204b20d4cb43035e06941a38571005252dca1440bb809627c43b489ef1e721d9448889fe809700244fc844f0352012c05d802f007e265a05dc04b035200244fc844f0abe027c6d4853300fa3c92025c2030352273c00489f90fce113c3b489ef1e721d944ff845d0176187c310804b0852110c48d81f113ee)) (q (ReplayFast.packedGroup 6 0x27c40bfc84d11a62f6484389f6827b21344fc877509f62f644b7813d13ed017e46989f306ba21344fc893f070a0e6411a805f13e21dd427d8b6312de191c09ec9550e5e1b54911405f91a627cc1ae884d13f224fc1c289e9295e2d441038305129627bc09e856113da4e6402f85eb096615ca02fc84d139e163c09289ff01de407c600817f00be3c147ad413d81a604f42f4494b9f3a25162ae85e8927f213449dc9fd126b1a5c80449319dca15ca1f4c3e913ed1b0601589e88bdf1f942f745c98fc60b0485886c1173a2d442e4492ba5b615e2494c7f50f4124765728a7c922f34bc5704285850a0a4c25149158b561eea488c3b3100923d64bf898d11e90b4616892b8868b1fb41a248e58c822b4a427d40b1599180628185a70bd517fe2ff86008fb7239456447cd990a00e238fcb0d0a0a39aa300c60115711c1e0b185e881a3193c16080d10c3d1b8617e830103620ce21fbc2c1109e1f3215bc6450e0e073c15b863f0eaa1b8430f428d8c9e1c7c3a98293051a0d4a04bc5f90f521e743fa864f1a5e0fdc2c78ee51ade0adc4c58939012e1e942bc925b090212cc3388755042a0a4c1ad409795921e9404b925a87ef193c052cd2f0aea2b240528572869b306c32088fd24be3aa41a683bf077a2c048b88aa509b235141fb8750869b19047548d9111fa0d341aa800f102507162fc8c6f288a07143ed490b9e521eb2481c2152039240613b8fb891fb110c30f48f5a6e641ba478cac9285123b617e82fb1097021411b458196762e04425423786b21fec11b4419953623642f98af918a2106463e40638b02018a186ca23061a2882471ca4514861a1c52448c38e7628d244cc3610f26223c511911b1439225e2fc905325a11ba62fc86e9165d214e1b98ac29083081c48f80ba878702ec3ec83c3056a0ab61829001040d04a6545884c800304a4000427d8ac2214a000c63304fa43940008d16854f0a9c15641dd803607723cdc2cd0f3513be2c288408487164c12143138c8a0c4a075c02701d5037e8b580de81c71a1c07143fb87f613ba3dac7910f690db67bf937086130da4a04423b89b608ea0a2c30902890c2e185836c90a71f844854047808e214a430c89910c120f667a884c898b193c262431986323042329c30b0ca51c5e8a2885a8d6b0c7c38b41ff863a07fa02ec25100b90cfe35a833e8dc3108497446439c2a225a23bc7751952245c4b4896712e216142c18b65167624647c0878d20ba3502061c4fb02a6215442b8819002a487423f8eeb01861b8432140938eea11744b38bef1f1e024c37886f308ed2036a3c8ba0823329ec08c88608e83020441e40998132203232cc02911862c3c3a081b68013002432c48d38012527a05dc0090175042e004810a8f7700243dd48178012205a45fc0091ed522d600491f69167002491b48b18012468a455c0092639228e004925291430024a0f489d80124c822b3c0090acd0ce600483388fe300243f848978012272244ac00914a9223e0048a248feb00243fa488d801229ca19ac00906690cde004833690f7002453c47ef80121fba3f9c0090fe521860048a7e8adb00242b6485b8012291a2b5c0090ad515be004856e90a7002451b477180121dc232ec0090cb91956004865490a30024530465b8012196a427c20d0652005a0d1c1a32a09213600489fa90972bec3c6882690830dd40a78cb6907b426c29b481d801249dc4fd481b9a461ddc4b489390cd6271452e8fff13bd037e33d80df0cf1203603794288fd70c5c4d847e9801228a476c8b3f144900d600487f100691f9e299951f0a6108de0c28236894b12945cc427590fe09d2090d0d1024105260a483b507c91b6e8648890853b1b6c14e441d8a6e1074222861d28251e8e1b8830b188a1de44bd85850b06259c5cb8695167602545618afb07661e8a3efc6a90cf619e48f092c0892f3f3c1678496882317c4185923d0b82066416787ab22161ff42088bba8fbb31bc3edc1c702f2001462847c39a0e398462443e1a29e4efa120c3b121560f844268ac304823d4a3e0c5f508c51efe1d88b27215a3ba23dec75d0c16301a3dcc07f234d1ede3d2835d113d1e8e3c78597153500b62cc802d0f591e3e4b4896716ca2cec40e87ac8f03383c71440ff887217c43ba84fb19222ac44b4896f032e06640c888d101fe11fc3df8e9525591a2662486891d911a9613d8bea89f3160c77b437b8cf247843aa410389f23cc200ec253114624fc1bd801d020633fc352477f86fe0c0417e831d036d00f601e87fc8edb160c3498cbc8ed31a541b4897a87d32ffc81b43b784fe0eda1b7c77912d22e8c5b28c77032e31240e98ff9259d019e185877712e620444b48ba300360dbc75c806719021d8416682cf180e23cc21c842b02021fe41f48861054a0672057c30b0eee25bc468896917462d1c492836d087226bca998c0717f2017c05790348e9f259c59d896f12661d3a3b3d52300ce183445a47659c0a445a3b1d0d1088a189417c85368e9f1b7447c845d21c51d36009806c8cdb00942b0807d0a722c8c22445db856e1a0c251c7530bb61d5224bc51711710d161608344891b40a42fc8a8920de416c6b743b784ee128a06fc2310456037c01c848d092e0eda251c66b0cda17fc25184cd10351cd625d87c28e470b0418e8406849b09348cf471b96d6) (ReplayFast.packedGroup 6 0x213410388d302ca0eac39083d5060a1cac397868328ae13c45f5826b04f601642028d6d24bd016627689fd139e25a401589e912de24cc426820711a6059405a805913ea18d422e89ef0aba179a05ac3ff0bd5016656880390e1e037c1aa4001909a273c10388d3060a27cc000805913f2002c4ff80b502ca03fc1d58409080a1f9414b89fd0d2e04f43ba812312de1eac7fb412393fa1a5c426877516c625a44b3897109ee24945b28b3b03761e3417182e105b20de47f186111892048c093875d104a3fe207fc84d040e234c05a816500b227e400080bb060a03fc3f294cb052e0ad43d3868316c613b43e791c50bd503fe426800b13fe30044268bff00b2002c48789ff01fe16740bfc76f13dd03fe426805913f2002c4ff89cf13e627f409e80bb03b6234c1ea8d8d01fd04f64268c0518ed03fe3d786e5171e209c4408a9b0d2e0a9c39884f715860de480440b5909a01644fc800b13fe00044f989cf062202ec0ed88d3060a27c43ba896912de259c5b289551676023405a89fd0f621a5c7bf8c771b3616644568c48811b0eac04640b5909a01644fc89cf13e21dd44b38b3b12de234427d800b13fe27cc18882070176076c4699037178a27dc05a89db0b320b544f6843908fe1ebc00a86e517a102d6600884c811b1dd44b8891912ce2cec4b7895509f60f5402f8ca917ba050c080811d080a0a5c5b1872f0d361a64372878080bf16642cb87ab0e5e314c7d38d53054d0166027884d040e0c1400088d301760b0449189cf0eea25a497589fd005627a4046840500b20efcac080b500be039c0f2408d91a621341038305000202ec160877525d627f44b48b6502b2057c02f9245016a050202fc9f3109a081c182800111a602ec160892313e21dd44b489cf25d627f44928b6501fe25c448c896716760c446cd83d51efe31dc56188550b8a114c4b78933011a017c3ea40ff939e1a0c6d4879713ee0b8488340b5909a081c182800111a602ec160892313e24bac4fe89f30eea25a45b28f7f139e31dc6cd8c49114e00ac4b38b3b12720f5436a92450f5e1eb44fb850b02560edc1dd408d93e6213410383050002234c05d82c1124627c43ba8969139e4bac4fe802b13d225c448c896716760c445b28d9b07aa3dfc63b8ac310aa17142298c49114e25bc499805f0ba230043c684ed07761d54093864913ea35bc64f89f713de0d4c115823100523b946b6405f8b1e16642b98789125a27d202cc9f3109a081c182800111a602ec160892313e21dd44b38b3b12de24cc4b48b65139e101420783ab0fc627f45d98b8f0b6e31dc6cd89ef0f121dbc4fa400193e600044fc805f1832234a000c00106ba21344f989cf062202ec0ed88d30e421954314805913e21dd427d896912de259c5b288d1167606ec1c294af13d2023429d876b13fe404480d8fa9104e20ac40a88c9002a11fc23e8b8308c502364f4884d139e27c43ba89711232259c59d831111a60f544ed8bdd1de6013c808901b0119016600087210caa21344f9820711a601645a887e50ed627fc05a877512ce2cec07f9087298e11b207fc84d139e27b49cc80ef05ca05fa05ac8d30fca21341038165017615742f785b10bd213fc01c858f056a1f541564059909a0d7449d89f280030d7442689f300b204f44fc893b11a60e14a5789f50be2213410389cf11a600044f7877512d2249405a89f101fe27b40018e7d1daa27da05ac8d30fca07d2000c9f5109a273c18880bb03b6117410588b916ba23ac05a892f0dbe0002105c53b13ea21344699399000614d20fac84d040e234c0b2855d0ab617a44ff858f197504f64f9805913ea17c4426820711a60f5405d83050e420b0402f81930b922d441cb84ed0972361c89f86d500222c2c22e89ef1cfa27b421c847f119a232c4928b17162a35c4318405f93fa0d7442689cf11a61dd418d896913ee2d94015879713d21a0c92f84930af203b41a792450cf901664f9884d040e02ec469830500be01640b2815902be10041f683fd13e207d45808b891b0e2e741d3405980be27cc42682070176234c02c89f1027a07d43c283ab0176234c160835d109a1dd44b4896716ca2cec105889316a21a0c90b420b8176234c1608d870daa1c0c3d789fe83eb2134008820713f21dd427d896f11a207d209ec84d0022081c3ba896912de234409e89f909f607d623f8429087227b429b80c50a6104f646983ff06ba21344e787e313fa00ac18d89e913ee1f1492f405993e6213405d88d3060a016415a81cf041648d400681f5027a0ab20fac037052618fc3b7846a827b234c05d82b5006600dc1ae884d0fca0fbc4fe8295063627da02cc35d109a27cc46980590fca1fb44fe893513f1016602f8011109a27cc4e782070176234c09e884105820164664803913d204fc2f5846d09da14144f68b51087227f423f802b119904f642689f906ba27cc3ba896916ca04f40ddccc713f904f642689f311a627e43ba89671676017c05d8b51072e0e143b5813d037608e415681f5109a1dd44b78955041d08e64ff83ab07a640dc09f8d6d13ed083e469876b13fe27e405d830504160a5c84389f70c8e062636c872a827b234c1c289f9017607340bf818b0312421c939405f86ba27cc05d88d3060a08e41fd84dd052e0b0415d83fd13f224fc1cc805f039a083c0c58d77027a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe2c286835d109a04743be897310220e8c019883c874714dc10f8fcc80670e6c1c5896b0aca52041e185d7091e15d49f693d3074600cc93943f1966618521f7c3ab21b614321cec929173a1e921c0c3f117a902d600580b50afa1e9485e86ab0fea03d404083fd0a6502d600580b4864322ac59382619dd23b3a106c4952a8502d605a884d023a1e9494a839d130627fc3be8967167637ac2c7857315ee15240dbc9f9206e27da05ac0b507f61e943d087f5173a02041f686c3036d02d6426811d07de1554190853108521014269884d256210142aa85311fbe02041908017023a1e943a5909b0702003413282610ede228c32a820d03b2203401b80330b1e02d493044059fbe020493243ef909a0fec08e87a10f4a1fd434183ef173a10a47b1876f080a3f1c3bc8967167631a40fe440594ca2ac453743fb8f420fec3fa43ef8a6e14c4040855507dd07c61cd838b0d8a11140f8853687fb14dc2eb8c54836f01fc8738537213600343e581b72b4d0fee35d9413083a1e94012802705f237fa1fad24524750fc63d083ef973a1fd21f6c56d0a650fa6514831513990f0e3d08af30716520208ec00b13fe207495894c5060a0f0c1ee8305103a0f0ca6292b1111e225442d89e9023a3f721eec7a9079314344ed8c0087870e2c7ec436582522a34447434b843e364c2bc8575096a4a8210fc5330a6e175c98040f78d0651fc4268c190f521a0c3d2889d01ee0d745a88a0d14ba11141a540f794a22134538877712ce2cec18d896911362e8c34c869b0f521a0c3d2889d06ba283468a901105960d947ad81911c8221e407b821e87773384222938e86cb0b2c3bb8b1d12ce0d9459d83cb20363ea48088826876f18940c58c80874f2874186860e87031b34089c0290a66044c3d24357804e009407a8aa9070a04e218dc31b07022d443d887af1766163c2b9849328f21dbc1ab43998f4a03d435b80e71f8e138466484c687031ec42c785930ae615d41a883570ede22a21abca95206e290a1a8c0f50afa4c9218dc7a90fea0b965b083ce85c7058c1fa883485c319bc33586ed09090b6600b8208857749bc9f640db86fe36e483d80da856b039c94f8dfb15910ab649686788327124cac941399b72124c90c85790ae604e40c9423985760e0411590cc841f0594105849324be01bc014420baa2600e42d58572840f41ec8b586790932126c2498cc90072497c07441f58dca0d420f9cacb0cf1079633c8331159506ee47e8916836b1eb41f885cc8337183c30a85f7049e54920c9c03924ce15020a9c15f00df039c4178115170e01ba09ec24b1afe0a9c6368437110617dc0cd8614824b13ec02c877516c61b9488d89690b0a160c5b28d7f0247092c3cb40b58976142202cc775166231d2000c04f0176000402c89f90c9e234c16081230b86049405a86d50eaa39d409280bb000201644fc864f11a60b0405a86d50eaa136c09185c323c215ca05ac84d024602d405d800100b227e44698207060a054c5be813c82a7213459f884d040e234c0ac8143024602d44fe89cf06220f540a9803904d61dd44b4896712e22d940158b3b1232366c32885990f59054e09281230b8602ec000805913f2193c46982c102a627d4382876f0eaa27bc4ed84ed1761054e092884d024602d44fe805913f2273c18888d307aa1dd44b4896f12ce25c45b2802b12662cec48c8d9b0f5a04ac328827b18de0f744fb413d8582101409e8cb9109904f61ae85c3109a27f44e789db0eea25a45b2802b0f3227a4ac0925f088a39f2092c05913f2000442680b50246234c1038c050d06170c4fe864d06ad048e42680b513fa02ec000805913f2234c16089cf040e0c144f8865302ca1fb449183450756497ca5789e90056262c3d887af0b1e1b542f4846d03e6157434186a9273203641e489f712fe199c45d40b5800201644fc88d307aa064c0da4059909a01643ba89671676002c4ff87b10002234c1ea89cf109a0c4402c80b513e2002c4ff80c313fa1dd44b38b3b206e27dc2c7857d0a5615ca061c84d0eea259c59d8bc512e224644b48b6509f603fc6cd8f810f5e166437284f91a8102d6426820711a6059400089cf060a030c4ff83c3182e27f43ba81250fb225a44b7802b12aa27a41e08409081a1f2414b80b50daa4f32061c0590002273c05d80c313fa047481b87af0f6227dc36a86dd0b1e27d4322812312d200ac4f486f91b5a46b401441238eea213208ecbff1099030e42688d300b2000459283e880b300044698059182e000402c884d139e0c4405d81db11a60f544f8877509f625bc4b3897112aa234459d8919024632a45ee8101023a054c061942f10ae27d44ff88190c8a325400a89f708fe1ac4876412393e20f544ed805f0c55016642689cf062202ec0ed88d307aa27f402c89f10eea13ec4b7896712aa2cec07f805f009d03fe4268477009d016642689fd0756273c10388d307aa02ec182816500b21dd44b4896716ca00ac59d89e901fe102420287d9052e0ad44ff871d0f5a1e344fb86e317d6045c04540ff93fa1c84469835d24be1e5c34194570016124c4ff8c930cf1016642680590ee9037e944807d1fbd016602789fd139e25a45b28f8112ce2cec015812b0176076c46983d500b23e9c15383bb114e220202cc7ab13fa273c4b4802b13d225bc4aa812b0b1e) (ReplayFast.packedGroup 6 0xcc00380c50b5229f44508a4b000e1dd44b78955147629dc514838b17aa052434186c716d2309414e816f206644741f48b0500ae01ec3328c07021626c2062c033018a1dd44b38b3b071622a41d58355029309f45ea40c5818a00ca085c42b01222e6a062c00707162f543638b6901ce309411b9033223a0bec03d833880670cec2e180070f222134019884d11a60314085814882fb407c64882df01dd042e3ba8969124a108c469810b0be628845388a3300cf019c0574149909a1dd44b489250846234c0628967167625bc4aa8a1d14ba28fc52f8a2f055e3bc43b98ab5023b1a2c03386571589042e3ba8967167625bc4aa896912722e8c492810b061a230c648843904a24c34458850f09621d9c81a410b8c2206640c8810b022630f45194113992a40dc36c911102560472085c47b1469031e4fc89f71f4a27b2062c04509a500ce4f985a3000e1dd44b38b3b13e60e2c3d2868312d224943078611008a062c17d904f0066531c05ac98307161e9400380b50182179c25d850909ae15ca05ad0d7114a2b82019c0c70ad5001e426800b0216096450080b5145200cc4e988d30ef225a45d180070596031410986bb0c9e1e941ae82e903161882085c259036e031410986bb045a00cc05a88d30c0a1e941ae8d3d02161ddc4b4896f12e6044c5d1889b1266204450a8ddd128629bc6258ebd03b6193c3db818b1d364b149648a770052035c44b86e9047e0d2441581732089044e01980b5045a06dc12c80c504261aec3d2835d0216052469e896712e62cec408817d0b1e16ec77281fd248a19ec11281130ab2255a0becd3d06ba15d42b9810d084a46c42a98559098a143469388b713350526469877912d225bc4b389731746226c4998b3b17de20440be81491dd2282c5028f1f193e117461a8f9108aa1d7428b86f10c66345c82a809084b70b349234259836e031410986bb0066234c3d2835d24b6111429b8057076d08b60628213045a031435d8c1b24b908b632086bb11fa3cf460d87a5045a098c962810d02261f4c37d857509ca3bec31f4213816a03143fa92c6818b002c06241f180ae11a20bec58f0a3e00bcaaa857507622082088cba5092d042e05a89f0818b27fc426803302220314085858f0a1a3002088c9ff016a0314019810b0b763b940be8111109905f60be82310fea0fd4355849324b9044606280330216163c469877912ce2cec3b7956e8217087c2ba85730ab2096a062c0c5073a27fa062c111021602d4019913d0d561e94271839f1a56096413181f10a6e14c42b680c5018e2b3c39c821328590e7642680b5022215a42b6810b0066234c3bc896716760e7429b8f630ae6163c6f8439d806602d446985690a5e01f45ce8df10a3e555416587b68223042c08886ab0f4a496c1a8c49324810ad615a80ed2489044642689ff006602d4469877912ce042c1638b9d073a0d4429985370ada3d8c96489090ae604440768ac909ca163c45e8b3b25b622fcab783a78c920e9a1a8c0b5058e0e741ae80330696029c02b88d313b60d421d3c1cd0c7d0d463bc896717de2cec4b48ba313ee30045d0878d0dda273c1758761059e27ac4f783b51a2e150a1a5c56d29150b1e07392c90a6e14c403e856c8217042c05a87f509ea24da085c0b50fea27fc0be810b006602d4469877912ce2cec3fa817d13fe531c1e7410b90f621444468895021633ca13ec0e716d102d600580b4836f00cc4e740b5816a09f40db884c83e33d8c33f41b7816a15840198001036e07c42be835d090652bc16389e71d022c72163c0b50ac206dc0f88483006615f469e86b10dae1584000928302265074114867b0daa49620f8c9ff006600043bb8967167606dc05a856103e237c42c7821f9eea15ca0f8c5610cda2c8c0be80f51552496c249821f21aa50720dbc0b50ac206dc2418568836f27fc05a85610a6210a47b194150ae502d605a87e124a22134286803300021de44b38b3b05ca27fa05ac84d006600043bc8967167602d40db857d0d6207c44ff8df11da6163c36a85750cf6043412c839e836f00cc000877912ce2cec0db81f113fe37c42c783ac84b7364c89441b7816a00cc000877912ce2cec3d080f5036e27fc6f8858f0aea0d442b941b79f8e039c7b192a10ae902d601980010ef2259c05a81f10a1a2cec0db40b5816a00cc00b833500021e843d2834b16d21b1c12d8d9301ce1d2429b850d0bae110c30b861d0ae6127401b82c704261df44b38b3b13fe27e481b957a84b715d496492a0816b00cc9dc8967167602d40f8850d036f06dc4ff41f1a4b60d2c5798fc90e8502d601987a1016a1e9208ec901160502d61a586cd04b615244fb93b912ce2cec4ff903713f100ce00580b50066213403f81f10716047429b8f63074715cc190c58f2a8d050e53e83b1141d00ce0058143006602d41cd838b0a1a0d7442684930ae6163c4f88c01074d050e01980b507360e2c2499481074500ce08e884d016a0e2c1cd80330286127c1ae876f0ef225cc4088967167625a444d850d13e20c841d3ca29116e26c2190d56f0f5e21cc2cc8aeb07c60f940a78240828715b42b44033a52a02d41c5850d073607c41ae884d023a00cc69183c30aaa14c421484b913fe0c84454858f131a264c2f389271022050c1f283a687871df44b38b3b11522282019c0b50736)) (q (ReplayFast.packedGroup 6 0x2cec116808300ce1aec4fa86e717aa3b4a12cc9db2ade263447b89ef273254ea116c0c500ce020c35d80331e7a33740c58429045a0964469877912d2259c59d8bef0ede27ac5d18b4711a62bec4ed87ad0f1a27bc4e786ed1e062dc42d08d1684b3019c35d80ad0ede00cc1b2877912ce2cec4ed8bd51be1020e041884c842724941098719168e17cc2908e8f11720b3c7f7852905be4c4210dc5130a2225a44929085162906162f986910435020e4ff8083030a55c211bc433221506164f589f3010608b40c280c48437065430841858ede001c3ba89f712e224648508969168e259c49285f313de4e6471182371879020e003822d0b2e166412c8d230106285c5108a1d143e1b9c3ba8b3712d225bc4b3893912662cec9cd887304f639445f584190682086c77e88b88107096411685990b2e001c13288d3030a27cc3bc89731022259c59d896f126625a404189f504be273a041c77912e620444b491b928b6020c533418591a628cc5178a31105206144ea92bd06761ddc4b4896f167e249449c893307661c6401882750831099612c822d0b32165ca2e8b3f13ee0ecc4fa83ef13e61dd410a896912de24e449984188427317410942598ede00cc4ed4067909a019c01987f5075e0962131d49b23a5097e2f88b3717462d1c49285210f5e173c7288efd0822474c7118ec481071bcc37885990f56148404185c11dcd09664f58bff13f203143ba896913e627fc116825911a6098c4e7425980ce00cc3fa90bc845b00cc4f8406780ce2132075c939124a08b462b40678eea27e403389ff12ce2cec075806700661fd44ff948f05c9095e12f8e70845b3fb42de406780661fd492b8033113a00cc00386831a9a08b419d89ff00ce234c19d877913e6259c59d896f12aa25a449c88d313fe095c12c8a21144641440cc808684b3259c59d896904b227c4131c92517460c2c5a3868b15f640442908a9b1dce3bf48e9408792ce2cec4b7895512d224e4043425992d2249453885f308f5095e4ff894d13c2277c4e989d91e1a32343359011206e2bec32b81731201019e0338a34846f164c3488581189108b6019838b0701085e165835f0c6e312a0c2c82911a60612109c719189106de21c8b4e8067213401989fe81e328cc2f98a2e806706dc000877912ce084c59d80331be2163c0784213a4a200ca0dbd295006506165938e70821732542c7810a82fb04ac352417b87ce45341f241298a1e1ebc55586a4823b05ec0e341118a7a0442089d2b911bd03ae36c8ed2815f10cc54e40878a42044a033c0eb146500ce019884c80b717c4209403393fe00cc4f5403d97de143c22a8ebf01de2d5c01e40338066019c02d80870a19019e02d89f90066047428680af0eea25bc4b38933167614ec1d983b50b8627cc2d280670f5a27d440285f112b1047602d850d006627e402d80af0daa0472057c3b3076a001c3ba80af018a259c4b7895512d22d1c00389f313de4e6421c8daf2a46209c1e58606818b001c4f640af8eea259c5f78969124a1b8c3d581f5104e27b44f989ef273210e407795231dc60f2c0db405b8066001c02d80af17fe33ac04389e8815f1ac436a867b0cf2502c7b48257030a1dd44b38b3b0f62163c358929f12c205f202dc05b167d019e03386fd0189019e388870f007203b42bb84930ce6497202dc9f90066001c4f6806713e61dd44b38b3b015e4f5c249805b103a04a4000839b2821016e4b38b3b20ba25cc408896f11a225a4492853b0dc61b741f38213118e231402d42138e4e1c948ff87c11879016e40a8967167625cc408896f11a225a45a3892500b607ce82e83e680b710e43938725054a11fc61e8ff3002a016c78240af8dca14ec2e1900480cf001c01989f913da001c33080af13e61dd44b38b3b12d2226c49289ef00ce27a2057c9f30daa02bc08b86fd018a05f42d3838f01ce00e41188358815f1dd44b9881112ce2cec4b48b47124a1b9437185c303ea02bc182800127320e2c19982fc815f10e447388270f224014287901516aa03bc05783cb0b1a273c02b8edd093e0e320dbcf05187905f655481f2823b1bf42d280c58ae6124c24d925b00522b84073882e816b124ca0940878d6201c43d2820b0926496a019c03313ed019e21c8b8f0d16143c3b99523180e00c454d8827079621fc76e8c3d042e1d7c7618f04806727fc426803310d227e2019c84d0066001c08e8067010e2972033c007023a28cc0628a210b861e4405a806713bd04760198007023a021e2d280868293039c932408782161e942b9857524b60e3c1a7940b01da122c247876f00722b84043865d159904764ff80070676031405a84eb01d71cec51789d50be6234c3bb8c8b12d225bc4b38199032224e44aa8b3b022502d61c58033000e16945ea85730aea12dc0a486cd01d6099404282fb0aba02d2062c03314fa001c51a8a71144614ec2e187910b4a15cc2ba80e701da03144f088d30ef225bc4b38933167604745b487a524b6122c3b7803914d222a49b4826b0bf22564a4e411d946a1de44b48ba3168e24945388a5f087217cc38c852118ba317c0be949b206903165ea81490d06154452f4033909a27fc4fb89ef000e1dd44b38b3b13f200cc64a858f02161e9492d849f018a27b44b7895511f2273c4f58c95206e04ac36c811c821746b45b440c5909a) (ReplayFast.packedGroup 6 0x259c5a3895512662cec04680f713e2025c6f589ed2022166410a876f28f227a44548fa9136a3d6c413899913ea27dc7bd85bf1dfa018c3444097800e0e549f8809707e60d540738b69113903de003808d016b0e542be803c811b019c0398e090ef2259c59d8d27011a37a42c7803d01ee27a2046c07300ce349c02189e8800700f4225808d0006019c2b6834b0a65023600180731c1200f4033876f28f21de44b7896712aa2cec04689f1192a163c07b89e9224a273a001c007000600f4003825f0af901ce01e80b501fa01cc000877912ce2cec11b40fd80ce01cc000803d0ef2259c59d826701de19140218bd681df1ac400383bb000501ce03980d701de1dbc000877912ce2cec4b7895503b6001c1ea8087130d03de0038385029215d207ac56f049103be0008f9a811b001c4ef80f712f901ce3b789cf011a062c0008073008652ba039c77912d22e8c01e807305d1023601e808d0d62019c7b4856f2816564c33c84e909ce0c9c2a9408d8006001a039c35d0af900f64fc89f3007a023403980a701ae03d4077877512d225bc4b38925168e234459d901113d227b47d4901b087213ec54d882708fe205400a885f03d23a5477740f581ae00f40468073014e1ddc4b4896f12ce25c44928b4711a22cec48c80ef202227a44f68fa9203610e427d8a9b104e11fc40a801510be3a546c7852d0ba603f41e540ef800e0e549bb40d780ce27c2046c073007a00043bb896912ce2e8c59d808d011e27b44e789f713d23aec109408f846e15642b4408d80ce01cc000877712d2259c59d8ba313e202344f489cf13da3aec7d4901b20221484773836303323452046c06700e600f44f8942d000e019c05382d500021ddc4b38b3b0636076c19489db276e0d5c5a8808c80e727e403989f2810f13ec02f407380e600f4003808701ae0c7c7518caf1116062c02b8bd9011e28ca06bce1712d2249412c4087807a001c19480871d4632bc445818b13da015c047cc910eba03ba043c073067600f403380010eee259c59d89f1011e27b44fb8087139d023e003832903b60e140538067011a0c6a039c03d00ce01cc554889c80e7001c1c28152809b3b94063403d93e627e4132803d00e63824033877712d2259c59d89f1202227dc4f490371d2603aa01ec9f913e6019c03982651c121ddc4b38b3b13d227c47d4901b20222a6c02689ed011e276c01e89ee811f38243bb89671676404480d8fa9153626644da896f126625544b48b47124a1dbc4fa86dd0be22d045da822d1d4e077477e80631c81013603389f100e638243bb8967167609944f4901120363ea454d899917de25a44928007285a0e543d0827513b627bc3d280f50d06020417e8537080610a408a860f042e035c3ae875f1dc6023c0264275800e0e5413a858f0f4a03d42b9849b0e8109d63b793b684cb27e4132804300e6382400389f313ee1ddc4b48bff127240dc36c83ab12062c0a137c9bf138a1b64342805884cb27e40398e1712d2249402189f304b327dc95489ce810f25a449286850e32021a063cdc71825025e003839517c2212c4454073818e1dd44b48925012e019c3ba89671676096413289f92a2a1b740399347276d099612c8067018e1dd44b38b3b0ade01cc124858f276d098e5048c3d140501ce039800684b3031c3ba8969124a2d1c00b82590d06098c32a826484cf54549db87ab22fd09960038e2f0aae1e92131c0c70eea25a45a3892504b21a0c00387a504bf0d5c5a8425993da27cc4e7899900ca3fca124c5730aea1094a33423780ce08564ed8dea8087010c00340c7800e031c001876f0429085e782860e842b019c2b687e700ce15b400383850732087a063c9f90eea076c033800707aa25a44b789671272255459d8deb13e627c418d805f018e399a102d3090c85019e0038c1700cd02d6003839522e9020e13d85e080cf02d41028a6514fa29dc34280671476001c041800113ce1dec4b4892517464f646438ab329e64032102c9f313f21dd44b48967167624e44fb80c7992a51b42de40b5a10e001a04bc0c713e5020e137800680cf001c3f28dbd210e1e7460b87a104ce353c5a89481245d001e005800680670ce44764007800e019c0418097042a02d401989e91a4e193c5eb40b58d5642f410280b51ba9025e04b884c842b019c04186ab06a2020c8a08066818b0d743fd409793fe020c3308033012e031410a850d13d6234c4f8877912ce2cec4b4889b17463b4c57d8b8f13ea1bcc54d89e910f2085c4e7421593d6020c03380c5000e00cc04b88d30ef2259c59d896917462d1c4f88afb13da08544fa83b3139e45f44158a9b13e6098c2f885211dfa3b9c45c8199046e096a10ac6ab0f5e1ec436a9432818b00cc04b88d30ef225cc4088967167625a444d806701061aac33087210c521bec33d8215018a14344f594af1da6092457d924d04e627a416d89ce8493281c5ac89d8818b020c03386ab0df619e4249929f056a41ec8b5925b06aa2e44570409780ce020c04b877512ce2cec6f8806701061aac2c780c4845b063c64840c59ada504a04bc6ab17a9020e42689f713fe27ac0038033045a27c412f88d30ef2259c59d956f0b32165c4b7893312d22e8c5a38083018a096403386bb139e27d413186e70b9e3b4c04b89b518fa3dec7738e6d059e092212fc77512ce))) (q (q (ReplayFast.packedGroup 6 0x1d448f08678811b381404640678a1a1de44b48b970056019a0d4d5551be1066632489cf03522b4458081dd03321dbc6d48fc709323ed401c8ad7173d07762e180b50a3638143bc897b12d20dc40f441a98c9202d44e784df25021bec28694af0352163c2d585a7019a176c01c41a98ae63d8c44f401b8006289c509949105960d7c0d48ceb1dd22e3c1a182db15da0f9413984d511020aa400d801f209a21c4120402d8006018c4e7802d14c6297c50e93650006298c0ee87f3043907760018a631c0a1a0c4e0819903be2822016c00300c6273c05a851b005a29ec93d89c714461ddc0cb837122ce25a44b7896718861a0c70286a30d422d945d1887516762fbc0a9907b1e6a0ba47768ef9103e0134885825b274a3ccc522402d8006018c05a89cf0c52146c0ee87f300e608743bb8201197a25a44b7896712e225ec2c18585124a2e8c43a8b3b12320dc41bb89b91892065c9ad8eed1ffe25247fc802d03a6350210ec6831c0a1bec33d867923c2419427940d58cf603543a982810585085e05c842e83bb170c4e780b50a3601cc0ee82018eee32f44b4892516ca2a7c63b8797137240bc0d741dd816a170c28d86831c0a1a8c350819909be52bc62180fd1df1066637d8db9253e41ec8b5934115c1018e4f98063139e01cc4fc876f016a146c3bc896916ca00ac10081991efe08244f7419993e227e403980b503ba1dbc32485c307aa18a428d8777197a25a44b3892516ca00ac59d8c770f2e072c07b81af0eba12b41f8818b07ee073c4f781990f1a03644fb81c98b1e031a0ccc77712ce2fbc59d8aab17022fac926406380c627ca0a6cbef16762aac925406380060f544e7862900c6053453d89c714a61ddc0cb896912de259c4b8892516ca21d459d891926b631dc1098d9b1dda31244118949110a00b410b81ec829b018c69389cf039201cc05a877912d22d94100879512722e8c492897b06f20ddc28d82131046008477c887f11ba05341f88c8d08521d7c78b414d832e06448db821d033201343568da9077a08c40a6421d9b622714305842d00860b84242821d0dde2bf2100c6831c0a06644f441c980c6349c1ea89cf0c5202d428d877912d225bc4b38971124a2d9443a8b3b1232080463b81c90f2a1e5c0838213035e31244118209129222144de819726b607b4776802d042f004c6a042139efe40bc4df42098ef225a45b287970f2a041c63b896717de2cec5d18925035e312440f859308aa096c104861105120bb2104cdb3176609fc0c88c6b15563f8a0e4c77912d22d9463b8967167625bc43a8ba3172e0f5431480b50a361a0c70286a10df6081c5039555136e341c411886f110a0722100c00300c61de44b38bef167625a45d18d27139e18a49998a4926961eb43c687b1040221843ae85f315562e0446b420180061b5450983d50d06081c53a868f0dda0df43b0858a80c7273c0318003016a170c4e7851b14f649ec4e38777032e25a44928b651746072c63b902f14e207ac341879503e3054c77c41eb840e41ec948806f8b56031a031c0b50a361ddc4b48b6500e600ac0f587950eee25a45b28c77005624943f685c312f60d740d7849f086e40bc6d889b70df60cc401481630c0201bc642833700c507ae05a86831c0a1bec33c82071ec626dc29b94af03e107a60e58a2083bb19243418e050df647c2074c0e9007107260cb8eed055607ac0e48e030f35054e082810705e103de08386111ece262205ac84d13da00044f989cf0ef225a45a38b65174601cc63b80f702a602d207bc77912d21d7c3b080f682a71d742fb815283331bec10341538bea118455c87bd05d9052663e8c6f20de09ec7e740f7924a2d1c5b28521117231dc89682cf1fde4f7429440f381e636a42d29476802b1dd44b7893312ce2cec8ae8a8912d22d9463b88d108ba03dc28a8517176e1d840858789104e13f473f80fd102a0c4400a410b8b3a30040938c9e81fb0de47038c4281ef1dd44b7893312ce2cec8ae8a8912d22d9463b8bef1746407c5d28aab059e3f3c3c485450c5a345c0cb830f20e903be0738da90569035e188877512d22e8c5a38979086a30cca99901f08560b34167825b0ff2207c1bb871312f502d63bd89690a421dd44b48b6518ee24944bc936b18923a3c80f82cf1fde23fc88540978ef2259c5f78b3b1556198a047c9ef107e2ad4a3489ea811b25ec1b889ea807b0e0c01e4073800627f2033c70d1401018e664803902ba1022021c597000f1bb45d04003800e3064001403d9992102a001c84d0016000a008c4431065000e4ff800300ce00443ba896f12ce255459d89f91bd6001c1ca89f10b2627bc3b7947918c631d2008c007016a000e4fc80670006349c02189e88007035c0ed8011000201cc001803d00ce001c1ea877912de259c4aa8b3b1bd6163c0318deb010e22a2031c3290c8a15d42b98d7928162b340af876f0ace4b6c06740438002019c3bc89671676004401e889d021627da008c9f9007a010c00080730006019ca1680070652010c358879d17ae1de44b788d113e213ec00880630af900460088201164211fa039c03d00e6019c001808d00022c9c047408d913a120c5b48559058d01ce00380ef0afa2d4422284930e29018e0038b51072e0ffca4484931df62b54104400393f200f403380731c12000c3bc896912de) (ReplayFast.packedGroup 6 0x34e2079c7b1075652bc079814581de21ac088c6ad06a103ce7028fff0b69023664f89ee80d7065c0c08b2d03a610543fc402d800629b4544882b10da201c46e8a75270a1f7200ac00b0006170c01080b50a3600b40ed806b002a23bc079811114fa00c4046880a822317c43bb896916ca31dc4928697199a1afc3cb408d800603cc28d85c30eee25a40e5802b02ce11cc538808d0b4a01342b98231077a124c5a4408d8006170c0f18473011903ce001851b0b861ddc4b48925039600ac0b38b6518ee259c59d896f12aa076c5348a6f14ce4afc34b8ccd10161e5c0838ef901ee3ddc24f8f2f0e621b5415389631102126c24c8ff91992384401d401580d600b405a801501d627fc3bb8967167625a439081db0b86146c01889d30056072c5008a2115a203bc2ba858f0b4e1ec42cf803880631ddc4b38b3b12de24cc8ae8969205a17c44928b65032225cc408803120ba0ed489c8ac102f500c62f88a8922ba1bfc0188375110a45cc62140eb804227d200ac06b005a008405a87ed058203ac0a2801513ce0364525877b12d225bc0158933142a33a456880ef0daa03ca00ac14501d600b416087ed0e4201ac2e18021016a1ddc4b480d9139e00ac08885f1002a28120c8c6a30f2e093c308414581d600b416087ed00d600844ee877712d200ac505811195a203bc92280f38aea15e42ef85a7092623ea075c06b1c0a008469185c3016a146c0758cbd0eee25a44928b6516263d9c557879681d701ac01080b50a362774533877712d2170c0e540d98aaa1694236824880d7000c01089e5005a02d433b80030b86076c53685f10eee259c59d8a8312de24cc8ae806b12d2292406c8a7b15be2ef45a08ba10256044206cc0031492198453685f10eee259c59d896f12662a248ae8969174624940ed872107b6042c403882b128e21b4872811d0322458430984af247a1a9a035c00314da2a0c3bb8967167625bc4998a8912d24e1453a829b17421ebc0958e5111b22014544882b10da24e40e28496805b273c01680730042170c05a851b0eee25a44928b65174631dc03589cd032e40bc06c8a2903e230aa06cc77712d2249453789cd032e2e2c53e8cad0d0600ac50a8ad10cb60362035c003016a146c01085c300e600b44e7877712d224945b28ba300d603cc23989c7032e2cb421480eb2686078a075c47301d503ce63b8a69138633340cb902f03e101ae010877712d22d9463b89731022259c59d896f126600ac05a806b13ea05140cc89b7137203cc1b88aed0dfd06662aa8ba3124a065c22f89ea828b17c4544915d0e422d9463b85c30386065c0cc85611b4a1bfc0468a19028a26820e1cb6518ee26f44dc877318561e24413868d0bd90666492819719a62cb206cc7ed248a1d443a9850319c501ae33b87210eee25a44b38b3b12de21d42e1806b0be2036400a89bc81b31ddc4b4896f10ea259c59d892500d61fb40158cad0d060664502865b01b1066639080eb8b86023206ccad1056a49142ba87530b4e338a046c5f1002901ae1ea872116ca31dc01589250a36270c5058a41032e40bc7768ad1248a41b46d282091586207c34188831076096c8b5929f055611a401d8e0300d501663b082d315563f3c4038a9b11ba1ff4243841e805b01cc01085c3016a146c0168e051a461ddc7ff896903962712016ce050042279c4ee89df136647d43bb92bd1742206c4b48967038607044928b6512722cec8d7890d0f2e2bf43d7833d11b5008600589ff005a273c05a8073011a076c06c802100b229343bb896912de259c5b2802b12aa2cec7c08d9b1412404427d913b03d632f454f8c730b0635fa02cc9cf005a01cc04680d903b64afc34b812513e1008600187210a364ef40108a4d055e0162010cccd0eee06642c1896912ce16145b28b3b1f02404401088dd01d627da06cc9f30006077c2e1808d03b601cc0168721139e02d428d92bf0d2e33343bb896912de259c4928b6512aa2cec7c0879701ee0de40d78f77093e12b479787310c2a1b5437286e3054e062c4b18881093612644138ff9022e00ec97b80d883bf170c039802d0e42273c05a851b03320abc0018721277a1ddc65e8fbd12d212a45b28f81035e4f3a0ccc77712d2072c4fb408d80e600b439089cf0ffe1ddc4b4896f12ce25c45b28955167624647c0808d03be07a44e08a4d1412366c80884fb1c8a07ac3ca8583033107ae341869d158a045ca8e41e9811a273c01680730eee25a45b28f81124a02d428d92bf0d2e33341098797035e0de4561812500b20dbc0fa859908ed077e001808d139e00b4039877712d22d944b78955124a1c849de84a70282160c4d6877712ce2cec808896916ca366c7c08971123225bc43a826f032e3bb40cccac509f616649bf408d80e602d401689cf0a36170c04680030b861ddc4b48b651f021c843ff81df14122b44948951d0d062a7c65e8797143a06bc24f819883bf000c2e1877712d22d947c089250e421ffc34b8ccd04021e5c0d7849f095240bc7de89b70daa07ac0ccc9630da61264664826c811b000c3bb896916ca3e044928721016a146c9de93cf02820de40d78f77095a3ef46d882ae805b013c4f9802d13f1018e568951c805b000c0168063139e02d428d864900e606643f9808d0df60774341876f0ef225a44f88b651efe2a7c1048a1883bb)) (q (ReplayFast.packedGroup 6 0x2d945cb83d5002a1814390857f23021e641ae8065013227744d984c3091a163c0a689de813325a45b2857f0f320d741298971123218146cd802d07aa05f2032c77912d22d942bf87992302094c4b38b3b12e2246472485b7168e25bc49988751a4e26dc68989d1091a366c85284af229e1494296875d00ca0b9c8448eea8037213400d89fe805b1c8433090a5095606342e6401b93e21c8400a800f005a006c302800900e601a63bc89711232259c59d896916ca2d1c00a86050e4215fc8c085b70f323924129809913ba274c89785cf0e5a209c8528837095e453c292852d02a201a204cc96916ca15fc3cc835d04a6259c59d8971123239242db8b4712720cec8238b7316f6287c1218a19018a378c43985f90dce0262062c971123225a45a387210cc2429407784ab095e20bc2e6852d0b1e015c032857b133a126c5bb40098ef225cc4088967167625a45d18b6513aa071c5188a1700124bd46cd917d06e21e8c2e78afb0b06209c8528837089e09440a89190803703140ed877912d22d9403381b508de006a0dac1c70056280a0c6c58f029900b6016800f13da06344f840e981de07ec33d867903ca4a7c1188499070603a20c6c0150c9e1de403989711232259c59d896916ca0cec16083d522ae15fc3418799036a0d742c7814d139e05f64b48b650afe1e644b38b3b12e2246472485b7168e24e45bd89f513ee17e4373906f01333e4c04c8beb0a22113413b8c50829b03bc093c57b09323d22016c02d018903ce12189d6818b27640e18367140d00b61ea800f018a00b44ea81cb13ba27444ef87790afe46044b48967172e130c3b4869316ca2cec2cb8f891c8241ba016c3d503b603cc1b381c503e217e43bc896912de259c49c89331676406c416802c81e708dc0798a0b141a1de42db896f12ce1e3c4998b3b0b2e05f2062c00f002a1aa43278e7b1085003e007884c8133366c2d682c2801f003c4ff409383d20262007c9f1001e349c04989e9002a1ddc0f48967167602640398967167655bc4fb89f512d22d942d68967167625bc49985f90dce41bc31789cf2736366c7be827b1d8902663ef86d50e0207243d6409393fe03143bc896716760f540078d2703ba024c06c80988127003c69380c513e20f543bc81dd12ce1c8406c8af10126275c8fa8db281271de44b3896f1266024c4b48b651b3625c448c896717de2cec4b78875268e290453389c30f1a2e9c7be878f18922b0c0a6905d024e31ac44185d10a8e063423a81ec81272cec12c848d1486117408585931fe2024a12cc9c51e3a26f20eec967167655545058a050f621e345e6810b17d503164ff800f1a4e1ddc1ea89e901d625bc4b38933167627d404ec9f7091a26d2007c00f0ee102660e282591ade07c2007c00f139d019e4e989d90396274426f87bf12b5003e03989ff002a02640f48067018a1114221800f05aa1114221800f0c9e224c15e82cb0051003e32786a903ba13146979245001e52dc04e40c58c9e210c73e93b912ce2cecab7858f0e7a34bc47e86270316031204cc099139d06ee3b4876d1585026604c807281a31aa41bd40998ee2005415a82c10c9e026406884450376005c16586cb1a5e224c221844524be0b2c564835500520fcc3c342d58d960b2e07392c88377559426240d193fe005473e82b501320342062cac90a6e06ec02b8ee5018a3202068c77912ce2cec29b8d9313ea27dc373890a81330b0432786a91086034469788fd088a132c92f84c5001e02641aa801707e60842161cf7d18910ad63bc82ab8d8225a20bed06f1ade05f463740d18d520342154cad12a8a4a4401c8cc9173d005600a884c8007000c4714119800604620b3c00302cd00d600180348013000c004429d800623a214dc0030a150a260018ac6850f000c37a41bd800606f213fc00312bd09f6001863a84eb000c2ca42738006149a0f1c00303c509be0019584808f000c023426d80060a1a133c00311a90996001891284bf000ca84425b80060e9212cc003269509060018f78846f000cab5422d800653aa110c00312d9084e00189628413000c367420180061fc20f8c00314e907ae00187ee83d3000c3f941df8006289a0e5c00313c9071e0018a38838b000c53641c38006295a0ccc0031505065e0018a488303000c1d4417b80061b420a9c0030da5051600186c881e7000c50940eb828a03bc5b640d981de07dc0a240b58fda036200ac9f30016008400a806b8006243a00ac02113ea01ac00a89ff00061ddc4b38b3b12de24cc4b48b65124a17c405a89e513b2274c0c88afb15de1bfa05ac0730e4202d43bb896917462d946cd83791436310c018819702a502d63bb896916ca17c4492819112ce2cec4b78933172e1bfc05a8a1b076a1c3205ac77712d22d942f889250322259c59d896f12661bfc57d89ea80d701cc07589cf00d627fa046c6a10b0632f2035c77712d200ac2f8892516ca06444b8891912ce2cec4b789331746005405a851b205a45744f88d9b0dfe207c41188031892166482e883b10da21fc3d88d6f0442049c046853b01e601ac4f4851902f6071c7028d391d8e46ba0bdc77712ce2cec3d883ab028901ae3b0846900d64c8a079c0150eee00844b489250be22d940c8902d12ce2cec4b7893322ba27c46cd86ff0b32207c43688b904b603cc0ed811d08ae) (ReplayFast.packedGroup 6 0x8401589ef13d226d4081939913da10d455580bb12f2025c0fa8c491f4e1ebc12380f307561a0c038951d041e03b40138168805b273c4ff80c307aa019c0ed8065005600b43bc896916ca3e044b38b3b12de255400489ef020627b49cc80bb225a025c07f826b0115040e2e1851b0552515c4fb8cbd12f61b6477881ae81ff220c15380f3a8ae06244fb40e9a6da025a06fc69f05421e5c1278e0281ab1a7427b8cbd095a2caa061c76f00cd017e7a38c00805701cc0058001139e1de402f802b13fe25a44b7896712e22d944aa8b3b123201944f890111f0226644da84fb1c8a02642cc814680bf00ac4ff8777014e0f544b4896f12ce2d944aa8b3b00ca27c44da84fb01fe030c722812b013100ae00089cf13fe017c3bc8067004200ac03240999f02366c043d01115363e2c561402b92d22d947c089711232259c59d896f12aa00ac4f889e91332366c80884fb03b60f5489d81470b32021c54d9037158602644fb405f93fe1ddc1ea896f12ce255459d8065014e076c4f884fb01fe017c061406780ce01ca068c77512ce042c59d882d0e9d019e0008066818b1a7c091872a80cf02a44fa8067005a002c03289ff01c62d041d585a5050627da05dcf81078e44b4561408b95a2022a054c00b0ee1029656d934880fb16741dc87b080df208c40f88670149019e4f8806700fa0f54005806513fe349c03789f4814b06740e988008133127c2c1925f0f2a1a0c25582390b9a00a42c780e7024d01be10287770dba2d044b789671742255459d85990b2e01bc5f5407d80e6019c05383d5001627fc4f889cf00ca27d405d87770dba25a44b7896712e22e845b28955167624642cc8d9b1f02040c6a0806f9f4e3dc2033c00b00ce27c2034c9ed048627ba033c00913fe0f5400081db13f227d43bc8967167625bc4aa8b41010e32ea032c00913f100fe22284930e6a12fa004c001001100f65b28f8920361bfa004c00b001100565b28b3b1022026488b4009909a005401e800900d22b4401f80171602019c320807d007201bc19a80a500ca0a3c06280e7258a1fea052c1cf0f3d01f632085030b4e01f42ba8c1b01ce02a4014403f95a200fc052806f9602190401c806f00ce1dbc03e80c501ce3f1c7da863f15ae05c41ad40c58c821b2c251828505660a040c08352814b19042d3807d8aea15cc073884e80df1dbc320806f0072073c15b8aa50d963ed47e3406f8b4e190439e80a480cf2b443f686411602019c0b1806e80cf1fb43208b0100ce01be36587510ea6141455340678fda0e0c30087cc807f306c2b0803f0a663aa413c807d165100f642689ff139e031419d80670012005401e806f01a203540e28a67143e28c45208371107e1de44bd896912ce2e5c34a8b65156a4dcc38640d581aa077c0e3819703e21de42fc896f12ce32244998b3b059a0b3c3b9814881ab170c302872101be03a43bb837112d225bc4b3897316ca2e8c4998b3b102244b454f8c2b0b9e2bb42588adb1486429406a8ab5089e029c5e040e994322884287883f0ef217e43738bf112d225bc4b38c8916ca24cc59d8bef059a0b3c8968f7d0252312408f8b9881bf170c50b8a2b14661de41b8896912de259c5b28ba312662cec54f8c2b1efa1dcc2588ef9020a0bac16682cf029103464fa8073001201bc01e80c50676019c4f687790a76170c06840d59352429412881a681a325a45b2912d12e620444b38b3b12de24cc49c956f13d60dc454f85cf15da401440289f70f56133426885f91efa04b4252867080df002400a80c50d523c2c038806f007100f64fa801500120314068803d013b0cec1ea809c81a31aa40388cc901d22b44922409d8ef2259c59d896f12660272062c06910990266886906f2149024e5d087af105a2b62034c9cf056a01ca033c009002a1dc42aa8fdf0b4a023c033857300d2037c21282b1042e154a047c5550b4a0922034c6cb021e1d1a033c5550b4a09e4124403d85820d143f6925f051a1b2c0b1860100790026426800913e1006e1218a18801f1bec06a400980e627fc00a80090036019400789cf13ee1e8c4f5401b801e019c034801b033101a6004800f00ce01cc3b7806913aa274c1eb89d680d31de44b48b65172e259c4f6857f1e4e023a033c04f00e600540048c1b098a003c3b7877912ce2cec0338093058d019e3bc8967167625a45b28067005606a2007c9f100e6005400480690132003c3bc896916ca1dbc0628a3b04e6279c53b85a911e61e643ca869305ba094c2ff88b8818b1de41ea80c501e62752062c3d50ef20344ac085b70189034651982431485031632f878e81331bec3548206801f003c00a800900ca01a43b7834d058e1b2a034c00f0ef20aac8ed406585de246c757400f8012003c4ff877907aa27b4121817e801f0b0400a80091836131400a800f005a0b2c0738531058e15342ba402d8ef20aac4e7400f8c821bec0684009909a003c01680090332296400dc27313ce3114514400993e21c8400a8605001e006c01680091a4e01cc03489e880130024516402d8036003c00a86050e420f540328a6f1476066452c827313ce27346ee877912f225a44b78971197a310c5a3887512662464129835d16f600b453b876d1f2640a40968ac31d1e3a44441884480cb27c4039800f0036349c4f6877912ce2cec4b7893312d2)))) (q (q (q (ReplayFast.packedGroup 6 0x4c4ff40e98002059418f855d01a5024e59d89ef13da01f455a870b13f101464fc89f501c627da009c0130ee100f6008803d0d96014403bc001088a110c30d8cb280a30004312853704064fb4282848f18cd004600081630726020408a8537223a004201ec051000100ee3d78e410ed227da00fc3691892429418487b280270004009877712ce2cec4b7893312aa25a45b289e9002a007c2d2803d276e27d44fc89ed105a1b740718b411f060f1c0c38f8713ee2b0c7208e3f09822a24888872f0bf617f434182970ff2564c24d849300762c3488e93a91ff900f6000877712ce27a429d801f0b8616940098b3b12de24cc4688015017e27d44da882d007a266404989f70d5203a407a8b0d0046040403b921881271b9c374809281eb0004365853b01f600a40ab8429088e2a4c70e86d5248a116c5d081171009007e009877712ce2cec00a801f276e163c07e80f482071ddc4b48b651b6d0406000864b223903f600081eb063e4bf406b8023072601ec0af92d50589035e06b80fb9fb603a200fc9f50002004c00a89e9017e1c843bb89711232259c59d896f10ea0f5441680fb1332007c07e86a901d2008c07f8625031626d4ac089f11c0616dc724824d197903fea0585d5088d03f6000856f0d9603a458680290366556c772824881f7000400a89e9063e007c079c6a901d2035c01183de803f1ddc4b38b3b105a25a45b289f11f12007a074c4932a2624c206bc001161a00a40d982fb0001007e80d917d153606ec4fb401380ca023c4fa801500ca146c3bb89e907aa181400f80af1332004c0b589f08027004c52940af92de255497c806d8656000200fc00100ca146c1ea86050e4202fc4cc89f1002701743bb8967167620b44b8884912de234443a896916ca3e2480d917d1536209c41c8863118222044da801303de01b40e080af003e0da46ce85cb188502be02e819f03d9026636e80c4812b00042b9849b0926182490d86af1d824fb2037cb410eee2dfc4b4896712e601bc5b28b3b1022445c837910d09624292037c3b12271005600a807280b3249445c8b3b17de2d5c2f88933288a0b4c55588af105a05240578058802b27cc4ff89f500de00542f8877712d225bc4b3892516ca24cc59d8191151227a44f7807d0f123e1c4f6406f93ea000403794c5002a17c43bb896912de259c4b8892516ca226c4998b3b109206448ae8a8913d227bc03e878910560dac4368799020a03ec080899908ba0c64319862d023a05e41a4401d947a28b42dc80e8802b0254039801d0a1a026452d8a65143a0054504409993fe01cc00e89e90a1a02544f680bb13d500764f989ff13ea007404a847313d227b44fc85c30eee25a481680990b4a259c4b788d108e600f400b8999018617c421c8c91136a063c8348113169d030e00087ed058204c41e280b6807b16943f68165128900761ea89f313fe27d43bc8967167625bc499896916ca249404a85f1032200f400e4015945e2d043bb8b7f12d2259c4b991390b0e005205dc3610eee2dfc4b4896712e644e42c38b651676204454c8ee919d62bb419283e2816f1a0c70292450ead02663bb8969124a17c45b2819112ce32f43cb91af06d606bc2198c490a3a0b4200ec05d0eee259c59d896f126625a45b28b4702ce282c5018a07046e2824390915d22ae45f46218d0f003a16dc41340958cee01bc039408392d2259c59d896f126627cc4fa807196ca2a6401e406f93d227fc03789f2807b00f44f8406f8eee25a45b28a9912ce2cec4b7893313e200f44fa4065a5620002031d3a5104e1f0a02ec2d7000300044264009a25e1a2c04b4001939e01cc00589ff00ba019403883710002234c004877712d2259c4b98b651676204454f8d3715da1a2c34189f70132018c4f8405d80021ea4286807111a61ddc5cb80948013002c42689ff000227ac0328073139e00242e189f506e2000446986dd181a0a8c5a0806f1742310c4b4896f0766161c2c48b6517462554499881f15863b1454f88651c7e18bc734805d1e6901c600089ea80df0dc400088d3181a0a8c621896912de259c4b98b6512662cec408806f0d3a2a7a037c37115da1a2c36e806f1df20a942f6406f9df203f43af82cd0c622a248724009909a01cc00489ff0002234c4e789f90eee25a44b38b6516763e049db89f11b36166404380678d1627aa030ca510d0e294a02fc6b3092601c4105402d8b4a40f2010c58f26910006426800b00e600044ff8021139d00ae3be8971109225bc43a896916ca037c009805f016e1e64080810506310086033802b0b86030c01680bb00c2008430280f30eee25a45a38b65174601947c089ef0ad601bc041936d13d9020e4b38bef167625bc4aa805f133e143c41f809715563124372878d1f4e44ec123858f25ce13b434189a920b2547202fc967167623e400980d500be2b0c041406f932a26ec29f80d716e220fc4bc875f082e329c0bb806e81e702ec016806701860024015877912d225bc5b2895500c201947c0810280c31de44b8884912ce2cec4b48b6500121ffcabe9403136e266c7c088f90026017c06a808315860de4030879902020c62041c967167625bc43a81f515361ebc7d3808280bf1de44b888490b3a017a05dc9cf13fe00b4061806500121ddc4b48b651f02259c5f78b3b12de25545a387ff00ce) (ReplayFast.packedGroup 6 0x447401e82fd0a660c7c3b7856c821319040a386fb05de3abc4218efb21261dbc583863e8013002c004404380ba26a43a689c4806b381452e8a71024a2942004c009008600d45a980cb9c0a24945b287971a6a032c1b08a1d127a285a065ca090be6098a05dc0010a3617cc6ed80f70852170c45a40358a36010c0048e050eee32f44b48967124a2d9459d87971a6a00d450480bb0be6170c07b403580860024702877712d22d943cb8cbd222e00d451440bb942a28045048a071da637c49e385830dde4e92049c0010fda0c7c0dc816505720afc3008409007204ec2d580cb116601ec90f40438012010c1ea877712d22d944928015012a024c1834095808a3782049c0091c0a1ddc4b48b650f2e249401a89f30872525a048d3770001010e616851b07aa002470281410f2e1ddc4b48925002a27fc01ac0091c0a27dc4f983690eee259c59d8969124a041c2f980f71ece406c0218c491cb600ea00ace0502821e5c0838a0d141217cc7b38014801b00042aa92b11fbe00d429840098eee25a45b2809100121a0c23c4009801a002c3bb896916ca02444b38b3b002602543b78093017628545008a0f14062814504938d278e002205dc77712d22d9405d8a2914fa10c453240bb8eee25a45b2884712ce2cec49280bb0e661e5c88b8f831f52041c50e8a171432147404b40bb913202ec52f949303c2287205dc697146a288c0a180ba812b0034005877712d22d9404889671676249400981db0ede024c0b591b30211024e0008db90016080409c8509012653144ff8df10b1e1cda049c00113fe438445a86d504421122048c00b001a1ddc4b3896916ca06040bb80010126002c006877712d22d9404a86830f2e0d743ca81810a364ddc0b385c313d20da40d7809114fa273406a89b081230004005800d0eee25a45b280950d061e540c080930f2e0d749bb81670b86146c4f48369035e12b424f81071eee25bc4aa89f90e521b5414382130a6e126c02b93ed02de0242049c00100ba002c006877712d22d9404a86830f2a1e5c08389250302259c00981db00f204240498a7d14ca28ec02283c70335042602e87950f2e041c5078a0314120f1c074c439033502560c0800b001a1ddc4b3896916ca05dc0098181001600343bb8967167625bc4aa896916ca146c04a81890daa27cc4fc8ccd0d2e3cbc06287970952041c77c85c32a2a27fa04ac001012a004a029c001063e15740b2805301d10386000809582720fe2017c58f0e8d0036000817d00161c84017877712d202540098b65021206040cc86830f2e0f341ae8661001a27fc19c819705fa163c325400d800236a4aa2816100f60454070800d0fee0c02070cda901c200e437d846b1066074414a87450c7d0666009817d005e1bec6dc867b22de05fc2ba800b02fa0c820bfc001253e19e4249867b02fe00a412d822927ed05fe94f80e129a220ca084c00b03d20874055409582fa1ddc4b38b3b00261bec0058def012900be000817d0026002c324804f02fe1dbc017877912ce2cec6f8858f032a1a0c6d4897b06ba15d49fa81090ad61d1a0cac6fb1b7219e494f8fb5074e1c240e78e19007105fe00086fb02fe36a435780810a6e426c2ee84211df61c220bfc0010ede1bec33c867b253e3ed41d3870927da073c1c88efa82fb002c3308013030203740ca817d1b5205fc4ff856b0ef60f5439081970b1e01a43f6870682fb00040c0801301ba06543bd8969168e1bec390800b0cc219e433d929f092645bc586817d0602015c04281991e52065a0ccc04505e5065e3bd896713d22cec4b788d1002618a43d88ba10f1a26d44cc83b91c86235a0cac0010302004c06e831d0c920b043e28b0d030e1abc0ca8017259a474477d8aff093619620cac0010ef20b041ea800b037201a20c3c6fb0559037600086fb030e06243568da90d5e2c34040910507da551429b87ed2436058c2ee800d046a037442e4189800204e433d929f22de2c3c040809f27d9061e00086fb00f20ab20c0c76f002505fe882800082fb0004586831f06062adc03d809e82f309d441e40b38d2e0902048c77712d22d943cb892512e221244b38b3b197a27a44f789f911f226644da89f316c63ea407b83f10bea079c04880b282ef27a40b5c09313fd05a647c870b13d9059e3bb896916ca27fc4fc8291197a1e5c08389e90eee259c59d896916ca27bc7c18fa900fa021c4f84139804e04e20a4cfd312f5051e6388000825320cc964412784ea25ea091c5ab1bbd047e9d78a14823b1fb40ae891482270654811402f8ef225a45b280ab0d06259c59d811312e6204428681e9002608bc37d8753009e0a5c6f88e13005d044e0d48a14821f1de4034c9ff00d227c2085c779020b25a45b295810281004e005801282031ddc5b393ce81eb11c4529406fa576000200ac05d14120644811401380e627fc4fa80f5002614343f480150c0a2d040378a0e81f74d842f540f593fe27d43b880f50b8614ec07d80f50026143400a86a9164e03f62d2853b0b863b4c6f88b8f0daa1bcc94f867b0cf220142498499022e00e49338225167103ee00980150c0a1ddc4b7896712662cec0fe94a5291e03ec50640f593fe004c07a850d03d20054302877712ce2cec83787af0daa1f7c57580fb80de288207aca0b143e555c52783610f7e42bc8df401380e6)) (q (ReplayFast.packedGroup 6 0x27b44b4896f12ce17c402c40ab8002531440e4097879227fa017c001001201cc40e8a8d060a025c2ae80ab0c9e06c47db85d906062c24341835d02c200bc06640ab812e01cc4f5877513d227d44b4896716ca2cec88b87650d0603f204dd4c50001025e03980970135027e08692c8813709d4137915a812f0024032881c80e30c544dd40618fd628a200fc073000201c4030801f0fda00241828e0913fe059400c80938106248c2068b0d075614146238c008107000435a82b91c5a024c87888b280ef0004586931503424f9c14991dc80e3000400f80bf00e201dc00489ff058201843f68305002e1dd4098896912de24945b289330f2e0d740d0872302ba4f9c1e98baf05260b64171818b1a461844981407780020b043f680170262030c2d580b680e3000405f82c100c2007c3f68009060a1ad448f86f707560d7458685051166163c2d580b701910186000801f0fda002418280611c1215740b2801901a6026c21e82b900e2103a025c04b01ed01c65a68b0c80c3000405f801f00120c142d28061016a005c06189ff0002007c00b8131017e0b043f68009060a1dd44b4896716ca2cec3cb835d0bd61c8c0ae83ab27ce0f4c3d78baf05260b64171818b1a4620a464891a880c3000438f86f6803f1dc44ff89f101060024704877512d22d9403289e91f12018430289671676029c1ea8721203602242cb80711d6e1e5400f869313ed007e3ca801f0f3101c600080091c120c1407940618eea259c59d896f126625a44f48061149e29340388a5880c3000404180091c121dd44b4865b16ca01944b38b3b014e27a41ea89ff0112163c2cb806100ee1b542b99105092600a46d482bf06f501de4f980770f5d020e00089e9017e1dd404189fe8113259c59d826f011101de2cb836c80c338147c481410f2e09ccacf858306d2406c00840498002191435c40138dde1eba008cc491c821eca004c07300160022006c049000100260098009001a01843bb8967167625bc4aa896916ca004410080970e6601dc3ca8797023e170c083809f1a6a095c36c9037192a4b9c062812b22223e9c01d8804813f1dbc6f8858f0ae600042498ccf281617ac2f28157260e15aa04bc0010012004c34180ad00c21ddc4b98811002214340bc4061802201840934077802230b405540618012003400980110d063374a0583a280a707a42d98226809301fc88e82788087000432281b108b202040a4400d985a00340298049002208b439987971a6a1b6492c400d80a6012400893ad278a1ddc4b4896716ca2cec1f58793001a01843df8ecb1aa1003600080130012012402980110d0602b43bb896916ca0fac3c993c5275a259c59d826112e62044a62800d2afe000c03e859b00861a1c02ac02b1389010e0218a711446271c34a81430295014e0008011001214344ff80530d063f6c04085370c3a0522029c0010026002400880ad027236e40be87770886259c59d876f0f5e37c423586d50b1e19ec0b8863f0c3605fc2ba40498002004c0048641028e042460d8029010214dc221877912d22d9409481ab223a3aa41ae86830f2d00460058010808305942d2855d00a6179c66785768077143c04b40118246004c3bb896713f225a45b280110ede27a44ff8b3b13de01f40b44011800200ec2e181230012004c301851b002253143bb896916ca01043418cbd0f2e012425e809e80930004091800b0012004c30180410d0632f43bb896916ca1e5c01d94c50b86146c298855500920da403b4049942a283c4db899b00562812020c0010076531400480130246180c3bb896916ca00442e1851b10260154020804903f232f43cb8445013f00a411f8077835e26d44cc80d513f1015600085370a66186c58840498026002401d801102460124a2b404180024fb403b89211e76080c17b82f9091e010463340498002204c09c817d005201dc114863d00a9010e34e869314e100ee00081230012004c301877712ce2cec4b7895512d22d9428d83d5001627fc0c08cbd0f2e0d74083809f0086185c30c8537009202047ed89f11bd616642c185c70b2e00ec1b4824b18e6283a01dc05d12e221244b38b3b0075010e000805d013e048c00480130c061ddc4b38181197a25a45b28797020e0d7400589ff12e2212459d851b07aa04940d5911d0c46012404084bd08b208244f880431bd504960008125097a110c30e8cb2824b00043b788b4813f000402e81230012004c301877712ce060465e896916ca1e5c083835d001627fc4b888491676146c1ea809f024a05bc0d581f9223a0124222808113e237ac01480438b32160c2e38597047e00ee40f8c49204620ec413803b0dde010a0b7c00100ee14dc0b788b483031a0c04f945682df00049f68203091e0972092c0010c42187c47e81b303561114092409f800204e4586816f02fa01dc88e863d0102027c02a417d8002080c29b416f8002188447e833f035604969f6876f07be0fb2091c009002604940be811d8002048c36581630fda0e4c3b781670032024c08e860100720ae420583ab0f76163c3bc896716761ec40b7417d824a004c3b581778ef20f543b7806882df1dac4ff41238c82187ca05812282d70eac20d41238c82187c0a387ed11ca16ac0ae81230dd600a20b3c0010c821ae2092c013001200f60008c1b161a19040a380290102) (ReplayFast.packedGroup 6 0x18340c7900680d32a3403480711c0a040a00dc01b143501a63ba896912ce2cec4b7893316ca285c4dd8a2f006a28b45188afb166a472c04680690dfd012e039806d13fe000400480771c0a53142e181db0032012c804877512d2259c4928b6516762fbc0a0876f00f201f450e8a5d147e1dcc1b9850f20721cb203ec05d0b0e402408380e880f328bc07880f68097000400480771c0a53142e18323009616942ae900906ba4f5c2ba84250aa60bec17e80b9035a2a1428285e680ef000407785790116124c0df404b9c0a40243ba896916ca05044b78933124a348c9818c3d009501b600c806d13fe01c403ac1050ee901c6004804500c30bd400040458eea259c59d800901de01141ac87fb06aa0eac5c883d10f5e15ec09d86d500c101b6000832300123f641ae90d1022238148044069a74a13ba030c49b0cea02ac0f2404580021dd44b48b6500120d7486881110f690066005804500020c7c004837f00320bf40508ab700c20594568820d199216bc01c406180020c7c004837f00320bf40508ab7119e123c2c8802705f6110421389ff03d60b1409a8159250a1dd401c840712ce119c244846507562bc2022c001003200241bf831f119e0bf40508ab708821af466e848f084e1dc42a78572803301cc4f980010032002465789ed0eea25a410c858900ba2d1c492937908720f54004833b13f21a5c8048edd0226066a00cc07300020024022800b063e32bc1bf801900c20102022c073000200241bf8caf063e1bdc02280418eea01044b4406182ca1fb40dc8c8508120efc21e808280832d945a3892507aa002419d804100ba05043da9319020e567c2f9819118da408a022c00105820dfc5af83c10fae5132020c00100120dfc07780eb15461f1c1d5818d180100260058008802b00048049147191900461ae9008801300240088015151900d60388a16805f288c18a89c6803f018413f8317037900560008009060a00543e8801100e6007c4fc89f30d2e04ca00ac01113fe007c4fc92d713e9004600480111c120054008801f014e27a44ff807313f200d44f6877512d2259c5b28b3b008227bc55a802e80830064020403580e627fc1ea89f10eea25a44b380e5011100be03e870a804b27fc13281e304ce164c1218118802b00440048e0900120c140088019002a00040b29136802b01cc00f877512ce2cec4b48b6513fe27a44f88f89203627e47d48f83010d004600f81db002a0044024802380ba27e44f6807313e61dd434b911b12d240242c48587124a03a2008c00100ba005400885c303b60f5400f80090a360c4c4ff807313e627a44fc86970eea25a44b7896722364024492895516760dac1b48fa91eee04f4398401583b60f5400f801500e627fc4fa89ed0eea25a44b7896716ca255459d93b713d23e1c41689f90dba02641e387af158635fc71f872e802b00440ed801f00120c144ff89f500d601b4a3c80150eea205c4b7893328f603444f74015800206c417f80810aaa4a2401383f88023008c0248023003e076c1ea807313e227cc3ba896912ce24945b28b3b0022005426789ec802b000403c80e08023007c4ff8f7f002a37ac7c48a992036165c00880348047007c4ff89f10eea259c59d93b70b2627bc000801f001227c4182807300d61dd44b48b65036200bc4f692fd22ae035c3418025004603fc312402f803e01cc03580af0ee9007e0008009060a007c0178a8d0fa20004004802f003e14344ff80450ede2a3440e807301360c143ba8c0112d2163c5b280cb032a1a0c6d4879700f60d7417e4045805e27fc00f876f07b900be0008097001200bc704804502ca1fb400c89ff060a024a022c02f00123824039801f012e0f54022877500d201ca022c03d0eea25a45b280dd05361e5c1ae8090805f000404b801f00120c1432482c1005e1fb4022801702621d643ad8b0100ee01e40ae856b1699011600087ed0582192435a891f0dee2c342828d87160204fc459402f803e059c004830500b2025c039802f13e215b402289ed0afe30140a087950d06061a022c0010e3600de1fc8000805f007c0b38073058200bc03a8e05008a00dc36a8b01167e0eac3c5835d180a1ed201bc037003e059c017809700ea01cc7028045013e12dc16480c9000200dc00f8167005e002418280970ace01d40398e05008a027c25b82c10c92361c02c8ab7125600040678401234d01160228a64813f00dc160801f0c921d5425c809f125a00241828059012e00bc2b38075004a059c05f81590186032600080731c0a0024182842708a209b4602814126ce4c62061c001156e477c06740bf8c9200e414581cf154a13648c18576806f000400f816700120c1403a80590c922c3401b94e902f500de0008b0d05821d54283803727ce08f4418815f212a00a203ac001058219240c387c51b522c349fa402f8002025c00f8009060a0164160864900f201d43aa8b01017e0004017843f116900be000807f23be00ba05fc00102b201fc58681ff0f1604dc08a4075800201fc05b81ff0a0e057c9f38074816f000425c88b481571e0c000409f8e0a14043aa40978ede007a022ca77008a501a02cc001039a2aea017d4f12851007e0008009060a007c546881d0a1a27fc0178097015601643278be303622a4458485d9013e0c0a02cc77513d227d44f789f32732))) (q (q (ReplayFast.packedGroup 6 0x40244b48967168e2d9459d8bef156a404c1e38aab01a201b400c877512d22d941e39009168e404c4928009067628744dc885f01b901b60298019147e286438b924f137a3334152896912de259c4b985870b122d944aa8b3b10224f1c64e8d0d0d161b8c264805ba6e607ca01ac02f0022011c04d85c30032285c01a89bb145e1ddc65e896912de2d944aa8797278e178c0d7402f8022011c04d800b00a6170c00c804b014e29f45118a35138e00bc5228775197a20fc804896912ce25cc2c4837316ca2cec55a88110076200c9b98773053202aa008c00b002202cc02d89ff00de1dd4287900912d2259c5a38b6516762fbc55a9013078e2aac068806c80df014c4f7405b808e026c4f64011801a01bc08c82910165003600589ff0096003400c8011034a02cc4da8a8d12de255406091211db23dca02bca311476038c519400d808e002403f856100ae003429c84450191015e023856100fe004402b8019151a1ddc29c896908522d943cb835d0262062c1f889f28023016c02b801080b7002c05e80470136014c02581e304ce1dd44b4896f124a234449980e1120a016c39f40e18032012c3ba896916ca0f1c02b9009168e404c4b38bef1676143c4058ab515560346345812e818705d402e40bd80ae014c00c804b14fa288c5348a450eea40244b4896f12ce0d741b9837512662cec09487730dfe297a02bc0bd0032015c0d28a8d001602cc34f89ff0183014c4b48b4712ce2cec5b2801900964edc4f689ef26da167428780670cc502f602b813d008e012c32e80b30d0e27dc08183a08167012c4fc4057827a1a0c029804b001201bc0868089020a0344312805708521104a05877501ee25a44b790d5168e24cc138903b0a5102ae42c815a80a70024025804700a602f400c80c3151a1ddc4b48b650f2e0d742ae800b0b4a02cc9eb8575040217a425b80e7020a00a406080930155030e05e80530023004409440bd80120064025804700a61a0c059c00b040216942ae93d70aea2b442f485e501ce12cc26b80c9020a00a401c80c10126088c070826880a71dbc09e4047827e006402380b300a61e544bf8b97034a01bc08c4053827e011c00c800b13fe014c34180ad0285011e0238c230167014cac040478096002c4ff800900a604fc341864701ea41ec032804d00a6012c02387750032006c1eb89ee80cb02cc98c405380fe0024029853700ca111430e80ce80cb01fc2998537024a110c0618109017a23c2029c0190096014c004800b00fe04fc032843b01da0524804835d026214dc8b78f6311220d1c2b94053827e012c004806f0232049c06480530c8e052424980ed0af10526341951d0c8d04fe09f80a882872a340a1413f827e0064546800b13fe01940a1c77712ce2cec4b48b650032012c4f589f113f227b413785b722421a2c8978086827f019409e804b001201bc0948089020a0d74068900922b61a0c12086250d0e502c220959f21aa03da09ec04b0067002c03540018066000209dcbe90001036e06d800082730aec00041378dc20002099c1a3000104c68b4800082572f8c00041298b220002093c7b9000104963b1800082471c6c00041218e46000208fc77f000104663e8800082270754000410d84660002085d01d0001042688e8000820b233c0004103867e000207fc459000103f69f6800081ef2adc00040ad815a0002079c669000103c66f3800081d307fc00040e58242000202ec05d2a4903864a0800081bb017481140d79bf2000206ac8b50001034e0d0800081a345e400040cfa7de0002066c8a30001032e91580008193434400040c39fb2000205fd0d3000102ee6b48000817320c400040818102000203fc07f000101ee03d8000815f2a8c00040ab86020002050c2fd0001027e1c3800081330e24000409786fe0002049c1b3000102260d8800080fb0c74000406f86460002025c00b0095014e00080110f71012e03989ff00020024025806f003201f43208c7101123aa466e80530356026ca05807725923f1c3ed408980021aa4365838901ce01ec88e8fba80fb1dc4004804b00de0064546877712ce2cec03e80890f5e1b54a2f8331005902262e18a8d0eee259c59d896f126614ec00483ab13ea02244fb956f13d61ba40958910811303bc7df802c80fb0064025806f151a1ddc4b9881112ce2cec4b48b6503d2019403e8b8f0f5e1b543ef882910e622249f98afb053e1cb44fb407d951a1ddc4b8891912ce2cec4b48b6513da27ac1d983b5225e27c413791811c92310c413825307b20f84624406f80020c8c037406d803227aa025c07313fe025c025806d00322a343bb896916ca0024044801900fa1dbc0494097813601b2049c019151a1de44b4896716ca24942e1800900ee38144bd8e0500f227cc00c89eb278e024659d89f713de023655a87730e5901f6546877912d22d94004807d011301dc0a0407d80ba2a343bc8969124a259c59d896f12662d945cb8009067601dc4f98e051a4627b47b390090322162481189f513ee2a2447a406d8096006403e877512d224945a38b6500da2a34038810a80db006453289cd14520fa4036407d80020024025801903d21dd44b4892516ca2a3495888b500fa3d8c10e85790f2e32f4077808393e602ec4fb407d80024ac43b8406d94b202341448a3b04fa3f848978c491dde) (ReplayFast.packedGroup 6 0x92c127856314ba0abc9738a5e802f002401d80db0d061e54045826e802b001c0ed80050045001e0038005001a005470481011c0a32f4008876f0065005600880070ede00140a28009002a08044ff80110ede00349dc8967167637ac2c780250ae615d49b08ccf0bd5005604b807d022600dc01a8123027214bc24784bf084e15cc11d80b6800f0024008876f000a003400380151c121ddc4b48b650f2e0d7400c82a903d6005c4ff40198012003419c80cd22de152c36d86810926039200bc009001a00ec06d80c7053a163c6d588bd1c0230044bb8d02802b0044004876f001a0054568808b2522028c1188133120e03f44784015802200340048005000e1dbc3ba896916ca1e5c1ae80d50ada0a1c10f8dab2521001e341814901b641ec07680c70af22e4424980f0800b0064702800d005e40243ba896916ca0504083892512ce2cec4b788d11272005439080090676001412a80210b8601e42c3801706e62b0c62488e110ee11340208095008a003401880391bb63fb42508006808b29740468a3e80830064702800d005e1dd44b4892516ca050480480210b8601e42c3810700120cec00a8005002e0dcc6248877158623844b8884912ce2cec4b788d112721c849eb8095090200e44d289c114ba2d3c2918b9b0632046c1ec87b280730034004833b1dba00c42f9866f15fa05cc61b4031935206dc4e24021803200bc03a400580323814008802f20121dd44b48b650282249449c896703b600142e18079012a1dbc0108373012100160838e0504be0a2498c91070be6093c7b38c4900ba1134002817305c1005e4dc8a1d002e2882017c0110032381400a800d0ede1dd440e900912d200c465e40259c0a003440e89f713e617cc0174021802a27aa00cc019002a013c004807700e1006600a80090032009200ac00d002a008401c8e0520121dd44b48b650282041c492896f10ea0f54004833b0082170c03c858701ba092c1278edd134a380c4e04041802a010201cc00d00223814804877512d22d940a081070012025c1ea833b00fa27b402c858701ba08fc6128085014100863ba8967167600e200ac0151c0a00843ba900912d22d940a080338eea25a4018c925010500863b78010802f061406e401581b20022008c00b002e348c7028011001a00c412a877b12d2259c59d80151a46381452d8a6514ba4dbc0108d6e802b0ce400a4031802e004400683d51c1227cc3bd8969124a2d946918e0500120cec65e900903223d9c08380dc802f005c035402d87c2018a00bc00900ee00cc004800d0062005c00883d5012e00ec0a68e2d1c12043a00bc00901de005c016809f04560d6200bc0170067004400682550eee25a45b28031006628ec4e68a6514de26c452c8a29051217c49ed912f0436449a019c031002201a2018c0090022007c012c11101de03241ac916f0199007e3b8801781d60022008c00b0022076c00680250066381469180310e42015c00f8017008a1ddc0808cbd19160dd41b9896912ce161c02e892516ca05d428e8886806300cc6918e05004a00440ed800d103a4ee465e8969124a2d1c5b2879713e600c4083851d08c2064464680c3203d011613f8a28806700cc0354031801a267c50b8a3b145e00c4518403380120094008807700c201144ff402580220f544f680251a463814004833b0eea40244b4892516ca24e40a085890b0e011a012c0090076004401983d50eea259c59d80390116009201cc009012e03bc0a680af0b1e05aa019c03300d638140088c23001227b403e8097001a15fc4f887ed01a616949eb8ad1026a058c2ba8039010a122c074404781ba06441228a5b14ca29749b7818280770ef4118810a80670024075806a805f00342b6802e802302a40058010802f297c52d8a6501c62972008c06b0022005a017c777065e25a200bcd23002e14ec017851b03b600349dc881d12d232f44f98b650f2e041c492861103223d9c02e88030a3205d445c40118022002200bc009012e01f408980350272005c00480f3006e044c04b800d016a123c6128d630ae6202405c4017806e1ab400b402f805e1c84019402f801600ba01ac0f3023d00c618b8030802f002406b800d012e01f41608113006e047c09c8f0b087e12440ec855f1992005c0908dd5042100be702868303b60034004801914d2297c4c8802f003e00c4511402f812e01f4089803701e6047c09c81932192031c21f8df480330024006807701ae044407780c9006e00a41aa808102d9004608880ef01921fec026400d80e6002c4ff8009008e00640258011151a003465e809b034a25a45b2879706ba00ec05985c312de255401a83c7020e00bc4b9881112ce2cec0298373158626d464e82a50dc6016c0fa4053867626e406e823f1ee600a402f8eca8077039c03d8161022900d60838a171376178c058400d816600bc023809b0096006400881a512d225cc4088b65151a0024005800d0b86029c341869d0d3e27b401a8a29160a4eb489782a500be547440180c9022e03b442c835502aa33ea01ac019008e026c0088a8d034a02cc4f6869f12d22d1c4b38b3b16ca01bc9b68067007500be00580b3006a00bc4ff403580a6011c04d804b003200440d2896912ce2cec5b28a8d00160cb44c886970d3e287451f912f0d1600ea017c035005e004403687750a1e)) (q (ReplayFast.packedGroup 5 0xc0008005001a2072002c009001a02ec704400393fe000c0038001001e1ddc4b38b3b00221dbc3bb8967167625a45b289eb13ee00144f7877313da44bc55a802280231dbc00680111bd6163c00982148023003400486410022306c0a38339019200a404080a0800727fc00380090ede0f54007877712de25544b48b65168e0cec001801513f227b41e389ef26da27dc6c586d9018a037200ac003000e000408e800702ee000e00380010ede0124007877712ce2cec4b7895512d22d9428d803d002a170c4fc8003002e01546c58cd90d0e1b6408380c51eee3ef200bc00f001a1ddc4b7895512d22d94abf89a9101e32f43cb8ef1018a06ba001c77712de21d44aa896916ca00344d08003148626f465e87970db23bc406f81ae802b00344fc8015147a268c01589be802b003400a918500aa26a200ac0031d06290a007c9ff0002001c3bb80170ede0034004800f0032007c19c80150036017c064802901ce008200dc9711232259c59d896916ca2d1c5cb89f900361a2c890801d20222bec016814f010d006e00d8a16803f02b43598fdb0192039c5e340198012003400c8339002a007c04c8081026d007e7ed80ff005218e401f401980861a0c056400f8c8204ac354807703d2003a00bc0070012000406d86b31fb6005c07381f6800f001c00c80510032001c3bb896f126625544b4893916ca002419d8a6f275a29dc53e891d197a1e5c55e818319be031443e401993fe001c3bb89671676000400493b70b1e27e400c801707562d044fa401989261acc07c8192802f03249c540138aea15cc6678016800f1dc400980070002006400f89fe8047209c54d812d197a25ec2c38852803f1ddc4b38b3b12d22d94ab7858f13d644bc4fb800513ea259c59d896f126625a42fc86e70149006600486a91e160132009c771002627b200ac027012602fa009c007001a023c4ff89eb13e227d4006877712e225cc408891912ce2cec4b48b65172e26642e7917d02a22bec227802c80230224327813b03ae1b2c04080ce800f007c4ff89f50012000405d809c800b0ecc009400180e6002c00680070eea25a45b28011000a4f3c1ae80150012006400040218ff638b42ba4017840203ea008c015001a0044003877512d22d94002801706720084804879506ba0024011826f011608c43fd85710a81008e004800d0aea031c2b9808520f6124c06581528043005400b800d000a001c12a801100121a0c0a4907b01da0084621835d1b5620bc9e440178022001c3ba896916ca005a010c08b00c900660028011000e1dd44b4892512de25545b2800906760f544f68017279e0504083858701ba) (ReplayFast.packedGroup 0 0x426800b00e6)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h27 h44 h45 h52 h58 h59 h61 h64 h91 h100 h105 h110 h122 h123 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u36 := (R (R (R Z4065 u27 27) u91 91) u100 100)
  have u109 := (R (R (R Z4068 u27 27) u45 45) u91 91)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3321,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z993,Z4077,Z993,Z993⟩,Z1629,(R u57 Z2506 57)⟩,⟨⟨Z466,Z3545,Z466,Z466⟩,⟨(R u71 Z1139 71),Z4166,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1852,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u6 Z648 6),Z3746,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1320 u89 89) u122 122),Z2040,Z2836⟩,⟨⟨Z814,Z3877,Z814,Z814⟩,Z1509,Z2342,(R u123 Z3084 123)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3376,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R Z1028 u5 5),Z4097,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u65 Z1670 65),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3596,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,Z1176,(R u6 Z1912 6),Z2770⟩,⟨⟨(R u7 Z697 7),Z3773,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1414,Z2126,Z2859⟩,⟨⟨Z872,Z4022,Z872,Z872⟩,Z1529,(R Z2406 u45 45),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3425,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1060 6),Z4126,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1725,Z2674⟩,⟨⟨Z565,Z3633,Z565,Z565⟩,Z1207,Z1958,Z2793⟩,⟨⟨Z735,Z3811,Z735,Z735⟩,Z1439,(R (R Z2191 u44 44) u59 59),Z2896⟩,⟨⟨Z902,Z4041,Z902,Z902⟩,Z1564,Z2433,Z3247⟩⟩,⟨⟨⟨Z433,Z3488,Z433,Z433⟩,⟨(R u70 Z1099 70),Z4150,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1763,Z2700⟩,⟨⟨(R u109 Z610 109),Z3690,(R u109 Z610 109),(R u109 Z610 109)⟩,Z1280,(R u71 Z1999 71),Z2813⟩,⟨⟨Z778,Z3840,Z778,Z778⟩,Z1485,Z2262,(R u57 Z2928 57)⟩,⟨⟨Z956,Z4059,Z956,Z956⟩,Z1601,Z2478,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3331,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z998,Z4083,Z998,Z998⟩,Z1636,Z2548⟩,⟨⟨(R Z472 u66 66),Z3563,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u71 Z1148 71),Z1879,Z2756⟩,⟨⟨(R u70 Z661 70),Z3754,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1387,(R (R Z2060 u72 72) u100 100),Z2840⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3881,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1513,Z2348,(R u123 Z3088 123)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3384,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1037,Z4101,Z1037,Z1037⟩,Z1693,Z2594⟩,⟨⟨Z528,Z3610,Z528,Z528⟩,(R Z1186 u8 8),(R u6 Z1920 6),Z2780⟩,⟨⟨(R u7 Z704 7),Z3780,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1418,(R (R Z2141 u44 44) u58 58),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z878,Z4027,Z878,Z878⟩,Z1533,(R u109 Z2411 109),Z3211⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3437,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1069 6),Z4130,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1742 u66 66) u100 100),Z2680⟩,⟨⟨Z572,Z3645,Z572,Z572⟩,(R Z1215 u72 72),(R u7 Z1968 7),Z2800⟩,⟨⟨Z749,Z3818,Z749,Z749⟩,(R Z1453 u61 61),(R Z2196 u59 59),Z2901⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4045,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1576,Z2444,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3498,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨Z1105,Z4154,Z1105,Z1105⟩,Z1786,(R Z2721 u61 61)⟩,⟨⟨Z618,Z3707,Z618,Z618⟩,(R Z1291 u58 58),(R u71 Z2004 71),Z2818⟩,⟨⟨(R Z787 u72 72),Z3859,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1490,(R Z2271 u100 100),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z965,(R (R Z4063 u27 27) u91 91),Z965,Z965⟩,(R Z1613 u64 64),(R Z2484 u110 110),Z3308⟩⟩⟩,⟨⟨⟨⟨Z141,Z3339,Z141,Z141⟩,⟨Z1002,Z4087,Z1002,Z1002⟩,(R u1 Z1644 1),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z481,Z3569,Z481,Z481⟩,(R u71 Z1155 71),Z1884,Z2760⟩,⟨⟨(R u70 Z673 70),Z3758,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1391,(R u57 Z2072 57),Z2845⟩,⟨⟨Z854,Z3885,Z854,Z854⟩,Z1518,Z2387,Z3158⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3390,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1045,Z4117,Z1045,Z1045⟩,Z1699,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R Z550 u44 44),Z3615,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1191,(R u6 Z1925 6),Z2784⟩,⟨⟨(R u71 Z720 71),Z3787,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1422 u91 91),(R (R (R Z2164 u105 105) u110 110) u122 122),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z886,Z4031,Z886,Z886⟩,Z1538,Z2415,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3446,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1076 6),Z4142,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1746,Z2688⟩,⟨⟨Z577,Z3656,Z577,Z577⟩,(R u57 Z1234 57),(R u7 Z1976 7),Z2804⟩,⟨⟨Z758,Z3827,Z758,Z758⟩,Z1468,(R u123 Z2215 123),Z2906⟩,⟨⟨Z937,Z4049,Z937,Z937⟩,(R Z1585 u91 91),(R (R Z2460 u44 44) u64 64),Z3294⟩⟩,⟨⟨⟨Z450,Z3509,Z450,Z450⟩,⟨(R u7 Z1118 7),Z4158,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1797 u67 67) u100 100),(R Z2726 u61 61)⟩,⟨⟨(R Z627 u69 69),Z3713,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1295 u58 58),(R u36 Z2017 36),Z2823⟩,⟨⟨(R u1 Z795 1),Z3863,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1494,(R u109 Z2317 109),(R u123 (R Z3050 u91 91) 123)⟩,⟨⟨(R Z977 u52 52),(R (R Z4069 u27 27) u91 91),(R Z977 u52 52),(R Z977 u52 52)⟩,Z1618,(R u57 Z2490 57),Z3312⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3353,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z1019,Z4092,Z1019,Z1019⟩,(R u1 Z1653 1),Z2580⟩,⟨⟨Z504,Z3589,Z504,Z504⟩,Z1168,(R u109 Z1892 109),Z2765⟩,⟨⟨(R u7 Z688 7),Z3762,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1395,(R Z2086 u45 45),Z2854⟩,⟨⟨Z863,(R (R Z4017 u27 27) u91 91),Z863,Z863⟩,Z1523,Z2392,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3413,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z1054 u69 69),Z4121,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u36 Z1707 36),(R u123 Z2625 123)⟩,⟨⟨Z554,Z3620,Z554,Z554⟩,Z1198,(R u70 Z1944 70),Z2788⟩,⟨⟨(R u71 Z727 71),Z3803,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1426 u91 91),(R (R Z2169 u110 110) u122 122),Z2890⟩,⟨⟨(R Z895 u66 66),Z4035,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1550,(R u109 Z2420 109),(R u123 Z3242 123)⟩⟩,⟨⟨⟨Z424,Z3472,Z424,Z424⟩,⟨(R u70 Z1091 70),Z4146,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u36 Z1751 36),(R Z2696 u100 100)⟩,⟨⟨Z592,Z3663,Z592,Z592⟩,Z1270,(R u71 Z1991 71),Z2808⟩,⟨⟨Z771,Z3833,Z771,Z771⟩,(R (R Z1479 u89 89) u125 125),Z2253,Z2910⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4055,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1590,Z2468,Z3300⟩⟩,⟨⟨⟨Z457,Z3519,Z457,Z457⟩,⟨(R u7 Z1126 7),Z4162,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R u36 Z1821 36) u44 44),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u6 Z641 6),Z3721,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1312,Z2025,Z2832⟩,⟨⟨(R u1 Z804 1),Z3873,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1500,(R (R (R u109 (R Z2327 u105 105) 109) u110 110) u125 125),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z986,(R (R Z4073 u27 27) u91 91),Z986,Z986⟩,Z1624,(R u57 Z2499 57),Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3323,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z995,Z4079,Z995,Z995⟩,Z1632,Z2511⟩,⟨⟨(R Z468 u66 66),Z3546,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u71 Z1142 71),Z4167,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1858,Z2753⟩,⟨⟨(R u6 Z650 6),Z3749,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1321 u122 122),Z2045,Z2837⟩,⟨⟨(R u65 Z821 65),Z3878,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1510,Z2343,(R u123 Z3085 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3378,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1032,Z4098,Z1032,Z1032⟩,(R u65 Z1673 65),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3598,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,Z1178,(R u6 Z1914 6),Z2771⟩,⟨⟨(R u7 Z700 7),Z3775,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1415,Z2135,Z2862⟩,⟨⟨Z873,Z4024,Z873,Z873⟩,Z1530,(R Z2408 u45 45),(R (R Z3208 u110 110) u125 125)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3427,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1063 6),Z4127,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1727,Z2675⟩,⟨⟨Z566,Z3635,Z566,Z566⟩,(R Z1210 u72 72),(R u7 Z1962 7),Z2794⟩,⟨⟨Z739,Z3813,Z739,Z739⟩,(R Z1450 u61 61),(R (R Z2193 u44 44) u59 59),Z2897⟩,⟨⟨Z905,Z4042,Z905,Z905⟩,Z1569,Z2435,(R u123 Z3254 123)⟩⟩,⟨⟨⟨Z434,Z3489,Z434,Z434⟩,⟨(R u70 Z1100 70),Z4151,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1772 u3 3),Z2704⟩,⟨⟨Z612,Z3696,Z612,Z612⟩,Z1281,(R u71 Z2000 71),Z2814⟩,⟨⟨Z781,Z3841,Z781,Z781⟩,Z1486,Z2265,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z957,Z4060,Z957,Z957⟩,(R Z1609 u64 64),Z2479,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3333,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z999,Z4084,Z999,Z999⟩,Z1637,Z2551⟩,⟨⟨(R Z473 u66 66),Z3564,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u71 Z1150 71),(R u109 Z1880 109),Z2757⟩,⟨⟨(R u70 Z664 70),Z3755,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1388,(R (R Z2062 u72 72) u100 100),Z2841⟩,⟨⟨Z845,Z3882,Z845,Z845⟩,Z1514,(R Z2351 u45 45),Z3095⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3385,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1039,Z4113,Z1039,Z1039⟩,(R u36 Z1695 36),Z2606⟩,⟨⟨Z529,Z3611,Z529,Z529⟩,(R Z1187 u8 8),(R u6 Z1921 6),Z2781⟩,⟨⟨(R u7 Z706 7),Z3782,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1419,(R Z2142 u58 58),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z880,Z4028,Z880,Z880⟩,Z1534,(R u109 Z2412 109),Z3231⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3441,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1071 6),Z4131,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1743 u66 66) u100 100),Z2682⟩,⟨⟨Z574,Z3652,Z574,Z574⟩,(R u57 Z1223 57),(R u7 Z1971 7),Z2801⟩,⟨⟨Z751,Z3823,Z751,Z751⟩,(R Z1454 u61 61),Z2201,Z2902⟩,⟨⟨Z925,Z4046,Z925,Z925⟩,(R Z1581 u91 91),Z2450,Z3291⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3500,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨Z1110,Z4155,Z1110,Z1110⟩,(R (R Z1794 u67 67) u100 100),(R Z2722 u61 61)⟩,⟨⟨(R u109 Z619 109),Z3708,(R u109 Z619 109),(R u109 Z619 109)⟩,(R Z1292 u58 58),Z2005,Z2819⟩,⟨⟨(R Z789 u72 72),Z3860,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1491,(R Z2273 u100 100),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R Z973 u52 52),(R (R Z4064 u27 27) u91 91),(R Z973 u52 52),(R Z973 u52 52)⟩,Z1614,(R Z2485 u110 110),Z3309⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z3341,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1003,Z4088,Z1003,Z1003⟩,(R u1 Z1647 1),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3570,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,(R u71 Z1156 71),(R u109 Z1886 109),Z2761⟩,⟨⟨(R u70 Z676 70),Z3759,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1392,(R u57 Z2074 57),Z2846⟩,⟨⟨Z856,Z3886,Z856,Z856⟩,Z1519,Z2388,Z3178⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3403,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1048,Z4118,Z1048,Z1048⟩,Z1701,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R Z551 u44 44),Z3616,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1193,(R u70 Z1935 70),Z2785⟩,⟨⟨(R u71 Z721 71),Z3789,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1423 u91 91),(R (R (R Z2166 u105 105) u110 110) u122 122),Z2886⟩,⟨⟨Z889,Z4032,Z889,Z889⟩,Z1543,Z2416,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3469,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1077 6),Z4143,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u36 Z1747 36),Z2691⟩,⟨⟨Z578,Z3658,Z578,Z578⟩,(R u57 Z1235 57),(R u7 Z1977 7),Z2805⟩,⟨⟨(R Z760 u8 8),Z3828,(R Z760 u8 8),(R Z760 u8 8)⟩,(R (R Z1476 u89 89) u125 125),(R Z2218 u105 105),Z2907⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4050,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,(R Z1586 u91 91),(R (R Z2461 u44 44) u64 64),Z3295⟩⟩,⟨⟨⟨Z451,Z3510,Z451,Z451⟩,⟨(R u7 Z1120 7),Z4159,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u36 Z1800 36),Z2729⟩,⟨⟨Z633,Z3716,Z633,Z633⟩,Z1306,Z2019,Z2824⟩,⟨⟨(R u1 Z798 1),Z3864,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1496,(R (R (R u109 (R Z2323 u105 105) 109) u110 110) u125 125),Z3052⟩,⟨⟨Z981,(R (R Z4070 u27 27) u91 91),Z981,Z981⟩,Z1620,(R u57 Z2493 57),Z3313⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3372,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1022,Z4094,Z1022,Z1022⟩,(R u1 Z1655 1),Z2583⟩,⟨⟨Z507,Z3591,Z507,Z507⟩,Z1170,(R u109 Z1895 109),Z2766⟩,⟨⟨(R u7 Z691 7),Z3763,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1400 u27 27),Z2117,Z2855⟩,⟨⟨(R Z866 u2 2),Z4018,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1525,Z2399,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨Z368,Z3415,Z368,Z368⟩,⟨(R Z1055 u69 69),Z4122,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1710,(R u123 Z2628 123)⟩,⟨⟨Z562,Z3623,Z562,Z562⟩,Z1200,(R u70 Z1947 70),Z2790⟩,⟨⟨(R u71 Z729 71),Z3805,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1428,Z2170,Z2891⟩,⟨⟨(R Z896 u66 66),Z4037,(R Z896 u66 66),(R Z896 u66 66)⟩,(R Z1555 u27 27),(R u109 Z2421 109),(R u123 Z3243 123)⟩⟩,⟨⟨⟨Z425,Z3473,Z425,Z425⟩,⟨(R u70 Z1093 70),Z4147,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u36 Z1752 36),(R Z2697 u100 100)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3668,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1274,(R u71 Z1993 71),Z2810⟩,⟨⟨Z772,Z3835,Z772,Z772⟩,(R (R Z1480 u89 89) u125 125),Z2255,Z2911⟩,⟨⟨Z951,Z4056,Z951,Z951⟩,Z1593,Z2469,Z3301⟩⟩,⟨⟨⟨Z459,Z3521,Z459,Z459⟩,⟨(R u7 Z1127 7),Z4163,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R (R u36 Z1823 36) u44 44) u52 52),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u6 Z642 6),Z3722,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1317 u89 89) u122 122),(R u36 Z2028 36),Z2833⟩,⟨⟨(R u1 Z806 1),Z3874,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1502,(R (R u109 (R Z2328 u105 105) 109) u125 125),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z987,(R (R Z4074 u27 27) u91 91),Z987,Z987⟩,Z1626,(R u57 Z2502 57),Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3324,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z996,Z4080,Z996,Z996⟩,Z1634,Z2541⟩,⟨⟨(R Z469 u66 66),Z3550,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u71 Z1144 71),(R (R Z1874 u5 5) u45 45),Z2754⟩,⟨⟨(R u6 Z651 6),Z3750,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1375,Z2051,Z2838⟩,⟨⟨(R u65 Z824 65),Z3879,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1511,Z2345,(R u123 Z3086 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3380,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1034,Z4099,Z1034,Z1034⟩,(R u65 Z1679 65),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3602,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,Z1181,(R u6 Z1915 6),Z2776⟩,⟨⟨(R u7 Z701 7),Z3776,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1416,(R (R Z2138 u44 44) u58 58),Z2863⟩,⟨⟨Z875,Z4025,Z875,Z875⟩,Z1531,(R u109 Z2409 109),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3433,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1065 6),Z4128,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1736,Z2677⟩,⟨⟨Z568,Z3642,Z568,Z568⟩,(R Z1212 u72 72),(R u7 Z1965 7),Z2796⟩,⟨⟨Z745,Z3816,Z745,Z745⟩,(R Z1451 u61 61),(R (R Z2194 u44 44) u59 59),Z2898⟩,⟨⟨Z911,Z4043,Z911,Z911⟩,Z1570,Z2437,(R u123 Z3255 123)⟩⟩,⟨⟨⟨Z437,Z3491,Z437,Z437⟩,⟨(R u70 Z1102 70),Z4152,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1783,Z2707⟩,⟨⟨(R u109 Z613 109),Z3699,(R u109 Z613 109),(R u109 Z613 109)⟩,Z1283,(R u71 Z2002 71),Z2815⟩,⟨⟨Z784,Z3854,Z784,Z784⟩,Z1487,Z2268,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z962,Z4061,Z962,Z962⟩,(R Z1610 u64 64),(R Z2482 u110 110),Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3335,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1000,Z4085,Z1000,Z1000⟩,Z1638,Z2560⟩,⟨⟨Z474,Z3566,Z474,Z474⟩,(R u71 Z1152 71),Z1881,Z2758⟩,⟨⟨(R u70 Z667 70),Z3756,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1389,(R (R Z2063 u72 72) u100 100),Z2843⟩,⟨⟨Z847,Z3883,Z847,Z847⟩,Z1516,(R Z2353 u45 45),Z3098⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3386,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1041,Z4115,Z1041,Z1041⟩,(R u36 Z1696 36),Z2607⟩,⟨⟨Z532,Z3613,Z532,Z532⟩,(R Z1189 u8 8),(R u6 Z1923 6),Z2782⟩,⟨⟨(R u71 Z714 71),Z3784,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1420,(R (R Z2143 u44 44) u58 58),(R Z2883 u64 64)⟩,⟨⟨Z882,Z4029,Z882,Z882⟩,Z1536,Z2413,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z391,Z3443,Z391,Z391⟩,⟨(R u6 Z1073 6),Z4140,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1744 u66 66),Z2684⟩,⟨⟨Z575,Z3653,Z575,Z575⟩,(R u57 Z1225 57),(R u7 Z1973 7),Z2802⟩,⟨⟨Z752,Z3824,Z752,Z752⟩,Z1457,(R u123 Z2202 123),Z2903⟩,⟨⟨Z928,Z4047,Z928,Z928⟩,(R Z1582 u91 91),(R (R Z2456 u44 44) u64 64),Z3292⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3501,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u7 Z1113 7),Z4156,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R (R Z1795 u67 67) u100 100),(R Z2724 u61 61)⟩,⟨⟨(R u109 Z622 109),Z3710,(R u109 Z622 109),(R u109 Z622 109)⟩,(R Z1293 u58 58),Z2011,Z2820⟩,⟨⟨(R Z790 u72 72),Z3861,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1492,(R Z2274 u100 100),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R Z975 u52 52),(R (R Z4066 u27 27) u91 91),(R Z975 u52 52),(R Z975 u52 52)⟩,Z1616,Z2486,Z3310⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3351,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z1004,Z4089,Z1004,Z1004⟩,(R u1 Z1649 1),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3583,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,Z1158,(R u109 Z1889 109),Z2762⟩,⟨⟨(R Z682 u110 110),Z3760,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1393,(R u57 Z2078 57),Z2847⟩,⟨⟨Z858,Z4015,Z858,Z858⟩,Z1520,Z2389,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3408,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1051 u69 69),Z4119,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u36 Z1704 36),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z552 u44 44),Z3617,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1194,(R u70 Z1938 70),Z2786⟩,⟨⟨(R u71 Z723 71),Z3791,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1424 u91 91),(R (R Z2167 u105 105) u122 122),Z2887⟩,⟨⟨(R Z892 u66 66),(R (R Z4033 u27 27) u91 91),(R Z892 u66 66),(R Z892 u66 66)⟩,Z1544,Z2418,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3470,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1086 70),Z4144,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u36 Z1748 36),(R Z2694 u100 100)⟩,⟨⟨Z579,Z3660,Z579,Z579⟩,(R Z1237 u27 27),(R u7 Z1978 7),Z2806⟩,⟨⟨(R Z761 u8 8),Z3829,(R Z761 u8 8),(R Z761 u8 8)⟩,(R (R Z1477 u89 89) u125 125),Z2250,Z2908⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z4052,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1587,Z2466,Z3298⟩⟩,⟨⟨⟨Z453,Z3512,Z453,Z453⟩,⟨(R u7 Z1122 7),Z4160,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u36 Z1806 36),Z2736⟩,⟨⟨(R u6 Z635 6),Z3718,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1307,(R u36 Z2022 36),Z2829⟩,⟨⟨(R u1 Z800 1),Z3866,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1497,(R (R (R u109 (R Z2325 u105 105) 109) u110 110) u125 125),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z983,(R (R Z4071 u27 27) u91 91),Z983,Z983⟩,Z1621,(R u57 Z2496 57),Z3315⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3373,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1025 u5 5),Z4095,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1656 1),Z2586⟩,⟨⟨Z513,Z3593,Z513,Z513⟩,Z1172,(R Z1901 u69 69),Z2767⟩,⟨⟨(R u7 Z694 7),Z3765,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1412,Z2122,Z2857⟩,⟨⟨(R Z868 u2 2),Z4019,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1526,Z2401,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3417,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1056 u69 69),Z4124,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1718 u2 2),(R u123 Z2629 123)⟩,⟨⟨Z563,Z3627,Z563,Z563⟩,Z1202,(R u70 Z1950 70),Z2791⟩,⟨⟨(R u71 Z730 71),Z3806,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1430,Z2181,Z2892⟩,⟨⟨(R Z897 u66 66),Z4038,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1562,(R u109 Z2422 109),(R u123 Z3244 123)⟩⟩,⟨⟨⟨Z427,Z3475,Z427,Z427⟩,⟨(R u70 Z1095 70),Z4148,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u36 Z1754 36),(R Z2698 u100 100)⟩,⟨⟨Z607,Z3670,Z607,Z607⟩,Z1275,(R u71 Z1994 71),Z2811⟩,⟨⟨Z775,Z3837,Z775,Z775⟩,Z1481,Z2256,(R u57 Z2926 57)⟩,⟨⟨Z952,Z4057,Z952,Z952⟩,Z1595,Z2470,Z3302⟩⟩,⟨⟨⟨Z460,Z3522,Z460,Z460⟩,⟨(R u7 Z1129 7),Z4164,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R (R u36 Z1824 36) u44 44) u52 52),(R Z2750 u125 125)⟩,⟨⟨(R u6 Z644 6),Z3742,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1318 u89 89) u122 122),(R Z2035 u8 8),Z2834⟩,⟨⟨(R u1 Z809 1),Z3875,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1505,Z2340,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z990,(R (R Z4075 u27 27) u91 91),Z990,Z990⟩,Z1627,(R u57 Z2503 57),Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3328,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z997,Z4082,Z997,Z997⟩,Z1635,Z2547⟩,⟨⟨(R Z471 u66 66),Z3557,(R Z471 u66 66),(R Z471 u66 66)⟩,(R u71 Z1146 71),(R (R Z1876 u5 5) u45 45),Z2755⟩,⟨⟨(R u6 Z653 6),Z3752,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1386,(R (R Z2059 u72 72) u100 100),Z2839⟩,⟨⟨(R u65 Z830 65),Z3880,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1512,Z2346,(R u123 Z3087 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3382,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1035,Z4100,Z1035,Z1035⟩,(R (R Z1687 u105 105) u113 113),(R Z2593 u122 122)⟩,⟨⟨Z527,Z3606,Z527,Z527⟩,(R Z1184 u8 8),(R u6 Z1918 6),Z2777⟩,⟨⟨(R u7 Z703 7),Z3778,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1417,(R (R Z2140 u44 44) u58 58),Z2869⟩,⟨⟨Z876,Z4026,Z876,Z876⟩,Z1532,(R u109 Z2410 109),(R (R Z3210 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3434,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1067 6),Z4129,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R Z1741 u66 66) u100 100),Z2678⟩,⟨⟨Z569,Z3644,Z569,Z569⟩,(R Z1213 u72 72),(R u7 Z1967 7),Z2797⟩,⟨⟨Z746,Z3817,Z746,Z746⟩,(R Z1452 u61 61),(R (R Z2195 u44 44) u59 59),Z2899⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4044,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1575,Z2439,(R u123 Z3256 123)⟩⟩,⟨⟨⟨Z440,Z3495,Z440,Z440⟩,⟨(R u70 Z1103 70),Z4153,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1784,Z2713⟩,⟨⟨(R u109 Z616 109),Z3703,(R u109 Z616 109),(R u109 Z616 109)⟩,Z1286,(R u71 Z2003 71),Z2817⟩,⟨⟨(R Z786 u72 72),Z3858,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1488,(R Z2270 u100 100),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z963,Z4062,Z963,Z963⟩,(R Z1612 u64 64),(R Z2483 u110 110),Z3307⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3337,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1001,Z4086,Z1001,Z1001⟩,Z1639,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z478,Z3568,Z478,Z478⟩,(R u71 Z1153 71),(R u109 Z1883 109),Z2759⟩,⟨⟨(R u70 Z670 70),Z3757,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1390,(R u57 Z2067 57),Z2844⟩,⟨⟨Z849,Z3884,Z849,Z849⟩,Z1517,Z2382,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3388,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1043,Z4116,Z1043,Z1043⟩,Z1698,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z538,Z3614,Z538,Z538⟩,Z1190,(R u6 Z1924 6),Z2783⟩,⟨⟨(R u71 Z717 71),Z3786,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1421,Z2158,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z884,Z4030,Z884,Z884⟩,Z1537,Z2414,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3445,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1074 6),Z4141,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1745 u66 66) u100 100),Z2686⟩,⟨⟨Z576,Z3654,Z576,Z576⟩,(R u57 Z1226 57),(R u7 Z1974 7),Z2803⟩,⟨⟨Z755,Z3826,Z755,Z755⟩,Z1462,(R u123 Z2213 123),Z2904⟩,⟨⟨Z931,(R (R Z4048 u27 27) u91 91),Z931,Z931⟩,(R Z1583 u91 91),(R (R Z2458 u44 44) u64 64),Z3293⟩⟩,⟨⟨⟨Z448,Z3505,Z448,Z448⟩,⟨(R u7 Z1116 7),Z4157,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R Z1796 u67 67) u100 100),(R Z2725 u61 61)⟩,⟨⟨(R u109 Z625 109),Z3712,(R u109 Z625 109),(R u109 Z625 109)⟩,(R Z1294 u58 58),(R u36 Z2016 36),Z2821⟩,⟨⟨Z792,Z3862,Z792,Z792⟩,Z1493,(R Z2275 u100 100),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R Z976 u52 52),(R (R Z4067 u27 27) u91 91),(R Z976 u52 52),(R Z976 u52 52)⟩,Z1617,(R Z2487 u110 110),Z3311⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3352,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z1009,Z4091,Z1009,Z1009⟩,(R u1 Z1650 1),Z2579⟩,⟨⟨Z501,Z3585,Z501,Z501⟩,Z1163,Z1890,Z2764⟩,⟨⟨Z686,Z3761,Z686,Z686⟩,Z1394,(R u57 Z2080 57),Z2853⟩,⟨⟨Z860,Z4016,Z860,Z860⟩,Z1522,Z2390,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3412,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1053 u69 69),Z4120,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u36 Z1705 36),(R Z2620 u59 59)⟩,⟨⟨(R Z553 u44 44),Z3619,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1196,(R u70 Z1941 70),Z2787⟩,⟨⟨(R u71 Z726 71),Z3801,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1425 u91 91),(R (R (R Z2168 u105 105) u110 110) u122 122),Z2888⟩,⟨⟨(R Z894 u66 66),Z4034,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1549,(R u109 Z2419 109),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨Z421,Z3471,Z421,Z421⟩,⟨(R u70 Z1089 70),Z4145,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u36 Z1749 36),Z2695⟩,⟨⟨Z580,Z3661,Z580,Z580⟩,Z1269,(R u71 Z1988 71),Z2807⟩,⟨⟨(R Z763 u8 8),Z3830,(R Z763 u8 8),(R Z763 u8 8)⟩,(R Z1478 u125 125),Z2252,Z2909⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4053,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1588,Z2467,Z3299⟩⟩,⟨⟨⟨Z454,Z3517,Z454,Z454⟩,⟨(R u7 Z1124 7),Z4161,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R (R u36 Z1820 36) u44 44) u52 52),Z2742⟩,⟨⟨(R u6 Z638 6),Z3719,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1309,(R u36 Z2023 36),Z2830⟩,⟨⟨(R u1 Z802 1),Z3868,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1499,(R (R (R u109 Z2326 109) u110 110) u125 125),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z984,(R (R Z4072 u27 27) u91 91),Z984,Z984⟩,Z1622,(R u57 Z2497 57),Z3316⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3375,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1027 u5 5),Z4096,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1661,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3595,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,Z1174,Z1905,Z2768⟩,⟨⟨(R u7 Z695 7),Z3767,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1413,Z2124,Z2858⟩,⟨⟨(R Z870 u2 2),Z4021,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1528,(R Z2404 u45 45),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3424,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1057,Z4125,Z1057,Z1057⟩,Z1724,(R Z2643 u113 113)⟩,⟨⟨Z564,Z3632,Z564,Z564⟩,Z1204,(R Z1952 u110 110),Z2792⟩,⟨⟨(R u71 Z732 71),Z3810,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1433,Z2188,Z2895⟩,⟨⟨Z898,Z4040,Z898,Z898⟩,Z1563,(R u109 Z2424 109),Z3245⟩⟩,⟨⟨⟨Z431,Z3477,Z431,Z431⟩,⟨(R u70 Z1097 70),Z4149,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1760,(R Z2699 u100 100)⟩,⟨⟨Z609,Z3689,Z609,Z609⟩,Z1277,(R u71 Z1997 71),Z2812⟩,⟨⟨Z777,Z3839,Z777,Z777⟩,Z1482,Z2261,(R u57 Z2927 57)⟩,⟨⟨Z953,Z4058,Z953,Z953⟩,Z1599,Z2471,Z3303⟩⟩,⟨⟨⟨Z463,Z3524,Z463,Z463⟩,⟨(R u7 Z1130 7),Z4165,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R (R u36 Z1825 36) u44 44) u52 52),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u6 Z647 6),Z3743,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1319 u89 89) u122 122),Z2039,Z2835⟩,⟨⟨(R u1 Z811 1),Z3876,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1508,Z2341,(R u123 Z3083 123)⟩,⟨⟨Z992,(R (R Z4076 u27 27) u91 91),Z992,Z992⟩,Z1628,(R u57 Z2505 57),Z3320⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
