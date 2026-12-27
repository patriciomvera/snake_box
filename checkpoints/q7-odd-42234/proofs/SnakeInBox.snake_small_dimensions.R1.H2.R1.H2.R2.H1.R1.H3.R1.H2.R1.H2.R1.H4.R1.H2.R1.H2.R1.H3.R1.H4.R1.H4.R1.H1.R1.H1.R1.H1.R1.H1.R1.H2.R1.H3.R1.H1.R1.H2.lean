import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 13422362631) (lf 286739) (lf 286739)) (lf 3288703013) (lf 1679437) (lf 8855504637150434525356)) (node (node (lf 1187977) (lf 14630977560) (lf 1187977) (lf 1187977)) (lf 103915996881045) (lf 118761551593620) (lf 140754468831420)) (node (node (lf 84628054252200188107210772) (lf 123158187999296) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 9150449853405433594008) (lf 9150593986187843141784) (lf 3244337)) (node (lf 123708011454623) (lf 141300197744817) (lf 125909249589412) (lf 3187075))) (node (node (node (lf 73735) (lf 16107044871) (lf 73735) (lf 73735)) (lf 4228259887) (lf 14027448523) (lf 131407411994799)) (node (node (lf 46732801155093) (lf 125355600674856) (lf 46732801155093) (lf 46732801155093)) (lf 7010591510958326464662) (lf 9076798002144061571222) (lf 141303956119745)) (node (node (lf 7969822190145161560200) (lf 16913072200) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1423172670715166748) (lf 6510338135) (lf 3440961)) (node (lf 99517413531813) (lf 46734412161093) (lf 7584145509) (lf 10201636888))) (node (node (node (lf 368657) (lf 12885426193) (lf 368657) (lf 368657)) (lf 62126769446959) (lf 62128917192777) (lf 1153054011731837136)) (node (node (lf 7822230220957885309060) (lf 15704948788) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 35737953542185) (lf 66526963769429) (lf 3178761)) (node (node (lf 10537361557) (lf 136353804124246) (lf 10537361557) (lf 10537361557)) (lf 139100905971869) (lf 1843297) (lf 3359063)) (node (lf 100617059377319) (lf 47834057990211) (lf 8121098313) (lf 14362386518))) (node (node (node (lf 9961593105864873607174) (lf 1916945) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12282405043) (lf 14295916691) (lf 16577781943)) (node (node (lf 118209782161559) (lf 12886425664) (lf 118209782161559) (lf 118209782161559)) (lf 136902151184567) (lf 136903762043081) (lf 3326223)) (node (node (lf 12819095707) (lf 15705342052) (lf 12819095707) (lf 12819095707)) (lf 105015911309487) (lf 1153045214564909264) (lf 3391845)) (node (lf 92919941079177) (lf 119310502125765) (lf 132507057873125) (lf 2064517)))) (node (node (node (node (lf 1204359) (lf 14362001415) (lf 1204359) (lf 1204359)) (lf 11611234469) (lf 14027432139) (lf 7584211047)) (node (node (lf 1543675923) (lf 15704719384) (lf 1543675923) (lf 1543675923)) (lf 828761849185206420) (lf 1540282755513507862) (lf 909407)) (node (node (lf 119307280507029) (lf 131954281152576) (lf 119307280507029) (lf 119307280507029)) (lf 103916399648923) (lf 122610245001371) (lf 3424565)) (node (lf 123708011454617) (lf 141300197728417) (lf 6912794663) (lf 3383707))) (node (node (node (lf 1122439) (lf 2064391) (lf 1122439) (lf 1122439)) (lf 7449600047) (lf 13893198023) (lf 1974385)) (node (node (lf 117108257235091) (lf 136350717116456) (lf 117108257235091) (lf 117108257235091)) (lf 9076653869361651826838) (lf 1777753) (lf 1157561459784024256)) (node (node (lf 102815008776339) (lf 125358553464916) (lf 102815008776339) (lf 102815008776339)) (lf 139101174472891) (lf 6376054863) (lf 3293509)) (node (lf 810742502202318980) (lf 117111747322053) (lf 8121098343) (lf 12080685108))) (node (node (node (lf 1417361) (lf 14227767313) (lf 1417361) (lf 1417361)) (lf 91882494582086001678942224) (lf 132505178595529) (lf 1153054011597390000)) (node (node (lf 30238650343447) (lf 12483739702) (lf 30238650343447) (lf 30238650343447)) (lf 66524279119913) (lf 66526426865689) (lf 3326217)) (node (node (lf 12684861589) (lf 15436824678) (lf 12684861589) (lf 12684861589)) (lf 1564735) (lf 12986944728738600517664) (lf 3490135)) (node (lf 819750800968704134) (lf 118211393167559) (lf 13282196226605524254760) (lf 15033475168))) (node (node (node (lf 1302663) (lf 16643981329) (lf 1302663) (lf 1302663)) (lf 12282388627) (lf 1744981) (lf 206716306915384)) (node (node (lf 118209782210711) (lf 1786042) (lf 118209782210711) (lf 118209782210711)) (lf 106115288703145) (lf 136904298930389) (lf 3375385)) (node (node (lf 14966841503) (lf 15705358438) (lf 14966841503) (lf 14966841503)) (lf 860289795624386718) (lf 9445746397715736690848) (lf 3309935)) (node (lf 6789194545579406164104) (lf 119311039013061) (lf 139104127639781) (lf 10200743943)))) (node (node (node (node (lf 172037) (lf 15033171975) (lf 172037) (lf 172037)) (lf 12685025453) (lf 15906513101) (lf 7449927727)) (node (node (lf 14161191059) (lf 98967321215016) (lf 14161191059) (lf 14161191059)) (lf 1396149973103861798) (lf 122610110881991) (lf 141304224751857)) (node (node (lf 119307817394325) (lf 117661166649416) (lf 119307817394325) (lf 119307817394325)) (lf 855787295844221098) (lf 120410617757850) (lf 3408183)) (node (lf 8265006124671624741008) (lf 9445602264933595545760) (lf 127008828350631) (lf 3539327))) (node (node (node (lf 40134926082057) (lf 11274616849) (lf 40134926082057) (lf 40134926082057)) (lf 16040468655) (lf 16040714439) (lf 141303419363565)) (node (node (lf 99516339658901) (lf 105565196386356) (lf 99516339658901) (lf 99516339658901)) (lf 31339772813353) (lf 48934106603545) (lf 3219847)) (node (node (lf 837756402579759250) (lf 136353669906516) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100906021037) (lf 123710025195679) (lf 3457353)) (node (lf 30239321546787) (lf 954875284611965060) (lf 8121016361) (lf 1523845))) (node (node (node (lf 1679493) (lf 1785873) (lf 1679493) (lf 1679493)) (lf 132504104607919) (lf 132506252353741) (lf 1859795)) (node (node (lf 47832447049751) (lf 117659958689846) (lf 47832447049751) (lf 47832447049751)) (lf 66524816023577) (lf 66526426767385) (lf 3260685)) (node (node (lf 6375612447) (lf 2064602) (lf 6375612447) (lf 6375612447)) (lf 4362592303) (lf 141302345490649) (lf 3342685)) (node (lf 1384489) (lf 963883583378350214) (lf 131407411765419) (lf 15436128358))) (node (node (node (lf 1695903) (lf 92369177608216) (lf 1695903) (lf 1695903)) (lf 1387141674337476644) (lf 1531272257522401300) (lf 141303956054201)) (node (node (lf 7896026205551489900678) (lf 1917114) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 136901614280873) (lf 136903762026649) (lf 3522841)) (node (node (lf 53330676293663) (lf 16108044400) (lf 53330676293663) (lf 53330676293663)) (lf 11806208975238779568176) (lf 15772475619) (lf 3252619)) (node (lf 828759099802173576) (lf 972888033719779464) (lf 139104127639725) (lf 12080021511)))) (node (node (node (node (lf 1220741) (lf 15435874311) (lf 1220741) (lf 1220741)) (lf 15906349229) (lf 6376005711) (lf 132507192090799)) (node (node (lf 7748434236364146507923) (lf 109962437656616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101717107957911) (lf 118211661586583) (lf 141304224686273)) (node (node (lf 6789122479188201341064) (lf 126457259802696) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855786745484361882) (lf 1567305453124812828) (lf 3277117)) (node (lf 29140078370853) (lf 4765294659) (lf 1071983720075411622) (lf 1187845))) (node (node (node (lf 6198790635083801870468) (lf 12214255633) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819226791) (lf 53331750412361) (lf 141303419347153)) (node (node (lf 6641530511650192507012) (lf 14631206964) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 35737953558553) (lf 66526426882121) (lf 3449251)) (node (node (lf 4093878293) (lf 125358687682646) (lf 4093878293) (lf 4093878293)) (lf 139101174472885) (lf 122610245099679) (lf 3391829)) (node (lf 56628540137507) (lf 1630279) (lf 7584129065) (lf 13422862408))) (node (node (node (lf 918828892453732484) (lf 15301640209) (lf 918828892453732484) (lf 918828892453732484)) (lf 132504104607913) (lf 8855446076609906966672) (lf 16712130791)) (node (node (lf 100615582834835) (lf 15704965174) (lf 100615582834835) (lf 100615582834835)) (lf 101717107974297) (lf 119311441764505) (lf 3211535)) (node (node (lf 10805829783) (lf 131956428636256) (lf 10805829783) (lf 10805829783)) (lf 106115691405487) (lf 141302345490593) (lf 3440993)) (node (lf 3288670247) (lf 1646665) (lf 1071986469458493610) (lf 16107217008))) (node (node (node (lf 139273) (lf 105563317338136) (lf 139273) (lf 139273)) (lf 103916265447603) (lf 118761551708356) (lf 136905708208312)) (node (node (lf 48930482233367) (lf 109964048269376) (lf 48930482233367) (lf 48930482233367)) (lf 136902151184537) (lf 136903761928345) (lf 3309861)) (node (node (lf 87045020344130017658339344) (lf 16913399920) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115691421857) (lf 130307497681093) (lf 3449251)) (node (lf 129205167038635) (lf 129207314784459) (lf 139104396091597) (lf 1523719))))) (node (node (node (node (node (lf 548899) (lf 13422878792) (lf 548899) (lf 548899)) (lf 4094042157) (lf 5436448837) (lf 9298226494919463764140)) (node (node (lf 1319057) (lf 123155503644696) (lf 1319057) (lf 1319057)) (lf 6936804533563976614036) (lf 1761367) (lf 17181941948)) (node (node (lf 84628054252196339615170568) (lf 125357211287616) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 9150449853405299277976) (lf 9150593986187708924056) (lf 3309873)) (node (lf 106113677893785) (lf 141300197728441) (lf 1062975421309026468) (lf 3219847))) (node (node (node (lf 188423) (lf 16107233392) (lf 188423) (lf 188423)) (lf 7449485359) (lf 14027448519) (lf 1080995317913600174)) (node (node (lf 46732801187861) (lf 126455112319016) (lf 46732801187861) (lf 46732801187861)) (lf 9076653869361651925158) (lf 9076770979996205891734) (lf 141303419248833)) (node (node (lf 102814874558611) (lf 117661971955796) (lf 102814874558611) (lf 102814874558611)) (lf 106115557187765) (lf 53332690001951) (lf 3506497)) (node (lf 125905692598437) (lf 55531042054213) (lf 8121016421) (lf 11274616837))) (node (node (node (lf 630801) (lf 12886089792) (lf 630801) (lf 630801)) (lf 35737416605737) (lf 101553901283135817486237712) (lf 1153054011731837104)) (node (node (lf 1237015) (lf 131953475846196) (lf 1237015) (lf 1237015)) (lf 35737953542169) (lf 53332287332377) (lf 3211529)) (node (node (lf 12684861595) (lf 16913186902) (lf 12684861595) (lf 12684861595)) (lf 7084401006900703232156) (lf 53332690051105) (lf 3408215)) (node (lf 127005338443943) (lf 56630687883331) (lf 8121098281) (lf 1785861))) (node (node (node (lf 1302673) (lf 1917073) (lf 1302673) (lf 1302673)) (lf 12550840499) (lf 14698602707) (lf 16577650871)) (node (node (lf 100615985488019) (lf 13423296584) (lf 100615985488019) (lf 100615985488019)) (lf 101717107875993) (lf 119311441666201) (lf 3211543)) (node (node (lf 14966579355) (lf 131956697071716) (lf 14966579355) (lf 14966579355)) (lf 105015911309471) (lf 1013431976446263456) (lf 3457383)) (node (lf 101716168335497) (lf 119311039013063) (lf 139104396091627) (lf 1187847)))) (node (node (node (node (lf 9798992004) (lf 14362402902) (lf 9798992004) (lf 9798992004)) (lf 12684992683) (lf 13758980293) (lf 7584211023)) (node (node (lf 10134659219) (lf 131951596797976) (lf 10134659219) (lf 10134659219)) (lf 846776247694688404) (lf 1540279456911376406) (lf 909375)) (node (node (lf 119307817394327) (lf 136352327729216) (lf 119307817394327) (lf 119307817394327)) (lf 103916399583387) (lf 122060489244874) (lf 3506485)) (node (lf 7084274890716363292816) (lf 106115288670369) (lf 61029808136231) (lf 3441023))) (node (node (node (lf 1237127) (lf 2064519) (lf 1237127) (lf 1237127)) (lf 11879702699) (lf 14966972619) (lf 62129856716849)) (node (node (lf 99516339626131) (lf 16912810024) (lf 99516339626131) (lf 99516339626131)) (lf 9076653868811560468630) (lf 53332287348821) (lf 3162371)) (node (node (lf 120407194820755) (lf 126458065109076) (lf 120407194820755) (lf 120407194820755)) (lf 103916399665325) (lf 6376054815) (lf 3342661)) (node (lf 1026915284316102788) (lf 125907840344261) (lf 7584145481) (lf 12214255621))) (node (node (node (lf 1679505) (lf 14228267092) (lf 1679505) (lf 1679505)) (lf 97318524526761) (lf 132506252353743) (lf 2023651)) (node (node (lf 47830836387863) (lf 105565330604086) (lf 47830836387863) (lf 47830836387863)) (lf 66524279119897) (lf 66526963769417) (lf 3178765)) (node (node (lf 846764701413228692) (lf 1917146) (lf 846764701413228692) (lf 846764701413228692)) (lf 35738356211759) (lf 12986944728738332016672) (lf 3539287)) (node (lf 1035923583082487942) (lf 127007486189767) (lf 131407546245347) (lf 15301640197))) (node (node (node (lf 1433735) (lf 16644186232) (lf 1433735) (lf 1433735)) (lf 12550824083) (lf 51133264076821) (lf 141303956299993)) (node (node (lf 6715326495144419672198) (lf 15033909344) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106115288703129) (lf 123709622493337) (lf 3408153)) (node (node (lf 8191210140627843104918) (lf 131956831289446) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1581121) (lf 1153045214162190496) (lf 3342703)) (node (lf 828759099802173604) (lf 972891882211819716) (lf 130307900350669) (lf 10201653272)))) (node (node (node (node (lf 303109) (lf 15033491552) (lf 303109) (lf 303109)) (lf 15906250925) (lf 15906480325) (lf 13503521126143398363182)) (node (node (lf 10403111059) (lf 100066832859176) (lf 10403111059) (lf 10403111059)) (lf 1396149973103861782) (lf 135804653084887) (lf 141304224751841)) (node (node (lf 101715094446217) (lf 14631370824) (lf 101715094446217) (lf 101715094446217)) (lf 855787295844221082) (lf 999919527894007962) (lf 3424567)) (node (lf 2617548835) (lf 9445602264933595480224) (lf 131407143297191) (lf 1105925))) (node (node (node (lf 79790579942186610048679940) (lf 11275477032) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11745452199) (lf 16040845519) (lf 132507192107217)) (node (node (lf 117108525703317) (lf 109963242962996) (lf 117108525703317) (lf 117108525703317)) (lf 31339772813337) (lf 53332287348809) (lf 3227907)) (node (node (lf 1286173) (lf 16913170516) (lf 1286173) (lf 1286173)) (lf 139100906021021) (lf 123710025162959) (lf 3211601)) (node (lf 30239724216359) (lf 1026932878649892996) (lf 6912811049) (lf 12885426181))) (node (node (node (lf 1417373) (lf 1786001) (lf 1417373) (lf 1417373)) (lf 106114751766697) (lf 132506252353737) (lf 1859763)) (node (node (lf 84022336846697872777953286) (lf 14631223350) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 66524279021593) (lf 123709622509781) (lf 3293453)) (node (node (lf 4228112407) (lf 125359358771296) (lf 4228112407) (lf 4228112407)) (lf 4362592287) (lf 123710025179297) (lf 3318163)) (node (lf 26940786663461) (lf 1035941177416278150) (lf 129207851638955) (lf 1916933))) (node (node (node (lf 1695919) (lf 98966247473176) (lf 1695919) (lf 1695919)) (lf 1387141674337476628) (lf 12544200349672429617172) (lf 140754200477912)) (node (node (lf 7896026205551422750854) (lf 16107651184) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136901614280857) (lf 136904298930377) (lf 3277089)) (node (node (lf 53328528777241) (lf 16644915320) (lf 53328528777241) (lf 53328528777241)) (lf 11806208975238779568160) (lf 128658297356515) (lf 3375481)) (node (lf 828759099802157192) (lf 972891882211819656) (lf 139104396091621) (lf 12080701492)))) (node (node (node (node (lf 1351813) (lf 15436144742) (lf 1351813) (lf 1351813)) (lf 8707709976289488486564) (lf 6375989319) (lf 132507192058063)) (node (node (lf 1220629) (lf 116559507521576) (lf 1220629) (lf 1220629)) (lf 105015777091735) (lf 122609976533143) (lf 141304224555201)) (node (node (lf 7969714099905612644488) (lf 15705112648) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1548349) (lf 1567303803253391388) (lf 3350935)) (node (lf 55528894308389) (lf 1613893) (lf 1108012517094375590) (lf 1089553))) (node (node (node (lf 7379382255801213173892) (lf 12215001142) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040452263) (lf 62128917192783) (lf 141303419347121)) (node (node (lf 7822122132367603810436) (lf 123157382692916) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 66524816023607) (lf 48934106505241) (lf 3514795)) (node (node (lf 6241361941) (lf 126458199326806) (lf 6241361941) (lf 6241361941)) (lf 139101174472877) (lf 1008928926708908190) (lf 3424597)) (node (lf 56628540203047) (lf 47833655337027) (lf 8121000009) (lf 14227767301))) (node (node (node (lf 253969) (lf 15302008932) (lf 253969) (lf 253969)) (lf 7084346957107568115856) (lf 8855446076609906933904) (lf 16712130775)) (node (node (lf 118207768879251) (lf 131953610063926) (lf 118207768879251) (lf 118207768879251)) (lf 136901614297269) (lf 123709622509769) (lf 3244303)) (node (node (lf 12819112095) (lf 136354475212896) (lf 12819112095) (lf 12819112095)) (lf 106115691405471) (lf 141302345441489) (lf 3490145)) (node (lf 2751766537) (lf 40136939708425) (lf 1062978719843958954) (lf 16643981317))) (node (node (node (lf 270353) (lf 109961363914776) (lf 270353) (lf 270353)) (lf 101716973740197) (lf 118761551708308) (lf 140754200232120)) (node (node (lf 48932092846103) (lf 116561118134336) (lf 48932092846103) (lf 48932092846103)) (lf 136901614182553) (lf 9150593986187843240136) (lf 3162407)) (node (node (lf 87046200935750735069642768) (lf 16913465464) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 141300197744829) (lf 130307497435301) (lf 3473785)) (node (lf 129205167055019) (lf 129207314800843) (lf 139104396091565) (lf 1523847))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14227767303) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094009381) (lf 6241787981) (lf 9298240007367613317292)) (node (node (lf 1450129) (lf 125354526933016) (lf 1450129) (lf 1450129)) (lf 846777897163571364) (lf 52232641372183) (lf 140754468831420)) (node (node (lf 84628054252200188107210760) (lf 126456722931776) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 105016045559979) (lf 122610245066955) (lf 3375413)) (node (lf 123705863938201) (lf 106115557105825) (lf 129757741613220) (lf 3416479))) (node (node (node (lf 319495) (lf 16643981319) (lf 319495) (lf 319495)) (lf 4228243495) (lf 14966989007) (lf 1080995317645164718)) (node (node (lf 86321931657363) (lf 15704850472) (lf 86321931657363) (lf 86321931657363)) (lf 9076653869361651925142) (lf 9076798002144061472918) (lf 1157563659344150720)) (node (node (lf 120407060603027) (lf 14631469140) (lf 120407060603027) (lf 120407060603027)) (lf 106115557187757) (lf 6510338127) (lf 3522881)) (node (lf 125906229469349) (lf 55531042086981) (lf 6913040457) (lf 11275378728))) (node (node (node (lf 9887797121271134814212) (lf 13422362641) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 62126769446957) (lf 114912858317001) (lf 1085498367919390896)) (node (node (lf 30238247673875) (lf 136351522422836) (lf 30238247673875) (lf 30238247673875)) (lf 66524816023605) (lf 66526426865737) (lf 3260681)) (node (node (lf 10805813397) (lf 15034171488) (lf 10805813397) (lf 10805813397)) (lf 9298023808194401632412) (lf 53332555735073) (lf 3424599)) (node (lf 127005875314855) (lf 56630687948871) (lf 7583899689) (lf 1785989))) (node (node (node (lf 1433745) (lf 16107044881) (lf 1433745) (lf 1433745)) (lf 12148170899) (lf 14430134419) (lf 1117028512710705334)) (node (node (lf 118208171532435) (lf 14228602964) (lf 118208171532435) (lf 118208171532435)) (lf 136901614297257) (lf 136903762043033) (lf 3227927)) (node (node (lf 12819095703) (lf 136354743648356) (lf 12819095703) (lf 12819095703)) (lf 864796144299262110) (lf 1153045214564909216) (lf 3309929)) (node (lf 101716705222821) (lf 114912455614601) (lf 132507057873101) (lf 1105937)))) (node (node (node (node (lf 1089541) (lf 1785863) (lf 1089541) (lf 1089541)) (lf 15906218155) (lf 15906480331) (lf 7584210991)) (node (node (lf 10403094675) (lf 136349643374616) (lf 10403094675) (lf 10403094675)) (lf 846777897163456660) (lf 12617996333166656798742) (lf 778303)) (node (node (lf 101715094462601) (lf 16913006656) (lf 101715094462601) (lf 101715094462601)) (lf 105015911211163) (lf 122060489244826) (lf 3522869)) (node (lf 8264866511433774596240) (lf 7121298999747529801888) (lf 1612349146650951718) (lf 3473791))) (node (node (node (lf 1368199) (lf 10200743953) (lf 1368199) (lf 1368199)) (lf 11879702695) (lf 16040714443) (lf 7583965233)) (node (node (lf 117108525670547) (lf 100067638165556) (lf 117108525670547) (lf 117108525670547)) (lf 1515577) (lf 48934106603593) (lf 3187075)) (node (node (lf 120409073901723) (lf 15705210964) (lf 120409073901723) (lf 120409073901723)) (lf 103916399665309) (lf 123710025195735) (lf 3260743)) (node (lf 1026919682631049348) (lf 125908377215173) (lf 7584145449) (lf 12214902838))) (node (node (node (lf 1286277) (lf 14362001425) (lf 1286277) (lf 1286277)) (lf 106114751783081) (lf 123709085556937) (lf 2023635)) (node (node (lf 47832447000599) (lf 109963377180726) (lf 47832447000599) (lf 47832447000599)) (lf 35737953443865) (lf 53332287234073) (lf 3195149)) (node (node (lf 2214846487) (lf 16107913328) (lf 2214846487) (lf 2214846487)) (lf 35738356211743) (lf 12986944727638820388896) (lf 3178845)) (node (lf 1035927981128999046) (lf 127008023060679) (lf 131407546245323) (lf 15301910628))) (node (node (node (lf 1695879) (lf 2064401) (lf 1695879) (lf 1695879)) (lf 837769598330101906) (lf 1531274456747122756) (lf 141303956299961)) (node (node (lf 7895918115861830975622) (lf 15302344804) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136902151184565) (lf 136903762026697) (lf 3424537)) (node (node (lf 1318945) (lf 136354877866086) (lf 1318945) (lf 1318945)) (lf 35738356260897) (lf 15504023779) (lf 3457393)) (node (lf 792726454291169416) (lf 7969930299079227113608) (lf 130307900350637) (lf 11274616839)))) (node (node (node (node (lf 565253) (lf 15301640199) (lf 565253) (lf 565253)) (lf 12684992677) (lf 1062963875027697860) (lf 132507192090855)) (node (node (lf 12013723795) (lf 12483625000) (lf 12013723795) (lf 12013723795)) (lf 1396146674501730326) (lf 122610110881943) (lf 141304224751809)) (node (node (lf 119309428007061) (lf 123158724870216) (lf 119309428007061) (lf 119309428007061)) (lf 855787295844155546) (lf 53332555767885) (lf 3506487)) (node (lf 1351717) (lf 9445602264933327044768) (lf 1108016365720846534) (lf 1089543))) (node (node (node (lf 79791760605864921497911300) (lf 12080021521) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12819226795) (lf 8781650092566125297862) (lf 141303419363537)) (node (node (lf 117110136316053) (lf 116560312827956) (lf 117110136316053) (lf 117110136316053)) (lf 66524279136309) (lf 66526963769431) (lf 3350935)) (node (node (lf 2214830101) (lf 14631485526) (lf 2214830101) (lf 2214830101)) (lf 106115557138605) (lf 123710025162911) (lf 3342673)) (node (lf 56628540153895) (lf 1026937276696404100) (lf 8121098341) (lf 12885991488))) (node (node (node (lf 1679517) (lf 15033171985) (lf 1679517) (lf 1679517)) (lf 132503030833321) (lf 8265082710607389065360) (lf 1728691)) (node (node (lf 84023517438318590189256710) (lf 125356540198966) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106115288719541) (lf 119311441764553) (lf 3326221)) (node (node (lf 6375858207) (lf 126458870415456) (lf 6375858207) (lf 6375858207)) (lf 4228309039) (lf 141302345490641) (lf 3375457)) (node (lf 22542605918217) (lf 1035945575462789254) (lf 1071986469458690250) (lf 1917061))) (node (node (node (lf 927837191354318982) (lf 100065759117336) (lf 927837191354318982) (lf 927837191354318982)) (lf 1387139475112755220) (lf 119311307530437) (lf 140754200477880)) (node (node (lf 1253401) (lf 16644522104) (lf 1253401) (lf 1253401)) (lf 106115288604825) (lf 123709622395033) (lf 3293473)) (node (node (lf 53330676293661) (lf 2064618) (lf 53330676293661) (lf 53330676293661)) (lf 11806208975238511067168) (lf 1876069) (lf 3408249)) (node (lf 102816082665643) (lf 972891882211803272) (lf 132507057823949) (lf 12214255623)))) (node (node (node (node (lf 1613957) (lf 1916935) (lf 1613957) (lf 1613957)) (lf 1433647) (lf 7449731143) (lf 132507192058031)) (node (node (lf 29138736029715) (lf 117659019165736) (lf 29138736029715) (lf 29138736029715)) (lf 105015642841239) (lf 9076798002144061571270) (lf 141303956250849)) (node (node (lf 7969822186296669536392) (lf 131954818023496) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35738221977645) (lf 1826911) (lf 3375425)) (node (lf 55528894341157) (lf 46734412128323) (lf 1108016365720617126) (lf 1187973))) (node (node (node (lf 7379454313395251101828) (lf 1523729) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040583343) (lf 53331750395977) (lf 132507057660081)) (node (node (lf 7822230218758660702340) (lf 125356405981236) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 66524279136297) (lf 66526426882073) (lf 3547567)) (node (node (lf 6241624093) (lf 15705227350) (lf 6241624093) (lf 6241624093)) (lf 139101174472861) (lf 1008928926440472734) (lf 3490133)) (node (lf 88858040197222780681601030) (lf 47834058006599) (lf 8120999977) (lf 14228168788))) (node (node (node (lf 385041) (lf 15435874321) (lf 385041) (lf 385041)) (lf 8855234388183685070992) (lf 14430150867) (lf 16712130743)) (node (node (lf 100615985504407) (lf 136351656640566) (lf 100615985504407) (lf 100615985504407)) (lf 106115288719529) (lf 136904298930391) (lf 3260687)) (node (node (lf 14966595743) (lf 16913268832) (lf 14966595743) (lf 14966595743)) (lf 106115691372719) (lf 123709622460577) (lf 3514795)) (node (lf 3288670217) (lf 99135164195684672269221896) (lf 1071985919098699946) (lf 16644087928))) (node (node (node (lf 401425) (lf 116558433779736) (lf 401425) (lf 401425)) (lf 103915996995733) (lf 972894631594852500) (lf 141304224653501)) (node (node (lf 48930482233365) (lf 117660629778496) (lf 48930482233365) (lf 48930482233365)) (lf 7084382990303170461848) (lf 8265118743802991411352) (lf 3227943)) (node (lf 106113677910169) (lf 141300197744825) (lf 129757741859012) (lf 3506553)) (node (lf 102266259734699) (lf 119860593524939) (lf 139104127590605) (lf 12885426183))))) (node (node (node (node (node (lf 1204357) (lf 14228185172) (lf 1204357) (lf 1204357)) (lf 11879686315) (lf 6241755205) (lf 1957999)) (node (node (lf 1712273) (lf 126454038577176) (lf 1712273) (lf 1712273)) (lf 846777897163571348) (lf 1540282755513507910) (lf 16980476092)) (node (node (lf 84628054252200188107194376) (lf 15705047104) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 105016045559963) (lf 122610245066907) (lf 3391797)) (node (lf 123708011454621) (lf 141300197728433) (lf 1892455) (lf 3359103))) (node (node (node (lf 581639) (lf 16644104312) (lf 581639) (lf 581639)) (lf 7449468967) (lf 16040730831) (lf 1076488969238724782)) (node (node (lf 99516071190675) (lf 131952670539816) (lf 99516071190675) (lf 99516071190675)) (lf 9076626847213796245654) (lf 9076798001593970114710) (lf 1157563658807279808)) (node (node (lf 120409073885339) (lf 123159530176596) (lf 120409073885339) (lf 120409073885339)) (lf 106115557187741) (lf 6510338079) (lf 3547567)) (node (lf 125906229502117) (lf 97926681079912863791333380) (lf 6913040425) (lf 12080021509))) (node (node (node (lf 1286289) (lf 13422960712) (lf 1286289) (lf 1286289)) (lf 62126769446953) (lf 123709085573321) (lf 1153054011731607728)) (node (node (lf 47830433718291) (lf 16912908340) (lf 47830433718291) (lf 47830433718291)) (lf 31339638497305) (lf 48933972287513) (lf 3293449)) (node (node (lf 12684894365) (lf 15302606948) (lf 12684894365) (lf 12684894365)) (lf 9298023808193998979228) (lf 12986944728738600517712) (lf 3473751)) (node (lf 127005875364007) (lf 98531217821735768159698950) (lf 8120770601) (lf 15033171973))) (node (node (node (lf 1695889) (lf 16107315312) (lf 1695889) (lf 1695889)) (lf 12550856883) (lf 14698569875) (lf 2039929)) (node (node (lf 118209782145171) (lf 14362820694) (lf 118209782145171) (lf 118209782145171)) (lf 136901614297241) (lf 123709622493385) (lf 3277079)) (node (node (lf 14966579351) (lf 16913301604) (lf 14966579351) (lf 14966579351)) (lf 864796144030826654) (lf 1153045214564843680) (lf 3285391)) (node (lf 101716705222793) (lf 119310502125705) (lf 132507057873069) (lf 1187975)))) (node (node (node (node (lf 73733) (lf 1785991) (lf 73733) (lf 73733)) (lf 11879686309) (lf 14027432133) (lf 7449927759)) (node (node (lf 12013707411) (lf 16912678936) (lf 12013707411) (lf 12013707411)) (lf 1499191) (lf 1540282755446259734) (lf 210014103650366)) (node (node (lf 119307280507017) (lf 116561655005256) (lf 119307280507017) (lf 119307280507017)) (lf 102816351084699) (lf 122060489179290) (lf 3359031)) (node (lf 8265006124671624773776) (lf 9445602264933595545776) (lf 131407143526599) (lf 3506559))) (node (node (node (lf 1630343) (lf 10201735192) (lf 1630343) (lf 1630343)) (lf 12819243183) (lf 14966972615) (lf 13577312605488510795824)) (node (node (lf 117110136283283) (lf 12483723316) (lf 117110136283283) (lf 117110136283283)) (lf 35737953558581) (lf 66526426882133) (lf 3195139)) (node (node (lf 120409073868947) (lf 131955623329876) (lf 120409073868947) (lf 120409073868947)) (lf 139100906021045) (lf 123710025195727) (lf 3375433)) (node (lf 1368103) (lf 125908377247941) (lf 8121016393) (lf 1523717))) (node (node (node (lf 1417349) (lf 14362484822) (lf 1417349) (lf 1417349)) (lf 132503030849705) (lf 132505178579145) (lf 2023603)) (node (node (lf 47832446984211) (lf 116560447045686) (lf 47832446984211) (lf 47832446984211)) (lf 66524816023593) (lf 66526963769369) (lf 3244301)) (node (node (lf 4228128799) (lf 16644784248) (lf 4228128799) (lf 4228128799)) (lf 4362592311) (lf 123710025179345) (lf 3277149)) (node (lf 1035927981531652230) (lf 127008023109831) (lf 130307900137643) (lf 15435874309))) (node (node (node (lf 1433759) (lf 2064529) (lf 1433759) (lf 1433759)) (lf 1482805) (lf 1531274456747122708) (lf 136905775325369)) (node (node (lf 7896026202252887867526) (lf 15436562534) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 101716973658265) (lf 119311307448473) (lf 3490073)) (node (node (lf 53328528793625) (lf 16913317990) (lf 53328528793625) (lf 53328528793625)) (lf 35738221944865) (lf 15772459235) (lf 3482023)) (node (lf 828755251310133384) (lf 936859236700815496) (lf 139104127639757) (lf 11275395112)))) (node (node (node (node (lf 1122437) (lf 15301927012) (lf 1122437) (lf 1122437)) (lf 15906218149) (lf 5436465223) (lf 132507192090831)) (node (node (lf 14161207443) (lf 105564391079976) (lf 14161207443) (lf 14161207443)) (lf 11437260579666835849238) (lf 122609976631447) (lf 141304224686305)) (node (node (lf 101715631349897) (lf 125357748158536) (lf 101715631349897) (lf 101715631349897)) (lf 846779546229620890) (lf 53332555767837) (lf 3522871)) (node (lf 55528894275619) (lf 9445602263833815416992) (lf 1108016365720846502) (lf 1106053))) (node (node (node (lf 110512261243017) (lf 12080783412) (lf 110512261243017) (lf 110512261243017)) (lf 16040452267) (lf 1712209) (lf 141303419363505)) (node (node (lf 117110136348821) (lf 117659824472116) (lf 117110136348821) (lf 117110136348821)) (lf 35737953558569) (lf 53332287348761) (lf 3416479)) (node (node (lf 6241394717) (lf 123159664394326) (lf 6241394717) (lf 6241394717)) (lf 106115557138589) (lf 122610245099727) (lf 3375445)) (node (lf 30239724199971) (lf 1026937276964839556) (lf 7584129097) (lf 13422362629))) (node (node (node (lf 1679533) (lf 15033573472) (lf 1679533) (lf 1679533)) (lf 132504104607917) (lf 8855378520966094717072) (lf 135255098540210)) (node (node (lf 87421443301523) (lf 126456051843126) (lf 87421443301523) (lf 87421443301523)) (lf 101717107974313) (lf 136903762043093) (lf 3162383)) (node (node (lf 10805829787) (lf 15705309280) (lf 10805829787) (lf 10805829787)) (lf 106115691405495) (lf 123710025113761) (lf 3408225)) (node (lf 26940786663433) (lf 1035945575865442438) (lf 1071986469458690218) (lf 16107044869))) (node (node (node (lf 1187857) (lf 12483493912) (lf 1187857) (lf 1187857)) (lf 11363464596172608667668) (lf 119311307415701) (lf 1153058410315055288)) (node (node (lf 18143619768341) (lf 2064570) (lf 18143619768341) (lf 18143619768341)) (lf 136902151184553) (lf 136904298930329) (lf 3227941)) (node (node (lf 53330676293657) (lf 136355548954736) (lf 53330676293657) (lf 53330676293657)) (lf 11806208974138999439392) (lf 1603340847750348836) (lf 3424633)) (node (lf 129204361732267) (lf 120410416455883) (lf 132507057823917) (lf 12214919222)))) (node (node (node (node (lf 1105927) (lf 1917063) (lf 1105927) (lf 1105927)) (lf 3288719399) (lf 7449862223) (lf 131407411994831)) (node (node (lf 46732801122323) (lf 14631108648) (lf 46732801122323) (lf 46732801122323)) (lf 105015642742935) (lf 8191327264458147414166) (lf 141303956250817)) (node (node (lf 7969822190145161576584) (lf 136352864600136) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35738221977629) (lf 53332690001999) (lf 3408193)) (node (lf 88255274378863047984037892) (lf 55531042021443) (lf 9076870067985174806694) (lf 10200743941))) (node (node (node (lf 237585) (lf 1523857) (lf 237585) (lf 237585)) (lf 1450033) (lf 62128917192781) (lf 141303419117745)) (node (node (lf 7822230220957683957892) (lf 126455917625396) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 66524279136281) (lf 53332287332425) (lf 3383707)) (node (node (lf 10805813403) (lf 131955757547606) (lf 10805813403) (lf 10805813403)) (lf 139100905971885) (lf 1004422578034032798) (lf 3539285)) (node (lf 88859811084653856798556166) (lf 56630687899719) (lf 6778593321) (lf 14362001413))) (node (node (node (lf 647185) (lf 15436226662) (lf 647185) (lf 647185)) (lf 8855301943827497320592) (lf 14698586323) (lf 16577781975)) (node (node (lf 118208171548823) (lf 16912924726) (lf 118208171548823) (lf 118208171548823)) (lf 106115288719513) (lf 123709622509721) (lf 3293455)) (node (node (lf 10671579287) (lf 126459138850916) (lf 10671579287) (lf 10671579287)) (lf 106115691372703) (lf 141302345375905) (lf 3539297)) (node (lf 101716168335525) (lf 114912455614661) (lf 1941613) (lf 2064389))) (node (node (node (lf 663569) (lf 117657945423896) (lf 663569) (lf 663569)) (lf 103916265447573) (lf 117112082825364) (lf 17181941996)) (node (node (lf 84626873552489231146975240) (lf 14631305280) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 9150449853405433594024) (lf 9150593986187843240088) (lf 3211569)) (node (lf 123705863954585) (lf 106115691323553) (lf 129757741858980) (lf 3539321)) (node (lf 128654538801323) (lf 128656686547147) (lf 139104127590573) (lf 12886007872))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d0235bc4e5016a15de22e847a81f71e6400686bb0fb61c1c06687ab01f60b2c16887a70f66292c3d787df0f861f4c197812713421a1a07dc6bb0fb603ec00980110f5e1f7c3e98a1f002a004c19786690eea1adc3b086870bbe17a42bb87ca8f27114c4fa47398ade195a383c6bb0fb6030c3df8707055a0afc16887ab0f66198c51b47078f7e1aec3ed80fb0186005400980110f8619a423187750d6e1c1c39c827508e21e9c3dd8793001a1ebc3e18263001602bc09780988f8f004c0088a1c8dc3098c19182848d6b018435a86e08d7703ec0618993019a1eac32e89f90f4e1aec15682c314011aee3d589f90f4e27cc32e80130022003c13a89d70e0e1c2c35b86bb0dd61cf40838a3f0f7613a43e3817713e127e651e89f3802600440078a110f6627e43d382c304ea1c1c35b86eb020e05dc4f949f98f26003451d87af0f861f4c4fc83fb001604bc4d9462b8c56152a530c4410a9527c63d982e1146d275e53887aa932703ec06187bf13ae264c4f84a01946e1eca4c9c9d714f21eac3c9800d14221ecc16187a71476264c3d787c30fa627e4005853707f604bc28949d78cb6275c3e384dd0f8627662318a6093af275c00a8011001e280426b87bb08e21ce439e86b70d761bac385810702ee27643d94a3794821eba500ca6513af28443d989d713e728043e349d78f2600540098011001e00340bb81070dd61adc383873904ea11c43d387bb08ba135c4eb49f1855a196c33a47858e721e143ab49d98cb627ca07dc4a901f6033425e84b714f61eaa07dc4a901ea1e6400687bf01f61f6c26484cf0f761f1c22e8a370f5e1f7c3e187d3025e049c23d80b913421e1e197868681f71efc07d87b31422299a07dc0c30f7e196c07d84a90ce6196c25487990f2600343c387af0f860d241a784630f56128c2508267085e14e41558075001608cc3dbc12f06311e1e32d87b70f9e12a43c98013002200343d787df0f861a4434984630fae1f1c25086090986147434787bb135e1e1c32b86bf13b21c144f84a818bea016253fc3390d0529f62f0864494f71f6c3e38a0114e129e632d82ad05721ecc5088674940f149434747b7940e1edc25483cd0946118c3e14a07899a131c3e38a070f7529de1d6857c94eb17d43244a5f8bf2297a520c357148129ce0e2859694e319743394a6f879a1652536ca050ea929ae11c807494d3298c38f4a678952299632d867294c71e1438349f3802600444f94a618a5a128252fc5fb00b129760838a5b8efa1bbe3ae86ee94b3196c4ea4a57875211e252ac70f0f121c72529c6b90eed294618d8372949f1ddc3bc8720949b05a41b34a4b94960d5c3d74a4b8fbe1ebc524c26706520c4a523c6950ce9291612c839494870cbc1894a4184ce0a9251fc015002211c251ec65d05b619d251dc65d04c20b6c1524a398a6e0fec2894a378f86118c296850c946b17fc02c4a3385ee19d2518c65b09ba28be3508672945b28143824a2b85da19d2514c45d0945289e13082d50549289622f850c9447286c138470d8d7a1c32510c25903e1287e3d38a1d84ea286e38386b70eea19a250cc33b00b1285e3c2870704e9285613082d7054d284e35d873c94231a543ef4a0f84ea1cf4506c75d0e15282e3c2873894130bc433c4a0788ba134c250852d0f8528163c48786940709940054a018d261f7a4ffc7730cd11bf63b886fc93fb1a544fdc2e10ce927ce4f9867493f31e643c9836306c201d24fbc3cd13c527d61d683f493e70bb44f8c2750f4d27be2f4868093db13b433949eb8e8a1de43c549e985da279e34f867493cb0f342cd49e185aa27824f1c45d09aa128a4d3c9a70e0d278619c839693bf098432e82db054d277634e867293b7197c1e684e10b36194425149d98ca2275e00580af08f5275622e84d70941274e2c0857f082617dc02c49d18b0215fc20983b0939b10c44e649cf8cb2195a4e6c23d00e9272e206820d00b11b6636c89569393103428849c7881a19fa4dac655061214324d3c7850ee91d8e3b78762933306e40dd88139332001236cc9b50db207ec42b88130f92269c4a283fb135a002c03a812f04d6271618981690a19270e097850c93830d6c18949b590261f244da89ad128926fe0668292937b0e8c256846c936f26dc3a049b590261f244da8945025e002a4ddc5d50866142a4dcc6b70e0e09ca4dbc6bf0e6d2696002819d134926ce28889ad88ce002a36cc6d9135a19444d989b58a2225124d9c6d9135a194c4d3831693630ccc4d049ad8db2215c40987c912ba25144d689a7062e26be135800a934f257419989a6935b176c4d08333062e195428849ab8bae177410c840d00b11b6636c89a98f92204c00549a790ae1f244ae894506620fe402c46d9825e2512366c6d90d63011435886cc8d571aac00249a5808a1aac3c086ca93471e2438749a18be217bc02c499f84c60c8c189499d8ca6193c4c7499b879a12724ccc0610d5e1e0c36c49978db201824cac6690b520aec484499388ca002a4c8c0e10945263e0e2859a931b0aec334498b834a16024c4c2c51195261e4658985859e224a4c1c92b0b5224ba4c0c97f11960b14456497f856a0aec458496d92fe25944b685a112ed25fe4bf895f0b52258a4bfc5a30b6a25aa4bec97d12fe248c25a892692ff1304257893692fb24c44a084ab12b5) (ReplayFast.packedGroup 6 0x2cc61748b30951700ac54549f78cbe27da22dc08708b50f5e01783d687a300bc1e843d5805e0f521e9c02f07a50ed600e83b4807b00a401e4455810e115222cc08708b1115e04384568173006405c40bd803202f205dc019017502fe00c80be84bb021412e425b810a096a0c5c083031506460418190807300a401c403b805200ea0c6c0830319273601789cc81d700ac07540ed805603b2078c02b01e103be01580ee839300b40e440f3805603ca1d8c01d0761030600c80c084bf021412f418f8106063a0e6c02d0399073e01681ce839700b40e543b7803a0eda1d9c01d076506b600d81ac8357006c0d541a9803606a20c0c08303012cfe00c8b3e951b102c1ff4a81803a2a324d9c1a103fd081e103825e900f05dc16183728ef3015c1a34665806e047a186c779100e212c1ac835b00ea0c343bc8b4d150219341ab880710960d641ad807516e61992186c8070f7a24b449285710c3e0fec2ee830d13652db62f18680969710cc2128646964b190c213864895032d2c5408779164a2dc4403884b06b20d6c03a8b790ada24bc4988b6d079617044874b6d96da16525bcc929164a24c45bbc5b5125d2dd61fd85710c3e17525b9c92d124a14dc1fd850a96e31de41bd8b71125224b45b0893296e324ac59285a312612dbe15989be96db187c4964b6b806e04825b4c3b90b3529be32f8a6e9657196451949af8b9e14423bccb2b135d1c263bc870896cf197c32b49af8f7a201c4d78313001604bc4924b65875616125b1c5eb0baa102c2be4b618bd21a1a5afc16306252d762f285e700b12d6e0fc83108daf1b5c0304b59841a07fa114c58b0521089e114822705211b4e02287530da52d5e32a831296ab15743244b538c8610443234b5182ba0e525a7c0cd05660a5455e848c969b2c945a5c9f112652d260c383928d5f1abc00247298ea61ca25a3c221043e0a425a2c1fb06212d0e27c867a96830ca43424b3f811a050405f4b3d806e046259dc03709f2047a4f5c9eb15712ce610481ac893f193424f4b3784c60c4259ac31b032a09c2564c65b15912cce32d8678966306943704aed84d62bb2594c80716512cbe2318656965b1ba4082418182ae04fc0c6416b830204b40b54a5b94b60412595c32912652ca63de800a964f0eac2be4a818d3224ca4d5c3190622050c4d545f78bee2a02592c69512652c8e0e282a28c03015402986009643117c3418a2513ab142c10c8143138e0162154c16502d22752150c2a90c9e0a82539c66114e52c7e1e884230862191220bc51f0a96105c2434b1d80aa015c1a14b1b895611b258cc289050a052405d4b1786be037415249d193a22c5600e858094d700b45354b138032007423e4b118cb613843394b0f88ba135c23d4b0d82ca129a585c3ff0a1d1b5e3c086d69613253c2768912960f00640a48a5e960b006400e847e83330664581c31d04e126b63ce87e7135929f604380850c2a29f2580c4ed0edd1cee3bc873a95ff099c32b4afd865e20fa376c7790dd92bee1b98a550525174e2e9851295bf135456f47178e4e1c5a57cc61510c52bde2e9831895eb217c2b8886295e7098432b4af1874611ca501c79d0fce280c32b4aef85ea0e32576c09306252b7e32f8ade95d71d8c3a34ae98cb219ca567c5c10ede211a4fac087010216a456783f28edf021c04089f48edb1dbc3b64ae78be6021c04286910c912b9622e849c941b15b44c5473d8e7a28341394ae3819a0ae455c834f157a0a4a570c9a30e6d1b6e36d806093c30b4415f82cb108620ec4f08836952b0b4c54a88328eb71d743ad4adf88ba266a56ecadd106503de07b827295bb2a2442f4adb8c4a175256cc26306252b5e05a812095ab19e417086a695a702bc1454ad1810e02143488646959f0f3442f4acd810e0204565c3cd09c20fca564c4e10cf12b1e0508274958b12fc22085468e271de43894ac381c2047a560c4c905a219a24f0c0850106278255fc3b90d7d2af63a4875d0e291dde3bb866895771aec3b94ab9819a122255bc2730d761c1255ac46702612ace17282a695630c6c3434aaf85e219d2556c5210a8d2aae0b7854a952b021404082ad057e2a52530c17714c12aa650d82768e4b021404085bd03e620ca35ec6bd0e492a9e1a78290954b0ca441f4aa385aa0e5a550c2ad0cd12a7e34b867e8f131a4433a470f8e1e1e243744a9d869e0a4a3c1c2ad05290f6e24583db02051abe3c186ae8d9b1b340304a9b8a42122254cc171069a0dd254bc0a108e11b2e3658044952b07c40e2883a9527028423746ad859619a2355c6ad0d552a461df84868eef1df4509846e8d731ae43bb8668951f02841394a3988c628e2546c40b076d17ee34c85fa94eb114453a4a8b812a03aa544c2dd150f07140f84a19867a2862542c411081e15f2541ca830bfa19fa541ca350cfd29ee30e8646949719fc2fe85ff149529e600d801d0f7216cc2df8a718fa21f34533c56d0b0117ee33f85fb0bf2292e02c833d0d0528ee1638031020d28de19c828694530f2c2ca4a1f89b228a2508c0b508f5280612c838e93f30b1433447318ede1cc24f9c1af052116462c886568447088c1ba49f186521a0a4ebc32f0d05264e17986748e8315c42ca46bf8d7e1d0424347bf89ca19e23d9c4530c2a19023b0c5df0c5d1d164f584868e0f1de43a246bb8f12)) (q (ReplayFast.packedGroup 6 0x317e257848918bb2aec3344c5b8142040a235c6dd0e950046350801081a7027c23580d2951f0b0c54746f984320d0a37ac01302f61bd437c4c598a6a14cc5e84a358bfa28d262bc7f30faa292a3f9c7f318ab15bc2f4801b003a160a629c019003a12043de4c518106021c2b549ef804e008c24547f393de0cf43f94c4f8ada29ba626c4e71865266e26d899a9897196433c40d381a61222624c2cd02ee0dd2623c5710bd2307e60f85d6988b11e4621c40b07653106609847e987f05d409d8548987b026c23f4c3b88ba135423c4c398112035261bc4d908f530d622f847a9867117c5ff4c3180fe2e22617c6590cba235a616c4f90cf130ae270899a901719644054c2988461162613c4ed17fd309621483fe982f305c2854c238bc215f2610c7fb0bb5307e3fd857e983b119c1348656983715b42f9857e9833304c2884c1782c614420bcc1790de71b4437944058a9610142a44c15838e167a609c141011a02e2607cc0f0cd13046465869911b5303e3be875b173130365e489969817133c3344c0989de2ffa603c83700121dc2602c56d14ed2e8e22e847c8f57038433182a48873133c35643c7878e1eaa07dc4390a9500461708ba2801f004400780fb0205300e1d685849803038408e4bff875a11e25fec52909112fee20e848697ef1b5c5fb899697f30c6c3414bf78d960e743574bf5879a129a5f9c56f12ad2e5632e8b9497e32f245e34bef8ade15fa5f6c66101c22fae27183cd09452fa61e78bd097cf1304334877514162f9a239c6d7132e1b2c5e483a508e52f9e36b86db132e1b2c5e4839d000a2f9604f8776873b0e742364be38526089c37280d49783198c5e04be1898219a25efc4e115d12f763e685e90fa92f6e27c8ae897b313841fa4bd78142201c5eaca6904e52f4e051827297a3002401647698ed218a43094b7d8bd2218a4eac6830cfe27542864b218d0619fc10c845f160a2c845be85e90bfa01640a181490a2211fc5e7c42b15192df6341867f0432117c5828b21179e052402c89c70a2202345be4bcf88be11ec23f84ed179b104c1d94bcb8c2a16525e4c5170a2a1ac25dec51517792f1e2618a929323198c4c84a6589ae29925e2c85d10321b325e1c5c7122d2f0607084a0977f136423c4bbd887a151a5ddc1950b092ee62c0857d042e06a25dbca8508a92ed607082a4976725c4220891a97630b2433446bf8d7e1dca5d7c5e90cfd2eb617c867a93f719744fd4bab88620f425d4c56d0cb216525d3c5f30af92e962b6857c9747197433b4ba18ca60a925cec65d17392e7e32e84f1173b0b9c33b4b9b81860a925cbc4f1172d2e6603f807b0a95214e42980090e4d2e5e17c8676972b0b9c33a4b938cfe1a0c19e89a08dcb1b9436d4b91882619fa5c7cb8f059e0b144484b8f912e0b244584b8d971a0af416488ac971b224415a889297172514290893483ef07dc2ec4425884a10bc1f94b89887e10ec3664b87819a12325c2cb8511260b4c43a4b85857e0af44384b8396ba1752401c5dd100607f25c0c02f0056128a5bfc16701e12df60b18130962b006c58a4b7b886618945bcc06f0a792dce00d801905112dc603680690a792d8e0b380ec94ab29545b184cb09a2220a5b1c915099e21ea52ac95b111a133448f482b94aa20aa59dc16701e52ce62dc85c312c900f6040803c94ab295449b84bd11052a0e07382a494ab12d4267887e949326a425a87ee9037099440d482b92b6250425b888c904f09b4015802d0541208e017802d0b3d207e2ea88030c09206e057881785120a1c10a81aa901f117c1fc83b308f1202e27686789007175410685dc8fff05dc16683768ff708240d447f794aa0dc23f9c69b1505002e3ec800a8fdf1f043fb47eb8f6a1fca3f3c7ad0fdd1f863f087ea8fcb1f743f347c58faa1f923c0c7b90f011dc63d487708ecf1e843b3475d8fa21d723a9c7cd0ea51d263d287488e5b1ec439647278f8a1c9a3cec357149101d63ce80748e371e7438d46fb8f361bea014c0170051007e3ca801e8f2f006c59c42078456081a01ec017007900e600b80388077005c01d403380f200ca01ac079006900ce0108032806b008401a40758f2e01d2004c00900e9002e411800a8fef202c00547f38ffe002a3f7c7f700151fae415800a8fcf209c00547e5903e002a3c0c80300151dc63f9800a8ecf1fac005475d9036002a3a9c81700151d263f7800a8e5b1fec0054727901e002a38dc7e700151bee3f2800a80d701ac005406980d2002a017c02f001500b6016800a805300a4005401f803e002a036c06d001500ae015800a808b1c6c02246c98e361b22030c75300c11bd63a986f48d8f1d4c36346d18ece1b42359c7670d651bde3b3872c8d8b1d9c36240058ee20012378c7710ded1b963b886e48dbf1e0437d46dd8e4e1bc236ac75d0e91018636f80608da31b7403040458daa0112367c6cf00891ace3688044800b1acc0024999804a266258fc02f163d2c8e2b78b62962f0bec5a14a4385f62cea4fcc66116450b7e16f8b168f8f098c52143c7856a1f1a124c4b513f1035601180d4833f01f4124417980f605e20bdc07b02f5004e009819e81a7008c06941bf804a06fa0dec02503790e9e01383c6802b00541d34033801e00ca221c07f088500d600780348553196c1544b4d85da1b82103c085040d) (ReplayFast.packedGroup 6 0xabc3cd800d0142040437586e91416298c4d186bb152609cc1498c7b0912122c28a8517063a32021edc7ad14e21ed4157800719d21f0406686370d2631c405084b119da09e413983db0a3a1c2c3c086ef09e633ce080816d0ac90f6e25880a10e7a09cc382870b0d761bbc1ed4cf193462a72677c6930fc133b6003831b0fc233ae349868299d3137432d80070fc2339e349867299cb118c3934af1898e2bc2538c7b1000e1f841948a710fba338e34a86828e1f040c387829499c31a7c33d4abb8cd22aec2454b3b803a005c22984db07e929c63d880070fc20ca453887d90d322cea66ec00719b9337e5948cdd8e4e336e00e801919b3117c23f4cd786421acc38c4cc394e2002a500c6991401204e257866887770eec4094c53800e2ca42758c5299831dfc3344b1388ba2c4a638c007165213a46294bc78032005c6384b4181a21222538c01d003616d42d48a70960b00d40814afb803a006c2d185810f99281e028801900360ce414547018596269a37fc60b140d04e6257846e826b04e41b98137026a11ba09cc13d027211ba31bc0070fc10c2626f89d90e4d074e18d80070d061f820d8ca9b0f81014600381b1001601443f286530b6a2bea0d8c00700a21f940268019002e0c243f086970d321f243da8b41178e19a43ba87731416268c58287bd19ae1f3466087ad069e0a4c06181d303621c040678089018a1fbc23887a107461e0439384e31986046a0d8c309000e1f8434c87b519821eb41a78bc700a21f9434b87c9168219a43b989a3052206bc3278653002e006c0d881b90f4a1f440f686370b2d074e66b87cd160a1ef400380510fca0c243f086970f922d0434c87b5178e19a43ba8a6314161e6c006839f08da074c39686ff04c62f2466987708e031e5400680050e02074a66bc0070fc2194c00e801b19ad074e00380510fca0c243f086970f922d0434c87b5178e19a43bf86bd0ee6268c3ba8a630c52006c3e2872d0bc62fbc13182670d0e1f343b887ad06360d3c148827106e206740e98b47033d334e0ce8b02998b1f9c133872c978f001c02887e5058a0aec6624b41800e01443f28655003a006425484c108fa2ca258ac1fb0bad0c2618482ad16821ed45e38cd30ee6268c58a40f982da030c00c8017095203e408d87a0962b001c02887e50c9e194c58a87cd0b4616f43e887a50b2e29cc0d78aa70f59334e5e38309055a001c02887e50caa194c00e801919a612a458a847d0f9a1ef42d185bb095e1f443c08a6f0fdd2f1e00387e10faa001c02887e50ca6007400d86150eba178c2d18bc699af17cc2c14b41800e1f143f0872d0bc62d0266ac61514dd334e00380510cd21f9257dcb150f990c260038309160a2ca2184cafb000e01443f28653002e006c58a87cd0b7a0c2265ec45307e92bee0038afb06362cec3f04afb800e32f43b887b5000e01443f282c5134e1e8457d8cc10fcd333e55b87ee95f7001c02887e50032005c1a78afb095219a43b9877f13461af41498373018605b408c4afb8032005c090811d02da030c57d4b058caa2c12184c7a504b207ca028c051061133362ca8cb78b3618740e44cb5809a006400b8121023a037c0c74c29809e005c00d8c0183de07cc116825e80a3001c3f08c010d22002c34980510ca62c543e685b70f0213846144c0180a2193c33984dd0f92001c27287670cea32d43de84e1055a1f8453c87a505ee1ed417287ad0d060c6c1a78bd696771a042f187d4956f006400b8c0080a3001c3f08b3b0c9e1a4c0288674861332f43d44051800e014439342798962028455b8ab880a3333c28e8b3b0d261a0c0038279199a09b41848cb70f6a1eb432a8b050f7a1f0433f80510a2214bc1ff85e30bd2002c3e685b90f4a0bec3b38cd189622b8a667c00716761a4c3418279199a09b44da8726999b09e4027804d04ce0b841a14ccb824204740ac818e9993178c2ea4c29803a005c02883f118520fd2663c4ab02ee2a4c3c28548998b1f9c13087a89677001c59d87e0978f160c3e649b789562ae44db8bc69677330459d8695196e1a0a65ec2630f612cee3e087c90caa2c143de84ab19821eb429087b515c61e8402680070e4e330c65e8655167603cc0af850c998719540c7815719661432660c2670f6132fe2158510997b006400b80070236046465dc4f905f629e43a44cb984c61cb265bc00706720ca41364cb58caa135c5894cb382ba063a658c4d30aed32be2f685eb00b132b61798cab816a0a1a654c05500a6180a653c42307ad32961e183c51025328e19f834100b132865908683193f19fc19883330826016264ec4b1152d326e09385108e7b12c4050873d08e1326622983f2992f114c2b54c9589622a4a4dcc9b90e21324e32783130632082c1a34c918626082c18c4c8f95b20c5c11a8b58991b06942bf4c8b88be30d4609880f901e1442644c15d0315321e16d865d13be0a8c045836301d9321636c88ea9907215c00489a8934b065c4d24bcb8ae22f2a640c0270d6231f263fc15f01d531f620d8155132d31ee1498225052931e61dd848a98ef071417281ee813b02741394c758d3e27ea639c03707e1200e329880298e306240904c6f8c2a165a636c019003a1202635c4a318d310bc1e94c67875e15f2632c6970d05269e26480a10d5a269c1394c63895e1222630c5b51141))) (q (q (ReplayFast.packedGroup 6 0x5ec00087c10f5a0d3c3e48521055e013c003839d04b60bec1d3c7e50cd21dcc50289a30d761a3c14884870c0e162c1dc87c50fa215c42cc439d8742056c04e87a1002e00640b2811b073a04621d0ca7102f6000404e87a1009a006400b8007031e03cc1b3811b023208bc11c839d87420e743dc43a194e202743d0826f002e006c27c81ed05fd0e76000817b013a1e841ec839d0f4a0bec66e84fa873b0f6453c40f98f5a05ec04e87a114e21ed4157804d0032005c14980c301f2046a100c31d04e208041b840f982da063c0ad801382ae0762000c7b1000e0004009812d0e4d004e0008007002605a439384630a19004e53887b50f5a0144189831b069e29c404e87a10f6a1eb41578007002613943f284a90cd21dfc35e877313460764149816d01f1076653887b50f5a0abc028800706e60c6c379401394e202743d0817b0002037c003804d002e006408d8cb3171202743d0800101be29c40bd80170032046c0ab815b02da004c3de87c90f6a1eb41578051000e196c3f2834f098219a4396877f06261af4528409f89b22e8a000c09d0f42001c000801316510006538817b013a1e8402880070e4e1f1423180010cb6139432b8739196a15c43e682fb0eba00ce2d387488003027c53887b50f5a0d3c0bd87c9009a063c241809d0f420abc1378019002e001c3f284c117ca1ddc33480a30eea1dec3b9877d0efe282c39889a30eb61af4149829101f2030c18e811b0232000427182ff06de1ee40e885490a4e00ca04fc0070e4e118c3e28a710f6a1eb41a7817b0f9201340c7809d0f420abc00c8017013e32d408d80c305261c5c3bf81d900a2001c32d82fb0cae1ce43a485710f9a0c262d3875c813f001c53887b50f5a0d3c0bd87c9009a063c04e87a1055e09bc3cd87950032005c00684a909ca1f9433487730efe28144d186bd0526030c08c82ff013e1a3c29385430a4a0dcc1ba831d168e303204fc7ad14e21ed41a782af0ee6268c14881af0efe1af400387c502f61f24241801700360c2404f817114d90c26303860f0fa2197c2b88596813f29c43da87ad055e1dcc4d182270eea298c1a7817b0f9202743cd8795001a2f8c4cb809f1792087618e827283b32f843f240d583f60c62009c4d916250006333848302f61f2404e87a10f5a29c43da82af04de1e6c00c8017001a130433487750ef61dcc3be877f1416298c39889a30eb61af4149829106ea030c0b8811b0232138c17f87b903a200cc000809f17ca11c413a851507461b3c378801280671e6c3ca800d01aa1b8c3738bc90d621b1437b843d177a0e841ce80330d5e0f740dc841b074d03e653887b50f5a0abc1b98371013a1e8400c8017000e030c07c811b09ca1f94334877313460764148417b800e1f84003817b0fde08742968726843b001c184869304390c26003817b0fde0c24325865b0cbe1f9457d875c861329c43da87ad069e02743d08c53000e05ec3f784df055e0c2406182930e2e1dfc37e849d17ba1d7433987e517a616a43c08b3b0fb12f761e687b917a619cc3ee4bd3898a19a237ec00702f633943f74309813a1e84003817b06121fba379c3130e5906fe37e81be8a5308f41b3417b800e1f840bd869314e21ed43d6834f000e02743d0848309ee075c17d8749055e14a414881b515d21f42294c6930cfe33b43888a6304e2066c5ee434d855e0d34068829287b70c7c5e941d9847e06bc00b801b03b207b43d241d38cd2293c1b9417b813a1e845fb84f50f720f6c3de80070fca12bc3d6854114e21ed4157879b0f2a0d3c33487750ee61dfc50589a30d761af4149813501a22fe41de81d306e60dc40bd8b470de50ef629483bd090d2fe600387e1000e087610e87e497ef0f6c3de80070fca12bc3d68483013a1e8453887b5055e09bc00c80170036075c17f834f0cd21dcc3bf89a30d7a0a4c14880c3035e046c0b68a6d86ea08fc0f64a3b81862a7231bc01d002e32f228cc6b30e9e14621edc09d0f4211a462941d78032005c003811d024203160ac80f2813b001c3f0800714e21ed43d682af018a1f940eb87c9013a0c6c341821d8d2e330a04ec79b0f2a00640068007134e2ca46368cb10952139c3e086ad0f7203343ba877314c6268c35d809d04e20a4c63d8295091631e455c81930d5e31f20ebc007018a1f943d6826f14e203d418087b5055e005c00d84cf02ee1ab43b9877d0efe268c37786bd19d20a441ba81af047e07a43a481d7020e028466f40c5800e1f8400386370fde031427087b919d20f6c3e48c710f7a130c0508a710f6a05dc3d682af17ae0c6c34187b5000e1a44338800b18521d241238a3b06ea03263778722818b29c43da87ad055e0f6c3e480070c6e1fbc63887bd19d22fe45eb831f063a1a4400584c30142196c0bb8c8101860324062821d14da152428e8b8999ca1282536c7ad14e21ed4157879b0f2a00343ac87550ebe1cec3848713140a1af413a82910dfe0dd40c9824117ed08763cd8795001a001c5e4872708c6128c250842f0a3a14e403a821d1712265c2a58a6d0dfd2fe600386370fde33a41ed87c918e21ef453887b50f5a0abc5fc8bd699d329c43da834f0f5932061ed87c9000e18dc3f78c710f7a130c0508a710f6a05dc3d682af020233c43744c7189ae2c4a31bc3db0f92001c66f87ad019a12dc53887b502ee) (ReplayFast.packedGroup 6 0x1c1d18781006613cc33887c902ee1f840838683063607741bb4033801a00cc3e8836b003209bc07a81d10606001c0d887d9013a1f820d8c1d70b721f320c0c01d002e0f3427083f0801b00cc3e8801b0f4a01d43ba877d0dde003203ac0070002006417287e5003619a2006c0a103ae1f343cd801d002e00340038a6304ea0f6c0cb8473074a0e8c1cf86b10f0201d436187ef006a0f3408383f102ee136c3e44033800e000400c803305ca1ea43f240758f361e5400686cb0d621aac36180c71609014618e819d04ed013e0038cde8067075c3e68007006501362de87488033001c00080190cc21d740eb87cd0cba1d0200cc0070fc21ec4003804d148e1f940eb87cd003619a43b986bb03621df4377800100a2013c1ab8a410f3a0ca418882a302be08cc00c818107220e3434c825d001607142d0875c8033001c02684370002006426d80ed04450066026869b000e1d9c5038771086e006c0008051003201d427d82a5018603b42bb87bd014233ca03ac001087a0004028801d002e001c15282a301da126c29983ed00ea155c1168394836310dc02684190f920134000805109f60a9406180e1036110de21b87dd000e19bc026443789fe1ee2085c437047e1912026c1d70f9a001c02687e5021616d4005410b8f62007400b800702161fbc39187810de61dec22483c907dd1bce003804d0de61f923bdc00106c60d8403a4723800e01343f284ff83ae16ec3e6410b800e01343f281d70f9a1c8c66e87bd000e01343f2801b10261dcc35d877b0002014408583b909161ea406187d1054a0a9c0e383cb06c601d2085c483003a006400b83ef07e2114c27f810b0f9204640618a9a8f53075c2d187cc8ef7001c02687e503ae1f3400086610b461d723a0c5a30fc91c8e2dd87b88dfb05dc0804473941611c2026c001000e197402687c90fc20a0e3498674809b000432e8675000e1f842a081d70f9a1a4400582830f42013427c8722809b013400c801719950a0e37e87c10a4233743de80070fc21a4400582830ee21ed400d80a102ee331c28b84730a961d04080846b15351d0600384410f0210dc29082830ee2000432e801b00a2007400b80c301960a941a487410e421c1c24383b907dd1d060bb8795001a201c1ba831d048230c2239ccdd0f7a1bf43e08521000e0a0c3b881d70f9a1ed4663851702ee02843f086910016000432e801b00a21e6c3ca800d0eb21d543af873b0dda281435e81010186032c1528349100e0dd437f831d048211ca37ec0070fc21a44003800b03ae1f3437e84e10e4716dc3dc46fd80021bde32e86788de7075c3e6800100a2168c2de87d113f21e92085c00100a20134085818f02b60a92378c0070d2a1f82112c22500011b8e1ab872c844b139455b401b800e0ab400d87dd05061dc4112874905821fac39687e10d8b1a544f842258002006c3ee865d055a001c1128c290cdf291c3f04225855a089220dc6170ba90a0e0288b72844b000432e80070cea1a443f0401b855a014400c801b08360ab400080510032001c00d822505061dc416487a5087a001c3f0800700a200044fc875d1402002c0eb85a10f99089600382250fc113ee000843d86ae1ec220dc7b5058a0a243d4441989ea2f1a1ddc4330ba90e9e117825e8743038426f89d8873b08e40e5422586521ec2111ca410f61076611281d8843f064c13841d9843e0dc20ebc0070fc231543ea41cd8a9a106422141998f521ec40288019003605ee197828a81f312c455c409d8d222ba2000c0010f52014400c800700360a2c3f0832f0f61004e34e8ae8800329c43da87ad069e073400980010f221af407c4001839a02743d0801700321eb400087c114e21ed4157834f00260a4c061811b02da0d340eb817b0f9214843cd8795001a001c347822701f21c9c390872319b61c243838a530eb61ef412484ab0fba105c2a482fb132e1d240cc8bc8802707341ce80010f8205ec3e4852114e21ed43d6834f013a1e840268019002e001c38a87130daa1c843938cdb0f7a12ac24480c30026046a0e6c0010f8205ec3e4852114e21ed43d6834f013a1e84157879b0f2a006400b800d095207341d082490fba13c427c87bd0f72076438887150e26282c53186d50eb61c843c5813509120ef45de82010d1e030c06886b10232265c0b6822283b31eb40bd809d0f4229c43da81cd073a0d3c157804d0032005c14980c3023205b40c78157074e1e4435e81d8874f29c40bd804d039a006404e87a1002e1eb400087c10f6a0abc1a78293018604640c7815702da033c148834d0f920e8412487dd09f21ee4254839d0a4201443cd8795001a001c347872d044e0c4c0ec831b0e421c243838271077a121c0c983ba87430e7453887b50f5a0d3c0bd809d0f420abc0268019002e1dcc3bf89a30d7a0a4c0618119002705b4009818e839b12a400087c102f61f242908a710f6a1eb41a782af000e07341d3809d0f42001c65d41cd895200043e0817b0f92148453887b50f5a0d3c04e87a1055e001c0d782910e2a1c4c38b86d50f161dfc34782490c0e1f7424387c50cde0bec1dc874103990e7653887b50f5a0d3c04e87a1055e006400b8007074201bc0b2815b02360464254839d035e072414882fb0e2e33043f2439d8742056c04e87a1002e00640b2811b095204640378a710f6a)) (q (ReplayFast.packedGroup 6 0x21c041806500c6019c16880f7109e134c57a856281ef1a6c42182d100ca018c033853f097a2f443ba87730efe298c35d86bd10c62d84244883f06360cbc1b980f7180d2f46560884b0b82139c42349a7934626fa269c06500c6019c269884b10c6269c5b04bc78b6a219a57dc5cb0cc22bea5dec50d174704bc38d4b938cc6172c032806300ce20fc1338b2f10a52e262b1853f1627213c57ac52d10a5172e57a8b1310b6172c2d1886a934f0c6c41f832f134e301a35cc28901161ae257ec0930a1929fe34c8a7e84870ce40538242906f2bf441b4b838a7e213a5c0c12f062d045608a80c096e7194c32582dd05491cce39984428b97172c589885a8b972dcc4338087010a218c2e586450bc621ba2e5cb7310ce021c04285cb167619225b9c5a115e92dc657e868696c70c6c13b4b5d8a76128259dc69110dd2cde09785109633073c0f64b138ade218a536c0830102018c538453f94da12d429f8856960b021404081c505c607c257dc2670f92195a55cc3550c1a1a3a538c121023e022c079459d8c961672536ca6d108e29c442f85bb0b82216c4338a7d94fa218a55bc6610cad29b65388a6d10be021c04083f307722adc35f8668956f020c04082ad152a20bc08f812101161c6a538c48314e129e635d8a9094e3161c043808100ce16bc52f884694db148442b80830a3a021c2b1453f890612bc25e884b105e019c0318083010e158c29f8c3501521c6a52fc3d707e5294612c864294970cf40eb4a418cba28d61728674945b0cbc59b439d854e0e741524a1985120a140a48a18943f098c142832d86560cb402c4a198432016250bc26b0fcd283e17882f30071281e19381270295276622e84d708f127561318caa93a71a0c33f83330d55272e0eb83410d0526d60e18596936320ec00487e693572b7c4fb816701d526a634c82590c91209e22f8cbf14491e1625580a3104e1e142374097812e2d8a4d2c82f00121d9a4d0c2af052110fe21f85151559209e0ba85170a91208e32a864d05460a9c0b280ec8fff0fd465383f08fbb024405e47d9829202e23eac28901221ae23e8c2450d991f361cc84868f930194031806708be214a000c00119411f060008c9e8f7b000465147b9800231623dac00114691ec60008cae8f5b00044ea47a980022fa23d2c00117a11e860008b9280d70004035479b80022dc23cac001170501a6000806880570004015477b8002209a036c00100d900b6000802c805f000401747418002208a391c001170117de00085f68de700044d546f180022d7235cc00116311aae0008a5e8cdf00045254639800228622fdc0010bf518de00089ca8c6700044e94059800201620ebc0011341074e00089b080a302840bb8051020e2fc43618034836300043278653005a00bc0eb87530362166c3ae81d309da1d020e9c00103ae00b4017864f0ca6166c3ae87530b4a1e020d8c00103a61c6c0d8800103a6195423c841303ae0ecc23d802f0052052434183f30002074c03686390016116434982250fc9075e0eb81d289ff10341ff44fb89de046a0e9c1d30e4d10de20583fc84fb084412f42258002193c329802d005e16a421b41d3800219fc34382250fd6074c005864f0ca601a427f851d0c661a4c2a887e5186a0e9427d827d145a1a3a319c00100d21a1c27f867f044a074c319427d8636026c13e8771058a09ca319c0010c9e1954034806d0d5214f426b8b80844b000419c837b07060ca441341d38002193c034802b005e01b438d85fb153e1fac4d4867f0d0e1a4418d87e5044a13ec39384ff0a7a287c3b382d102ee074a2bbc6b90e4113fe32a850d136a050c09844fb869e3312112c001044911262e185b50e9206943a9443d841207f21d2c001074910de2cd875c88330ce4121c2430d0d0c0e0a2839284871f1418187e50bd2178c121800a87db15c4330859e874b181c30488230eb90c26143828b05e206aa181c001005600b44ef871b13420d042f1800b0bd201a4035830306ce32e4184828702821f1c396430980161d4c17885b90e910c0e1a0824319c61f92121c5b50ea508962548a490caa193c5c042238ae2077632f859e809f000402741d78bd21f120d8c9a10f8906661d2839f1349065e000802d005e168c3ae81818ae218542cc40cb819614ac2444075819612240a88100809f1a6c5c9404d832e09d2019c2dd054100660668100801b13cc339400789e62ba2000c1d70f9a001c00c87e5001a013c26487a1000212a425787ef156e0b8c0264019809e00342548001000e00cc3e480190f4a0b9403a87810c6e30a4378867a8067000400384c309561e843f782e70449006600684a9003200ca03ac4a90002001c26384ad199e1e82019c0010cba001c67786768033075c3e6804f001a000400382e70ece131c25887810fde0604184400d800e075c3e68001003200343d082e30e920b9c2de87e4803b15c43108b14801b001c3f0800d0331006e0af80ec802f18cc2b3400d800e337c0eb87cd00320004003800d0fd60b8416e804d0fc9003605081d70f9a09bc07a80190036007400b800706d6003418e805114c61c7c3ba80750e920c0c12187ff0b7e1f243c084f307ea114c0d8800a801b02840eb87cd003600340cd8a0f014211c400d80a103ae1f34006819b142e1c7c375836b003209bc07a81d10606) (ReplayFast.packedGroup 6 0x13e420f82fb10662b9c42f8acd109e0d3c290868f10c62bd40cc4a3b80ce01940318a03180e027442d8047108e2c044258843055e020c04087090e2609d4563809b105e13e451d811a95cf027442d8ae70b5a219a589c04d10ae027442d886f15ce219c02388471602212c0438081095212ac26183f3109e20bc1e68ac910be0bec2d68832960b011c4238af98cba0b9c6164aa590962be45524aff810a02040328afb839e07c2552c047108e027442d85cb14ed210e552884295270eb423f4a7d95f215fa501c86f15f22dc22c1c5cb1525011e023886e80970abc1384049956209c2023c09d10b6011c573886b0b5e29f442f404780962be4552804d0b960124023886f0d0e19fc3548afb0cb21f2432b8a030b060d0a57dc8670b56217a025cafb00960f641d84afb8b96027442d857d15f3218c57ac09d10b617a44374add865e2d82568c2610cc6038416c82a6959f027442d85f310dd2a96437809d10b6218c5528b60957b013442b8775141621bc58d839b013a216c43185e9013a216c2e5857c953701345f08856952b0284159827294ff0694174828494f32c3c0458a5894db0d3c4d047838d3e2eb2392c4ef08f508861b983770442067a04ec085010601940318067013a210c536886b14f2301c55e87750ee6298c4d185a30b7616d453f8a9b10be211c433883b105e2a543928271158e0c6c425878305260d241c9869910dd1e0e06180cd13ee213a392ca9b105e29fc41d8a6d10d616d443385bb108e168c42f85bd10662af43b989a30b96021404081950e4a07b40d78783019a213c57c8a6e957b019c032806314f2301c536886b009a215c21c882f153729e4536886b013a210c2ba80490b7a20cc17a81ad0e4929fe536886b013a210c04280810b7a168c56e4a7990de29b4435809d108629fc5e34a6d90de2a6c42f8a791536217c04e88430d2a2cac536883295370274421886f0d2a02140418a9b154a0e5a54dc2f70b4e20ca4ffc4f1189526b6101819e81f7149407d409d809a01940318067107e26b404e84830a7a2ef4429409d93fe0272549c9ad0cad27fe5c9884e935b01940318067135a214a4f0c4630cc6195a29fc4ab1535027629f88330b4e217c4f0886f13fe20ec29f8833069e013442b85bf0b72211c4338acd013a213c25484f90a4220bc4f5868e94f32be456849ff8c0e27fc437853f10662b44536c5b910cd27fe29f883313c316f443549c3865e1d562f186868a7f021c042853f10ce1d5430389c310d62cec32349c38eaa181c29f886706d6199c431804d010e021432386450bc61a9241bc1af154d1f4623286568eab20ec0268857010e02043aa886b05761f443c58a530cd2168c2dd84a9096a217c42383f3079a213a3e8c83b069e0194031804d10ae019c347851d0a4220fc429884f08c62ef23aac53f10ce218c43786f58d221b962f1867e8a7f14fc2da886b0cb2168442f453f8a7e16d4435453f8a7e172c032806300ce20fc42986af88c6195c2c1c26b0e3514fe2ba853f109620ec0268857109e1484255858315c620ba2c1c2fb14da13e42db88468a7f20ec02688570a7e211c2208583109e12cc357882f09e20bec53646af8a420d3c0bb82b9134e1d542a5458380960ecc4ec453f90760d3c02688570b96021c040806500c6011c03384ed1412301c1f98679055e0ee417d882f0a7e213c22e8b0f0172023c32b453f8a4212dc4df8abd170d0136026886e89a7198c57f441f810602040238121023e022c05f43bd85ce19e214bc2bb052d0e7e3f180770f3209de12087d0848b277c1b341998b96181c60f886281ef0b744fc40d3883e2fea063c46713850136026869310d61a5c433806500c6019c42980d30b6a216a026cc510cfe03dc435804d13c220bc27a88470b762df442d404d810e020c2b3806500c6019c063804d1625031e5be867e809b1a0c41b80f710d6216c62880c7009a212c27385bb108d031e25489fe809b03dc4358c51095219a407b886b010e020c2b3851d18a212a435d84890d060c6c2dd877d0dde1dd45318a0b09521f8c03b8799108e13d441780c701422a4c2388277009a0e7c0cc819b0d5e04dc3618035020d03de62884f3108e19fc5be885b10c6178c2db886681a7034c28e80f7109628945d1883e82a30d3c4df40f781a61a6c43388630106021c28e85630952210c2a08b61063603dc41d82bb069e134c3ba87730efe298c4d186bd06e20dcc122824702a20aec18d857500ca018c033883f065e2a9c603821f0e02288c1ed86f481ef210c41f8b61063617a4032806300ce0cbc60382c509a61dd45318ace81a71a6c421886700ca018c0338bc710b603dc1a8834f06a620ec41f88630bd22d8418d832f180e0b1426987750ee6282c53186bb14f22bd442580f50b961f8c03b806500c6019c139827110a606542c1839b0a7e12a426f84f508da213c42380d3077a1b9229fc087010614fc2b14af5810e020c032806300ce13ac5c44a7980ca018c033882f0e02212c13988530136117c23d8cb1109e2bec42f84a909ce29e44234acf8b9616a42e085c30afe217c4238833032a30145828277109627d6050882e89a719a426984a9105e2b3c560884a81ef2f1c42d886701ee134c417453f8a5a2e0a269c4d3109e14fc27a85c1108d134e26f85c113ea211a07bc69b1086)))) (q (q (q (ReplayFast.packedGroup 6 0x2f7633f8bdd18c931e60738465094d31c61af804904c20b541ae883b054d31b6310861f1075096e32386410426096a633c26105ae27e262cc3cf001200ba62bc0090fdd315613082d709491ea60e387a9094d314e0f881ef041e097a417c26105ae20ba628c059075e11e2624c597038e013212ec20f04b9108e21183d0936f13ac23d42798a22142c0b1853c833b26dc0668ac704f2145c28a86fd033a335a0fec1fd0bb130f60588286894b071433082a6893f127c2524c2989921ab219ac337066a016260fc50d0a16049c1fc8058981b119c3ae4a6986e229a41384bfb85ce0b9401c4ae58cb6135c5724b5b86622d6a5fcc4ed17ef0b9433c4bf197e221e415d887497e30b4415f88ca97d715ac6448560904700b44114be9848e31225f2c6830cfe2f762fc87bc9757165c5d5859a97a7117422f893497a30c9c1928058978f1a1c5e2c333066201625dec6830cfe0ccc3da4bb58d2e274a525c0a90e49011e0238a4a941f011c5074a1f808e287a4e9c04713a5013e023804e8003011c00047c1808e1f023dec0470f791ee602387b88f6b011c3da4ba3808e315a3d8c0470f611fce02387f28f5b011c3d64b21808e2c823d4c0470f511e8602387a08f2b011c3ca4009808e00222fbc0470bed1bce02386f28de3011c3784b07808e2c1a355c0470d5519be023866e8c73011c31c45fb808e17ea31bc0470c6d18ce02386328073011c01c403b808e00ea4e6c04713990166023805883af011c0eb41d3808e074a5c9c61b0796160a5c4c0470b3a0024017858295870b8c5614b878bc617625c1c0b5028e32ac32a847a96fb08540d64b7185c62ed25afc21705152cee328841308fd286602381a5191a16042098a1896330d3c4844b138c9a2ffa075c46501d50cb6023832c960b086410b828c9603011c0eb85d68c63011c1998331060e01641fc850e802f18c400b476f808e1984153859b0ede165a57fc08b01d52bd60b48b5e95cf0d3c4868b4d11ed2b3e11d81c8876f0edc566c05703592af62598a90954b0d3c3474a9b92a22a0e23387e094fb14845714a6b8bb6175411b81fc9477011c004872c9453176411a81fc9397011c4e5867e9407011c34a87a093eb0bdc67049b988520ff2437c0e7055521ae2b2856709b6115a421c15f1085219e293899690c705a40b0850c90bf049c18b485b8792127242bc2bf1159213e06b8068909704bc035484791da066c44a4843812604c241fc5a50b42247241dc047001200aa419c42108121162417c1c105451bf605082c30df906460c78191028a00dc08e47eb82920d1a3f1c2e503951f264dc89be8f4b011c00487e08f330fc41f9840f076d1dbe0b289cc8e8300dc0f9471b806e07c2357c23b0b39172e07484a08b3b011c3d24151857205421cfc64b073d0276134809c8b33011c0a080588b0716742cc4579804e3292239c267190d09e6159827882f301ec0bc441f8f9e2f121d0c5f518cd0e7e328872285ff197c5f541018cb230b204ec6631505021e33183a0810b08cc0fe408388520f4a040c579179901de0498c7e80cf15c43e24065808e00243ae4063808e00243f5404d9452013200dc0930035013602380090e81012653580479086019c03280631406301c03b8047058a0b0c4358b05105d011e023886b00ee19740424047954a011c0268857098221bc04e885b0b9602044338acf0afa19a43ba8a630091020602688570982019c03280631406301c0408a230c5221bc421831b009a199c1b58082810b01dc41f82670b05011e026884300ce01940318a03180e199c040886f06d6027442d85cb0afe011c56782710636020e3548682808f019c03280631406301c04e885b008e211c2e58581075a212c03b839b009a215c3858a6314261dd4041886b160a20bc2618a968107027442d8047108e172c2c083ad1536212a040c09d10b6172c357407790de210c033806500c6280c603809d10b6172c41d82af020221ac04184a90cd21dd4531807714fa0126033806500c6280c603809d10b606542bd804880ef019c03280631406301c41d8843055e0404435804d10ae020c25486690ee6268c023884705fe212c04284e3109e0d343ba8a6307b61dfc35e86bb013a216c2e587e3010e020403b87990b0215f41f78195159e0ee41388abd10ce121c18e85151792147c2a1839f132e0d2c1ba42ff9086019c03280631406301c41d82af020221ac04184a90cd21dd45318047108e027442d85cb075a16040ca87c9187a09d2042c84314060404417806700ca018c603883b055e21ac04184a90cd21dd4531809d10b6172c0508ac7032a16041cd8472810704044358047108e021c04083f301060f345c140838202027442d8047108e1dbc043808107ea0e6c17f883b1086019c03280631406301c157886b009a215c42584c10cd21dd453183f306d6021404183d715fe0c0420f811b013609d40ca8b18883f036c38d42ff9086019c03280631406301c41d82af10d6013442b884b098219a43ba836b05fe11cc20f89f4820320ec04e885b0b960404357c19514f9066636e873e82032c4c02688571086027442d886f00ce01940318a03180e011c4238b0110960abc2e58853033220bc0508177158e1c2c41f86ef02020334427865b0d5d06664218a3b0f16013442b809d10b6011c4238b011406) (ReplayFast.packedGroup 6 0x386634c8685072e060c3554e1789de284270ac23506252ad62858ab50a1d07d60fa8310960f1a0c372867f0d562c1c0a18ccb19b10e4e5e883590725384e2b98d9c9c2338043f04d9187f23642707cbd11be138360e0859c9c07179c7014e0b88be11e2704c1271baa051c2b34e0790be0fe42ed4e05824e144a42fc26310be0162701c32b04aa07e40d0821a9c0304bc13580c714720c64555c53903f60022221c0450d621cd44cb8443155537fe267882c9bfb098c1968df0882b113c1d484149bf701ec03e83748eab2f143aa4df980121d22677cdf116b633ba6fbc7bd0d0d37c61898311024e37c26facb5b183d37ce25080e71b6d37c60fc80589bdf1a5c3724ded87f210526f5c20903552f7634b8bdc9bd3055c09fc13f0315379e16782d110e137960578cd89bc72d8410a85e90ade1ef41fc8a6a991f098c6474de180e214c45854a9f8be62a7a6efc0d900550a36058828c9bbb22cc15a88cc9bb7117c05b847e9bb3117c6bf4dd7862e173c54d85109bab307c28786550b9e0c5a6e9c97912de237c48686091549374630489789b9f0c9410683109b9b0ffc59b4d259a4a031a6e5c71313413506063806c970309ac5c04d139a82344a6e4c23b0c4930f61758c3c9b8f00243f24dc588ce01a26d6c00918ae12e43c04a1784ce285a58ac61916292d166818b4488370fec20d49159b5a130448a4dc38056129a6e0cad9062e08d40ff4dbf92de22ac2d8897a9b7b08541a34dbb8cb6129a6dcc32d04c6361a21ac44b086936ae6938263041236aa6dbc02f0056127a6dac521127934fe26b8d3e9b6710cc3114db184c6195a6d7c921115616fc4b3438f84c60c8c176831104560e3a6d6c90f0996249a60ac661182936ae1968310922b131448a4987930e0aec15e88969b531c8c3cd430f8bb60c3c32b4af78ca6142457b4da7829202626d2c5110616176a6d1c50b0a1a102c09380589b4323641a789069b3f1f846cec26b0cad366e39c8d9984d61f826cbc3310d0d066e0cd88aa96332c6446d4d95825a14c42874d939a1207fa6c8cb370fc1363e2ea8d670c492de60398b789b1b117c6ad847a9b17023c0d8413180e204c256dcd6713762b6a6c4c26105b6205a6c3c28b050a0bcc05d4d8581ba20ea6c1c46311cd32963308ca50cad3606231852d0a1535fe2758a109afb167441d82a09af7119c4914d79812600aa60bc64d182d057e0b3815e9aef0d3c470415f82be143a6bac5310a1e055c2b349bb87f626ea019c02b005a00ca1ddc3fb077535ce475852111cd35c613082d7050935be5bd850a825714c4095850c9adb0fec297850a924719543268ca090ff21fc49184bd10f90c0e0a483028af3033c2bc4d6b8cfe33fc3544d69811600aa6b3c5d5046e176a6b2c2b5059621d26b1c933118e2a5c4474d6184d201a26afc8e1069e23226aec4a301161c8a095c12b00d1356e2858d510a21356604282aa9aaf250c4b78a911241355601582a49aa7332c61a8d5182c604c24adc95b111a130c49840c58242206c062811c8337066c4634d4f92e218244b444358a5e10d26a6c36306c21e9269fc45f15ca196c69f84a29a97099c6a4c65d0cad351e32f849c9a8b099c55b4d4383f2176a6a0c93d0a42255a69fc537107534f632f86571a7709ac3914d398ae225d2693c2631a4d34de68181f90bae176c1fd86248cdf1a543374d3585ae346a699c8e7019a21da698c335199d21fe26484af10fd34be16c8d1a9a5b05940b0806904d20262695cb6106620ccc18280590816176a694c0c70fc1349e196828a9453058403484670a1907de11e81f714513496004842b166d348e3e28b3788ce2cda569c26515a53486253849d09ca01da68fc40b07613476477860911e51e7e13086b9054d003e007879e9a3709841444d19908e22ba68bc2ef050d345629789889a271aec36c891b12d22af449e4d118012002a687c02b0739262600487c492ff25fc46e82af121525fe4bf89889a1b098451b4d0b88ce01b2098c08d02613426233806a868b015402b83449a0f175c4ba4d0589220f42681c23d046a175a098c141026102fe08e811f028a02fa680c92f11862a5c4454cff8c721a1a67ec77f0d7a1b6448388c1100e222267dc2f1050933e64b3896f0b4e22aa67bc9430a422572678ccf1127133d649f852112b133ce343867f06521aa2678c52112a524de49b8cf110fa12dc4934cf1895612c44414937926e248c261887e99df0ccc02c43a5874a1824033875c99db098c6094ce98cbe128a672c12702920c5a4ccc9990521338e0fd864b08c601541fc8ce30baa075c288812d0f49338e0fc84630a6e307a66fc05907f21e5266ec2630bae1794378885f865a217a66dc23906cd333e0d282e9051931a6328856d094631a4250417b84c605ea665c45f104e2a342884a1b88fe11e404d84a9143609ca662c45f0d0619fc2f487b5028605244138511151a11fa661c64b18861e5261ec059066a30f2660c4e717fd32fe3298288997b0e6c5064cbb97a613645084cb583420a3204fc0b5013d32ce2b68596995f0f342c14ca795020fba652c2690361082e0b1826706322bd410581fe994709a400481c710dd328601682aa993f0c6411982aa90b7135442d4c898aa211e2643c0dd0541263e2b6898e990318e43424c7f81ce00aa63ec1450319)) (q (ReplayFast.packedGroup 6 0x13cc33d4eb9915e23dc75bc693139623c275ac69d09e6114c33d8a0f14bd3ace32685109d533aa447a4eb1834a3abe0f981ef045a073a611c56f18453aa64778ea9115e3ab447985a111ee23b46f188f09d5b2f9447b4eab814e1d22754c01b11e93a7e3498bae9d3b0bdc33d4e09997624820f2c4f30d3a19ec22986490afe083c0f281a8803723bc00d880304de23dc349867f0d0608641a181471c12238c73c85ab11e539e62f188f09c131a4c64b88f311e217a474e4cd18ce619ec32e82fc992f13cc64b4c2d8072297a5bdc2f71c1227d25a8c24f0c852d2e34f82f704b22d2c29e816916a1006e477801b100723dc50188f08af30be427c8ce088df0024594401b88de147473288e711ee23cc47288eb11c212ac00d85790cba0b9c74f8c2d13d623c22bcc609107a1ebc464834f055e2a943c587130e0e0d341488293090e06ec0dc8578803723cc5bd8cd1003616b444a401b8cba2de41728e231cf228ec1b2842b0a22006c152880311e139e60b481671ac20a92739c4f9006e109429e816702ba290a737c0090f01392617d86749c3f104422c4e1784a6068c3a0446f821a23d2051c0a30a2e11ba0cec4ab033934ae2f48d2a841705a4105486f84d221ba4ccc29301a2033c4cc405185860142221cb9908850676159819c9c131a8c7374dc19c3e01625ebc2c317ad1fde15787f69b57014c7044d5585aa35526bac2631b81354e6a98e0a8f53198c3d4420b80de082a3c2c5170f0910fe255843e871f0d641c74d0d80ae36aa514c1691451328e3308ca28dfb130c37e4a7d896e29f2682c45d1c2d32ee2568a9094971184525499b8cbe266a634c64b18d1216e22e885a98f3120c65d4b718cc62dc25fdc45f0a2121be331886e93cb197c4f24ba38d362e8a4bfc26f12fd2fe616a8d0c931f10bc68248678cc2263a3f9c65d17f10e862b683a0892f1a6c3f94097892e025a3a0c2f50e81208e03d807d06ed1eb62f48bee8c230d44308868e88af1784724410d91ee39944788457104604346f187ad18f234823d6c4630cb6138433c850b141e20cc54083f4821b23dc73288f108ae208c08689eb11da23cc14cc5b711c509b65e48866821b118c32d845709c2128433c850b106609b45408bd917f6043403b850c84db196c2b78b2f012a0a64136445794061a4c6ba86830cfe1eb458e81d70c9a050c0a386730a1e159c27983fb08ad208e73288f711e2208c5b1c9eb11de20fc47649eb8ade17a42be8e790afd208e4788e6511ee2d8c6f1882305e639ca411c8f711e22d8c5018e65126e23cc41188ef11d6239c47088771192182429089eb1549208e47b88f105b60984411850d0a1602ec1fc87bd050d2d8e47b88f11cca3a8c5b18e9b1d4f23cc44a85ad11dd2d8e2b785e90afa15fc0ca839b140624dc47288e110ee22bc05082c3152e1cfc3868b6316c13a962d088ee9d473994750c8ef1d3f23cc74ec5a111d9378e2b785e91bc615fa74dc2fb09f219e4325864d1d3617a42be857f0756393a74dc2fb1ce53a6632a84671d2f00b401582a69d2b19444e84e7389f219e4326850b106639ca5b2c67d16ca1ef2749c8bb10e622b4066853e8f7f196c3df4e659cca23da748c6911d153a3e3248b2508a9334647288eb11ce238443b88c90a423342746c3a311c53a2e2f9867e9d13258448d85bf11493a1e2d988aa9d0b3a142d985ab114d3a1648e85ad11313a0e0d281f303de09340e74d71834a35c2579c56f15e53a066b184070a311f2605082b30f910fa634f89f504b20fa43244e7d89ee39f21dec65d09ee0ef209fc567027e143a73fc56f0bc215f42bf8d1f184139f617d867a9cf719342864e799a3e10f66b3843d0bb539de17d8c2c9ceb13cc7384bad8d4213dc5d64e7395020fac21483d69ce31a7422985609cdf09640f98b7d035a0e5c10b8b548abb09640f881cf047608e4323855d072939b62d089789cd7085402c40bb811a050405d4e6985f619e2578c0a115e1399e2908cc69aaf33dc6ab4e658d221b944784d758d261a0c33f87bd081a10446ba8ab49cc737b46fb4dbb925a24f429f895697cb1a445f242b185620b1c43a47f78fee2682690c65b08c6143428580831a4131e632e84630a16020c6dd8c790055398611c81ce9cbf18244b14e4b9c96223a72ec45f1cb713a423c49df8056277a72ccd69102d395e0048752818b02d417984f101892e7627b8b9c823f062427b811f14e205941c84d5584c231c46aa4e5585622312458c8fb11622b1c43c4e5392ae05dc4444d35834a34d2728c90705762362727cb610a1a08540a18058903f0fec40f4e4d82b6059408f4ab580aa2ad2725c933128632544634e498ade106a723c6f10835391649984af1285390e48b895f152224e2720c8ef11ce2a4447145d38ca204bc2e98b809c7f193c1434e3d81b600aa71dc45f0d0619fc19787bd082610346ad8cd883a7074c3414e3988f638e470546c98d921caa71ccc13199538de26784c9124d38d645782cb10ed38ce0fc8b809c63059c29e4e2f89de11e2716c35118611c9622f87249c5714845524e2987f22f12713c0b3186938960eb8686849717c4103824b1602176c21686249c47118c4114e2184ca106270fc127135e217a70ec32f11e1345e131832f0f0e345c05881d693c315cc4f0482388ce208a70dc2b50525) (ReplayFast.packedGroup 6 0x1a42338d4b1d7a237c7398ae3111d00663038e911a9e15bc2f480190baa347c2be40038196199c7548003121a3a444848907003216ac47c40198bd215bc2be83ab178d000e0018884802b32440ff400383b61e2c06580031c562304456856f0cba30743b840038196000c00a8e8707b23a44742401582be000c0ed878b0196199c75480151c561e2c43a8019037b16b445540198a421a3c4ba897911be223c1a4856f0bc22c5423580c30fc5005600181db0f16057c06586671d52005471584ab0eb21c842d682c10f461fb443885210c59000e0ed878b0196199c7548003003222cc46385ab002900d61a5824106e9006600181db0f16032c3338ea90a421a3c46388c1069e3a442b78e9b04ee22b2001c0cb03b61e2c3338ea9000616ac00a87bb00320b9446f401991be25d432e82671d321ce200ace9119ea1a3c3eb89708007076c3c587590e42057c06586671d5216243b3801502ee0b0c05081d1095615d433380030e6e1cfc35d86dd13de105c03a810700f200d436086c70dae1d942e4824106a20dd200ac1770586028425580cd003211ac37489a30d761214245400383a215d42908c950a2a327425580a3147e05dc16180a11732005408386c900062bac3e640158dd61ba453186bb0f9a0054395821d0089000e01a86c90d821b0c00183c30dbe1ac42c6831d03b206f22c4c0cb03b61e2c7158728890b162424282948e53199c75488751d221ca417d865d04ce2be449b48918cba099c151487591be2be449047bb99ee2a923b3c5210d1e22241a7856f04ee21d237bcc2312e9076e0af80cb0cce3aa438381db0dee225c2d6876712111bde48086f7120223e43dd8e7709f20bec3268e730a7e030c5218ebd03211eee48088790a4203e4465865d04ce0b947118739120d1d9e748890c83b71c1c0af80cb0cce3aa40ed86290ece22ec25585210a7e2af424380c311660ee42d68891124e3a4c32e826705ca2acc15281c106c634943b847678cce3aa436c81db0b5616b40af87070e261bb439d80cb0aea12ac51f87671062148424383c507863b2c16087bb01420b0c0bb8c95193a041c28a86c88ecf057c38384ab03b616ac31480cb0cce3aa43b382fb1126148429f848701860ee449388cd0cba099c49bce990e72246a493c2fb006e13e45218c7307e606441d5807108b11d9e0af84ab03b616ac2d687070dda1cec06585750cce3aa4449876701420b0c0bb8c95193a041c28a86c90a421f323b3c8750a7e197413382e501860a941b083631a4a1d9a449c4ab055e1c1c3898521154e162424348858cce1b6475447bb8b5a21c2394c8cd1d36236237bc52119751b2601a86c900290b0644c8af91125076e06589370196221449380cb02be1ca438387130e7612ac51f81db0dee3a444328cf51d0a1eec24341db89560b0438486ed12a63a440ed888a92a712ac16087090dda223c0edc0a102ee041c0ed8ac6910b057c06581d10e53249c38387130e7612ac51f888509561c1c39d85750cce254c748888b1a0233d43948c9492a712ac383873b19ee392c6b18729957a1f3428a85c9002a1ca43b24885910a1bda49bc8c31d22231a493c9591d222572442ce9110ca33d455e8487123a1eee1e283c315f23b2c46d46f78e0e1c4c4368cf71aae121c57c83c507863b2c46f415f819624ac0af86090196057c47d8933125616b444d85ab121e18a437b8885126d1bde3338ea9124e24ac2d6889b0dee1e4435e878f0eb616ac48785210c5222d440287bb0c5a21f4442ce9b125918b616181770a9618b41bb8375063a0c7c1a98e2c8def1484764892c84ef352c1728e2282bf24bc748893281973afc06588bf117a168446140cb9d7e3b143338ea91d9a1bdc4af890312a633c472f8963019616b445040cb81961e2c552868f12c223541a4865d04ce0b9467782a505460fe43a9815f1d9d032e49c87850956216440a87cb12be1c4c3838e430a7e121c06183c507863b2c46a865d04ce0b9433c82a509f20d24442868f058605dc66380cb0f22145413b86bd06e91bde75f86f7120a168448441738a2e05cc2a446f79d7e1bdc49d85a1127d221e1fc8b370fdd1bde7668ebf1d8a1bdc76988870b72228a768c1710a95221e2db89550a42199c754891912d23a6c443846b019a030c46b8c2f1da13b4e2d086f69da3099c1728ab3054a08e401683631a4911ae25586fd08d61222559c65d04ce2aca37bcebf12d61bdc2d388a6888705dc20284428faf0d2458c826719de0fe459b800a8def3afc766895919ea1e14255896b0dee1c843ac878b12e220fc75f8cf512d6184441087d712b23b143338ea907b23b44347860f1d36222c0bb8807080a0c742214e9b9ce63a6a768c3491632197413382e50cf233bc15282a309f20fe40af80ed1d9f070469246f783a212ac43287d70e261c1c55e8487123a3b1c1e283c311163b2c17d84f90dee236a766cebf125624a42d0892e9d970d3c15789989d932a9434788cf0692197413382e519de0a941fc8b3700553b1e39d86ed0e120142762cebf1cdb25bc73689669d7f199c7548ebf1d871a444e94ebf9d7e01cc03886671d523b06692806c9d7f199c7548ebf0a7a058c0b3816915361e6c1358af519221fac04c47e38cba099c15287e305553afe3338d291d5138161fd8e051c8d3af6096850c9d77))) (q (q (ReplayFast.packedGroup 6 0xc32d8463031a098c39c8657048a1f84700812f090a28e429c8d4d001214a40fd8b81065a0cac1fc83990bb10ed611881f0840f08641a3418d831a000c10383b519f1116e133865b01c20b9c1ce43b58b92194c22d812f076a28e418b8aab0ba5172632d84630cae09ac22dc7490eba169c3a94207831a000c1938e6d040e092e0e9867e840f000c2a2818d0cb6118c1258653040e1384391812f076a2e042e9831303f614e41b343b58d862f12103c003031a092c32d846300760ed410386710e4604bc51c845b07a61794251849d1702059c0fd883a840f194c2a285c9025e28e422d85e51702174c1898797040e14e466d81e88bcb2f1433e8dec8b9300b40358c528497151432d84630cae067433884e100763abc3cb81ad00a617c46a1824b16020fec6e481f08a8b196c13382e51d2e027409780e706c628e41b7c049054d0c9e17d87be833b118c69d418d831a000c231865b1b3505ee2b7817b15b5063610e815f8bd22f1a065c64d0ce9000e06580031286280c49e40cb800606742fd896f02be000c17686671d52098c1918287033a1a7c1c78b4d019617ec0c68327062e02ec2bc8324864f26cc6f5418d8bf60634192c36f12cd0636176826306460a1c5a68579017627a418b864b0c9a06346f5415f800606742fd815f12dd063634f825905ee2d2c7028c1f0a1a015c02985e7064a04b458a8649072e167422a871b0319057e0ce80030bf624cc3338ea90db2067419380cb000617ec46389670fbe33dc0af857906df1694490432798ea000a0afc86d11be057c447419d833a000c33386c51d5106760658e6c82bf03e43a1874b14c61b740ce40cb8006199c754866f064e2d3419181a7019627a463a869f0c960e3c1b78d7502be04bc2fa8a850c8201b4313436f834e115c3f0836f0f490fa61fd8d0b0a210c9e00180cb0cde199c75489750cde15bc22b8c230bc215fc1938e7f0ff609dc5e88b810fc10c9e34f825907d22edc32440cb800619bc4ba80030cde032c4b7421d8ade17ac1fc821d1a16363a065c0030cde199c75489790b5a22ac6cc80ca82f7326c3d840cb800619bc3338ea901961ec419381271bad032e2b7857f03462a6c10e8bd100b237c45a2812706b61e941fd83bb0a25000e065893d0196000c3338ea912861fbc2338244819705ec4ba817b019615cc3338ea900060cbc0bd82630a8a119c0978b810cae35d464782090d0219b4142454582f61f12160cd4f0d1d05ee001817b17ca199c75482c10fc212145bc817b0cce3aa40018be505821f84692848502d22bdc59b4485825e19442e983c10a250b06001817b0196199c7548263058217242f2862d08ce04bc69284850d821b1c2a28a2915b11b1e50f86c387f22cda2f2c6671d52000c0bd85c904c60b041788e030c5a119c692836f19f6287c2f283f91b490dbe097846704c61b04361828115ea0dba361c12f08ce02645bf80c68d83029c06b80988c5b000c0bd8be50fc1172630c81fb19b905ee06586671d52000c0bd8651048a39b22c4caf506cd15160978263065a09fc1fc809916fe144a242cdeb035608545c0424584c60cbc2428e3316b600b4035806900560912242c7870bde37020bdc0cb0cce3aa40018263058205ec2428545050a0a2c17980bb062e2b640fd83508a8b0cb419583f90fc2119c09783990a260eec6c744858cce3aa41318485035637ac10b82151a6e0c42242c6671d52098c0d087e108ce04bc1cc836f077614f46c78af507830fe41964399939218121b7c467183d05ee13182c1065e272c1cc817b050a0bcc33680bb06de195a1ccc26305820e640d582171a6e2d6a1ccc32f04c60bc40d082871a2e1e1c05d85ef1b820dbe3e38d0906a328a41b342c18cba307401689de84ef17d45934241824e375210fc053034e18ca0afc32d00b2049c6ba40cb8196199c7548003003225d2065c6671d52000c00c82630ade032c0af85e1162a36446fe832d06ce2bd40dbc0c700d1057e00186671d52098c2b781db0032032c0af864d11be08746fe8349043e090415686d9036e23ec497889b10fa2fa44d3871c84830cb46fe8263143e0a1c0d3885f00b207ec055806906cd087e17981d8843b15bc2f583f915b5076e1788a1883b3098c1968a1f050e069c0588058836f12ac353896f121a374467b87bb0f161c1c07c8d57111e0bcc5a1415f95361ce2067c5eb10bd032e2b782db0cba2bcc60e8e23019617846468d0e81971974353899280332b74002c32f0f0e1ed40938c8e8007000c4a180030196199c754893d16c2221c5e240038196057c00188bf120a199c754800512de181c7488d4f0ade17a42ea83f9178d00164aa896f1d2225ac00c85210f0a12ac42e88190f9e38ac1a782af0f161e343c787910e761c2438987070eda1d6c35e834d13420a4c243843f0402033c36781db036e090400281d907322c6a0edc85d0f9e1b3c2438819083e30c41e084170a8e00140ec836f043d006646b8c2f04ce00644b441d986e20dd418d85450ec21a1a00ccc0d0e71000e06586671d52000c00c86070c122fcc4ac89570bc2115c2bf8b150bae320c104812d00d2337c233826b1d7a2bd40b38da68033199c75480cb00060064486815f0956199c75480cb000600643038dd119ee25d4591856f1846178422b8b150afe175c3d283b10ff6) (ReplayFast.packedGroup 6 0x7d66d586f0831737e472b85bf1cdd04fe0c5811f00062ed409f8cf88317047c0018bb50d3a39f401d818b0a5e14c43d2824f03ea0bc433d81f10a9e08ec32341f5823e000c5da869d148239f40c5852f0a621e94127803b027e07d41a4852919b608d45a8864716a607b42a782170ce601643278127071d07d612785310a5e2ed434e81f50ce6153c32386490d5e07b41cac217035907d6127864f08222d445a981f50c9e324c18c81fb1951062e1ca818a83eb049c02c820703e910460378073046e1abc18c831103da049c6de418b8006047c34e8e7d14822ed40db83670f4a112c0c5438f862e0c6c46f82e1928624cc46387c9111d09761178646827f047c0018bb5027e14c429787a512ea17842b78b14827f097408f80030d3a06dc09f807308960d9c170818b8ace37a40c5850d028e2d5a09fc003023e06dc5da813f071e0e56063806a871f39bc03285b31bf10b8634e84f70ce6192c3268e7b024e17dc2be8d1f0a1504fe001813f0d3a39f401d87a5049e29d4170812716150b8612785f700b22d440d186af03d904fe34e8c231a3e0ec4228856109ee04fa12ec11f00062ed434e865d173a28d451e86730cea39fc12e852f0a6226241b080970ee20b845768114812f025c6bd42e184ce19743b8812f08222cda12ec003023e1a7432e8a35173a06dc12e80730896096c216813e84bb000c08f81b70d3a197451a8a3d1cfe09741b0898884bb19740638770823f000c333811f0037006c75c411f80061e3c35089f10e56000c3c786a113e2047c4ba417b8a62345208fc0030f1e1a8410e8bd1023e098c5a682ed16620e3c0d3825d050e01640a28396823f1e3c3b3811f043a2f442b7864d0c9e05ec68f85090ec20c5a08fc0030f1e1a844f8821d17a215bc3b3852f0a620b84519803d023e0e542828d9e872b08745e8856f0a5e2cdc0bd8d8f017a141c3d881870295047e35082f9023d0b86350801106ae0b842a98395112208b46be478f8f1e25d43c780030d261a0c33f8bc5081a348a3c7c78f00061cac3cbc69304951e3e3c7865d00061e443b3851d1ba61e2c3838943126638244b7441187fe3244208478f80061e443c789748f231a4c5de478f80063a7c5418d9a8f0b1d0c2be8781881a01623b8c267005632823b3c0030ecb031c00c87e08ec3173c2be47438b02085c2be472b92de20fc4b3441180aa0d1a00cc6930d0619fc4f88333178a10444e385670ac2365427b818a8007000c47880191406000c47b411584d604bc00480990886052408a46cd8fa6207443086cc8e531f2c40a88590d99000e394800312e917260178dc28007000c00c85c90e861cac270865b08c636a23a1c4e1018e36da395c5390a6e38041ac80088db31d243c085bf0ea5172639480190006172429b85390db11ca636280188e3b231c46f888f0deb0acc56346df85ee279a36cc7a506b238422e4c0031a4200641ab826705c2000c04e865b1d2d0dbe32d80e105ce0dbc3d5454586ca35f20c6c24f038207c200cc019031a23c200cc18d00321bd447b418d80323b0c0c689748887385418b418d80061b6400c818d1d86118c2e48cf887830f042ec418d831a000c00c86d916221a444ba418d831a000c32d80190db2138450483d903a20c9c2a28b110d222574314893312de1f7c44788c712ce243446f886d1052130c1a78ec717ae1d643c5831b063a0c7c36f851d0c221a3c30784428dbf118c2508db701ca3804692823517011b660c680191d8625bc7618324831b000c00c8e9108c606342e489748d9f028408345c989c2196c69d8738831b000c00c8e91031a25d225fc4bf121e130c43d44bf897e133443e430f88c6127425080830b91063632d84630ade308c2f08d1f061e144200cc18d00323a9a360c3f307e2103c22c466f85e61efa2f2c9eb11ed063600c88f30bca00640c680030cde138432d8a09021a14745648673055a1b0435346c79aee0a4a360c6c111e21eb40ca8b6106361b1a360cd1d0d811b1e3c5870904e222ba360cd5f0d1d19be360866e8d870bc475846c1803223c400c8b62831b0634337c01911ed174e2ce8c52831b006447880030cb6063427080190ba63a822f2cea511d9174e231856f183a1c8a0c6c01913d6063447688e30b7e22520c6c0030032043429c85370cb60b940c684951c1a0a9c150826900d60d920c6c2e51666000a00cc18d003225d2073ce8512d6228c2e2891880330634001865b08c6006470980e70bca000c27084e50952174c28e862d0f1e1d6c48389571ca62ecc2a545d38ba6000a028c4c300a1179e32d87228bcb000c1338019031a278227fc96112d2169c452445b855e0a4a073c0030cb6118c391401981ce17943298019031a000c27287c5025e118c0638b370a6e12541ff809900aa0302073c5e50ca600640c680030cb6118c39185e70a6e14e400484ff01ce116c336c2fd0cf1116e32d84630e4604bc2f385370ca6036c63480991592044c59b8a8d10662f62073c12f08c6116c073836101320c4c0a480c089ff000c32d818d0bca118c39185e70a6e147432980190cf20ab417282fb166e13fc0978b370d0e2a3419985850182065404c80c30c5a1e2c46c87090e262a74458462d9b420b022f3c46315fa12822f2c00308c6196c32b818d04d61f122e9c4e11a41172603b8512831b)) (q (ReplayFast.packedGroup 6 0xc32c823901820c0c34e852f01de079c00481b5045629ea0f3c00300ce095a060c0c10006095c2b881e686ff0d9c00a4351847214bc00182570ca6019c09780090886000c12b857112ea1a4c5e281cb938e2cda060c00304ae15b42b886530ca208e432c83510396163c217802f171214f409783cd0936124422180990cf209fc0a480c105f63a220e5c00304ae15c411c81cb00e63b021a8c00304ae15c411c852d0a5e0d441e881cb8396012412785828397072c5c4858300d608ce11981b4839736cc11b81ca86a3000c32c823904ae0c0c297856d0ae2194c27986730cf21a4c1a8858f005e2e240978b3708862f3c1ff83f5141e09721a8c3f307d600a45408b36868f01bc034826b0029094630e825114f62d4c2ab8392861724341a788de860f10bc2198594802b005418c422d846208b42cb43038a9e155433942e18b26191212ec0550ef1095e11a8002849f08f431142358cb208d42338d9c8473031c0018067018e000c11ac659043b00b4017859a83eb098c4e741e78d8a25d20f2c59b0b2a08ec31141bd8cb2070c2cd416b8a4205aa0bdc67907ce07c20b5c7451c55056e2cd86af0b29045e21684290b2904362cb84310b3502fe1d58bc4812f1a7473e401b806e0bec05f40038006005c29687650219005e0018667002e006a00cc0bb062d005e00180190d4227c400b84f3012e0d6c1ac87a5019714bc2238560817b1a842798e9d175a30b204bc0190d8a25d400c80030d8a032c04b852f0f4a07ec0da87e0812f00643628d288033000c00b84f300321a7422986730cba02f404b8eb50a5e39c205ec0ef0a62056c2b44097812e000c00b84f300321a74339864f0c9619ec5da8453022e39d4297853114be02f40f387a50c8e192411b8ca9040e0c4208bc69d03ca17dc0938c97028e0c4a077c52904ba0d9a04bc003002e13cc00c869d0cf62ed422980cb1cea14bc52f8097017b334408b8c96812f079c3d286190c8d0066001801901de025c05e89750d26275a05ec0030f2e05ac05e8d91065a18140298e33071d02f613180bd0fc204bc242852f0a621e9429482350782110a0b5c56f043a02f42f6885f03f6173c6ca8366817b340c05e8dc506cd025e04b801902d60f541978cf882d70064001879112ea08746fe40ef8032000c00b84f30cba0b6c33c40978032098c001801709e628240c582f10c96193433d81db0d26025c4ba80bd06a208f41178239046a07ac2ee81a107f2181205ecd031a6e0d9c2988c1e812f0064001801709e60bc433d86931266062c27982f10cf61a4c4ba84f305e219ec34989431412237c3268dfd0196015c60f8d6d0a3a05ec0fa40198006025c05e89750d261a0c33f8019178a0c1c20680ed9a12144205ec003002e025c05e80ed01de1e5c09f40ed817a025c1a48017000615040b580ec827f25bc0de897881db250c49987df10da243446f88c7111e03b45b784b1063e0c743888a0b1d02392a077c4f3006e0bec726836700e605ea05ec0970006005c1b18361017a05ac07740bd8006025c1b08363173a1a4c0774097812e02f4001801702d624cc46f8943027e14740facdd30f161c1c07c888e827f000c00b80bd02d634a208fcae102a102f605e806f00e6025c09f80170006047c67c817b89e600dc73e82fb14be157c538411f827e000c00b869304962c5c27f40ed921a0d3c17040bd8006005c05e816b023d02f604b813f002e000c00c8cf9006e0bec05e40198d260064125817a812f04fc0018017012e03b40b5897504ce07ec425831882d713cc349868306662f142268bea81db099c32e8b9d05ce1a4c15280d90fc1025e0b5809701961e9429780c701d9025e34980190496025c2b98d4a82d713cc0c582670cba0b9c0b540ed81da1f8a0c5c65d17ed04fe0018791027e01cc0fa806b04d604bc2218c9106320d1c02a83ff031507d60fd81cb80d606d613587b6827f1e4408fc0cb01df1e942978d40819714c40db40bd839e314a00bc0030cce006c001811f0d3a04fc00b8263169a0c8c1768287017a0d5c0658bad007602ec18b84111bd5032e1918b4d13d22eb40d3864d017635d42888d1f184502f6191899f0722062405d4017827e047c0018bb5017a0d6c1ab83590396000c34e8bad00761044077844b0a5e06d421680cb164a17dc0c3801681df03bc23741b5889614bc323837f0acd03be4d28c571cde019460389b11bf2033425880a1056600c40da870e817b047c0018bb5027e03bc05e83031b5d062e1858d930a2102f612880030d3a02f453a823717a20e4c18881870c9e17dc5aa867281df047c0018bb5027e03bc0c581cb860633e20c5c0030d3a31d45d6803b082239fc313844b0a5e10b40658a75164a2f445a485f681971a742b3850b0716032a077c11f01de04fa0b5c1cb054503be00180bd06062ed434e8bad13f610d406381f501de05ac0c5844b0c8e190412b860307ee093a0fac435036e062c22581f50c8110d6297853103150c0e34e8b7b1cfa00ea05ec0030d3a31d45d6803b082239fc05e84510606190c21a825703510c0e2288bd10bee18f40c381270606052a21ac3b10b0902f632085f50bee2f440c381270296159c2b583911bc202f457f87dd0a5e0452208c69d05ee15744fa43d584c62b641888127025e37ac6c3438f842e36e2127c3d50869) (ReplayFast.packedGroup 6 0xbd401b87bb1d0609841af8b7314311eee06c803705ea05f408c806f01b613e420787410d5e0a041af84108d5f0bd4126c03715f5044606d84e309de13d417a80370222029c00487cf0f7e093429e81f10d5e1eec227864508260fba3ddc9510c76031c55a411182221e9406c803705ea0464126838d05021d02088c03705ea036c08887cf12a213d4271853d09de00dc3ae87a50c763424285475d85ea0964016871a8933029c01741cf8bb225d2084c1a104a61d0206dc0db006e0bd406c811d014e1f8206dc0d9006e0bd4121811c81b31d7408482f5006e35a43c487cf1412036c01580d9039e07c4207c25912d9036e084840f0f121d7417a8037049a07c40e087bb01b6126424d85c88ebb042417a80370386213c41d83cb1ad2103a0e1c1c3049a07c2222c3cb088a0fba084c10905ea00ac1328a370eba0a1a3ebcd31075628323e7cd351d051f2e35d853e871b01cc037824d03e201241c6440f85ea00dc5b583f307e2060c20787bf866a32d402c47bb839e01cc1eb47b78c3e25d23c4c2f50c9e38fc51b875d864623da06bc0d702fa2cf2000cddb016e015400087bd0ce20a1a320c4ed1625048605b82f309e22e0c090462d8d2619fa2acc6590f1111de1318287143e02dc10b805887ff05243da414f88ee050460981d71cc5046e2b68b66800b25cc4b887b7000a046c5d18974823725d41ff87b7000a23642e185a90ab20ce43168641023625f40a74641914606941748ccf050a023c3ae414f8672046c5bc8db30c8219a43b989a30d76053c47846418ada0ce415682bf0c8221c475581c91c7e165a320c56d067228345988ccf14322f3c32a8d5a8c5b0ce42e085a90e5624645068b31034a333c5e78e951ab515662e0891b0ab225f408d86410982260a2acc5a90b8225a448d811b125a230449e82b510261dcc4d186bb11e20ca40a7411b8ada046a237cc85098224b20a7c51d0ada046c5bc893d1b66121c1dc85950b06193c0d78af5052214f41a48313025e01b20a6c14f029a0a4a1ffc9750f6e117c4788cf30f6a17f4093882707fe14420f2c55712e100164b9846f000a14742ac896b1212236c31682bb0f16294c4ca84ff095230cc49784af03c91566237800512ea14742d485c111ae241448c862d05761e2c52985590a5a313449d8813125515663548641198a2f844954555977a23c2237c96d000b00144b841e597c21eea002c975000a23c208dc5370cbe0f340f240058f6e15b43df8bbd0d5215642a885550a5a14bc298800512e614744c085c30b82046c3c5892d11b2241c49e8989114a2a9425788130c0e1dcc55f83ea82372604529811b119e204c468411b94a619a443f871308de204c47e8c57113a244408d88b688df23ec23788b51136243c08dc34f1a1200dc22d83f501862f3c08d8b3f0a211efe22f8cc50d5215446448d53075e332c09384908f6f1edc4b847bb92b214b449f47b792c216d44b9462b82e218ac54c47a38636286a3cdc2b911191e460d3857e8c0b20ec2ce86048f1f225c16988788ef3192c2bf47718ada16523b3ce3710fa13044414765801217223b0c8db056a230a3a2c20903fd147e1e2851e8e870714659448b804e008c24588088a3f147c243472b8b82170c44c46f98df225dc18089628df32ce463088a88db3086c4bb866592c6111e2dd891c8437111c10d891e8c9324ac2d189288c8f239426088ea85330a6447644478b6a111a320c9550b522562291c523168118f615d89848c7720cc6534605980e28546fc427f8ae209fa2fac8eb0956239a228c68308a219fa2eec4ff123217044b5422b8c7608ac2eb45d3820a20b227dc03709f5163e01b81ec8ae70b8c01b818c860316f445341eb860207aa2b4c97f130223122b0cd6510ae21ca2afc56d0e85157617a86648a9f117c717854e8aaf16d44b0416f82de30c22a9cdf70f7a2d7a201c4070806151a2a7c45f0a1a304c66c45078be2365a27fc5a90b5e247224ac5a30b5e245a248c7b500b21a1c10a857e84ab09540f982170c8912161778a1888a3180437c444d8f821a0a225cbf10cd1111e2e08916843716dc4b241df84a60e340ef821a886b02bc19544298ada195c135821c882305f457743f78b7616f444c419b833609d21f5c1c30b0505d60ba83728657098c693832b04120c5a1d8c3b114e10f9e0e28c5287ab05dc43b43c187ae1b021dac4f11cd10ec60c7814508f50e4e2e986af07690e46054847c871f13c422f8a1087170004705437f88be38ec34180010fb211fa1a8c265139d09fe31089b484af0f440ad42518cb230aa11cc9d1177206a402b83b084670714172876f13f1079e47188f3036b171444a40f991ce239446480f910ed05ee017802d00d608742c185710c450456179810081df0bc40bd40c1800608e412b8571018204b40b4834681830d4407780c11d86000c11c81150a6e1f840048361194504565bc8d250f3503be00180c104ae194411c865901de06d434f86df13d219d433982f903ce08cc29b8495022908ce29e8b7909fa07245c941e78ada00ac3cd802d13b61b620dac0ef01823b0c00182570ae2194c32882390cb2019c097837f00e618745bc8443036a079c2c180490465079e24d8491013209fc33c41b584ba3732077c0030182095c2b682390cb21a7433984f301de1b7c128843481df))))) (q (q (q (q (ReplayFast.packedGroup 6 0x240cb8d10817300243a98dc70a8214f405c84d50b7639ba05cc53d08c60024017883b19d202e403240fb80c626c41a7800914761a3c4c486070fc22c8c0af40b99b8e00242d18752806b03ec1a7837306ea080c01a84410a9609b42a6403187c602e44ae81f50cb628241d8895d03ea196c48688df069e231c47b86730d4e2ccc17e8031036e1c4c22d80c308ba2ffc1e941b7918e196c44788df069e1c84403831b12a225d40db830e87630ec44b7865918960bec33980310d4d0ec64b3895d0846192c326865b03ea0ec44a889750b4225e423d84790166310c723850b182e14f2211ce69121a257444781f502ee23dc4a889750b0e237c463890d055e0d3c0db830f06360dcc390870904e6026c58741b78a7206da187c45d08460c3c3d281fb17021c8a187c42f07920c3a211c49d094614e429b807710762a2c22140b992ba07d426b865b0cda25740fa84d708461f82018c0b908ba135c018847a8173196436f869e806300c447b84d708ba34f2018c03105e2196436f856d1ad21a7c4fb80b88d3f18fc57481f50d3a257231fc4e9033707d44ae4031855a223c04d865911be22ac3f080af118e0bf434f8a650ce6250c25484ed019a2484018870f020606bc3758bab14c615b40cd896687631eec0fa424d89e200dc7348b1705f619341d8807100de297c31f824c8f7f117c4a847bb94961f823dbc4db079a127a3c4c2bb17c11dc61308a188ebb197c24d816702b51d0663f8c548def2b3c2cd463b838a197c2b6886f043917de32d865909e6114c34e8eb51d7601cc1768a0f04b610c41f945e797a611ea2c8c6a109e63a722acc4130c7112662748c34884702bc230847a8757394c483419d93721752033c55907c615640ce895d00ce312c26b89ff0cb215644f481f5928607d4447406787561564033895083eb243453e88de80cf076c2ac88f71036117c03381f4881f117c4e741ab83560b6c1d5c55904c234e411941ab8cb206ac1788a090ab20eac26b83e2875719640d582f10ab228241d584f107c7254406088f6875706ac178855911be19644f4819d03560bc42ac83ab12b90f4606089508757250c4478a7d121906ae12f8be50cb227a40d58c4b05e60eac447890d11be0f44587845d015e1c8a1e8ca7d12850eae0ce8be512b906ae32c89e9033a097c5f284a909e2135c27681ab111e22ac4ae890d11be250c4908ae702ee0ae401880cd134e2cb20d5c25f09ae13b432c8be503b60eac32881ab00ae0ecc23f80af0fc10eae0d5820f042e2c7c666425f9d5a03047618950833b196434e8aaf13d2067433984f304be0eaa0b0c31706220584294425f87a2108c039825e875719645e58bdd12e90d46469834f11fd097e30d825a845b17842f9897483b715b432c821d04ca076c12f8351147a19cc1d5822d09da13cc1f08ba707c508b621183d1045a072408643e38cb215b410e826503b60d4451e83ab0ce6264c12f84fd07c21bda116c22d14f50eae2b68cb70ee10d46348856d0cb208741328a9b0cad097e2b68659043a11941a8419d8d3a1374339415799221fac18940e5828e055c0c740b989ae117423d808b1826135c22e8951101e25d2045c40f064e299426b865b0cf20b94349819d011600ec504869501ca11744ec8b0f18860f8c24c83ab079e0ecc02a8057017229e4047853b00de097c2c881ec8757117425183ab0939126656683b2881f135c32d819d08ba27641d78b0f0932068c2078058893315b422e857f0f6a103e0568722833b135c32d867905ca0c9c0ce89d9075a0eda0cec9d9064e196c26b8a090cf20b941db8a650d2603941d4840f13c629641e4819d0a760aa40b188e9089f2f1412a8312833b0edc1d4869509ae117432d8c3507c614e46098bcf1d4206745e28df108860d9a207c3270cb6135c33c82e5081e29e4222c4d708ba179a207c4d708ba0eae0b383aa876f0edc1e943ef96322424461845b11b50f8e60c8c3487a7135c22e865b18d629621dbc4d708ba0eac038816707a62b921d5caff08f503963488a64811726ac4fb8adf0116039461a853b084a10cc0f18cae872313c4230839086f313a46734323834e0162170c1c513c9095613581b084871a7c33941df93961a1c19c86a8839f196433a41c38ae208ca088c57111e104260f881ef04a606b206dc56d14e6219c1af89cc81af01643da8b26805b00dc17a81c301b2096451087410b3a05f40168217041208540d181df072e393434c84ef076e035c2c983e304a9035e1f7863501ae2f2c4ba40d78c96341a016c03701b2096417a8a210e82036c02c802d05ea029406b40db80aa015c22781ad075617dc17083ee81b30bd401b80d90f7e04440e1810900b2036c12c8a21039e16740be8119014e1d720e7c44f088a186c209864481b7036c27782430f7e042402c80d9022200dc17a81c309ea0de413280a701ae00243eb8b3d0796111431d8413081e07c424c8323010a073c01b811105ea070c1bc80a701ae002412187b689330bd41bc80a704ca0a1a207c385050d0de612187e082230444121c24305ea388451b411181b613e417a803702221f3c4bd896f0b46259a088c4990f7e1eec0888379014e01b21bcc7bf0f76044403980db09f2036417a80370f9e2cf420787890d5e289c1308379050d1efe06c82f50162060c59e47bb81b2) (ReplayFast.packedGroup 6 0x1b40358069032d01963da8786803f098c19782f3050e02c44ea80c10f0e075c4a540018d2a23fc34a801f0f0e098c044800100c902263c38695186a02dc032c1d7120d00ce26b83cd15be00a621286c0803f030447f400982ee13342a640058f4a007c72b8989000a00243968add0f5a06a41988b60803f065c6e380050b7a37e200dc40308d9002e2b6859a800b1e94004801b0016007c3f382e90ee62814002802f10761674019898907da019430480290a3a1cb43938a1701122d6c4918c1e81130d94004802f0b3a0fb4032860900521474318868703ae17c412040338012006c00f87e70c4a19840bd401b80360224641401f8036320c00f806500663444044c009073d00ce0cb85a91b8d007e00282e90ee6281400f828f06ce0024017859d0b0605ec30386230c9a193c014872d0a3a2d6c136401f801200bc2ce81811311006e0cb8dc70036089400f86070a82001400487a514761c9c4c48089051e0d9c019864b0c9a193c1d886f307a6307c671853c80671dcc4d1801f0d16001403181971b8e022415d8291051e2624004872700661aec502801b005e16741d28d110302019407d858b0172121c0fa8c56811326240048727003e1a2c0028063006628ec3d2877f0d7a1df43ad86070a82006c017859d0fce285c1f680650c1234442f180891d2e0ab417189a502ee0dd4085854a8113192c3268663076214f460f40338d12007e3d28005003e065c6e38063003600a43c58a53131a065c6e3800500c620ec2ce80090fce00cc2a28a17094a0a9c03286630b46315c72b8249180e0cbc6b84033832e371c00d8aa08053018c41d859d001228ec3478349069e1c9c4c487e7142e33bc49182ab00aa17bc1fc864b1b4a389200fc0090a3a148462b872708c61d94327866306ce1f843968df5131100160048419032e371c0048c07000a0ad401987e6800b0024396800506521e92002c009003e1cb439380291312065c6e3801b0cd21dcc50280331362268c0048005137e1a3c62b87e10a3a118c21740058066065c00483490fc202246778005024e3892044c5ef0d0d00a601989b10d16065c6e3801b0cd21dcc4d18009137e315c3f085fb036e002a00fcc07032e371c00d8669006626c4004877514c600a441d859d134a007c17a831b04e209cc0ca809b03d20e1408c403380121b8c019401f80121f840d889a505ea301c014859d003e1cb418881ed03fe2d84084401f8012074c64181971b8e006c3348773140a0d2400f85270d1e181c4c485fb16c2002c3a9830f0749007e14783690692002439381d31906065c6e3801b0cd21dcc5028989003e1a3c28e852118ae118c2e48c1f0c96197c1d885fb0c49007e0cb8dc7003619a43b989a30522269417a80090d761dd4531802f0df600a400f859d0c0e1a241298089090e162c2c1806484a70024014859d0c162884688408985262f8c0448275032a07ba0f6c253041207a20d8c9a505ea002439381971b8e006c334877514c606c43bd8303024e00243f08e25131106c600487e1131206c43d08b29070207b2181c9a505ea0024393819700661dec3d28005862a19542fd8303000a26bc34343038caa14320e9c0090fc22624396869b0652074c34242e9832e371c00d822483db0024014859d03e207b415682e905ea06546038ac71349065e0cb8c8300121f844c487970e59065e18185410a7a00240cb84450cb205ea222c0090fc21c9c4c4872d0006117c217c507183d0c0e00484450606002432d817b032f065c004842e832f00240cb8726883310643d2424389da090a217c42f0fc22c1c429442f8d221e92211c4f319310e7e34b86e50f890c0e0018852803712a4004802f00520e7c032801b1b8e168c2d785a90845006e1cf8065095200240178029107610bc00585a10b5616b472b8e6f0e921b041f883f303160eb43618b29003626942588c570cb60c0c6db442f895200240178029107610bc73784490f3212ec32d89e2897710bc73784a9001200bc01484490f320e7c03287530b4e1d240c589f507e6114c6418c57049a12dc4d24449885e39bc2548009005e00a41f9845319060fc41cf883b075a000c594853b0956127c62b442f873e019400485b30e9210bc32d8c57096612ec6418097134910be2548e690ce6269434e84cd19050e7e2548009005e00a42ce8583073e315c21787e50cb219cc224869d0c6a320c1f984b31cdd112632c800902f510be004859d005e12a41cf8c57005236b421784af07e2002c59485b5075a395a1cfc39f0cbe166a211cd111cae39bc1f883f3075a114c59484c11905089600480290b3a19a4156822500c6108c16782c500ca1d2460385a303de069472b4225855a0024014859d044a01942d485b11a2228843a44225855a0024014883b0b3a18143a48a2103de002c2248225180e0ad425287e68c0b00245d882bd180e1f9c3308d54885f002401780291b5a32645244423801219a44c682cf058a1f9c330860487a7002439683670fc233bc393430f8c9600243f0872d07620c3c32f85a300c90ec602981f916010c3e32680090a7a09b660f872684071a645b641f588c6172205cc5410a7a002401780b91a7e065e060872c817300243a985410a7a018c4d8834f0a3a371c15d80b916522f843b98a050d1e065c0dbc3a50c12197c03241979312)) (q (ReplayFast.packedGroup 6 0x98c2218af506aa0012067c56f019e381a1aac56f1a160eec2f58dc0851314b42318d810a1a37a42b38421081221aa026c0050c3e0132132c355044e1a3a0acc64b0ca60e72079c183140d03162058490813f02d417984f1007a048456b83c102b2027c35b80f3018a09941d78cab1cd60a2204fc3c105e613c456b81590722027c07945ff816a34ba242c9eb018d0f3e27880c7186a02cc712436f972a19645748e4909e2264c242409d9c7a0bfa024c1bd018d00be32c830905ce13945e08991079e00bc0b480490ca60dba017c09d005d01262728991079e2f040b4836f139a09a402444d78116135c32d8a650cf20bdc35345c9950e0e04633459983ea160a2c5c2e50b15164e27882fb189509461288a6e8b1f0b94564803b0b1731dc543855d841e06b22a9c2e51895118643b88eb06ff2324140ca7d11cd09ae32c8a088397052410a82810685031e4a588f10182072c27880c68397252c4ba88f10002030422f80e308f230d466581271826072c13582fb189625c44b085a112d109ae4b889610b7222920e5c3af0f6a2f1a063c94b11e2030422f8975000238e44a588f1018225d40e5869309ae01a422f812f04d6031c4138b790a7a218c00a41cb81820e2c34184f1178a072c1bf439f85f6073a193c34f14d109ee071895084ab1a4c4a841bd8bd2025432d87ad037a135c22e86790e7209ec6c58255186a10d20dec56f0bd215f43d689eb1a3e00046104095812a00d4045801e812b00d404a856f0116000c4a540958cb6025201ac65b0ada00d404ac39f00d100d62b6865b08e6022c0718035175206f4184825113d636cc2538069012a2cbc47440358cb602ac47580e30116196c19383cd0ada27440ca81a508c20f3c2cb803b06d20ab417288e513d600d443b8ac7115d00d648383cd097e1c2c377800f14c61c7c3ad80e311ca23cc41e87f911c6232443b8177006911861e6808b0ada01a42c984610cb60e7c4784311800223a204cc09900d1038e188869113a639e2015c0e300550c46348867e84a313841e6825108660c422a6c571156d151637b8594851b0bbc146416f8a9205bc2a345038672133634d868488c32c8c23044c78d2639f221bc2f9148d084e2b7877081d715b417881a5191a07cc10981a5180100a601486c1093a127c03880ea884f138456583cd189e109c3604117887a045c21b40b181620b6414344bb8bfe1e42242c56d0cb219d417e8bdb047111f6219853c88e71a54519432386460a12233c6a1145511962b785e10afd11860af89ea88931094221444585c6321a21ac56f0afa15fc21e87fb085f10dc21685d6884b09ac03444198c2e186400244038d262e7208dc30902350fb6131831687a7304c18940d586c203521e0c4f105e602d408e436580e201cc1b240ef80ce045432c826118aa319c0e286b902ca06841b283a7047a03bc2c143a5933a12921cfc26b0fa100262208008872713a4628847b015b02b40344385818e01a21b4cc5300de0e4a1b3c46100d10cae0ac814a862333a43ae8d46861f02dc23d430988ca01a2183c76712b50c0e2b6815b860e056a174c6550fa9094e129894683bb0d6c00240a7814e01a2024c02f03ba091402442a988ce01a2136c4a709420f3428142538b6a2532122c1691619090634a8a2a844b19846388c66815f0a1c035c0af00d301a4035421d84361992036c265197101ae036806b0009085e240847f08ba1402106c18909ea15720ffc661038a07b20fac61d0c3600120f6c57118dd07ae4a385b9113d074e5bb8928836f163c0f541b188be196c4ec8b0f0cae310c6ad8ced0a21064616c87aa83030bbc01b84851d62193c132821c82bb00dc5e080e1158605740c841618cbe1d0c31d81c510ce27340b28d61054d02e60118025052a1fd2049c2f51489022617686a10cf50196032804f0d261a0c18d824b01261c2c50980888157137467340898112238a049ca8f152a232a044c4c707462a5a032c693049613cc2348ae9003f000c4744019882611e2000c32f04c6275c34986950d220224000858700ca058400f8461015e0064143830905b6283c338805708fa10d41d98129078201cc1b3401f80ca022400f8093017602ac05c818080cb0cbc0328b6103010196044812300c90606131832f062e06046ba40018362022413180010cb6119432b81b70ada25220dbc0010cb6098c04484650cae06c400f832f0032024c05d8317030235d42b88948830308343c3409384c60cbc184809180ae154a00cc1610112119432d81b113ae1a543498263065e02bc56984d701160aa46c48deb06ce0c5c039809316b900060d8893513ae06c434a8019000223fa00cc08913ae098c1978461015e0a1c338847a80030cbc131801f13ae1a4c04481b1000200641428287034e02ec0488d750e7219740c04019803e275c34981b105b60602000c9d70d2606c40448695003e0cbc000801902c106c604489d70d2a030422f80c7166e37941228bce82c30224131832f0f8e023468683088033098c0b0818105b60a1c00c8472832f29f4469416184c602bc569828706120b6c02b821704120cac0b0812906ce01cc1fe85d9129500664a282631102252453e88d305b60a7c62a8285050e37ac00c4181928a234c53e888082f71a3c304894c81f711e423d84130b3102e60eb87868113) (ReplayFast.packedGroup 6 0xf616d880b04c2164c2788b9f016a17fc656803d023a08540908ad701ba01641c4818f0d260d120d8c06b08fd00d60328035026f39944794035806a239400f88f711d2117c0638571026e3294464413791d623a401a88e511ee2c8409b867d079e21dc06380cf003e15c409188e10c5204ec53e889511ce077c0d84137806a239400f8659026e06cc47b88e908be031c2b886570246238420086290d0e37dc134831b115e23246af813b112a091c2dc87f711da06bc613813d837a2eaa09dc8eb003e164c26b8280826f00d4472801f0cb204dc09e813b11ee23a422f8123018e23842b8865704d201b44648d5f115e0abc5ea8372836b13b457441b3873e18a4475803511ca007c32c836b036a238c27686730d4e06cc43b81df112a1fcc26b837e83bf23ac43b836b0c52007c0e880390066239c53e88c9003e13b432c86730d4e23c42b88ca508be23a20d9c01f006a239440582ad06d6164c08a82e7112a22bc4648d5f048e077c0d9843b0c161bfc3c6876d0c5e16e42ef8c0511d906ce00f803511ca164c44a8247107a1fe40d9837104ff0c6c1e788e883671c843898aa70366144a0efc36b003e2a643908713154e1b1c1a681af0186276c47341b58c5200d4472801f07b2077c01a88e511d60f641b58629003e196443b803b036a135c4738a7d11920b941f3827f11e1077e2c981e6806b11a40ef88f711d2038c06388f3006a27ac14c414d8a4e3b4201ac01f0a82038c4798659006a23b40a68e770b7222520a6c01f018e15c41288541024623842308571029909462318250806b007c09188e1018e19645b087ad1bc608540d480351cee1184291c269038506662388199020505e61e684630a5a351a00fc179003d147e34988f688b30eb470f84590b0a015c0d4417991de05e444a8e650b5a23ca23ac4f10f0505e60bc88e7011623da201ca7d03bd05e60bc81df80ca23aa0bcc1791192200c47081df14fa21da1cfc80311c105e60c582690cba3a8c47881790ade15f423a8656871f01ac69a4281850221da1a1c69309d2193423c86830ab219fa144c4f10cf1077e474800303be200c47b84f11c4e0bec06383cf1c1630d46c681cb068608443d681f3006e310a0efc38f0005019647b88f1009e0194474862d11ea0a2434b814f0d0e077c457839f1bc623b21cfc0650c5a0e7a0efc8e511c223a413782c5163a151c6c181de851319fc032c04f0bd223b42f188e100ca23a428f88f50d26100c5908683139621dc14488e500060c6c45782c311ce001c746873c8a3f17a429140658bd223b4032839f8a3e23d2032c1d70bd223b42f188f30d261a0c4e58149115e23a42dc8499112a23940018065073e21da2adc14903ad151e47b88130eea298c47883830a4723b428fc5b50b4616ec47988ef11c61a5c2f187b287071eb459a8b6083bf23a447b8df7115e18b447a88e511e21a6c34b88e111e60b142a387ad16c20654727831b144614b425788e6829f23cc47888e911ee117c0ef88eb009e159c343867f029e151c3d683af1c9e072c2a8847a829f117c66c8e0b191213ac2ad814f0a19077e47488f708be23cc47886670a82147c29181df19b2356c1fc85671ad5077e47988f10cce159c0ef86870cfe0e0c4578e3506361aa45118639070e06541d483af007607cc68c4567819e151e2da88ec8a47150447488f711e623c433385230e4a170447143838d0e19fc1c186a88a47117c0598d5b03ae0fe46b5451f8a82199c25484cf1b1a30d443b83f90166075c6b545138dae1d3428d45058d76148a204c1c50cc209a4155428b80da0a2a19bc30915a210240e087b8851b18cc19b828c89bf14d406f87b681ef036c07b44c385c6138c0ae449391aa16d446d4421815211ea204c4df17810f061b38656849b15e412640ef8fe603ba193c2af064d0876333821c877701b472c439386ce0e4a1cec4ab0a3d08ae118822a868f04a41a34173898605ca1aac3091ab902c613080b081ab099c06a419184c20642091ca03018d01a60918068825304a403440a5814a01a2054c0a900d104be0978068811f023c034408d811a01a2134c26900d105e62f480cf12a105363308c1d00d104360868368824b16ac49040f3824a01a2078c4af0d7e204a067c0cf01db17a447b40cf8bda033c060845f07260532067c38501e614c429787b1024e0014076842503f617ac2248bd119ca0354282852d019e17a428e88c712f625fc04c8943018603c462f893309d630d20a6c3850f62049c0a640f3819e17a42f083850f62049c4bc895d12f603cc499814d88be144441385cf084a0c64672873902d211ec249853c81e721b441488c70fbe147409984c106aa0e7446f82b50cd21dd43b9877d0efe298c50289a30eb61af455c814d0a2a03cc1a7831d154a1bfc5e4862b132d03ce43687df02662434079820519ad03ce46388df056a1c740798274829b15242a3814d087630c418e82050dea05e21cec12707390d5628e812706aa237c1cec3e907390d56260886d10521f7c09982b506aa1c04334890d111e1dd4531827301e7026c079439d824e099c06a800506c60c642e78391966e01a21aac2c517c21dfc35e8773134628143ba8a63069e012c55c89a10dfe0dcc100819302e22f9a067c7b1024e17b406785cf06aa0aa428943558bda1ec409385eb065a))) (q (q (ReplayFast.packedGroup 6 0x15f43d683430ff6176c205883d084a34ac67741178ae2196408b8343027a0e2412041178cb215c42f4857d0f5a00046f18116827b17a43d6857106861fec2eb8621027a0724154837e827b19642b885e90afa166c1f0813c88c7000441e446188c216e4432446181c616f443444599a0a2132228c5710b3e31b4153443b8ae233520e6c1cd0a910e66067839903f20c5a21bc56f019e29da21ac64d14ad10be52b8058885b049c13f43938afe068c1c9442784962c8212fc65904be1a9c557417989b605e2207c25905ba07ca1bfc56f06fd100e290884c87fb216407b885c87eb0c245f643f1825e0c5a1f3c12d138109b632f826c87cb0d646b383f91c1d0d762b7835d0afd0f7e1b380b508fd0f4605b87b4879f0aa40a48098873f04b42988a24871708540a480588713117c32b808f18690dfe1348d4886bb068c02c80f314490c9e154812f0a2238a413f408989e60222120c24111ee0f44120c3270482031c1a1c56f0f5a17a43fd857d085e176a193c0010011096e2128656833b05dc16681048183099c06041138bae176c21683fc807b181c063819d0b29004e1c58002801b13cc00680e30026024a006c69d001a1934532803d064e13cc33d845304b6108c08989b684b70f5c039843104b50c9e34e84f313ba17dc66840358d260d0c01a844d08a10c0e34980350d0618b420987bc84630c0c543823107cd02ae32d80aa862b029c04c42e789522c244408a6111fd0a2617382888607196463b8a73038a0b9454386530546083c1d342ff85f20a22179c65300d6205a14cc3df09010a0622f8d4b070a04bc06a8511104e00145148af684ff09fc221850d0a2210ac002427f825a2712123cb590629030620780c081bf197c17f84e301be0c0c6a342418182002211cc1c9175508be44080a11249079e34e84e90cf504766ef811c83bf14cc42d41d58cc614d42e541bf85b232aa0dec5330a6a00120d9c3630b3106360e28b9304d227e42528165000a07d4117818d07d60f9432241a78a7214dc00241938c862c94313418f8cbe0c24251413b85c604ea0c4c3091c7a33a209dc0e104d21292088c0c712e504361ae835f0009024e0018950806b193472d40338c962e82017c76f0545007e0c486a30125002647b801f0012232401780c510ee00cc4728035020223ac47480c7024615c447082a90a9a094413088e71cce22ba080c693000d0316173810080eb196456a8ae8805f007c00488c900ea00bc086813b0e82163a03ac8e31cca23cc01988e5006a239c03288eb0a422b143ac873b16360e8c47885e511d9002600f8659001201d40c78a2a80eb00cc47280c510ee044447384b11a6600d400f8587107a1fe445780a10566325439b873f13461aec36e870d052a31ec5fe810300ea1bd40c986db03aa06fa0c7c18f0011044600480c5051e399400f81110cb213845ef83cd0d4200a401c82f71895044608888ed0012007c32c88e30b7e225417b81a6822300240628e65003e1964518811111ee0904239801f0ada00cc11c41119592109c17b8038801323dc47080c510ee002420188e6801306cc062828f1cca007c32c80ab001213841e680290072078c08889e48013031400f8659015623ac0d988e11cca23cc43b803511c600243af86bd0eb21cec147803311ca357c5f488f1112a06f417888ed15e222ba0d9c0c510ee238415c828f1cca23cc01a801f0cb219e433a869311d6357c0bb846109c2238c01d80090eb21d7c38986bd17d20dd444a823f106e07c2062ce6511e600cc4728035003e196406288af0cde264c179811511ce19e447184a909ee23ac22081b303be2ab4478875913d61cec4de88ec83bf399435341b3803e19640d3ca4711ed031600f865911ee10dc062801f034e027423188e8834f23dc73288f311e206f414c40c5803e196447b813711d63994479803311ca00d447385f5034e13e4471810d088223b41d1846d141603120d3c03311ca007c32c88f7026e17d414788e711c223ac137867905f6031c2b881a7188e181c310816b03922da20d3ce6511e622542dc88ec827739940f3413789ee339a086c033090a23da062c757155900ce7328032807b13a40094033803e196401988eb06f223da019c8f3007a043401c8895003e04dc0198541018a1714471410d803e04dc2b6880311c200f443b865911ee038c04a837911ce23ac53e88c90fe607143a182e50076043209bc8f7003e04dc40188e1007a21dc32c808b11ce0de44758a7d11921fcc172803b026e038c00f880311c200cc0e786930276162c4644137912a23dc01e880311c2007c32c80e311e6171447184ed19ce077a062c4ed075a0fc41fa83cb08b1027e2748a2e807b007c01e82e713fd00f600f8659007a063c5cb403d91ee2384278801f0b2600cc4788571007a1eb42f48435087a15f471380c4807b232400f8593112a038c4798247006622bc68c827f064d00ce00f803d0066164c08a809e806723dc75b8032824315fc0d383928067048417688e105e2283c01e88c9026e21dc475801f0c5229f4473803303cd048600f81cf003e019c090803d119206cc44a813b031e23820d9c01f1016238c03385c511e5063e34a88f68243007c32c84e90a3e19da01ec06b003e0b6c405803d0076019c1308659050e346c10a81e7155e319c54385c9074d) (ReplayFast.packedGroup 6 0x2102064c187108a032442a84cb03ab075419b884083ab21b43278329062604bc42840c9908a075406483d3830e0cde2bb8dfa83ab017c02e805b008600fc02084b9109a197c19b40ff949e37ea00fc081107204f4418805f00ba016c021803f008203fc1a7884103aa0f4c42284cb0972134442a884d105a197c00f84ff083d0756040883901fe0d3c420813d1062017c02e805b008600fc0208849098212bc2648855109a20b432f801f03a90f4e040883901fe0d3c42084a900be017402d8043007e0104589872910da17ec2da886481ff03fc3be838886ff020441c818700f201ec1bf41278bde21b207fc75b0c9e1934040883900be017402d804300f600fc03f8041069e210407f88550a961474290884d10a2197c28681270a16107c1e98dcf0f010f4e326850b0a1a049c325813d1062168c42c87790f0a068c6d141df90ca04762fd886c81ff020441c834f0193210443680878d3627c2040c18700fa017c02e805b008601ec01f8041023a210404080870cd21df43bf86ef0d7a0dd41a4886d107a099c06480ff0cc22ed40eac41f02bb16a443240ff827a20c403c807b05460aac1718190819303fc064886481ff20f44368bb50101032602d805d0082017c01f8043027a128c4184087810e2134257884906ce04f44188087109a12f441684b9108a00dc17184af1092020406480ff10ba07146608a870aba07ba07fc13d1062021c42684bd105a12e44228037095e212425480810b4616a442c879310c9021e2548081023a21040648187027a20c403c807b0cc6021c41684c909a22124422845d03be075400281c1107a099c1b082ab0186057439086ed01fe026c658415d90460c6c1e9847a810f020404388508103047409e883110aa020425484cf0996130425a882d108a212442682e302b9020608e8841019220d40c3813d106201f403c807b0cd2064c3be877f0a3a148437786bd109a208c1ba866306360d24436883d04ce0c4c5b88c13105a041408380c30142212422e847f08f61a1c32b84a707c202021e4c5210327061c60741918186174a08ec86d0bf6137a064c13d1062032408e884101b2211413085af0b760ff208ec13d10620b5c0c980c9023a21540c383c900fa01ec03f877d0efe1d6c35e854b06ea0d240c884028793064c1c4c1870cd103260c9813d1062061c03c807b105a032442a838910b234d404d81070dde1df41c78be110910e2602f805d00b6010c01f804109ea098409e883105ae017c02e805b008600fc02081c518ce1dbc174c5710d990326416805f00ba016c021803f008213e433182e90e5216ec42284db08da03a4064853307920c2424e42e989f2198c1c48261027a20c416b805f00ba016c021803f008206940b082e90d721e7c20f81c10f72128426d85038b5e211227cc389109220b40c9813d1062061c03c807b109a140c42c8d35013613e40834503909a0e24424882d0326061c03c807b08da030c08284f98dde1df4409446d827a20c402f805d00b6010c01f804109f10e2609e883100be017402d8043007e01041c4838f0e5211b427ccc5509eb168c20f446d89ce35a461a8850871304f4418805f00ba016c021803f008221141c48c551ad234d42364389908a017c02e805b008600fc02083378b5e107a064c193030e04f4418807900f6001441781c10692043450a8841018637ec0648104832704f4418818700f201ec2548193105a133c26484d1097a21544248845109a2f4c0ea866303be001441781c10692043450a8841018637ec39086ed01fe026c2f341938326213425a84af10aa2124109c3671afd064e09e8831066e0e2442a415d86ce05720c3c21310ca061c42082bb1072017c02e805b008600fc02084f50326107a27ac13d1062017c02e805b008600fc02081ff0d99064e0c38841058a20d415d8839055a04f441885a30325128e0e2835f8b52107a109c18710820b1441a82bb10720ab409e88310b6a064e42c821310c1061e0c38865094620e415a82bf106a13d44164187830e0d7c41a82cb105a0ad441c886d0d3204f44188259055a017c02e805b008600fc02084f9108a00dc2b98a87083e168c42c8baf0be6064a27cc699027a20c412c83d90b7616bc42c885d0be626a42b68a851d1d0d7e09e8831055a061c27c882d057e20e4436825917f20ce434c8a01072e0d7c63e44f9907a04f441880d9108a017c02e805b008600fc0208b3108db16ec3944187830e20e415d884108da218227ac13d106203641abc5c11089061e1ab882d05960b4441a884109be04f4418886d0d46096419c8aa3030e1aac2814357855a047441a82c510820d5c26fc865094704f441885b50b52216442e80f784d203da1abc2ad023a20d41628841027a20c400f835710790476053813d1062017c02e805b008600fc0208d350e5204742dd8844823b13d401b811c88db013c436413d80b60174020805f007e010c09e841f08da16c44344485977a20f2239c00310a111b602d805d0082017c01f8043027a107c43680e30b5a219209ec05f00ba016c021803f008204f4366446189be07d46274459869e37ea09ec13d10d90e2626084cb099e12d4424884508b220b21bfc0cd02090d0e2b886150bad04f623088590ae217a409e878704831eb42f4857d087a102c6fb413d83a2118442c85710bd2)) (q (ReplayFast.packedGroup 6 0x8c1d1819901421fc42df87ed035604362db88208093012440a8013103220a40718821101a031c2b882510b6e2002024c80d002620642b68251009220a203ec0131032008401381db1042171422087ed197a0f72009c07d0026209207fc0210046133c0bb8a5b0cd1004e00985a3102a20745d788288027004c3f8807d104a20a42d188150b5216bc2d8882110021fb42f981a516ca1a1a065c7f501030d3c14b407f856a1fd2009c0130ffa020441086991051004e009881100fe020603e85a9104901fe41086971051004e03e8825058a168c40a836b0a821a9400980b90e22298c1c1881c802701f441285a3102a004c404881d0ade0c2426987f880fb01f440a80810b42208203ec82900fa1fb407185ad104101f60098809012a20a2009c80d0026209403e8811096a009c0118521091a1b543be85a3102a1d1c3b1881d019e15bc03f882108ae16bc2d888010fda32343f886690872092415682b50fd21ff43fa803704b204342078573000a05f406e8411167a09dc1c5407d8026209441485a90b46208454f88148027161c03e88290007000c2748693002502f634e8003093213a42298c970196051405e8bea80fb01f43a3876300fe02ae410808181c620a203fc025004e18242c6407d902201ee2908023004e123a03cc5210919017e15480f30131017613082d718aa35a4143405b8d32178c34080e3065223d2021c94d01c6253a020c4b7169d00fe13381c2803f21b400f886900f6214401f882d09e202a461a403f80fa213400f886910a201ec06384270d262154091884101c6219402d805d0082017c01f804300f2107c09e883114fa20e43f985ab108901f603c801f10d204f4418886d011611ca03dc079003e11cc434407990da007c434807908c620d203cc01f10d2038c03c813d106219641418a470102212462584a910822154432807b00fe01f416182af105a20e473b84e5038a211442685210a961d6438384870b6e077c42c40819082215409e8831003e21a42c984d7101620b4426803b14fa08c441c407d827a20c400f886900f2312c2548659148e2104141885500f601fc03e884d0a42152c3ac875f0e0e1af429f84871bf6030c1dc834f074a20e203ec13d1062007c43480e310ca017c02e805b008600fc020809515921ca42db884480f304f4418801f10d201f403c807b055a0bc417d82f705ca20d4416884110720d3c1ba87210dda1c4c0a889a1052621340d780c30156022c4ed8855109212fc367401f81022154020804300b6017402f803f003e1ca42d1885d0b7621140c3807900f603fc42683090cbe0f340938849098219a40c9877d0a3a1bbc24e84a709c60642093c0410086016c02e805f007e007c39485bb108a168c42e808110aa03fc42683cd15be135428e81891bfe064a040c86d0082010c02d805d00be00fc00f87290b6a21945da883c803f049c432805b00ba010402f803f00860d7c093886506ae04f4418856d0452323441a818700f201ec6028849003e20b426486ad0142297200fc081107204f4418856d0452323441a801f035e061c06f884d01fe0cdc42a877313460a54061820d03aa210206fc309079a037a114c2e910c1075600f81af010220e40ea834f1b961c82093c1271082007c0d780811072061c0ea87210e262a9a093c1270d3221b2093ce8b10d90136114868e803f0134422801f00be017402d8043007e01042d785c110ba049c43241df87720efc005885c82bb13ac210411d88fe0ebc3de828a809b007c02f805d00b6010c01f8041023a2174026885502ba1ca407f884d13ca32bc1e686510ae216d443281f5048a0d1c41e415d809a215408e885d0ada279442680ff896a0f22026c15d03be0134038806f01fe188a19bc1870cd2204c254884906ce2ffa07fc15d10ca16d442c811d10ba15c44f2884d01fe0ba6067885081ff020441c8187180a0ba4424884110260d3c07f42e9892e21b2026c1df023a217400f88610ae2188402641df823a217400f805f00ba016c021803f00820ba42cb415d8082017c021805d007e016c08e885d003e049e0f686cc823b0474420815d10aa020441c818700be017402d8043007e01041a78dfb0e42294c5f0884910a2218421b812682bb057443686970b46121442c41d5810220e40c38458823b04740ae40c984b2032200fc83d00be017402d8043007e010400f834903aa0f4c420835906b600140ef8845066e21942d4885d0796160c30f86cc866f007c0ea834907a60cda0efc34907a621042e081de83ab017c02e805b008600fc02081d5109213042578855109a197c20f85a906fd07560ea865f109a12e425a884510aa0ff41bfc37f10c9075602f805d00b6010c01f8041083e12a4281805f00ba016c021803f00822c4c093c5a30e51032617a871a803f017c02e805b008600fc020801f024e107c06481d4866f047442040c9819212a42d488650b462164589884909820f820eac18703a9049e00f80c90c9e192c0c3807d00f6197c426833710ca0ff41c4872106ea210442888611c1e0fe40938d6716ea00141f3832910d90e26529838887fb017c02e805b008600fc02084a9095e212458985b50e510cde32f884d003e03245c98337096a0f8642a837f976a21b219bc13d1062061c03e807b0cd21df43bf86ef0d7a0dfc1ba882d005a) (ReplayFast.packedGroup 6 0x209440a80210b762002010c07500f601f40108ddf0fd100864048011104a019c010802305a203fc25e88110cd2139c3be86ef0206203404d8c3480fb01d44048013103209a4008882500ce0084011802718aa12943f882ad05c61fa407f84bd0d5a20443b9877d09ce1aec377848d0206041428e809b02da0a642b1407b802620640e286610b3615c440e4075802620640338c7f13ed019e0088825002620640108023100a01d43f6807b0fd2132403f87fd05a203fc33488110ee61df435d86ef00fa040c033865f01361fc404487f5038a34d416b826118aa319c40a80e9013e20041e68041195e114429981f5049d0226008882500fe1ff4402807b0fd2132416886690ee6268c040c0250046020203fc08900fe2052044c089104200442da882481132014008882500f61fa426480750fda004c40c807f102a022461486690b761fc415f88010fea07145c982248113004c40c807f102a20143b986bb013e01f4044880080ff01d43f6880500262064050877313461aec03f807d05ba0582050c013103215b44028011104a01ec3f484c900ea1fb461486690fe20ab415f80a080f701ec03a87ed100a0044412801310320094011877313461aec03e80ab0276032c3fe40ab900a004c40c80750fda1dcc35d807d007e200404f881513460bd40b0807e813f00442dd882480ff1fd403f80b880f701d43f6880500222094009881900f620842e08801007e202440985b5102a027c3fe80f700fe1fd204fc013103215b415680110156209203dc0750fda201400888250026206403d8801098a19a415685bb102a15b404f87fd01570b1415d87f101431dc43fa409f802620642b68011104a027c3fa82b50fe20694146409f8ada071453980db088a07d203fc0750fda004441282b50ff22cc43f8407b8026206403a87ed100a0044412803f006e2024409807b0ffa036412c87f1151201fa03dc0131032004441282c505761fc43fa81c518aa15cc5c98d8480eb20140088825002620642e385bd0b86200440a882100ea01ec04f877317c2204c40884611011027e00888250b8620842e38801100a004c40c86bb00fa022621d881c80f70044412807b0ffa171c40085bd102a170c410807503a2201400988190fd200e407f8ac110221dcc22986bb00fa0f3426d83f280f7004441285c7100216f440a85c3104201d40e8880500f61fa42648669002620642b6827700222094264802100461dcc3be86bb0dde01f408180670cbe0f34627809b0fe2166c30e806d066a0a1c16a81c880f7004c40c8011104a171c40085bd102a170c41080750ada022405c826900f502260098819002220942de88150b8e200440287150daa037c03ec011104a2024257848a80f7198416f81f5189101d600988190ada004441282bd05a60b2416787f50fd21fc43fe826104ee087c61e40678022209401080230992316a024c0110b822092020c309133500fe1e684e303110046033881100221aec024807b101100460098819007e200402488090cb2008401186e900fa1ff40208591011213cc04f8bad0fda1fc400888050fd20ac405084b10205010603e87fd0026206432c80410fe201d4515404180922024408852100fa1ff400988190cb2009c02088050956121c3a587171052291c4fe82ad017101d603e87fd0d2a20a2020c049101220442908013103200fc4008659004a009c0da824309da0bfc34a80750fd201043fa407d8dd200fc40080491012004c40c80250046009c03e87f500ce204405587e9022a1fc415782950e2a1b54290848e80f3008c0138078815700840118177057212dc082407d8026206401f88010cb201f42798ce7105101f603e880506d61ba40098819007e200402488090042008c40884ab01561fc408a82db0fd206743f6825f000203ba055c07d100a1ba401f88010026206401186fd018a1fa203ec6e90026206401f88010092202432c802100461fcc14487ed0fd2019c40884b70339019e01f8801002620640808828807f0124404803f096601f201fc0ab00ce004c40c803f0fd2164c0a2403f8092202401f852100fb20440338013103219641bc8828807f012440480ab0046009c24687470e6200fc3f880eb102216dc03e881481d702ac0338013103213a41358144807f009c02488090156019c0098819004a2d3c3fa803f102213a42a98144807f009c0248809004612343a387310156004c40c802108820f742db85c5103a0e6c40a87ed174a00fc076406780ce20542db80aa80cf019c3f481090ffa0be407541098156004c40c80670fd219640848811026e20a2084c6290026206403387e900920dac1b78809100a12b401080270a82110408483dd07362e94353810d8bd22072084c0230f961cba075c01310321964523882880cf0f640248013103203d401d8127055a019c62581cf09fa1a7435087fd059a0b0c3f680eb0fe1019e09382ad07b203d401d80131032205403387f105860b1c15987fd0fda1fd40e2810880cf049c15680131032019c08641278092202440284ad07b2049c3fe80f5100a012440480131032196409e87f105da119c27e8c4a824f0f6407a803b0092202440284ad002620641b58127102a04f43f881db01d620840a2c5c50fd904f601080230142040c37486bb13dd049e0248809100a12b400988190042)))) (q (q (q (ReplayFast.packedGroup 6 0x2c5398867038a03b4218810f06d1002e1b588d306a20abc552816b0f160ee438989f3001503b62b680e3046629cc43381c504ce10c415089eb049d03ae2b680db0d2625144408a7d11a609a411940e780fa252408b80c680fb22e4333804300fa16b444f407d8cce010c49a80db0d262e2c4a280e306d615d400081d100fa234c172818b01ce220407587590f160b9c0bd88e9124a0d241338b9b08d503ae44082c302ee12a439d86ed0e0e16ac5848925045e331c64e81070a2a1f3436440e780fa234c333804315f216ac489407d8cce010c304858701b61a4c5c58935128a000453e8aa511021e2c7348e770e0e12a403e40db8cce036c4a840df8cce253c00489510d8a253a06dc94f018e092c47440d98c722d82065c3ad0ffd031622e8c36817b09840df40b980d611ea039c07300de095a055c58b0fe600ea050c5f9082900c600086730d3a00c204fc7bf17fd02261d68c3a80ff13bc240407586ce2a4a01ac97311820ad446c401f825a0c4c64883f9079e0162001cb8d1152395446e400180062544071865b000600d45c580750cba19640638c8511d200044a489351172253403f8a03003e12cc4898641010316844a3407f81c6000c4a688e9000222e432d89350cb2252401a8c85171601d432e892509561b1400fc6090f8623fc1a882af154a05ac3c583c3078a1c4c00f407d92922a44489404f863e05d201ac03500fa013c0634035806a000c492808100fe000c03a865b0cba199c49a835100fa1a4c0218089117216b444f8b17110202843e44089800601f4349801280ff01fc0018035011223fc4928003110201d41a78003013e1f244a880a1863633aa04fc003012f22e4004800112a1022632d8003126901fe044807e811b16dc4a340898006131c4a84081800619644a4407f8006196413d80e6804b00944554035800609ec001895100fe13a4326847b0d260c0c33f86830ab600d203fc4e90c9a01f423d86930d060ffc33f407d80062542008c01102dd007e00f899880f7007c28c4051803e014203cc011003e2f9a033c011003e265a030c01f00221b5a02fc011003e1ad2024c011003e1b42022c011003e018201cc01f0d65009e00f86d28047007c0224017803e1ac2006c01f0d95000e06380490cb2196c00b849900d6012400686590cb619346b680171cba1264001864f00120e7c00281fb19ca008c20980590432212c1cc40238cb2196c3268d6d002e0e7c00284990006193c3258d0307ca02340ab400d8cb6196400b8e5d0c96003406783af08ca0e4c09087fb004d003632d8659002e13a4006809703ce02f41788c8a801b196c32c801709d2397401c8e27001a008c66140398cb6196400b8e5d0c9a35b41eb84e90c9600e42118c8b18860c3c60b84190f29012632d8659002e01242768435018e019c03c805f0cb6012403a807b12ba1a9c4868943162e29f4447407b8cb2197432d80170092017c03c824d033501e632d8659002e01242768435018e190467c8067801201e4033405f8cb6196400b804909da10d406386410c9e1934091805f00122f4423d807d04fe11d4609405f8092031c004865b0cb2005c27682ed19c2048c320807c8093031c03d865b0cb2005c327864d0c96033c03f89bb04f20fe402c8049016e017c0798e311449012632d8659002e01ec32680cf0c9601fc4dd827907f22fbc02481a880ff01ec0678bef0c9e082410a83f1001101ee03d8659064a25ba03ec65b0cb2005c326864b00fa0fe45fd8adb0826023466c407d8cb61964327864d0c96383c1ac835b000a207c1fd8d6e80f7196c32c80170c9a192c07180c7084e19ac7058c4315b614442f880fa80eb002432e88df00ea234c03cc3330c9e193421640758cba237c03a88d301c61964326864b018e075c56d40758cba237c46980c707f2019e28380588093193c326835d034638c42848059015a0262013c64d0c96044c2eb812b0831008e0118418801b025c2bc800c804b16cc490402389ee1a74071817f0aca14c44a8402187ee2f0c45040139396252a008c82900421ff4033801310320044011802510421a641d08c80804b004c40c801100ce008c60280491001008e0868011902a00843fe8011104a17ec2da88208043009438b877f00ce004441280210fea0aec01187e90026206433484a9097a13442f388091002197c1e68354804b0044412802101021fd2011c067004e1fc405a80210fea0044412802500460d3c14b87150daa01d4408880d18f230d440484a900f101d6033807b004f009c008882500421fd415d80670026206405c87170efe01d4410866900fa00fc40084cb02ba204203ec0210fea004441282bb01721c5c3bf806710120924408880d10521a5c58340758022209401087f5057602e438b877f00ce16d43348815095217045ff8800804f019c22f880c8043004441280210fda009c404807d102201d4009881902f2203203ec011104a00843f682cf00fa03fc3f4407d80222094033802717a6202401087ed002620645f680758b8e2002013c011104a00843f682cf004e204425a8c5d00f1009e01087ed00ea004441282cf002220940118027157501d601087ed0022209403a85bd102901ee4068dd90fe101d60088825097220040338c4d101900860108013103215b4033880d0ff2117c6a240218022) (ReplayFast.packedGroup 6 0xae47b80d500560fa400240c7921a231c18d807311ee109418588df018e0004065897b11ee109415480990186116c38987170e421dfc1b98669095203f44478e3d186a3912065c00112f623dc21282730e0a268c70d80c305520262063c00104ba25ec0a4838b02ae016410383050422175c2b8856f1cc236fc4b781b7092901ce47b842500e6174418c80eb05521432039c39111ed018e000890b0b62225c2b98063000e115c483406189de032a012c1c50cc209a42b6802e8013194c01240018012000406340519936001a01fc12f000d000600380970001009e19684768027002447a400d80d60412003c03f129603ec47f8007129e004c45c800d128e2544071877514c60b14013831b04e206543d64027929600344a38b6112a1003607680fb000e25444a588e9001a1aa4125400d800e253c07d88ff002622e44a880e30eea298c011894b11d2178c0068401178d008e1628cd2801b18a4084891301da251407d88ff000e253c00988b9058a038c3ba8a630efa1d6c3bf86bd009e1bbc3b986bb14161f0c0068027004616f438187350ea2227c06c80511102043406d835306a20db40308073082e24d2028c17700a2146c0e640db81da251407d88ff000e253c00988b9058a038c3ba8a630efa1d6c3bf86bd009e1f0c00686291226043406d8103029a018206dc0131172038c3b986bb140a03b44a285250d1e034c30780db126904364a580131172038c3b98a0501da03ec47f810d11a607fc039894917161842086c0131172038c3b989a3140a001c4a780fb11fe0b1407682650116036c5c540d9913e18a400988b901c61dfc35e877313461dd45318007129e03ec47f82c501da25141388221032a05dc440803701b20dc411f819f03e62d1c17188d281b303ec4a580d906a1013e18f804f04e61a3461f4109800e16ec4a74013800e03b44a880fb11d2252c00989c30d51041e19787bd0bde23c2082c47f023a0ebc2bd8df68207005c39941018cc2099c2a6834718fe1ea4155403f81da2514003894f099e220426589130982249401f802881c7001c4a780fb11fe0b14076894517c2092421c8669124a24d444084cb122600fe01f808901c502c616c82610f7a02c419140ef82e203bc1b940ff875e1e8c34340fb92a203ec003894f11d20ca44a58b6104a503ee47483290406252a07bc66306121ce2049c65f0612024a07ac31b16c103be0a9815518c503a607484a681db23a44a880ed0496252a076c9510d2e252c474894d000e253c2e0825302be244c2f4856f164d03ae11e816908660012073c35903b9038e4a385a31291037e1b3847a8103069404087710301036e01f894881b3001c4a785bd0b46227c0ff8948819f0344149815518bd03062b68a77018217a421b895081830eb42b6855f00ea02b406b8974817314742a78b8a81570a7c3b740a786ce11e423d83a9015a016204fc3670171025e2128326812b0d9c035811c812715c46d8408f875e0f7a046cde70f1d022e0dd834b052102060538cbe80e70c24261403181021762012c0a7102d00061f18073011602340008921076e023a000c08d004a01cc00084ed048600c2047c08b12de3a1c046802500e6000436f863f006102061fd8004804b001c22f8081004a39b2039c0eb00e6023647b897505022542045c7bf010300044ba88f70ae2096a039c0251156259c03985a712dd01ce00084f100e625e447b89511c4e031c0f686f1003a0722039c62911ee25d409f80070ae2000422f825a804b0004040808b004a023c2b683e3011a0ef41da8072811b023c2b6808d012623da046c08f004a0f8c046809709d2312c2b682fd12a202540904097811e00941f1856d0726254404ac0cf12e9024e0608006811f25d4049856f0002254422f8657084a23da012c08d01160004012819b07c6001c22f800904ce1ce44ba40258002009446f828907c5009601288ab01d60f8a012c1d1051e022c0408001004a25bc2b6807380e608e2012c1d101020092046c951011a25bc2b6823511ed02360008081011a1b7c012408d824a25e2045c3e301160004587808f0781022e2b7897481030f8c276809e80fb242415d88da8087280c2fd86d90ade17a401ec57d075e0362014c029096a3212014c667105625f42548bd30841002e0f7820f03e1001e4a886670086002c0f5807d01ce2544000803d122639dc4408007128a01f406f88ff01c6234c53e893509c22b241e6818f061200a46a3816703c614ec2198cae807b199c4a8808d0085001e03e80df11fe254401e89250016251c00086930506339c263800709ba2abc1728881122624d445c88d30746047c64e407d8cce2544021800b012a251a01ec03d01d6220201ec00b128e000401e89ed122601f42d2894880fb000401e80db01ea002c5578b2b0156299403e88fe807b025c00580f504de02044a480ab011624d406d81970079020613d894d0016020206dc94504aa036a075c0010769039e291894a8117022c4a8408d8016023204ac5a1129101f60cb89348017036c005803d91fe1a544a8400b92a20c4433380430016025444f803d0b5a252201ec56d001600041848657084a0022005c00100fa25242b6800b0c0e031c59185e90079002e03e89490ada036c3498b8b126a22e44a280e306d6000407380eb05f639a473b85930952)) (q (ReplayFast.packedGroup 6 0x1ef2048c11302760984156809101da198c22e86570282045c08a8159059a038406c414188ba04ec3318261055a01ac23f8c4318fe018c15381c1006502be09d8261055a02ba048c06b06ce120c09d8261055a0a1c048847b08fe0cbc3de8c430826001c031867f02c6154423e8b7903fa044209dc2ad00e604ec0098073055a04ec47082bb119104ee19789d480bb01744c38112821b0d9c0738c13000e05c42058c8881cf0d9c23d847f0aa2102c03140db974a0ebc67f4031976a23c2013c05908f605243434019804e0064194814e8033009c00c80db029e00c407382c112e203042ab40e78d0e0d9c71285ef00d2014421580e7089d00c60a780db0d0e00c40838e250bde01a42274107923617044b840198d0e0d9c28e852100c605c4083813b127a006408687b480330d9c0b88063004e1804621863708f211fc26c8019182628b40a7413b86ce38945b08141188611fa083c68706ce05c403181071c4a0436034814e820f1034612893d09aa35e424f40db86ce1a1c0b8814f00d21ed471281e48073146c01c874e8063009c1b3814f0242039c21580510f6a049a013c367021e1a0c33f831b020e053c005844d0496286c4604019829e0d9c09080e706b227c41be803101f611ec00c8027182605c402dc42b000d00c61b3803302fd000e0ae85da800304ec01880030002016c015404782ba29aa018c0310006011c09d80db0d36048400940fd8a2e145419080390e31036e00180310276036c194801281b7011c3408031800600c2064cd67000a055c0b58062814b17540ae80588007000c15a80a5118e032445780470241032600182b5118e011c09d88af06521332052c047027600ac34c867e808f011c0018561030e036a023c13b019200ac088801303ae011c0c180a4819300ac0008003056a04ec0eb8047030622bc052c069014a052a016c15702c205a40314003821a00b407e80030b821d82001c10d0ac20ab4064813b0006096470c802a81af0cf406b402d805a032609d88df06522322016c02d02a200045b088de805b04342b08003019204ec116802d14a21a6446f40c98276000c0868561055a00dc12c81f316fa0e540be402d8192096411d86af0c3600b20bec8df01920964314836b182228041cb8a511cc205f40fa411d82220304056c97100eb16a44b440618222062403a80ad075a16040ca898b0136022403083671982047450e88c083130224030802b00ea0eb4056898b182604442b0800b0f3a23c2056c02b00ea0d9c04480610c96194c00680ad1ad21ed433f86870312062c06d80d905860acc089810d06f62dca0c5c2ad0ac2002c1bd82a4831300ac03a80ad0f6a1a1c18d83ad0b0a06541b3800d013602240308cc1023a044455488c080c3030401b8060830f0acc06c41818d0e072c23f417f807e05c20bdc45d177d02ee05d817a8163023c058417b87da110c3a2417980c635440034131979e2a34098817082eb13bc52b4015802a2de40b8416584ce0cbc0df40ab8e56229c2e3891c8013098416c8ddf094a002202ec63d021a0adc08b40098ada0022012c2610cc20a9c1518b93015605942b68d69000a0eec1438361031a00942fc8344804b0b5c0ff8025031a2c1402c860306820172082c367020902ae14d80aa800f144400341718a1a001a079c0f3000d05be29c800682d714c400341698a5e001a0b3c52d000d05861fd800682bf14dc003415d87f2001a0abc2a9000d038e32480e282ab139c21740ab853a02aa0a9c56f048104562b682f281030bbc0404109878e045203ec07d02110546249810c828b074c071413f8c8e004a09ece51022103f66ee80fc820f041c0154071939600aa005cb8f02760ab409e82c5059621e4005890500e2242406e85c111f1037601b813e80e304ec5c7813d058a002c48281ff120d002e09e82c5001616bc47c406f870a001a031c50b000d007e2878006801704f4162806f001604f409d82c5059621e403885a300c6240a005c00b171e04ec0e0859d027a0b14037801f0279002e09e82c5171e04ec165887900de15cc0058005003f007c015400b827604f416282cb10f201bc0388063027a0b141658879055a2e3c01b81ef001606b2037c5a9121100ce0d38006803f04ec16282cb10f2037403782ad000e23841b189070066007a09ec13d118204b64578097812e001a00fc2670bc6106c0028363025a007c75982a4827f07141348a8700160e9c4fc413d918e00c4162890c806b194c33181c70069042e0bb82d10a96042c1bb403598fe0aaa000c001006904ee000856880070004001413780021be2097c001042d04ae000826c824f000436c412580020c1a091c001043504860008cf2823f000452a411d800220aa08bc0011151045600087da82270004485410f80021aa2086c00111b90426000897681fb000448f40fb80021402076c001128103ae000897c81c7000449840db8002231206cc0011119032e000896c818f0b44605407380022fc446e879b121500ae015897480bf017c3b5402b92a223dc097802a806300044bd402b91ee109401582a904fd00ae00088f7084a25ec063890d00620b4416282bb111e231c46f802b05520c52018c0c711ee00c4039832c818f23dc5e8807387f20e42018c07311ee109406380d5055200ac04c814902ae081c18283630061) (ReplayFast.packedGroup 6 0x546ba407f879a088a035c375135a0dca00fc01f00c900be2b88661038a09a40174063801e051200fc04f003e032a02fc09902a101061e684db008214d40de818f07d610946bc8c7f046e14a418c404f83ca044200fc57100de007c0b581690762013c002833300d2112200fc6210c3e007c0b58004804f009c0938057805a019200fc6210c3e0014094801f02ba17345e340538a56034462f404f83ae0292016c56f0bd200b434380c902ba2f1201cc0cf044e00c602f8612804f041c08840238b82246a010c157012100560358786801f003c0098031002a0d9c05b40158222003e00780150be6009c01083ad14ee300c3288180804300840188023004e003c00a85f30d0e00e458e867f009e05bc019815f11e2106422a856f04561912027cb1d06ce05c403181430106016442184a7042a192c3194039801600a433487730d7635cc7204027804e003c00a85f30042002c1b3868701fe2f12013c021115e00c40108367016e2302011c00f002a008c00785f307422f1a011c5f318360e842b680c106ce1a1c2488215011e050c01383430c2a05c44c780850b050056018800f021e2ebc2aa400f801e004c029801509aa003c04a814f0876006647685a311dd00560108031001600a4334877f0d7a1df43ad87730d761dd4531800f00a611a44788d73115e1ebc0a78c850bc6239c47088ed0d0e122402780230636030c01c8a2304e605b40bb8847013613ec43b400f86ce00c405b811100a600c401080b7013e003c26a807f1875003e0188053013e02dc010800b08d200a402b86690eea1df43bf8a630dde1d6c35e80b90152003c00c8267002a0d2467e8907009e0eac18e8038813f13bc0ba847b178a02cc04f4015816e008405e8bc5075205d423f8c13002902f604f8069062500660108031001600a433487730d76268c5028907127a23646d08487069a09943478019009a10740228768817300c405b8021118102de12580b7021d02a60188c8480af008428e817100d2027c5e283a90171014e1b380570026015c47180210062002c0548057018a047c334877f0d7a1df43ad805311e21474475816f11c2031405e8876818b03140bd8c4302f102f626585c111e610642f186870636042a05ac66302020d841b18c7f18b2129a02bc03101520084029816f0066015c05a811080af092c0fd810f00ae178c0ae8bc6816b246c2dd896080731524202803880a7014c0b8806309b2304c621812e815302f405a8127006200842f18687163a0ecc23f8479015203ea05ec8f1016b049c05a80b78bc61a1c5e2800782ba00fc00340b5816a11fc01f80ae816b00c401080a9014f03ec60980af08f1028603480af08fe11e405980fa81330b8c06e40918ada3512035c0690f69014e1b38c4500c500c601884eb06ce1082018c03109ce014c34b845317d615ac0a38c6480a700c403584e70222004c0298331014d014e7128053014d01ae048803109ce00841b3847b1826001c0b8816102d600140a7806b0891024601884e700420d9c23c807f88f6304c057403180fe37bc018407f80fe0084088812716c201ac009407f804201fc048809916c102460108091013301ac0a7409180fe1a0c712814f06ce01440348c43191205c203fc02100fe01ac478408f86ce05240a180af08fd01fe09386830d0e1ed403f806911e101fe1b38171015e3222035c367178a04344e387c11882001a02ac8c1111223640668da11c35008603587bd004231e403f833f065e02644e5810f0bde0d9c0ae8063000e2de40b1841903f9008603587bd00420ea4197836708fe05e40ae88f0804301ac19787bd067e00841308055011e23c4331845d0bf205740318c7f02de00cc02b81f71ab1023e03f806b0f7a0cbc07d8367012a023c23d405580fe0084130806b0f7a043c02a845d0cc6024433f8b3b0cad015603f810f139601ac19780fb0129008603587bd0132272c03f810f00420574050402180fe047c035832f1abe0c6c02a80210cd21dfc35e88eb11c20f541b9407f813201ac3de832f06ce05740bc807e81333874035409586ce026423d407f86ce11fc0738b9080d701fc71280b70d0e178c4e5806b021e139c06f407f80d6025403f8367013e11fc058c0f3015f001c5e78170812b02dc04a809f813e043c341409f8d561a1a04cc36702f204c423c409580fe01ae1b3868700d62f340d8406b87a2041202ac06b00aa01fe273809e80ab04444e5806b00aa01fc05b8e25065e1ef41b3808f82ba05e203fc36708f611fc2a88c4300c501ae0358111021e272a03bc07706562a2a035c1110bc61e1c009405582222d84082832f03960252006c3670019008602a802080af10645c340558162015c02a832f0f0e1a0c355810e804301ac010887705a22382010c0b100ae04ec13082ad0bfe02d40b280bd18f200841b3847f0816377c04c80e5023207841508d2d06ca14f40314021816202d403f806b011e008203fc3a900fd015e1098bdd0162015c02a806b011a0d9c0aa80af034a049a057c0b100aa015c156813b00d602341b38155015e2f7401d80d903de070413e40b180d604ec13082ad0f7a02f41438285016e01640d0808c80d704ec08980b100d5036601d81f2816302c406c82cd071e045a048c683138e0cbc0bc406b855a04ec048826106ce01ac143847f0752))) (q (q (ReplayFast.packedGroup 6 0x23040038015024a19a4010819502360c243ba8a630cbe15b413882750636026c34387b50bfa01dc095816f02b623c4612805080430c242b6857f14ce02c43da401f8cbe005400d845d085223c200ec0190037001c00a801b024a04b400e8195000219a43ba8a63002a03d4138401d8f5a005200dc0050112010a00cc00712ad005e002803f0f39005600a8971002a155a008c05f000200141b588d9111223041328701158e05cc10280fd0021005604b88ed0b6a23ca007c0050672098c37080bb146d002e04b8d730d7603e2004c005067229fa003c065010e00160048007000a004c007801f00120064003800502a60054005826901ee00a4334877f0d7a1df43ad87730d7628143ba8a631416178c47088e511d622bc6b988e7004200d4477861111ca028c47787af11ce006c1ce80670f5a005c0ca8b02800f001c00980090032001c0a980150016357c004801f0c52003c464813f0f5e238447288eb115e1e243ba87730efa1dfc5058a63140a268c35d875b0d7a08041ed8aa7052600c40d788e7003a23bc2d8808b0372009434789eb0c1e0f6400d807902060532012c7890efe1af4013401d8c2a009200cc0190026001e004800700121d5400f4019803a002400c80050b4623b200ec0090032001401088ee800b00fc002800782ae001a002c0d504ce2f14189831702ae0d8c0fc800500b205840284019802a006400e84c11909007600a801f0012003c00c891501d610ec0714019803a0064004803f084a055c0378007178a0c4c2218588804f14942938049008a1b9c381806b02ee150c61c8776803b003c00a8027001619a43b986bb1346281400f8009003a23946af8629190a232447680310b76239c21d88e2803b002400f85e30c2a15c42ea815d007e00742128bc5062629340374027803e00244e18019003e00242f186150ae233240ae8df680130024088401b8a2a006a004c00f002a11bc4788009005e002400a8032801323c400a801f0c52003c49689571b42236409e89070f121dcc50289a30d7600c449e877514c60024013802d118100c629080530d1e03c40698227009a00c201acab101dd00ce0378157041600fc02d853c805f198c1338c7f007e01bc0198361193d00b618485f3007e1a1c18d804b015e2eea013c01f001217cc3c340258cbe32ca004c111005a241c4b080550082009c00f802f0cc200d406385bb17c20ab4005826102ae195c004808d004a21ea01ac027008201540178661003e00e418488f104ce02d40b7803303ea071c1b082ab006a126c60a40398982009c00a87730d76007c007893d11e236ec24380c3077216f445281c503661022017c4c1005e0c2401c85bb0f12112c04e88cc807300bc3b98a05134604f46d088d90d1e181c55385bb035e32bc48d402f8b0e007c314802f027a2f82017c4c10ee628144d186bb127a04f46d088d9090e1a3c20e8038804f009c016c9610b4625a2013c961005e0c24016851d002a003c013800b00aa2f843b989a3009e368446c82930b76030c48d809d0255013e05a88f0804f007c01388f0805f36d40164025838a0092013c787065e1aac0348c8e803f009c009801f002a043c1254027802a043c00f8baf0196007c00a810f175e009c00a801f021e092c47040278082007c00780270f16294c0a28be100ba04dc156802e804f009c020801f0ae2018c027805711da024c0058be10ee6268c091813705c2279441b88d480af16d4013404f802a013c0318027003e043c02b86610b6a24e467888ed0d1e099c4e583490016317c06182ab038a04da02bc0150b6a23546788aa4809f007c2b8860700ae009c00a86070082018c00f810f00ba1dcc02789a30b6a23544e588bd14da06bc03f812680bf04243d3405d8f120542027c027002a1834305804100c6130400f810f0eea1dcc3be877f1416298c3ad86bd0b6a235449c834f0576141421f813513961ca410088bc804f0104007892f004e1e2c52980c70f120874445805f026d009e020800f125e13044b1801f002a013c479805d004e024c3b989a300e2111c32f83cd00e6188430f8033000a0c2407440718cbe2c641f7868f018616ec184851d17ea247202ec8f3125e043c67a893f0d1e01c41a48b19001619841338c5f01860aac0e28300809f007c027805d061209a42a640738cbe01fc1e681c7061200cc63f84a680bb003c020892f0982009c3b989a30c0e258c00f805d035e01fc223405d91b6007c4798a6d0126230a027c6070082003c497801f0ae2161c00a8cf5127e013c02bca73026d013e46d807d0f1203c43b9841d134600e2020c015190900b600a8956803f007c47840278cd20874560807d07ea222a00fc015021e2ef4027401580ca2ed400f80570222019400f802d002a009c26d80410cc60c240b38df2808325c403a8027002a007c1e6856d0cbe01042a24015802a004c00f802d0222005600a8064804309a40ab854c802b007c0168065003e00544b8802100e90156007892c802b007c0138015000201cc040805c802b0054009801f005a044200ac065002a00b400f4015920e23c4056801f0ada009c5de8541001e005404187b50cfa04cc03488c10fa624b449e8da1095e204c3ba87730efe282c53189a30d7a080402a81850296026c09c8471080e01ea041c687017e2e9200ac32f0976) (ReplayFast.packedGroup 4 0x298c04d88c104ea06540f98381048d00460058022801b0064005c09711e6005404b80090006002c2b78005001a385c00f400d812e27aa004c003002a0d9c6048015003a001c00188f106ce048421087b509b20282001c00300120054003800d11e5000e003800300120054007c8f1001b0014008879c8007002400a80170006002e2e188948007005c2b7800505ba000c3d681a3003d000e2f4867f0ade00ec5b080050c720cec1c3800302ba021421e81e8801300244b88009012e23ca004c015000e0034004800b11e2001419c89d7001e098c1be8313002301a43da812080170014004833916c20052004c01b000e00340928009170a19a43ba8a630ee628144d1877d0eb6002c01280108037002c00c400d802a003400a801b023a008400d800701f60d9c053847a8043002400a80890155006e00e80148013005400d806d0011006e003801b0052002c0138c851b6a0082013c00b000e006c0148001002a0184334877311e2344c00a8061000e001406d836701421ed2005c007003600a40008015003a19a40058772803f035c5b0401d8ade17a401e80048037001c00d801d003e049401080258a3a01bc4784021800219a43be875b0ee6268c502877514c600460088004803f007c00a80890bb9004647880110619007e00f80010036)) (q (ReplayFast.packedGroup 2 0x600081110002025c0094001802a000c0008007001623c400282eb03b217f40904001800e000400a800f000a17a404b856f16c218e419d80468003002c4b880010016170c4524001801623c40018005002a004401b800d05ea002c0008009000e0ca45de830d024213043da8669030601a43ba838d0296) (ReplayFast.packedGroup 0 0xac00085fb0009))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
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
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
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
  intro h52 h58 h59 h61 h63 h64 h81 h97 h110 h122 h127
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u63 (R u61 (R u57 Z3106 57) 61) 63)
  have u53 := (R u63 (R u61 (R u57 Z3116 57) 61) 63)
  have u45 := (R u63 (R u61 (R u57 Z3117 57) 61) 63)
  have u29 := (R u63 (R u61 (R u57 Z3118 57) 61) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3955,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1069 6),Z1905,Z2802⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4023 u45 45),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1312,(R (R Z2169 u110 110) u122 122),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z550,Z4094,Z550,Z550⟩,Z1424,Z2274,Z3547⟩,⟨Z775,Z1622,(R (R Z2591 u116 116) u122 122),Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3971,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1118 7),(R u71 Z1988 71),Z2845⟩,⟨⟨Z437,Z4041,Z437,Z437⟩,Z1369,Z2219,Z3309⟩,⟨⟨Z579,(R Z4111 u62 62),Z579,Z579⟩,(R (R Z1505 u29 29) u62 62),(R u63 Z2388 63),Z3616⟩,⟨Z882,Z1704,(R u52 Z2648 52),Z3904⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3989,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1172,Z2028,(R Z2906 u116 116)⟩,⟨⟨Z473,(R Z4058 u53 53),Z473,Z473⟩,Z1386,Z2235,Z3351⟩,⟨⟨(R u70 Z664 70),Z4129,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1526,Z2435,Z3716⟩,⟨Z929,Z1757,(R u52 Z2664 52),Z3920⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4005 u53 53),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u121 Z1246 121),(R u121 Z2100 121),(R u121 Z3040 121)⟩,⟨⟨Z510,(R Z4077 u29 29),Z510,Z510⟩,Z1408,Z2257,Z3390⟩,⟨⟨(R u71 Z726 71),(R Z4148 u53 53),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1571,(R Z2482 u110 110),Z3776⟩,⟨Z980,Z1827,Z2780,(R Z3936 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3959,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1089 70),(R u70 Z1935 70),(R u63 Z2811 63)⟩,⟨⟨(R u1 Z370 1),(R Z4027 u53 53),(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1319 u122 122),(R (R Z2193 u41 41) u59 59),(R u63 (R u61 Z3225 61) 63)⟩,⟨⟨Z557,Z4098,Z557,Z557⟩,Z1460,Z2317,Z3566⟩,⟨Z784,Z1629,(R u52 Z2604 52),Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3975 u62 62),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1130 7),(R u71 Z1997 71),Z2859⟩,⟨⟨Z451,Z4045,Z451,Z451⟩,Z1373,Z2223,(R Z3315 u127 127)⟩,⟨⟨Z618,Z4116,Z618,Z618⟩,Z1511,(R u63 Z2399 63),Z3639⟩,⟨(R Z892 u81 81),Z1730,(R u52 Z2652 52),Z3908⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3993,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1186,Z2043,(R Z2911 u116 116)⟩,⟨⟨Z480,(R Z4063 u29 29),Z480,Z480⟩,Z1390,Z2239,Z3359⟩,⟨⟨(R u70 Z676 70),(R Z4134 u45 45),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1534,(R Z2458 u64 64),Z3722⟩,⟨(R Z945 u81 81),Z1777,(R u52 Z2673 52),Z3924⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4009,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u121 Z1258 121),Z2117,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z519,(R (R Z4081 u29 29) u45 45),Z519,Z519⟩,Z1412,Z2261,Z3432⟩,⟨⟨(R u71 Z732 71),(R Z4153 u53 53),(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1586 u127 127),Z2486,Z3824⟩,⟨Z998,Z1836,Z2784,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3963,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1097 70),(R u70 Z1947 70),(R u63 Z2824 63)⟩,⟨⟨(R u65 Z403 65),Z4032,(R u65 Z403 65),(R u65 Z403 65)⟩,(R (R Z1344 u25 25) u59 59),Z2201,Z3301⟩,⟨⟨Z566,Z4103,Z566,Z566⟩,(R Z1476 u125 125),(R (R Z2327 u110 110) u125 125),Z3574⟩,⟨Z790,Z1636,Z2636,Z3886⟩⟩,⟨⟨⟨Z161,Z3981,Z161,Z161⟩,(R u71 Z1146 71),(R u71 Z2003 71),Z2887⟩,⟨⟨Z459,Z4050,Z459,Z459⟩,Z1377,Z2227,Z3320⟩,⟨⟨(R Z627 u69 69),Z4120,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1516,Z2412,Z3656⟩,⟨Z900,(R Z1741 u97 97),(R u52 Z2656 52),(R Z3912 u29 29)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3997 u45 45),(R u70 Z276 70),(R u70 Z276 70)⟩,Z1198,Z2051,(R u121 Z2942 121)⟩,⟨⟨Z493,Z4067,Z493,Z493⟩,Z1394,Z2243,Z3376⟩,⟨⟨(R u7 Z695 7),(R (R Z4138 u45 45) u62 62),(R u7 Z695 7),(R u7 Z695 7)⟩,(R u63 Z1543 63),Z2467,Z3749⟩,⟨Z951,(R Z1794 u97 97),Z2742,Z3928⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4015,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1291 u25 25) u58 58),(R (R Z2141 u41 41) u58 58),Z3097⟩,⟨⟨Z525,(R (R Z4085 u29 29) u53 53),Z525,Z525⟩,Z1416,Z2265,Z3439⟩,⟨⟨Z749,(R Z4158 u53 53),Z749,Z749⟩,(R Z1609 u64 64),(R u121 Z2525 121),Z3854⟩,⟨(R Z1002 u116 116),(R Z1849 u116 116),Z2788,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3967,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1103 70),(R u7 Z1967 7),Z2836⟩,⟨⟨Z417,Z4036,Z417,Z417⟩,Z1351,Z2211,Z3305⟩,⟨⟨Z574,Z4107,Z574,Z574⟩,(R Z1480 u125 125),(R (R Z2353 u45 45) u62 62),Z3602⟩,⟨Z856,(R u1 Z1644 1),(R Z2643 u116 116),Z3900⟩⟩,⟨⟨⟨Z188,Z3985,Z188,Z188⟩,(R u71 Z1153 71),Z2016,Z2899⟩,⟨⟨Z468,(R Z4054 u45 45),Z468,Z468⟩,Z1381,Z2231,Z3333⟩,⟨⟨(R u6 Z650 6),Z4125,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1520,Z2421,Z3708⟩,⟨Z913,Z1746,(R u52 Z2660 52),Z3916⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4001,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1207,Z2061,(R u121 Z3027 121)⟩,⟨⟨Z503,(R Z4072 u53 53),Z503,Z503⟩,Z1404,Z2253,Z3384⟩,⟨⟨(R u71 Z717 71),Z4143,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1562,Z2471,Z3760⟩,⟨(R u52 Z958 52),Z1799,(R Z2750 u125 125),Z3932⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4019,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1296,(R (R Z2164 u110 110) u122 122),(R (R Z3102 u116 116) u122 122)⟩,⟨⟨Z534,Z4090,Z534,Z534⟩,Z1420,Z2269,Z3495⟩,⟨⟨Z760,(R Z4163 u62 62),Z760,Z760⟩,Z1616,Z2573,Z3861⟩,⟨Z1039,Z1886,Z2793,(R Z3951 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3956,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1071 6),(R u6 Z1918 6),Z2804⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4024,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1316,Z2170,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨Z551,Z4095,Z551,Z551⟩,Z1427,Z2275,Z3550⟩,⟨Z777,Z1626,(R Z2592 u122 122),Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3972,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1120 7),(R u71 Z1991 71),(R Z2856 u127 127)⟩,⟨⟨Z440,Z4042,Z440,Z440⟩,Z1370,Z2220,Z3310⟩,⟨⟨Z612,Z4113,Z612,Z612⟩,Z1508,Z2389,Z3618⟩,⟨Z884,Z1707,(R u52 Z2649 52),Z3905⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3990,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1174,Z2034,(R Z2907 u116 116)⟩,⟨⟨Z474,Z4059,Z474,Z474⟩,Z1387,Z2236,Z3352⟩,⟨⟨(R u70 Z667 70),(R Z4130 u62 62),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1528,Z2439,Z3718⟩,⟨Z931,Z1760,(R u52 Z2665 52),(R Z3921 u45 45)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4006 u53 53),(R u71 Z301 71),(R u71 Z301 71)⟩,(R u121 Z1249 121),(R u121 Z2102 121),(R u121 Z3041 121)⟩,⟨⟨Z512,(R Z4078 u29 29),Z512,Z512⟩,Z1409,Z2258,Z3424⟩,⟨⟨(R u71 Z727 71),Z4149,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1572,(R Z2483 u110 110),Z3789⟩,⟨Z985,Z1830,Z2781,Z3940⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3960,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u70 Z1091 70),(R u70 Z1938 70),(R u63 Z2814 63)⟩,⟨⟨(R u65 Z396 65),Z4028,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1320 u122 122),(R (R Z2194 u41 41) u59 59),(R u63 (R u61 Z3226 61) 63)⟩,⟨⟨Z560,Z4099,Z560,Z560⟩,Z1462,(R (R Z2323 u110 110) u125 125),Z3569⟩,⟨Z786,Z1630,Z2613,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3976 u62 62),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1139 71),(R u71 Z1999 71),Z2869⟩,⟨⟨Z453,(R Z4046 u62 62),Z453,Z453⟩,Z1374,Z2224,Z3317⟩,⟨⟨Z619,Z4117,Z619,Z619⟩,Z1512,(R u63 Z2401 63),Z3641⟩,⟨(R Z894 u81 81),Z1731,(R u52 Z2653 52),Z3909⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3994,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1190,Z2045,(R u121 Z2936 121)⟩,⟨⟨Z481,Z4064,Z481,Z481⟩,Z1391,Z2240,Z3372⟩,⟨⟨(R Z682 u110 110),(R (R Z4135 u45 45) u53 53),(R Z682 u110 110),(R Z682 u110 110)⟩,Z1539,(R Z2460 u64 64),Z3724⟩,⟨(R Z947 u81 81),Z1778,Z2727,Z3925⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4010,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u121 Z1261 121),Z2130,Z3084⟩,⟨⟨Z521,(R Z4082 u29 29),Z521,Z521⟩,Z1413,Z2262,Z3433⟩,⟨⟨Z735,Z4154,Z735,Z735⟩,Z1587,(R Z2487 u110 110),Z3825⟩,⟨(R Z999 u116 116),(R Z1846 u116 116),Z2785,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3964,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1099 70),(R u70 Z1950 70),(R Z2829 u53 53)⟩,⟨⟨(R u65 Z405 65),Z4033,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1345 u25 25) u59 59),Z2202,Z3302⟩,⟨⟨Z567,(R Z4104 u45 45),Z567,Z567⟩,(R Z1477 u125 125),(R Z2328 u125 125),Z3575⟩,⟨(R u1 Z795 1),Z1637,Z2639,Z3896⟩⟩,⟨⟨⟨Z162,Z3982,Z162,Z162⟩,(R u71 Z1148 71),(R u71 Z2004 71),Z2888⟩,⟨⟨Z460,Z4051,Z460,Z460⟩,Z1378,Z2228,Z3321⟩,⟨⟨Z633,(R Z4121 u62 62),Z633,Z633⟩,Z1517,Z2413,Z3690⟩,⟨Z903,(R Z1742 u97 97),(R u52 Z2657 52),Z3913⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3998 u45 45),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1200,Z2054,(R u121 Z2943 121)⟩,⟨⟨Z495,(R Z4068 u45 45),Z495,Z495⟩,Z1395,Z2250,Z3378⟩,⟨⟨(R u7 Z703 7),Z4140,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u63 Z1544 63),Z2468,Z3756⟩,⟨Z952,(R Z1795 u97 97),Z2745,(R Z3929 u53 53)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4016,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1292 u25 25) u58 58),(R Z2143 u58 58),(R (R Z3099 u116 116) u122 122)⟩,⟨⟨Z526,(R Z4086 u29 29),Z526,Z526⟩,Z1417,Z2266,Z3472⟩,⟨⟨Z752,(R Z4159 u53 53),Z752,Z752⟩,(R Z1610 u64 64),(R (R Z2537 u81 81) u97 97),Z3858⟩,⟨(R Z1003 u116 116),(R Z1850 u116 116),Z2790,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3968,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1105,(R u7 Z1976 7),Z2838⟩,⟨⟨Z421,Z4037,Z421,Z421⟩,Z1354,Z2214,Z3306⟩,⟨⟨Z575,(R Z4108 u53 53),Z575,Z575⟩,Z1481,(R (R Z2354 u45 45) u62 62),Z3613⟩,⟨Z860,Z1693,(R Z2644 u116 116),Z3901⟩⟩,⟨⟨⟨Z189,Z3986,Z189,Z189⟩,(R u71 Z1155 71),Z2019,Z2900⟩,⟨⟨Z469,Z4055,Z469,Z469⟩,Z1382,Z2232,Z3337⟩,⟨⟨(R u6 Z651 6),Z4126,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1522,(R Z2432 u127 127),Z3710⟩,⟨Z916,Z1748,(R u52 Z2661 52),Z3917⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4002,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1210,Z2062,(R u121 Z3028 121)⟩,⟨⟨Z504,Z4073,Z504,Z504⟩,Z1405,Z2254,Z3385⟩,⟨⟨(R u71 Z720 71),Z4144,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1563,Z2478,Z3762⟩,⟨(R u52 Z967 52),Z1803,(R Z2751 u125 125),Z3933⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4020,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1297,(R (R Z2166 u110 110) u122 122),(R (R Z3104 u116 116) u122 122)⟩,⟨⟨Z537,Z4091,Z537,Z537⟩,Z1421,Z2270,Z3498⟩,⟨⟨Z761,(R Z4165 u62 62),Z761,Z761⟩,Z1617,Z2586,Z3862⟩,⟨Z1045,Z1892,Z2794,(R Z3952 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3957,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1074 6),(R u6 Z1920 6),Z2805⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4025,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1317 u122 122),Z2188,(R (R Z3208 u110 110) u125 125)⟩,⟨⟨Z552,Z4096,Z552,Z552⟩,Z1456,Z2313,Z3563⟩,⟨Z778,Z1627,(R (R Z2593 u116 116) u122 122),Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3973,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1127 7),(R u71 Z1993 71),(R Z2857 u127 127)⟩,⟨⟨Z448,(R Z4043 u53 53),Z448,Z448⟩,Z1371,Z2221,(R Z3313 u127 127)⟩,⟨⟨Z613,(R Z4114 u45 45),Z613,Z613⟩,Z1509,(R u63 Z2390 63),Z3619⟩,⟨Z886,Z1710,(R u52 Z2650 52),Z3906⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3991,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1178,Z2038,(R Z2908 u116 116)⟩,⟨⟨Z477,Z4060,Z477,Z477⟩,Z1388,Z2237,Z3355⟩,⟨⟨(R u70 Z670 70),(R Z4132 u45 45),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1531,Z2450,Z3719⟩,⟨Z933,Z1763,(R u52 Z2666 52),(R Z3922 u45 45)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4007,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u121 Z1252 121),(R u121 Z2106 121),(R Z3050 u127 127)⟩,⟨⟨Z513,(R Z4079 u29 29),Z513,Z513⟩,Z1410,Z2259,Z3425⟩,⟨⟨(R u71 Z729 71),Z4150,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1584 u127 127),(R Z2484 u110 110),Z3799⟩,⟨Z988,Z1832,Z2782,Z3941⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3961 u45 45),Z35,Z35⟩,(R u70 Z1093 70),(R u70 Z1941 70),(R u63 Z2815 63)⟩,⟨⟨(R u65 Z399 65),Z4029,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1321 u122 122),(R Z2195 u59 59),(R u63 (R u61 Z3227 61) 63)⟩,⟨⟨Z561,(R Z4100 u62 62),Z561,Z561⟩,Z1468,(R (R Z2325 u110 110) u125 125),Z3570⟩,⟨Z787,Z1634,(R (R Z2620 u49 49) u59 59),Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3979,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1142 71),(R u71 Z2000 71),(R u52 Z2878 52)⟩,⟨⟨Z454,Z4048,Z454,Z454⟩,Z1375,Z2225,Z3318⟩,⟨⟨Z622,(R Z4118 u53 53),Z622,Z622⟩,Z1513,Z2409,Z3647⟩,⟨(R Z896 u81 81),Z1733,(R u52 Z2654 52),Z3910⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3995,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1194,Z2048,(R u121 Z2937 121)⟩,⟨⟨Z484,Z4065,Z484,Z484⟩,Z1392,Z2241,Z3373⟩,⟨⟨(R u7 Z691 7),(R Z4136 u45 45),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1540,(R Z2461 u64 64),Z3742⟩,⟨(R Z948 u81 81),Z1780,Z2729,Z3926⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4011 u62 62),(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1263 u81 81),(R (R Z2138 u41 41) u58 58),Z3085⟩,⟨⟨Z522,(R Z4083 u29 29),Z522,Z522⟩,Z1414,Z2263,Z3434⟩,⟨⟨Z739,Z4155,Z739,Z739⟩,Z1590,(R u121 Z2516 121),Z3829⟩,⟨(R Z1000 u116 116),Z1847,Z2786,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3965,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1100 70),(R Z1952 u110 110),Z2833⟩,⟨⟨(R u65 Z408 65),(R Z4034 u29 29),(R u65 Z408 65),(R u65 Z408 65)⟩,(R (R Z1346 u25 25) u59 59),Z2203,Z3303⟩,⟨⟨Z569,Z4105,Z569,Z569⟩,(R Z1478 u125 125),Z2340,Z3578⟩,⟨Z845,Z1638,(R Z2641 u116 116),Z3897⟩⟩,⟨⟨⟨Z164,Z3983,Z164,Z164⟩,(R u71 Z1150 71),Z2005,Z2893⟩,⟨⟨Z463,Z4052,Z463,Z463⟩,Z1379,Z2229,Z3328⟩,⟨⟨(R u6 Z644 6),(R Z4123 u45 45),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1518,Z2415,Z3696⟩,⟨Z907,(R Z1743 u97 97),(R u52 Z2658 52),Z3914⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3999,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1202,Z2059,(R u121 Z2944 121)⟩,⟨⟨Z496,Z4070,Z496,Z496⟩,Z1402,Z2251,Z3380⟩,⟨⟨(R u7 Z706 7),Z4141,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u63 Z1552 63),Z2469,Z3758⟩,⟨Z954,(R Z1796 u97 97),(R Z2747 u125 125),(R Z3930 u53 53)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4017,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1293 u25 25) u58 58),Z2145,(R (R Z3100 u116 116) u122 122)⟩,⟨⟨Z527,(R Z4087 u29 29),Z527,Z527⟩,Z1418,Z2267,Z3473⟩,⟨⟨Z755,(R (R Z4160 u53 53) u62 62),Z755,Z755⟩,(R Z1612 u64 64),Z2541,Z3859⟩,⟨Z1032,(R Z1851 u116 116),Z2791,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3969 u53 53),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1110,(R u7 Z1977 7),Z2839⟩,⟨⟨Z424,Z4038,Z424,Z424⟩,Z1360,Z2217,Z3307⟩,⟨⟨Z577,Z4109,Z577,Z577⟩,Z1492,Z2382,Z3614⟩,⟨Z863,Z1698,(R Z2645 u116 116),Z3902⟩⟩,⟨⟨⟨Z190,(R Z3987 u29 29),Z190,Z190⟩,(R u71 Z1156 71),Z2022,Z2901⟩,⟨⟨Z471,Z4056,Z471,Z471⟩,Z1384,Z2233,Z3339⟩,⟨⟨(R u6 Z653 6),(R Z4127 u53 53),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1523,(R Z2433 u127 127),Z3713⟩,⟨Z919,Z1751,(R u52 Z2662 52),Z3918⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4003,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1212,(R u121 Z2093 121),(R u121 Z3029 121)⟩,⟨⟨Z506,Z4074,Z506,Z506⟩,Z1406,Z2255,Z3386⟩,⟨⟨(R u71 Z721 71),(R Z4145 u62 62),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1565,Z2479,Z3763⟩,⟨(R u52 Z970 52),Z1821,(R Z2752 u125 125),Z3934⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4021,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1301,(R Z2167 u122 122),Z3199⟩,⟨⟨Z540,Z4092,Z540,Z540⟩,Z1422,Z2271,Z3501⟩,⟨Z771,Z1620,(R (R Z2588 u116 116) u122 122),Z3863⟩,⟨(R (R Z1051 u69 69) u81 81),(R (R Z1900 u69 69) u97 97),Z2796,Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3958,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1086 70),(R u6 Z1923 6),Z2806⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4026,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1318 u122 122),(R (R Z2191 u41 41) u59 59),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨Z553,(R Z4097 u53 53),Z553,Z553⟩,Z1457,Z2315,Z3564⟩,⟨Z781,Z1628,Z2594,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3974,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1129 7),(R u71 Z1994 71),(R Z2858 u127 127)⟩,⟨⟨Z450,Z4044,Z450,Z450⟩,Z1372,Z2222,(R Z3314 u127 127)⟩,⟨⟨Z616,Z4115,Z616,Z616⟩,Z1510,(R u63 Z2392 63),Z3620⟩,⟨Z889,Z1716,(R u52 Z2651 52),Z3907⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3992,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1181,Z2042,(R Z2910 u116 116)⟩,⟨⟨Z478,(R Z4061 u62 62),Z478,Z478⟩,Z1389,Z2238,Z3357⟩,⟨⟨(R u70 Z673 70),(R Z4133 u45 45),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1533,(R Z2456 u64 64),Z3721⟩,⟨Z942,Z1772,(R u52 Z2667 52),Z3923⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4008,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u121 Z1255 121),(R u121 Z2109 121),Z3052⟩,⟨⟨Z516,(R Z4080 u29 29),Z516,Z516⟩,Z1411,Z2260,Z3427⟩,⟨⟨(R u71 Z730 71),(R Z4151 u62 62),(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1585 u127 127),(R Z2485 u110 110),Z3823⟩,⟨Z994,Z1834,Z2783,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3962 u45 45),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1095 70),(R u70 Z1944 70),(R u63 Z2823 63)⟩,⟨⟨(R u65 Z402 65),(R Z4030 u62 62),(R u65 Z402 65),(R u65 Z402 65)⟩,Z1322,(R (R Z2196 u41 41) u59 59),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z562,Z4102,Z562,Z562⟩,Z1471,(R (R Z2326 u110 110) u125 125),Z3572⟩,⟨Z789,Z1635,Z2632,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3980,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1144 71),(R u71 Z2002 71),(R Z2883 u64 64)⟩,⟨⟨Z457,(R Z4049 u29 29),Z457,Z457⟩,Z1376,Z2226,Z3319⟩,⟨⟨Z625,Z4119,Z625,Z625⟩,Z1514,Z2410,Z3652⟩,⟨Z898,Z1736,(R u52 Z2655 52),(R Z3911 u29 29)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3996,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1196,Z2049,(R u121 Z2938 121)⟩,⟨⟨Z490,Z4066,Z490,Z490⟩,Z1393,Z2242,Z3375⟩,⟨⟨(R u7 Z694 7),(R Z4137 u45 45),(R u7 Z694 7),(R u7 Z694 7)⟩,(R u63 Z1541 63),Z2466,Z3746⟩,⟨(R Z950 u81 81),Z1789,Z2736,Z3927⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4012 u62 62),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1269,(R (R Z2140 u41 41) u58 58),Z3088⟩,⟨⟨Z524,(R Z4084 u29 29),Z524,Z524⟩,Z1415,Z2264,Z3437⟩,⟨⟨Z746,(R Z4156 u62 62),Z746,Z746⟩,Z1601,(R u121 Z2519 121),Z3830⟩,⟨(R Z1001 u116 116),(R Z1848 u116 116),Z2787,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3966,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1102 70),(R u7 Z1965 7),Z2835⟩,⟨⟨(R u65 Z409 65),Z4035,(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1347 u59 59),Z2209,Z3304⟩,⟨⟨Z570,Z4106,Z570,Z570⟩,(R Z1479 u125 125),Z2342,Z3579⟩,⟨Z854,Z1639,(R Z2642 u116 116),Z3898⟩⟩,⟨⟨⟨Z187,Z3984,Z187,Z187⟩,(R u71 Z1152 71),Z2011,Z2894⟩,⟨⟨Z466,Z4053,Z466,Z466⟩,Z1380,Z2230,Z3331⟩,⟨⟨(R u6 Z648 6),Z4124,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1519,Z2419,Z3707⟩,⟨Z909,(R Z1744 u97 97),(R u52 Z2659 52),Z3915⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4000,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1204,Z2060,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z501,Z4071,Z501,Z501⟩,Z1403,Z2252,Z3382⟩,⟨⟨(R u71 Z714 71),(R Z4142 u53 53),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1561,Z2470,Z3759⟩,⟨Z957,(R Z1798 u97 97),(R Z2748 u125 125),Z3931⟩⟩,⟨⟨⟨Z315,(R Z4018 u29 29),Z315,Z315⟩,(R Z1295 u58 58),Z2158,(R Z3101 u122 122)⟩,⟨⟨Z528,(R (R Z4088 u29 29) u62 62),Z528,Z528⟩,Z1419,Z2268,Z3491⟩,⟨⟨Z758,Z4162,Z758,Z758⟩,(R Z1613 u64 64),(R (R Z2566 u49 49) u58 58),Z3860⟩,⟨Z1034,Z1880,Z2792,Z3950⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3970 u53 53),Z88,Z88⟩,(R u7 Z1116 7),(R u7 Z1978 7),Z2844⟩,⟨⟨Z431,(R Z4039 u45 45),Z431,Z431⟩,Z1365,Z2218,Z3308⟩,⟨⟨Z578,Z4110,Z578,Z578⟩,Z1493,Z2387,Z3615⟩,⟨Z868,Z1701,Z2646,Z3903⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3988 u29 29),(R u6 Z255 6),(R u6 Z255 6)⟩,Z1163,Z2025,Z2905⟩,⟨⟨Z472,Z4057,Z472,Z472⟩,Z1385,Z2234,Z3341⟩,⟨⟨(R u70 Z661 70),Z4128,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1525,(R Z2434 u127 127),Z3715⟩,⟨Z921,Z1754,(R u52 Z2663 52),Z3919⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4004,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1213,(R u121 Z2096 121),(R u121 Z3039 121)⟩,⟨⟨Z507,(R Z4075 u62 62),Z507,Z507⟩,Z1407,Z2256,Z3388⟩,⟨⟨(R u71 Z723 71),Z4147,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1566,Z2481,Z3764⟩,⟨Z979,Z1826,Z2753,(R Z3935 u62 62)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4022,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1307,(R (R Z2168 u110 110) u122 122),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨Z548,(R Z4093 u45 45),Z548,Z548⟩,Z1423,Z2272,Z3546⟩,⟨Z772,Z1621,(R (R Z2589 u116 116) u122 122),Z3864⟩,⟨(R (R Z1053 u69 69) u81 81),(R (R Z1901 u69 69) u97 97),Z2797,Z3954⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
