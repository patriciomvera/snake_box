import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2465175 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 679987) (lf 155655) (lf 155655)) (node (lf 8412526037914533249156) (lf 10200743941) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 95507501207548606221221916) (lf 14899929238)) (node (node (lf 9961593105864873607174) (lf 3195139) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053937981860438178) (lf 16107233392) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 35738356162593) (lf 138553297830044)) (node (node (lf 7895918115861830975622) (lf 3195187) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751766697) (lf 11275075624) (lf 106114751766697) (lf 106114751766697)) (lf 118211393151171) (lf 1612349146650951718)) (node (node (lf 2080595991) (lf 3490145) (lf 2080595991) (lf 2080595991)) (node (lf 66524279119897) (lf 131954818023496) (lf 66524279119897) (lf 66524279119897)) (lf 15906480325) (lf 132507057823949))) (node (node (node (lf 1089541) (lf 2072701) (lf 1089541) (lf 1089541)) (node (lf 100617059377319) (lf 14630469637) (lf 100617059377319) (lf 100617059377319)) (lf 9298023808194401697964) (lf 991305)) (node (node (lf 1187977) (lf 3178765) (lf 1187977) (lf 1187977)) (node (lf 15906218155) (lf 12483436602) (lf 15906218155) (lf 15906218155)) (lf 141300197728417) (lf 105784551419033653416149022)) (node (node (lf 50029859676187) (lf 3391803) (lf 50029859676187) (lf 50029859676187)) (node (lf 3959840803) (lf 12080431156) (lf 3959840803) (lf 3959840803)) (lf 1044949476249747652) (lf 1117024664621220008)) (node (node (lf 8191210140627843104918) (lf 3441003) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136901614297241) (lf 128657491050586) (lf 136901614297241) (lf 136901614297241)) (lf 14966989007) (lf 69826438324327))) (node (node (node (lf 1630343) (lf 210015244632158) (lf 1630343) (lf 1630343)) (node (lf 128104447402149) (lf 17046683653) (lf 128104447402149) (lf 128104447402149)) (lf 69823216705591) (lf 12765570287955625000986)) (node (node (lf 84672462880915) (lf 3162395) (lf 84672462880915) (lf 84672462880915)) (node (lf 4228243495) (lf 15704662122) (lf 4228243495) (lf 4228243495)) (lf 13356277955) (lf 53332689952801)) (node (node (lf 120409073868947) (lf 3195205) (lf 120409073868947) (lf 120409073868947)) (node (lf 846777897163456660) (lf 136351656640566) (lf 846777897163456660) (lf 846777897163456660)) (lf 129206509478091) (lf 1071986469458493610)) (node (node (lf 3422855203) (lf 3473779) (lf 3422855203) (lf 3422855203)) (node (lf 34638576115739) (lf 138553766936676) (lf 34638576115739) (lf 34638576115739)) (lf 114912858317001) (lf 1144046262788374734))) (node (node (node (lf 1417361) (lf 141304359002353) (lf 1417361) (lf 1417361)) (node (lf 58827831877675) (lf 12886007872) (lf 58827831877675) (lf 58827831877675)) (lf 105015911309487) (lf 6241869901)) (node (node (lf 47832447000599) (lf 3326245) (lf 47832447000599) (lf 47832447000599)) (node (lf 62125695688745) (lf 119856968712216) (lf 62125695688745) (lf 62125695688745)) (lf 918844288368394372) (lf 1603336999258325028)) (node (node (lf 10805813403) (lf 3244369) (lf 10805813403) (lf 10805813403)) (node (lf 1515577) (lf 117660629778496) (lf 1515577) (lf 1515577)) (lf 7315497035) (lf 68727060930605)) (node (node (lf 55528357437477) (lf 3441021) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738222026805) (lf 139654889193596) (lf 35738222026805) (lf 35738222026805)) (lf 679957) (lf 141303419363561)))) (node (node (node (node (lf 548899) (lf 2039989) (lf 548899) (lf 548899)) (node (lf 30239321546787) (lf 12080021509) (lf 30239321546787) (lf 30239321546787)) (lf 106115557187741) (lf 794711)) (node (node (lf 1302663) (lf 3293443) (lf 1302663) (lf 1302663)) (node (lf 3020251173) (lf 16912539772) (lf 3020251173) (lf 3020251173)) (lf 11806208975238511067168) (lf 69825498701915)) (node (node (lf 84122774184073) (lf 3424565) (lf 84122774184073) (lf 84122774184073)) (node (lf 7084346957107568115856) (lf 131952670539816) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 44535120453701) (lf 132506789388457)) (node (node (lf 6375596055) (lf 3424613) (lf 6375596055) (lf 6375596055)) (node (lf 66524279021593) (lf 119861129461846) (lf 66524279021593) (lf 66524279021593)) (lf 5436465227) (lf 9298240007368016167116))) (node (node (node (lf 565253) (lf 208915598639164) (lf 565253) (lf 565253)) (node (lf 819750800968704134) (lf 15301640197) (lf 819750800968704134) (lf 819750800968704134)) (lf 1564735) (lf 6510157849)) (node (node (lf 1204243) (lf 3293453) (lf 1204243) (lf 1204243)) (node (lf 12684992677) (lf 13422960712) (lf 12684992677) (lf 12684992677)) (lf 9445602264933595545760) (lf 140202699612367)) (node (node (lf 50031738740763) (lf 3277117) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339638579237) (lf 138550545711156) (lf 31339638579237) (lf 31339638579237)) (lf 1044949476249747592) (lf 59930565173291)) (node (node (lf 53330676293661) (lf 3309933) (lf 53330676293661) (lf 53330676293661)) (node (lf 136901614280873) (lf 139652607492186) (lf 136901614280873) (lf 136901614280873)) (lf 16040714443) (lf 69826438324271))) (node (node (node (lf 6198790635083801870468) (lf 1720444884026638398) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168319113) (lf 1187975) (lf 101716168319113) (lf 101716168319113)) (lf 69823216672799) (lf 122610379350171)) (node (node (lf 3556974613) (lf 3375389) (lf 3556974613) (lf 3556974613)) (node (lf 11879702695) (lf 16644186232) (lf 11879702695) (lf 11879702695)) (lf 1613893) (lf 7181475939)) (node (node (lf 1286173) (lf 3211591) (lf 1286173) (lf 1286173)) (node (lf 11437260579666835947558) (lf 109963645616186) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 120410416439491) (lf 62129722712165)) (node (node (lf 3422904355) (lf 3375481) (lf 3422904355) (lf 3422904355)) (node (lf 11584825526706189451290) (lf 16643981414) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1080978823360118928) (lf 1144046262788145326))) (node (node (node (lf 1679493) (lf 141304358904001) (lf 1679493) (lf 1679493)) (node (lf 10994736874783114616866) (lf 14362402902) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 140200551866527) (lf 6510321741)) (node (node (lf 84022336846697872777953286) (lf 3424553) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62126769446957) (lf 128653061865496) (lf 62126769446957) (lf 62126769446957)) (lf 1026932878649892996) (lf 130307766132933)) (node (node (lf 10805813397) (lf 3490133) (lf 10805813397) (lf 10805813397)) (node (lf 66524279136309) (lf 12885737536) (lf 66524279136309) (lf 66524279136309)) (lf 6241755205) (lf 110016824881924623630434348)) (node (node (lf 88255274378863047984037892) (lf 3359103) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 33539064504365) (lf 761925) (lf 141303419347121)))) (node (node (node (node (lf 1597573) (lf 138555109966004) (lf 1597573) (lf 1597573)) (node (lf 56628540153895) (lf 12482723845) (lf 56628540153895) (lf 56628540153895)) (lf 139100906021045) (lf 6510272585)) (node (node (lf 1695903) (lf 3449251) (lf 1695903) (lf 1695903)) (node (lf 4094042157) (lf 10201735192) (lf 4094042157) (lf 4094042157)) (lf 141300197744829) (lf 69825498701855)) (node (node (lf 6789122479188201341064) (lf 3408183) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8855301943827363070096) (lf 100067638165556) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 44535120437257) (lf 136905372803273)) (node (node (lf 12819112095) (lf 3359079) (lf 12819112095) (lf 12819112095)) (node (lf 101717107974313) (lf 128657222615126) (lf 101717107974313) (lf 101717107974313)) (lf 5302214727) (lf 1957999))) (node (node (node (lf 1613957) (lf 17249050861) (lf 1613957) (lf 1613957)) (node (lf 31338833174565) (lf 15704342533) (lf 31338833174565) (lf 31338833174565)) (lf 69823350956091) (lf 52233044189259)) (node (node (lf 1812127763) (lf 3244303) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 14630920282) (lf 1433647) (lf 1433647)) (lf 1597507) (lf 1004422578034032798)) (node (node (lf 102815008792731) (lf 3309887) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538930286629) (lf 109963377180726) (lf 33538930286629) (lf 33538930286629)) (lf 58829040083011) (lf 13355938164705535475754)) (node (node (lf 106113677910169) (lf 3375473) (lf 106113677910169) (lf 106113677910169)) (node (lf 136902151184537) (lf 16107044960) (lf 136902151184537) (lf 136902151184537)) (lf 8781650092566125297862) (lf 110621361578709332567638062))) (node (node (node (lf 368657) (lf 140203773386943) (lf 368657) (lf 368657)) (node (lf 8560118009301034123428) (lf 11275395112) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691405487) (lf 999920078253801626)) (node (node (lf 99516071190675) (lf 3277089) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226795) (lf 17046839422) (lf 12819226795) (lf 12819226795)) (lf 55530505183301) (lf 6913024067)) (node (node (lf 6241361947) (lf 3195211) (lf 6241361947) (lf 6241361947)) (node (lf 11437260579116744491030) (lf 125356808634426) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 981897982156300482) (lf 59930565189709)) (node (node (lf 11476967587) (lf 3473785) (lf 11476967587) (lf 11476967587)) (node (lf 103916399583387) (lf 136355146301546) (lf 103916399583387) (lf 103916399583387)) (lf 680003) (lf 62129856716849))) (node (node (node (lf 918828892453732484) (lf 141303956250817) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102815948431523) (lf 1106016) (lf 102815948431523) (lf 102815948431523)) (lf 9371810785588751548590) (lf 68725987057693)) (node (node (lf 118207768879251) (lf 3195179) (lf 118207768879251) (lf 118207768879251)) (node (lf 91882494649641645491191824) (lf 139648178307096) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 56630687899719) (lf 130307497435301)) (node (node (lf 14832345237) (lf 3359067) (lf 14832345237) (lf 14832345237)) (node (lf 31339772715033) (lf 138551351017536) (lf 31339772715033) (lf 31339772715033)) (lf 14027432139) (lf 132507057873101)) (node (node (lf 99517413499043) (lf 3473791) (lf 99517413499043) (lf 99517413499043)) (lf 68723570860061) (lf 1761367) (lf 9445818464107210014928)))) (node (node (node (node (lf 1335443) (lf 17249018041) (lf 1335443) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 13422362629) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115557138589) (lf 8120885273)) (node (node (lf 139273) (lf 3383707) (lf 139273) (lf 139273)) (node (lf 7315365933) (lf 12080783412) (lf 7315365933) (lf 7315365933)) (lf 141300197744801) (lf 69825364451407)) (node (node (lf 828750302635278472) (lf 3178809) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3557187603) (lf 117659824472116) (lf 3557187603) (lf 3557187603)) (lf 114912455614601) (lf 1117024664621449416)) (node (node (lf 14966579355) (lf 3506535) (lf 14966579355) (lf 14966579355)) (node (lf 106115288719513) (lf 139652339056726) (lf 106115288719513) (lf 106115288719513)) (lf 7449731143) (lf 62129856897103))) (node (node (node (lf 581639) (lf 16980484285) (lf 581639) (lf 581639)) (node (lf 10920724715757726105608) (lf 16643981317) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 69823350956079) (lf 52232909905995)) (node (node (lf 82814444134824463330082835) (lf 3522835) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449485359) (lf 15302008932) (lf 7449485359) (lf 7449485359)) (lf 6644342851) (lf 53332690051153)) (node (node (lf 120409073885339) (lf 3440961) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363446580124630417428) (lf 125356540198966) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 58829979607107) (lf 130307900137643)) (node (node (lf 864779649745617040) (lf 3482023) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1531963) (lf 15301656676) (lf 1531963) (lf 1531963)) (lf 62128917192781) (lf 140203907735759))) (node (node (node (lf 630813) (lf 1153061708313116862) (lf 630813) (lf 630813)) (node (lf 8560118009301034107016) (lf 12214919222) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691372703) (lf 1810525)) (node (node (lf 810733705035423876) (lf 3178789) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 16040583343) (lf 102264782405656) (lf 16040583343) (lf 16040583343)) (lf 112713432342723) (lf 59930162520101)) (node (node (lf 4093878293) (lf 3440973) (lf 4093878293) (lf 4093878293)) (node (lf 104465954168982) (lf 136351925076026) (lf 104465954168982) (lf 104465954168982)) (lf 1679437) (lf 68727060930661)) (node (node (lf 29139809902627) (lf 3219847) (lf 29139809902627) (lf 29139809902627)) (node (lf 855787295844155546) (lf 138554572243056) (lf 855787295844155546) (lf 855787295844155546)) (lf 5839151123) (lf 13577312605488510795824))) (node (node (node (lf 253959) (lf 1157564758855909568) (lf 253959) (lf 253959)) (node (lf 129204361715875) (lf 1106022) (lf 129204361715875) (lf 129204361715875)) (lf 9371806279240076607646) (lf 139103053766813)) (node (node (lf 118208171532435) (lf 3178801) (lf 118208171532435) (lf 118208171532435)) (node (lf 132503030849709) (lf 105564391079976) (lf 132503030849709) (lf 132503030849709)) (lf 98530627489893313900199942) (lf 1612349146651181126)) (node (node (lf 2214846491) (lf 3318163) (lf 2214846491) (lf 2214846491)) (node (lf 35737953542169) (lf 13422559304) (lf 35737953542169) (lf 35737953542169)) (lf 14027432133) (lf 130307900350637)) (node (node (lf 125905692598437) (lf 1106053) (lf 125905692598437) (lf 125905692598437)) (lf 68723839311917) (lf 52232641372183) (lf 9445818464106941382832))))) (node (node (node (node (node (lf 286727) (lf 203416228479026) (lf 286727) (lf 286727)) (node (lf 8412526040113556504708) (lf 10201636888) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 95509714830349899919622172) (lf 14430027926)) (node (node (lf 1302673) (lf 3219847) (lf 1302673) (lf 1302673)) (node (lf 1053944578930204834) (lf 16643981319) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 11806208975238779568176) (lf 1826911)) (node (node (lf 7896026205551422750854) (lf 3277107) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132503030833321) (lf 125355600674856) (lf 132503030833321) (lf 132503030833321)) (lf 927851487757353094) (lf 13208364209366475784230)) (node (node (lf 4228112411) (lf 3514795) (lf 4228112411) (lf 4228112411)) (node (lf 35737953443865) (lf 136352864600136) (lf 35737953443865) (lf 35737953443865)) (lf 15906611405) (lf 132507057823917))) (node (node (node (lf 73733) (lf 68726792364093) (lf 73733) (lf 73733)) (node (lf 100617059360931) (lf 14630821978) (lf 100617059360931) (lf 100617059360931)) (lf 9298023808194401697948) (lf 598041)) (node (node (lf 1319057) (lf 3195149) (lf 1319057) (lf 1319057)) (node (lf 11879686309) (lf 12885426193) (lf 11879686309) (lf 11879686309)) (lf 141300197630113) (lf 122610245099727)) (node (node (lf 32437539397651) (lf 3440955) (lf 32437539397651) (lf 32437539397651)) (node (lf 3959840787) (lf 128654940913716) (lf 3959840787) (lf 3959840787)) (lf 936859236700815496) (lf 1925227)) (node (node (lf 1318945) (lf 3457387) (lf 1318945) (lf 1318945)) (node (lf 106115288703145) (lf 131956025983066) (lf 106115288703145) (lf 106115288703145)) (lf 16040730831) (lf 61030076833871))) (node (node (node (lf 1122313) (lf 210015244632126) (lf 1122313) (lf 1122313)) (node (lf 128104984289447) (lf 17046741118) (lf 128104984289447) (lf 128104984289447)) (lf 69823216705583) (lf 12765570287955624935450)) (node (node (lf 1220629) (lf 3195163) (lf 1220629) (lf 1220629)) (node (lf 7449468967) (lf 16107044881) (lf 7449468967) (lf 7449468967)) (lf 13624713411) (lf 6510223393)) (node (node (lf 837756402579759250) (lf 3227973) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1499191) (lf 138550679928886) (lf 1499191) (lf 1499191)) (lf 120410282221763) (lf 129758144315562)) (node (node (lf 6644080675) (lf 3506547) (lf 6644080675) (lf 6644080675)) (node (lf 11584834534455804051498) (lf 139653278580836) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 132505178595529) (lf 1144046262788374702))) (node (node (node (lf 1679505) (lf 141304359002305) (lf 1679505) (lf 1679505)) (node (lf 58827831894059) (lf 13422362631) (lf 58827831894059) (lf 58827831894059)) (lf 105015911309471) (lf 8389369947)) (node (node (lf 30238650327059) (lf 3227943) (lf 30238650327059) (lf 30238650327059)) (node (lf 62126769446959) (lf 10201333784) (lf 62126769446959) (lf 62126769446959)) (lf 8412634141899923931268) (lf 13134568224772871192612)) (node (node (lf 10537361557) (lf 3342673) (lf 10537361557) (lf 10537361557)) (node (lf 35737953558581) (lf 119859653066816) (lf 35737953558581) (lf 35737953558581)) (lf 5436448837) (lf 68726792429645)) (node (node (lf 55528894308389) (lf 3473789) (lf 55528894308389) (lf 55528894308389)) (lf 35738222026797) (lf 6241804357) (lf 132507192074417)))) (node (node (node (node (lf 9518817198302440767492) (lf 2072805) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56627600613411) (lf 12080685108) (lf 56627600613411) (lf 56627600613411)) (lf 139101174472891) (lf 712777)) (node (node (lf 1433735) (lf 3326211) (lf 1433735) (lf 1433735)) (node (lf 4094009387) (lf 17046683655) (lf 4094009387) (lf 4094009387)) (lf 11806208974138999439392) (lf 53332690034719)) (node (node (lf 88520954929289) (lf 3473717) (lf 88520954929289) (lf 88520954929289)) (node (lf 8855234388183685070992) (lf 136350717116456) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 5436416071) (lf 136904835899593)) (node (node (lf 6375858207) (lf 3457381) (lf 6375858207) (lf 6375858207)) (node (lf 94300641436780481776877592) (lf 14362083414) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (lf 5436465223) (lf 9298240007368016167084))) (node (node (node (lf 1122437) (lf 1711436585126035516) (lf 1122437) (lf 1122437)) (node (lf 819750800901554310) (lf 15301910628) (lf 819750800901554310) (lf 819750800901554310)) (lf 35738356244535) (lf 8120967193)) (node (node (lf 1543675923) (lf 3326221) (lf 1543675923) (lf 1543675923)) (node (lf 15906218149) (lf 14362001425) (lf 15906218149) (lf 15906218149)) (lf 9445602264933595480224) (lf 140202699612319)) (node (node (lf 50031738707987) (lf 3309885) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339638579221) (lf 139650057355316) (lf 31339638579221) (lf 31339638579221)) (lf 1044949476249731208) (lf 61030076801099)) (node (node (lf 53330676293657) (lf 3342701) (lf 53330676293657) (lf 53330676293657)) (node (lf 136901614280857) (lf 15301640288) (lf 136901614280857) (lf 136901614280857)) (lf 14966972615) (lf 69826438291535))) (node (node (node (lf 7379382255801213173892) (lf 141304358887647) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160357) (lf 10200743943) (lf 128105521160357) (lf 128105521160357)) (lf 96111964126363120197550110) (lf 121510733373595)) (node (node (lf 3557007381) (lf 3490077) (lf 3557007381) (lf 3557007381)) (node (lf 12819243183) (lf 16912449553) (lf 12819243183) (lf 12819243183)) (lf 42336097181763) (lf 6778806339)) (node (node (lf 2214830107) (lf 3227975) (lf 2214830107) (lf 2214830107)) (node (lf 11437260579666835947542) (lf 117660227125306) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 129206509461699) (lf 68727060930667)) (node (node (lf 6644129827) (lf 3408249) (lf 6644129827) (lf 6644129827)) (node (lf 11584834533905444192282) (lf 16912449638) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1080978823360086160) (lf 1144045712696787118))) (node (node (node (lf 1417373) (lf 141304224751857) (lf 1417373) (lf 1417373)) (node (lf 10994736881380318609451) (lf 14630469639) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 140200551833775) (lf 8389402717)) (node (node (lf 84023517438318590189256710) (lf 3457321) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62126769446953) (lf 131951596797976) (lf 62126769446953) (lf 62126769446953)) (lf 1630279) (lf 15638241477)) (node (node (lf 12684894365) (lf 3424599) (lf 12684894365) (lf 12684894365)) (node (lf 35737953558569) (lf 128655746220096) (lf 35737953558569) (lf 35737953558569)) (lf 7315497029) (lf 110016824868412175078228012)) (node (node (lf 95119098552483) (lf 3383707) (lf 95119098552483) (lf 95119098552483)) (lf 33539064504349) (lf 761877) (lf 141303419314385)))) (node (node (node (node (lf 1204359) (lf 2039929) (lf 1204359) (lf 1204359)) (node (lf 56628003266595) (lf 12483338298) (lf 56628003266595) (lf 56628003266595)) (lf 139100906021037) (lf 8120967255)) (node (node (lf 1695919) (lf 3482023) (lf 1695919) (lf 1695919)) (node (lf 7315267629) (lf 11274616849) (lf 7315267629) (lf 7315267629)) (lf 106115691389105) (lf 52232909938767)) (node (node (lf 720660063086346376) (lf 3424567) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3691421747) (lf 102266661453876) (lf 3691421747) (lf 3691421747)) (lf 128106595147973) (lf 136905372803241)) (node (node (lf 14966595743) (lf 3408231) (lf 14966595743) (lf 14966595743)) (node (lf 101717107974297) (lf 131955757547606) (lf 101717107974297) (lf 101717107974297)) (lf 6375989323) (lf 62129856929895))) (node (node (node (lf 73735) (lf 17249050845) (lf 73735) (lf 73735)) (node (lf 31339370061861) (lf 15704563818) (lf 31339370061861) (lf 31339370061861)) (lf 35738356211759) (lf 52233044189211)) (node (node (lf 5570224147) (lf 3260687) (lf 5570224147) (lf 5570224147)) (node (lf 3288719403) (lf 786449) (lf 3288719403) (lf 3288719403)) (lf 4765294659) (lf 1144036915530023070)) (node (node (lf 120407194837147) (lf 3350935) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538930286613) (lf 117659958689846) (lf 33538930286613) (lf 33538930286613)) (lf 58829979623499) (lf 13355938164155175485482)) (node (node (lf 106113677893785) (lf 3408241) (lf 106113677893785) (lf 106113677893785)) (node (lf 136901614182553) (lf 16643981408) (lf 136901614182553) (lf 136901614182553)) (lf 1712209) (lf 140203907735787))) (node (node (node (lf 630801) (lf 140754603065566) (lf 630801) (lf 630801)) (node (lf 8560081976655523119240) (lf 12080021511) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691405471) (lf 122060556427418)) (node (node (lf 99516339626131) (lf 3391779) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452267) (lf 92369177608216) (lf 16040452267) (lf 16040452267)) (lf 6778593349) (lf 6913024035)) (node (node (lf 2214830101) (lf 3244363) (lf 2214830101) (lf 2214830101)) (node (lf 105015777091735) (lf 12483084346) (lf 105015777091735) (lf 105015777091735)) (lf 1053955576194228418) (lf 59930565189677)) (node (node (lf 11476983971) (lf 3506553) (lf 11476983971) (lf 11476983971)) (node (lf 105015911211163) (lf 138554169589866) (lf 105015911211163) (lf 105015911211163)) (lf 679955) (lf 62129722499121))) (node (node (node (lf 253969) (lf 1157564759124410608) (lf 253969) (lf 253969)) (node (lf 129204227498147) (lf 15301640199) (lf 129204227498147) (lf 129204227498147)) (lf 9371810785588751548574) (lf 8389369933)) (node (node (lf 100615985504407) (lf 3244331) (lf 100615985504407) (lf 100615985504407)) (node (lf 91882494649641645356941328) (lf 98967321215016) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 56630151012419) (lf 1062977070777794724)) (node (node (lf 14832607389) (lf 3391835) (lf 14832607389) (lf 14832607389)) (node (lf 66524279136297) (lf 139650862661696) (lf 66524279136297) (lf 66524279136297)) (lf 13758980293) (lf 132507057873069)) (node (node (lf 125905692565667) (lf 3506559) (lf 125905692565667) (lf 125905692565667)) (lf 35738221977645) (lf 6376054855) (lf 9445818464107210014896)))) (node (node (node (node (lf 1597587) (lf 16712016057) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 13422862408) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 139101174472877) (lf 794697)) (node (node (lf 270353) (lf 3178761) (lf 270353) (lf 270353)) (node (lf 11879686315) (lf 12214255633) (lf 11879686315) (lf 11879686315)) (lf 141300197728441) (lf 69825364451359)) (node (node (lf 828750302635262088) (lf 3211577) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 3959873587) (lf 119858847760436) (lf 3959873587) (lf 3959873587)) (lf 128106595147913) (lf 1117024664621449384)) (node (node (lf 12819095703) (lf 3539303) (lf 12819095703) (lf 12819095703)) (node (lf 136902151184567) (lf 14630518874) (lf 136902151184567) (lf 136902151184567)) (lf 7449862223) (lf 62129856897071))) (node (node (node (lf 1122439) (lf 1153060608667254972) (lf 1122439) (lf 1122439)) (node (lf 10920724719606218145800) (lf 16644087928) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 69823350956063) (lf 52232909905947)) (node (node (lf 10134659219) (lf 3277077) (lf 10134659219) (lf 10134659219)) (node (lf 3154468903) (lf 835601) (lf 3154468903) (lf 3154468903)) (lf 5033746499) (lf 53332690051105)) (node (node (lf 102815008776339) (lf 3522881) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464594523139899412) (lf 12214648886) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 12175256455500821782594) (lf 131407411765419)) (node (node (lf 1335331) (lf 3359091) (lf 1335331) (lf 1335331)) (node (lf 34638710399027) (lf 128658162139236) (lf 34638710399027) (lf 34638710399027)) (lf 62128917192777) (lf 140203907735727))) (node (node (node (lf 630829) (lf 1153061708313116862) (lf 630829) (lf 630829)) (node (lf 1400875) (lf 12482723847) (lf 1400875) (lf 1400875)) (lf 140200686117047) (lf 6510321755)) (node (node (lf 1237015) (lf 3195173) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 105563317338136) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 125907571876035) (lf 55531981545509)) (node (node (lf 6241361941) (lf 3457357) (lf 6241361941) (lf 6241361941)) (node (lf 101167352037526) (lf 138550948364346) (lf 101167352037526) (lf 101167352037526)) (lf 5436448843) (lf 62129722662989)) (node (node (lf 55528088969251) (lf 3375485) (lf 55528088969251) (lf 55528088969251)) (node (lf 103366643761306) (lf 139654083887216) (lf 103366643761306) (lf 103366643761306)) (lf 6107586627) (lf 13577312605488510795824))) (node (node (node (lf 647175) (lf 1157563659344281792) (lf 647175) (lf 647175)) (node (lf 129205167055019) (lf 15704342535) (lf 129205167055019) (lf 129205167055019)) (lf 1581121) (lf 138553297944780)) (node (node (lf 118209782145171) (lf 3211569) (lf 118209782145171) (lf 118209782145171)) (node (lf 106114751783081) (lf 109962437656616) (lf 106114751783081) (lf 106114751783081)) (lf 113812943986883) (lf 1612349146651181094)) (node (node (lf 2214846487) (lf 3342687) (lf 2214846487) (lf 2214846487)) (node (lf 66524816023605) (lf 125357748158536) (lf 66524816023605) (lf 66524816023605)) (lf 14832771277) (lf 139104127639757)) (node (node (lf 125906229502117) (lf 1187845) (lf 125906229502117) (lf 125906229502117)) (lf 68723839311901) (lf 12617996332616565440534) (lf 9445818463007429755056))))) (node (node (node (node (node (lf 286739) (lf 2072825) (lf 286739) (lf 286739)) (node (lf 8412526040113757855876) (lf 11274616837) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115557187765) (lf 122060220711062)) (node (node (lf 1433745) (lf 3227907) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 16644104312) (lf 1417261) (lf 1417261)) (lf 11806208975238779568160) (lf 53332690034775)) (node (node (lf 1253401) (lf 3375413) (lf 1253401) (lf 1253401)) (node (lf 132504104607917) (lf 11275124776) (lf 132504104607917) (lf 132504104607917)) (lf 963883583311200390) (lf 136905372803301)) (node (node (lf 6375596059) (lf 3375461) (lf 6375596059) (lf 6375596059)) (node (lf 66524816023593) (lf 138551887888456) (lf 66524816023593) (lf 66524816023593)) (lf 8707854109071898132676) (lf 139104396091597))) (node (node (node (lf 172037) (lf 208915598770268) (lf 172037) (lf 172037)) (node (lf 783718705347707014) (lf 786437) (lf 783718705347707014) (lf 783718705347707014)) (lf 9298010295745849426076) (lf 991257)) (node (node (lf 1450129) (lf 3244301) (lf 1450129) (lf 1450129)) (node (lf 12685025453) (lf 12886089792) (lf 12685025453) (lf 12685025453)) (lf 7121298999747529801888) (lf 140202699612375)) (node (node (lf 50029725442067) (lf 3522875) (lf 50029725442067) (lf 50029725442067)) (node (lf 92484965266054652776169490) (lf 131953475846196) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 8560226109437932765320) (lf 61030211084331)) (node (node (lf 53330676293663) (lf 3539307) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115288703129) (lf 136354072559706) (lf 106115288703129) (lf 106115288703129)) (lf 13893198023) (lf 61030076833839))) (node (node (node (lf 79791760533807327459983364) (lf 210015244501054) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521160359) (lf 139271) (lf 128105521160359) (lf 128105521160359)) (lf 69823216705567) (lf 12765561280206010400794)) (node (node (lf 1946329107) (lf 3244315) (lf 1946329107) (lf 1946329107)) (node (lf 7449600047) (lf 16107315312) (lf 7449600047) (lf 7449600047)) (lf 13624729795) (lf 12986944728738600452128)) (node (node (lf 981871590655615122) (lf 3342661) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 31339772698647) (lf 139650191573046) (lf 31339772698647) (lf 31339772698647)) (lf 129206375243971) (lf 130857655943338)) (node (node (lf 2886000675) (lf 3539315) (lf 2886000675) (lf 2886000675)) (node (lf 11584834534455804051482) (lf 15704342630) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 132505178579145) (lf 1080995317913600174))) (node (node (node (lf 1286277) (lf 141304358969585) (lf 1286277) (lf 1286277)) (node (lf 58827831861283) (lf 13422878792) (lf 58827831861283) (lf 58827831861283)) (lf 140200551866551) (lf 68725718605901)) (node (node (lf 47832446984211) (lf 3309863) (lf 47832446984211) (lf 47832446984211)) (node (lf 35737416605737) (lf 125354526933016) (lf 35737416605737) (lf 35737416605737)) (lf 1026930679425286276) (lf 1603340847750348836)) (node (node (lf 12684861595) (lf 3391829) (lf 12684861595) (lf 12684861595)) (node (lf 31339772813353) (lf 12885688384) (lf 31339772813353) (lf 31339772813353)) (lf 6241787981) (lf 68726792429613)) (node (node (lf 55528894341157) (lf 3506557) (lf 55528894341157) (lf 55528894341157)) (lf 35738222026781) (lf 6241804309) (lf 141303419347177)))) (node (node (node (node (lf 1204357) (lf 2072757) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 12214255621) (lf 30239724216359) (lf 30239724216359)) (lf 103916399665325) (lf 991319)) (node (node (lf 1695879) (lf 3350935) (lf 1695879) (lf 1695879)) (node (lf 7315234859) (lf 17046757502) (lf 7315234859) (lf 7315234859)) (lf 106115691421881) (lf 69825498701911)) (node (node (lf 101715631349911) (lf 3522869) (lf 101715631349911) (lf 101715631349911)) (node (lf 8855301943827497320592) (lf 138549740404776) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 44535120453641) (lf 136904835899561)) (node (node (lf 10805829787) (lf 3506533) (lf 10805829787) (lf 10805829787)) (node (lf 94300641436780481776779288) (lf 125358687682646) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 6376005711) (lf 9298240007368015970476))) (node (node (node (lf 1220741) (lf 1711436585126035516) (lf 1220741) (lf 1220741)) (node (lf 1384489) (lf 835589) (lf 1384489) (lf 1384489)) (lf 35738356244527) (lf 8120770585)) (node (node (lf 1812111379) (lf 3162383) (lf 1812111379) (lf 1812111379)) (node (lf 15906349229) (lf 14362484822) (lf 15906349229) (lf 15906349229)) (lf 9445602264933327044768) (lf 140202699579599)) (node (node (lf 10404224882845128286226) (lf 3162431) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538661834789) (lf 102266795671606) (lf 33538661834789) (lf 33538661834789)) (lf 1663051) (lf 61030076801067)) (node (node (lf 87045020344130017658339344) (lf 3285391) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115288604825) (lf 835680) (lf 106115288604825) (lf 106115288604825)) (lf 16040714439) (lf 69826438291503))) (node (node (node (lf 7379454313395251101828) (lf 141304358887615) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128105521225897) (lf 10201653272) (lf 128105521225897) (lf 128105521225897)) (lf 96114251527134608856825886) (lf 122610245001371)) (node (node (lf 83417800140907063963435012) (lf 3178785) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040468655) (lf 16912621692) (lf 16040468655) (lf 16040468655)) (lf 55530505150531) (lf 6778806307)) (node (node (lf 1946378261) (lf 3342663) (lf 1946378261) (lf 1946378261)) (node (lf 11437233557518980268054) (lf 119859250413626) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 129207314800843) (lf 62129722712109)) (node (node (lf 87650737709102135901454371) (lf 3424633) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 105016045559979) (lf 17046683750) (lf 105016045559979) (lf 105016045559979)) (lf 712787) (lf 1974385))) (node (node (node (lf 1679517) (lf 141304224751809) (lf 1679517) (lf 1679517)) (node (lf 102816082665643) (lf 14630838362) (lf 102816082665643) (lf 102816082665643)) (lf 140200551833759) (lf 6510321693)) (node (node (lf 87421443301523) (lf 3522857) (lf 87421443301523) (lf 87421443301523)) (node (lf 91880723694654925561987088) (lf 136349643374616) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 56629748359235) (lf 15638241445)) (node (node (lf 14832378013) (lf 3473751) (lf 14832378013) (lf 14832378013)) (node (lf 35737953558553) (lf 131954281152576) (lf 35737953558553) (lf 35737953558553)) (lf 7315628109) (lf 132507057873125)) (node (node (lf 99517145063587) (lf 3408255) (lf 99517145063587) (lf 99517145063587)) (lf 68723570860085) (lf 565269) (lf 141303419314353)))) (node (node (node (node (lf 1335431) (lf 25233924152) (lf 1335431) (lf 1335431)) (node (lf 56628540137507) (lf 12885426181) (lf 56628540137507) (lf 56628540137507)) (lf 139100906021021) (lf 6510272537)) (node (node (lf 927837191354318982) (lf 3514795) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094009381) (lf 11275477032) (lf 4094009381) (lf 4094009381)) (lf 141300197744825) (lf 69825364451415)) (node (node (lf 828750302635278484) (lf 3473719) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3959857203) (lf 105565196386356) (lf 3959857203) (lf 3959857203)) (lf 110514274869385) (lf 132506789159081)) (node (node (lf 10671579287) (lf 3424615) (lf 10671579287) (lf 10671579287)) (node (lf 136901614297269) (lf 136353804124246) (lf 136901614297269) (lf 136901614297269)) (lf 7449731147) (lf 69826572574827))) (node (node (node (lf 188423) (lf 17249050813) (lf 188423) (lf 188423)) (node (lf 10920724719606218145828) (lf 16107044869) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 35738356211743) (lf 51133398278171)) (node (node (lf 3422773267) (lf 3293455) (lf 3422773267) (lf 3422773267)) (node (lf 3288719399) (lf 1187936) (lf 3288719399) (lf 3288719399)) (lf 5033730115) (lf 1144036915261587614)) (node (node (lf 102814874558611) (lf 3375425) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464596172608782372) (lf 119858981978166) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 58829174300739) (lf 131407546245323)) (node (node (lf 725166411895472272) (lf 3441009) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 9150449853405433495704) (lf 16912449632) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 62127843434573) (lf 132507192090831))) (node (node (node (lf 368645) (lf 140754603065534) (lf 368645) (lf 368645)) (node (lf 8560118005452542083208) (lf 12080701492) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200686117051) (lf 120960977551514)) (node (node (lf 99516339658901) (lf 3424547) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226791) (lf 98966247473176) (lf 12819226791) (lf 12819226791)) (lf 6778626117) (lf 7181459523)) (node (node (lf 4093911069) (lf 3293515) (lf 4093911069) (lf 4093911069)) (node (lf 105015642742935) (lf 128655343566906) (lf 105015642742935) (lf 105015642742935)) (lf 1053962173398221003) (lf 68726792478797)) (node (node (lf 93469629776035) (lf 3539321) (lf 93469629776035) (lf 93469629776035)) (node (lf 104466222637226) (lf 139653681234026) (lf 104466222637226) (lf 104466222637226)) (lf 6107619411) (lf 1657386792662171728))) (node (node (node (lf 385041) (lf 1157564759124410560) (lf 385041) (lf 385041)) (node (lf 129205167038635) (lf 15301927012) (lf 129205167038635) (lf 129205167038635)) (lf 9371810785588751483038) (lf 8389369885)) (node (node (lf 118208171548823) (lf 3260715) (lf 118208171548823) (lf 118208171548823)) (node (lf 97318524526761) (lf 100066832859176) (lf 97318524526761) (lf 97318524526761)) (lf 56630687883331) (lf 61029808365607)) (node (node (lf 8117414157133615939732) (lf 3440987) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524279136281) (lf 117661166649416) (lf 66524279136281) (lf 66524279136281)) (lf 14832738507) (lf 139104127639781)) (node (node (lf 125906229436579) (lf 3539327) (lf 125906229436579) (lf 125906229436579)) (lf 35738221977629) (lf 6376054807) (lf 8892402629997261095088)))) (node (node (node (node (lf 1597603) (lf 141303956185273) (lf 1597603) (lf 1597603)) (node (lf 96218610196643) (lf 14362001413) (lf 96218610196643) (lf 96218610196643)) (lf 139101174472861) (lf 991329)) (node (node (lf 401425) (lf 3211529) (lf 401425) (lf 401425)) (node (lf 11611234469) (lf 12215001142) (lf 11611234469) (lf 11611234469)) (lf 106115557105825) (lf 69825364418639)) (node (node (lf 1269787) (lf 3277113) (lf 1269787) (lf 1269787)) (node (lf 3691405347) (lf 12080382004) (lf 3691405347) (lf 3691405347)) (lf 128107132035269) (lf 1080992018976014504)) (node (node (lf 14966579351) (lf 3359083) (lf 14966579351) (lf 14966579351)) (node (lf 101717107875993) (lf 125358956118106) (lf 101717107875993) (lf 101717107875993)) (lf 14027448523) (lf 69826572574799))) (node (node (node (lf 1237127) (lf 2089087) (lf 1237127) (lf 1237127)) (node (lf 10920724719606218129416) (lf 16912449541) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 34638576148527) (lf 12765570287955625001034)) (node (node (lf 10403094675) (lf 3211543) (lf 10403094675) (lf 10403094675)) (node (lf 4228243499) (lf 1187942) (lf 4228243499) (lf 4228243499)) (lf 5570617411) (lf 6510338129)) (node (node (lf 120407194820755) (lf 3547567) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464596172608667668) (lf 128655075131446) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 12175328513094859710530) (lf 130857723322570)) (node (node (lf 2617548835) (lf 3391859) (lf 2617548835) (lf 2617548835)) (node (lf 33539064487963) (lf 131956697071716) (lf 33539064487963) (lf 33539064487963)) (lf 101553310987325458780586000) (lf 140203773485263))) (node (node (node (lf 9887797121271134814212) (lf 140203706269886) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 32438747504683) (lf 12483354682) (lf 32438747504683) (lf 32438747504683)) (lf 140200686117039) (lf 68725987057755)) (node (node (lf 30238247673875) (lf 3227941) (lf 30238247673875) (lf 30238247673875)) (node (lf 1450033) (lf 109961363914776) (lf 1450033) (lf 1450033)) (lf 125907840311491) (lf 1603340847750594628)) (node (node (lf 6241624093) (lf 3178833) (lf 6241624093) (lf 6241624093)) (node (lf 855785096552431766) (lf 139650460008506) (lf 855785096552431766) (lf 855785096552431766)) (lf 5167996997) (lf 62129722662957)) (node (node (lf 55528894275619) (lf 3391869) (lf 55528894275619) (lf 55528894275619)) (node (lf 104466155389082) (lf 138555109113976) (lf 104466155389082) (lf 104466155389082)) (lf 6107586579) (lf 1657386792661942320))) (node (node (node (lf 385055) (lf 3162371) (lf 385055) (lf 385055)) (node (lf 129205167022243) (lf 15704580202) (lf 129205167022243) (lf 129205167022243)) (lf 35738356260913) (lf 121510666272924)) (node (node (lf 118209782210711) (lf 3244337) (lf 118209782210711) (lf 118209782210711)) (node (lf 132503030849705) (lf 117659019165736) (lf 132503030849705) (lf 132503030849705)) (lf 118210990497987) (lf 13208364209366475784230)) (node (node (lf 4228128799) (lf 3375457) (lf 4228128799) (lf 4228128799)) (node (lf 31339638497305) (lf 13422608456) (lf 31339638497305) (lf 31339638497305)) (lf 15906513101) (lf 139104127639725)) (node (node (lf 6641602578041397330052) (lf 1089553) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 68723570810925) (lf 122609976533143) (lf 811091))))) (node (node (node (node (node (lf 548883) (lf 2040037) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 11275378728) (lf 1368103) (lf 1368103)) (lf 106115557187757) (lf 122060220711062)) (node (node (lf 1695889) (lf 3260675) (lf 1695889) (lf 1695889)) (node (lf 3288703019) (lf 16912449543) (lf 3288703019) (lf 3288703019)) (lf 11806208975238779502624) (lf 53332690034767)) (node (node (lf 88520954929301) (lf 3391797) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607913) (lf 128654135607336) (lf 132504104607913) (lf 132504104607913)) (lf 1646665) (lf 132506789388489)) (node (node (lf 4228112407) (lf 3391845) (lf 4228112407) (lf 4228112407)) (node (lf 66524816023577) (lf 139651399532616) (lf 66524816023577) (lf 66524816023577)) (lf 1695823) (lf 139104396091565))) (node (node (node (lf 303109) (lf 208915598770236) (lf 303109) (lf 303109)) (node (lf 819747502366670982) (lf 1089632) (lf 819747502366670982) (lf 819747502366670982)) (lf 9298023808193998979228) (lf 8120967241)) (node (node (lf 1712273) (lf 3260685) (lf 1712273) (lf 1712273)) (node (lf 15906250925) (lf 13422362641) (lf 15906250925) (lf 15906250925)) (lf 9445602264933595545776) (lf 122610245099679)) (node (node (lf 50031738724379) (lf 3178813) (lf 50031738724379) (lf 50031738724379)) (node (lf 1482805) (lf 136351522422836) (lf 1482805) (lf 1482805)) (lf 1044945627757707400) (lf 59930565173323)) (node (node (lf 35736342732825) (lf 3178861) (lf 35736342732825) (lf 35736342732825)) (node (lf 136902151184565) (lf 138553095848026) (lf 136902151184565) (lf 136902151184565)) (lf 14966972619) (lf 69826438324303))) (node (node (node (lf 110512261243017) (lf 1720444884026638398) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716705222821) (lf 1187847) (lf 101716705222821) (lf 101716705222821)) (lf 69823216672815) (lf 122610379350219)) (node (node (lf 3556941843) (lf 3277083) (lf 3556941843) (lf 3556941843)) (node (lf 11879702699) (lf 16643981329) (lf 11879702699) (lf 11879702699)) (lf 111063963566275) (lf 6913040483)) (node (node (lf 981886983952629915) (lf 3162439) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 93694038668630720082395158) (lf 105565599039546) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 129207314784459) (lf 1941613)) (node (node (lf 3422871587) (lf 3252619) (lf 3422871587) (lf 3422871587)) (node (lf 11584834534455803985946) (lf 16107044966) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 941365585509941392) (lf 9372026984762365821102))) (node (node (node (lf 1417349) (lf 141304358969537) (lf 1417349) (lf 1417349)) (node (lf 10994520702001000833058) (lf 14362001415) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 140200551866543) (lf 68725718605853)) (node (node (lf 47832447049751) (lf 3408169) (lf 47832447049751) (lf 47832447049751)) (node (lf 62125695672361) (lf 10201382936) (lf 62125695672361) (lf 62125695672361)) (lf 1026932878448541828) (lf 15906709733)) (node (node (lf 14832345243) (lf 3424597) (lf 14832345243) (lf 14832345243)) (node (lf 31339772813337) (lf 125357211287616) (lf 31339772813337) (lf 31339772813337)) (lf 7315529805) (lf 110016382146554406048989228)) (node (node (lf 88253503491431971867082756) (lf 3539325) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723839311931) (lf 5570600981) (lf 141303419347153)))) (node (node (node (node (lf 1335429) (lf 1876149) (lf 1335429) (lf 1335429)) (node (lf 56628003282983) (lf 12214902838) (lf 56628003282983) (lf 56628003282983)) (lf 103916399665309) (lf 712729)) (node (node (lf 1433759) (lf 3416479) (lf 1433759) (lf 1433759)) (node (lf 3288703013) (lf 10200743953) (lf 3288703013) (lf 3288703013)) (lf 106115691421873) (lf 69825498701903)) (node (node (lf 88520954912905) (lf 3359031) (lf 88520954912905) (lf 88520954912905)) (node (lf 8855301943827497287824) (lf 139649252048936) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 4899528713) (lf 128108474212521)) (node (node (lf 10805829783) (lf 3539301) (lf 10805829783) (lf 10805829783)) (node (lf 106115288719541) (lf 14362132566) (lf 106115288719541) (lf 106115288719541)) (lf 7449747535) (lf 9298240007367613317292))) (node (node (node (lf 1351813) (lf 1711436585126035516) (lf 1351813) (lf 1351813)) (node (lf 26940786663461) (lf 1089638) (lf 26940786663461) (lf 26940786663461)) (lf 35738356244511) (lf 1794139)) (node (node (lf 5570207763) (lf 3211535) (lf 5570207763) (lf 5570207763)) (node (lf 8707709976289488486564) (lf 14630469649) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 9445602263833815416992) (lf 140202699579551)) (node (node (lf 10404368998033204142098) (lf 3277119) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33538661834773) (lf 105565330604086) (lf 33538661834773) (lf 33538661834773)) (lf 50032947060803) (lf 13355938164705535475786)) (node (node (lf 87046200935750735069642768) (lf 3309935) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 136902151184553) (lf 15704342624) (lf 136902151184553) (lf 136902151184553)) (lf 16040845519) (lf 110620845065368920025317422))) (node (node (node (lf 237585) (lf 141304358756543) (lf 237585) (lf 237585)) (node (lf 6789194545579406164104) (lf 11274616839) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691405495) (lf 122060556427466)) (node (node (lf 86321931657363) (lf 3211553) (lf 86321931657363) (lf 86321931657363)) (node (lf 11745452199) (lf 17046683665) (lf 11745452199) (lf 11745452199)) (lf 6778560579) (lf 7181492323)) (node (node (lf 4093878299) (lf 3162443) (lf 4093878299) (lf 4093878299)) (node (lf 11437260579666835849238) (lf 12483035194) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 129207314768067) (lf 68726792478821)) (node (node (lf 11208532131) (lf 3449251) (lf 11208532131) (lf 11208532131)) (node (lf 105016045559963) (lf 131957099724906) (lf 105016045559963) (lf 105016045559963)) (lf 745555) (lf 62129856946225))) (node (node (node (lf 1679533) (lf 141304224686273) (lf 1679533) (lf 1679533)) (node (lf 129204361732267) (lf 786439) (lf 129204361732267) (lf 129204361732267)) (lf 7084410014100092207262) (lf 68725987057741)) (node (node (lf 100615582834835) (lf 3162411) (lf 100615582834835) (lf 100615582834835)) (node (lf 91882494582086001678942224) (lf 138548666662936) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 56630151028807) (lf 128108474179749)) (node (node (lf 12684861589) (lf 3490135) (lf 12684861589) (lf 12684861589)) (node (lf 66524816023607) (lf 136352327729216) (lf 66524816023607) (lf 66524816023607)) (lf 100344827939109294114947140) (lf 139104396091627)) (node (node (lf 125905424130211) (lf 3441023) (lf 125905424130211) (lf 125905424130211)) (lf 68723570860077) (lf 1531274456344330260) (lf 141303419117745)))) (node (node (node (node (lf 1597575) (lf 17249018089) (lf 1597575) (lf 1597575)) (node (lf 56628540203047) (lf 12885991488) (lf 56628540203047) (lf 56628540203047)) (lf 106115557138605) (lf 8120885321)) (node (node (lf 1187857) (lf 3547567) (lf 1187857) (lf 1187857)) (node (lf 7315234853) (lf 12080021521) (lf 7315234853) (lf 7315234853)) (lf 106115691323553) (lf 52232909938719)) (node (node (lf 828746454143238280) (lf 3522871) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3557187619) (lf 109963242962996) (lf 3557187619) (lf 3557187619)) (lf 128107132035271) (lf 136904835670185)) (node (node (lf 12819095707) (lf 3457383) (lf 12819095707) (lf 12819095707)) (node (lf 106115288719529) (lf 138552827412566) (lf 106115288719529) (lf 106115288719529)) (lf 6375989319) (lf 69826572574823))) (node (node (node (lf 319495) (lf 141304224653533) (lf 319495) (lf 319495)) (node (lf 10920688686960707141640) (lf 16107217008) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 69823350956087) (lf 51133398212635)) (node (node (lf 5570256915) (lf 3326223) (lf 5570256915) (lf 5570256915)) (node (lf 4228259887) (lf 15301640209) (lf 4228259887) (lf 4228259887)) (lf 5570601027) (lf 6510338141)) (node (node (lf 120407060603027) (lf 3408193) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464596172608782356) (lf 12214599734) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 58829979639883) (lf 131407546245291)) (node (node (lf 864779649745649808) (lf 3457393) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 9150449853405299277976) (lf 17046683744) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 62128917192783) (lf 132507192090799))) (node (node (node (lf 368669) (lf 140754602934462) (lf 368669) (lf 368669)) (node (lf 8560118009301034123400) (lf 12214255623) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691372719) (lf 122060489179290)) (node (node (lf 810733704834072708) (lf 3522851) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16040452263) (lf 100065759117336) (lf 16040452263) (lf 16040452263)) (lf 97926681079912863791333380) (lf 1876069)) (node (node (lf 6241394717) (lf 3342667) (lf 6241394717) (lf 6241394717)) (node (lf 104465954168998) (lf 131953878499386) (lf 104465954168998) (lf 104465954168998)) (lf 1053962173398212802) (lf 68726792478765)) (node (node (lf 1351717) (lf 3187075) (lf 1351717) (lf 1351717)) (node (lf 104466222637210) (lf 136355548954736) (lf 104466222637210) (lf 104466222637210)) (lf 5839151171) (lf 1657386792662171696))) (node (node (node (lf 647185) (lf 1157564759124345024) (lf 647185) (lf 647185)) (node (lf 102816082649251) (lf 835591) (lf 102816082649251) (lf 102816082649251)) (lf 9371810785588483047582) (lf 139103053766861)) (node (node (lf 118209782161559) (lf 3309867) (lf 118209782161559) (lf 118209782161559)) (node (lf 106114751783085) (lf 102265856147496) (lf 106114751783085) (lf 106114751783085)) (lf 56630687948871) (lf 56631493189671)) (node (node (lf 1302559) (lf 3490139) (lf 1302559) (lf 1302559)) (node (lf 35737953542185) (lf 119860189937736) (lf 35737953542185) (lf 35737953542185)) (lf 15906480331) (lf 130307900350669)) (node (node (lf 99517413531813) (lf 1089543) (lf 99517413531813) (lf 99517413531813)) (lf 68723839311925) (lf 52232641470535) (lf 9445818464107209818288)))) (node (node (node (node (lf 873787397950718084) (lf 140754200363192) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100616656707747) (lf 14362386518) (lf 100616656707747) (lf 100616656707747)) (lf 7084401006900703232156) (lf 794649)) (node (node (lf 663569) (lf 3227913) (lf 663569) (lf 663569)) (node (lf 12684992683) (lf 12482723857) (lf 12684992683) (lf 12684992683)) (lf 141300197728433) (lf 69825364418591)) (node (node (lf 32437673631771) (lf 3359035) (lf 32437673631771) (lf 32437673631771)) (node (lf 3691405331) (lf 125356405981236) (lf 3691405331) (lf 3691405331)) (lf 128106595131529) (lf 1117020815994978472)) (node (node (lf 14966841503) (lf 3391851) (lf 14966841503) (lf 14966841503)) (node (lf 136901614297257) (lf 14630568026) (lf 136901614297257) (lf 136901614297257)) (lf 14027448519) (lf 69826572574767))) (node (node (node (lf 1368199) (lf 69826438225983) (lf 1368199) (lf 1368199)) (node (lf 97318121824421) (lf 16912523388) (lf 97318121824421) (lf 97318121824421)) (lf 34638576148511) (lf 104575551798932480008470554)) (node (node (lf 10403111059) (lf 3227927) (lf 10403111059) (lf 10403111059)) (node (lf 7449468971) (lf 15704342545) (lf 7449468971) (lf 7449468971)) (lf 6644392003) (lf 6510338081)) (node (node (lf 120409073901723) (lf 3178821) (lf 120409073901723) (lf 120409073901723)) (node (lf 12148056213) (lf 131953610063926) (lf 12148056213) (lf 12148056213)) (lf 120410416455883) (lf 130857723322538)) (node (node (lf 2885984291) (lf 3424627) (lf 2885984291) (lf 2885984291)) (node (lf 34638576115755) (lf 136354743648356) (lf 34638576115755) (lf 34638576115755)) (lf 101553901283135817486237712) (lf 140203773485231))) (node (node (node (lf 1286289) (lf 141304359002361) (lf 1286289) (lf 1286289)) (node (lf 32438613270563) (lf 12885426183) (lf 32438613270563) (lf 32438613270563)) (lf 140200686117023) (lf 53332555816989)) (node (node (lf 30238650343447) (lf 3309861) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737416622121) (lf 117657945423896) (lf 35737416622121) (lf 35737416622121)) (lf 125907840344261) (lf 1603340847750594596)) (node (node (lf 85837127663781805736280084) (lf 3211601) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 104465886920854) (lf 109964048269376) (lf 104465886920854) (lf 104465886920854)) (lf 6241755211) (lf 68727060930637)) (node (node (lf 29140078370853) (lf 3416479) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548349) (lf 139654620758136) (lf 1548349) (lf 1548349)) (lf 680005) (lf 1657386792527724592))) (node (node (node (lf 647215) (lf 3187075) (lf 647215) (lf 647215)) (node (lf 837765199746654370) (lf 16107044871) (lf 837765199746654370) (lf 837765199746654370)) (lf 35738356228145) (lf 138553297944732)) (node (node (lf 6715326495144419672198) (lf 3309873) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132504104607919) (lf 119858042454056) (lf 132504104607919) (lf 132504104607919)) (lf 118211393167559) (lf 1612345298024710182)) (node (node (lf 6375612447) (lf 3408225) (lf 6375612447) (lf 6375612447)) (node (lf 66524279119913) (lf 128656283091016) (lf 66524279119913) (lf 66524279119913)) (lf 14832738501) (lf 139104396091621)) (node (node (lf 8412490009117514285188) (lf 1187973) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 68723570810909) (lf 14899929286) (lf 811059))))))
set_option maxRecDepth 524288 in
private def p2465175 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x84440186fb195e26f26e8c4371a5e373e1a48dcd93de244e4e789129b9727bc6e4c9cf1329371e0f18335193231ca6e2c3691029370e07b8399023137063cb8abc998703dc08c4aa199862a82031c06300be1a026dfc3e1078936166c28349137a277c48849bb913226ec4014dbd84222a526ddc3df105136e627585229b6f202454c4db5900a2b226d9c2eb0fad36c63ca88409b5f1e444294dad98a21b7a6d5cd6718d136a636486de9277154c32b4897912e24ea6d3c9850dbd36963d086f89b471e546cf4da19122262436f4d9f8d1a21026cecbfd1b0d366e11787d697fb2ff44c44d998b761f7a6cbc7a10df536561a48d93845e120a6c8c4d10db9363e215834a9b1b19ac4124d8b84221bfa6c4c6c90ea2135436e4d878e9e209a6c2c31b1005360e3648c398e921b72440c9d91101220e44184cf187130be61780809b030c4c1a54d7f8e661cc42b0853a9afb1e846a14d7b834a10d42444d7987c212125ffc37b062a0f8419a48a1914201724e6cbff139935de18c887e9aeb10a41ea4c2789a61b7243fc87f184d35ce3a788249ae30fdc4144d6f81920cda6b6c4d31ad71b746b4cbff13111ebe04087af116a25e44d74d6784c20994320863d024e04ac29c85331845253e4eb894e8847130c2b984e68843108c03584209acb1b1c5e44d639052276c44c89e91821327e20e8c9e9ac30e5c1ab4d5f90a6215c22f8c5e9abb15fc2704d5b8afe139a6acc6891749355e0c7819b095530de33c8c36933b20b44ed8899133a26ec39786391005216e22e87bb10b535563dc85c30ff1354e22d88569aa3274440a4d4f8d0634ba6a6c307094d352e10e82549a9313fc3014d47843e0d6a483c4ff0c09223e44789069a8b28c43a78a289a8710dc421488f911e35064e588149a7f26143cb889913d2212269ec20706b534ee4128d39992a276a695c805147a201c5148029004e34aa69bc7b318b934ae69586e50eb228d269ac9e1104934ce3468d2e9a630fdc6464d2f886e21124b5c9cf12d534b663a89849a571c1468e4d298102112c497c8b3135a24ba693c6cf1a4b13c437c4ceb8b1a33aa652c3a3194922de4bd888d8102223445b4d23885233d2690c3ed0789347e2ea86850c8134765168d0b1451346e26085029a3305041ee4d178f0201c268ac2d307a923b644b88ec9a271eac42048e9939e23a2688cc951309343e68288289a1b26143704d0b8052009c64547858f0a1fea684c207047133863c28ce09a0f116c6554d0597fa2422681c7971a031b1c37c4cff8d8e1bfa67ec7590dc933ee36387970df533e6227835899ef11941eb4cf58d1a2112679c98711cd33c61b0835899df0b5404a4ced99ce24da675c58f108133a64938402993b327440a4ce793be241a672c68319c7334c420498793be261a670c78700e1325e40a8797192d337e642884299bb334c4224cdb8f421c0a66cc90f13d624d266bc891139923064eb88c099ab210c669c9e919a322644e48814999f22444e68814999b067c23b4ccb908a166c42148af810204bc45788c393b2230a664c75918e133166628904998f102c1eb4cc5913227a44224cc388220f5a660c9e9113226c43eb4cbf93a2265c37d48eb87ce20a2449c89311d532f64018cbb920a27ac4dd4cb98d4632de2a68656996b272c4eec9df13b932a61cd8ca89967306c4824cb188aa304a657c88f132532b6341860099570e3c1ac4ca988b60d62653c6a70c0d329618384ae994722644f488429943153c32b490d912e243264fc41b00e132764e589df120e0ce24b4c39106b5225644a896892cb277c4b24c9b8dc232664c5890a992f210c4e48c9593d627a2649cc75139132464e689cf1369323e3528606991b19744144c8b8d8e1b82471c9c711c532261e1891f9132247a643c027004a0ce2642c9cf13dd320e458894b938e252a640c6cf100531fe27586f8989f313c4834c7d918e23d64d688f498f70c541f6833498f30c4c1b2821106721bfc63bc90518eb27ac4c84c7389a61b82638c6c70dbd31be2e7880298db0acc1334c5f8b5a317a635c27d0e8931a636487490e61319e364874f0e5d3196364874f181a1cbc631c9db18c327ac4ce4c5f85b2025262ec86510a5316e364873298b315dc32a4c5784da0f6262ac7b918a721844294c51930e313e4ef89ca989b039c0728c0498972b8c0648b1c989324544cbc9b9132d311e23486af10b931160a086529887114c1eb498b9126262a620c1e3160130fe070834a987b08441a44c3b8bfe2f9261cc8810015308600581e5184130de33b8070986b105460c4c338e7e1d14156857700e130c616a81d4985f22bc616c05d1147220c4514c2b8f262eb2614c7930df5309e43e800a984b153c3a14c238016308602e887d13ae228260fc349183b272460dc9eb121d30663be877b00e1305e2a68c158d52193a609c40507ad30462208842981f1d64606c3f7104d302e40a8bb29813134c5bc4c0789f615242634c05842a085c601c00b010222044ec88ae980322bc0404bff904a2ff644889e097f7200c40a89bb13d627225fcc4c30e792fde07b860297eb0dec5974bf3965e2fc61c28af497df2fbc5c5862716e92fbe309861716f12fb65f58b2f06f62c425f5c36906de2c525f2cbe517d318745f3c60d17152f965ca860917652f8e0a1800d00e1) (q (ReplayFast.packedGroup 6 0x234a45ac9cf116925664ef8e62839b277c0e6493d93be25ca490c9df124124964f58970916724f445940b9927a02e2481c93d124922ae4c188aa9203260c4bb48d7930625ba2b7c9b90add200e4e2880291ab270c40148d3937e200a465c9c1100515be4ad856e919325642b7432592060c9245cc9010649073646981cc916b23540e648b391ae07320afc8c902bd22ae465815e817322e405c4081916a0202453c8b301010176455805c914b229402e488b914e0172005c88b00152226444800a910f221c0054885910a002a497c797125d34b63638d2c980b00dc6024d5f8082357a43ec02710f9324e3638c929a4f1e4c6934cdb8d9e336a775c3b31d093ba61d98e9a9dcf0e64738485b90d2216a075c03501d50bc604e82f085df027417742f3813a0bca0d6c09b035906be04d81ae85db027417641e7804e079a0f4c02703d103a601a80e8843300dc10c421b806e086a27cc03909f1135e01484d68b7b027c2de4045804601122dfc09f0b7d033601280cc9d430a747504ee3814a3b8a736c0a71cd9346e0208d1a9abb00c46ae4d5b8062356a2e5c0a70b95141602085048a07010428144e580621392026c03b0099171e05385c68b93029c2e440d7805a035a185c0a506150c260528308861f02941874311814a0c420dcc0a30371012601d8048809700ec0254c6d850e31b20dac0a30369317e0208c5e81ff00f407f4101807a0402114c03f0451040e01e810289c300c427040d9805a0362186c0a5061908160178204836f028c0db4227807e089a115c03f0455089601f822489cf00c427344e38062138a274c03109d1080e017820283ff00bc0ff4201805e08020fec02f03f93a260518e889d4700b47514e558ae63952211c031084521f636386d10da6002c0f4887d13ae2362772c7ff063a079c36f4ee385360c32770c1ab06f2121276fc1730d023b7603784269db715343274dfb8b82148a640cdfb108526f64ef89bd19013b660d984ae9daf16bc2d087f89dab1fcc2d187fa9da70b743eb4ed18a121f52767c54d0b613b361b38c3e934726e44d14ecb808e046a764c7390ca93b1e19a8909939e24224cfc9df133d3b160b084a89d8706641eb4ec18ee21dcc0384ebf84ea0f52456c8ad01013af616282c306913aee2248eb98d22211275bc15b066d22a602e897911513ad63a588269d671fcc2be87f89d63064c2564e7d9cfa1f52757cdb11a723862440c8810015228e176805d114623ea4a1c9c712853ab615b82b506913aae13d83d49d531e443eb4ea787be0f52752c7971b3d25064ec89409d4702f40b180d69d4307441014e9f808e044274ec1d307a93a6e02381189d3319744124e97869a075c10382509d2b34e44134e93842a1b4c37d492f8f321e6c040892f08993a463d088409d1f09f41ea4e8d89fa180a745c6a510b93a1e2758e869d1306340b081b49d0f16cc2914df98eb239fa4c8cdf913213a1638b881e9d0714042ff4e818a96131a73fc7d71cfb209c68bc9dd13651e2e1ee83d502ca30ca3c1c7831a2d1e263c4806f0f15251e4eb8946932b273c4ca86fa9cf70c6c22083c49cf33044421847388622cba238c473011e11c26fecdfd1821337e66f8994989f2c045d88bb7169e0bac21884828937313c19a4249849609242954491893612441ab4e7780da01bc20f4e75833e11d2739c5bb0f261d2c3ea4c93902a324c37f4e7188b203cc1ac4e6f96aa0f9c5b54e6d8afa171a735c36b1cd30c6c733c42b069139964ef85cf1cc726f44014cef807e33ba730c7bb08ce215265dc2fd0f761fe2637cc6f19760cda72fc31506262cb272ec46d0d5e215a72bc1e31cae378272dca850129396636386c9178933ce6798238915b275c4564e5799320cd272ac4c30aa534b637c8d2d0db9394e42e885308aa21ea728c42910b9393e18a83349c9b11941af4e4b83ae31c2724c7471049391e17587de9133226437c4e45900a1a024b3c9cf12cd26264e789889c830c4c6b883631c81390e3ac88991a05334636787a11ba5243e668890e9c832784489834a922f24f448b4e3f93de210a71ec01b017e24ea613c6c70eb2309a71dc759104938e63c8873e9c6f0eb42524e358852210a719c6f91c6313ac2ff4e2f814e02943c887a10fee1dbc5604dbd8e2636f2716c6c70f2e32164018841190a26fa715cd031b962112714cccf11d5389e3c8873c9c4b10a41ab49e993d627a421b8dc11085388e4f887dd136f26e44db4dbd9b7a1bea710c4311085387e2788d009c3b1d246d44c4d869631341a448b19162020270dc8631aa526064c189809c331d2c4124e178036050449d4e1598c61cc2709c3ed105138461bd88149b7736ec1eb4899932222644ed88249c1f2b043d987f69c1b074c14049cd902a1d644e64e0b999e20a2704c6c71b15381e1fb8df69c0b31d44ed4e039052078c700c9e7121a0cd26ffc797108237f63ea8dfb93d237e64f589b09bef34e44144df5904a37ce69c88409be3273440a4ccf999e27826f7c9dd12fd37b605180a11bd703dc1d081189bd31e4c36786f89bcf0c4c19a4de581b6180a6f1c79110a937860f18c709bbf1874564406380c636d66da8ab49bbb1e444204891932a22446edc9ef108137663e4873c9baf1d1c36e4c8389f2320c0404db58c3a36d26eac0c90671374e10886fa995f) (ReplayFast.packedGroup 6 0x1e5c5e548af857e22ba7f2c5a71ca93d3e7a78fe3963a2ca44028fbd8c3a2c9a7a7cfbd176a3d3c5d98b9b16023f7e7ef8fe190162eaa7efc37f0b9e0c547a4cf4910293d3e7de8f4e9fbb240c4fa4fdb975a1e5c5d84fbd9f7a2f847ecc8051f8f18745ef4fbd9eca3ef430e8fc68cd319b43348c2c9faf0dfc7ccc3151f313f5619c8fd38ffa179c3704fc79f8e2e9c5ee86891fa6211477984290862187c5a18b7115de0e6c7cd4fd38d12196c2e78a3d150e0c544f789ed13e6234c49e89810c3e18f43208127025604a47e28fcb900e2f027e3cfc71f961a247e64fd18f2e304225cc4b909ad3f3e6598a5c9f9b20145d24fcb908a10c421483b9100a3c645b78fc98c3e3e745764fc7862a27bc4f689f3127a26044058805177e28e45418ba50b9e196c34488d30c3e190431e8127025604a47e2c4bf198a1b2436688810016233c4ab81ad0d8a156c2c4853c9f8717442e9887e9f831b842f383389f7f1b1c5b44fbd961a20147ddc61d16153ee607b81149f6f17744424cdd88620e1466e4fb584222c827d9cd9716413ec63708c010ad630b27d7c76900ba26aa7d6cf3f10293eae55d8a77185d3ea62d58ee70d653e9e07b86009f4b1b547d1c5db12b13e86107820b18053e7e3d08ce29f3b0e647cdc0f706b13e661f48f9783be0cd27cac5dd0bb604a46014f9385d61f724a7c94f11413e465da8f8f8c122e5a7c6c92312ea359c1e14f8b8c12182c5bc4f899de611041b282111b9a3cd27c3c2df185d3e16220834a990b1b3c3d08c849f0727b44204f779eee2eca7c0cbbb0d9e2ee27bfc2e10fb93df65dd87a117713dee2228443185d3de63d08bc89eef0dfc40a4f7586363d427b9c6c717993dc642087a117593dbe3638bca9edb221447982689ed71e845904f698256308a7b3cbab171a1a145ce4ab19562005c009801512b53d967aa8be4947f0bac51f4f638d8e2c827b0c80516193d7e18a89589ebb24946308d670e613d6e0a5812c9eb322fc4584f559eaa3d5e4028b969eab18247a74f539de63d464ac89ec9e9f20145da4f4d835a222c4684f4b900a2e9a7a4c9cb175a1b1c4ac4f4796361a1458c4f438d963d0a662c431198a29727a2c8c318013d0e3668c029e83254429e4f3f9e7e0e141bd8af29e7f2be41bf8b149e7b27bc66b8f3b902a3ce679c837306fe2c4279ccaf306d22bd252ec3e114b93cde79b8f3917361a545c54f398d121a345c44f37976e2e643428ba89e6b0c6c1a44f33976619745d24f318b4216ac2944f2f88560f9c2414f2d84fa1e2a795c5b90b6e30ba794c7930e613c9e7938af507122b5a793c37506e62b4a792c4c30ca93c8e59e874f16713c860cc81449e3f2edc32e8ba89e3b064c0da4f1b85a60b5c0ea4f1996822d647798bde9e2f09f4760873e9e2b3b0439e4f138126169c3a28a5104fd3c46020803d0c053c3e2d585049b2f1b3c6cb4f0d975e19745d04f0b81fe180a77cc4731df13c262188441165d11ce4228ef308e53bf677e8f0797aa1d3c5e14f059de62cfc6d88b3c9e072f545ed8bcd1e031e4c3974eff8332050a77ecbd51dea2f0a77dce590e9e1b7277ccb471a5e2cb277bc9b912e63bd636486dc9dcb3b945e7874f17793bce22088449c132f0c5878bcd1c122d12778c08f0f913bbe04786b49ddb023404486b48c5b3bb477786270c5a2b8a777cb790c562b72776cbb315da18a45c14a7d8c3229f2615cc2b175d0136050804c9dcb1d2c3ac8bba9dc72eac3158ae49cc72a14731875919b32eac32e8b9c998f2ce45308b108c33331c5c5861915c528de51b8cd910493a8607d83589cc72a1466cc82707da2c7432e8b1a998f184c3158ade951b270c30989d69513256c32e89c2950b384c4128a818eb22c7a53ecbb3172a18545764a7987da1d645308a759a0a209a538c06d028529b639e8a510f1d29a65a089c103a60d5a524c1d11491299656a83a1162129860f18c7a946f28dc4124a5d862a0ddc52cc1e3066929562a784c694a31cf41508744949b06ac1c1848a94930a740fe4a3f863610ac1b58211069233642414a37969e19745a64a2383c231c24fcc3131dc9007e51b801e93af287c4eb49cf942e273a4e3ca0f138d271651f89c49387289c4e149c1947627024dfca43137d26e651989b8935b286c4d649839416260a4bcca0312f125de517897692e728ac4b94971940e25c24b7ca1312dd256e511895a93d7113c663409593fe0252499c9ff126500ee015803a93bf00bc75049d9858e3b8a026c02b009901260158048809700ac0254045813200cc022409593f2025200bc0170129005600a80948027004c04a401f9502007a4ebca69003d273e530801e938f296400f49c59512007a4e1ca71003d2706542801e937f2a3400f49b994fa007a4d6ca65003d260e52a801e92f3293400f497794f2007a4b9ca75003d25c6528801e92df297400f495b94da007a499ca49003d022e045801e8113022400f40418082007a01fc03f003d00ee01d801e811b023400f403d807a007a02ec93300b9002e499800a91c324cc470408192f20202444c979111125564bc8954914f26b4453488b935a222a443c9ad110d22164e3888491bb271c46e48bf938e22fa44fc9c7113d22e64ec88b892a327644a848f193b223c246dc9d911b524b64eb892c91df275c47748d3939e))) (q (ReplayFast.packedGroup 6 0xf0c421884519ea0afc34186910d1e40dc30d861f00f62a4c5278afb114e231c6e38361160a207c3cb8711161101ee15f89e1121226244ed862f062a0fb481e836106ca0ddc03d8a8f149628048138c0103c60cec063888280f701ec5978fa716c140f615f8909062a393c7cc83371b8e07642f088c711a623d481dc72d04d140e6065833aa06f1a3c34886831f763f263358e1313c2242431783ed17ca187430f8a83158e2bb460088c31b8e0d9480a4dc7862a3ff419b80c7025d33f618a8209085211042188fc919fa2ad45808b3716ca0e6c6e3837d15c640a45c585cd1f16207c403871106ae2eac5d88bad040e1b1c67d9009932e232a6e3cb6507362c0418a83ed103e201c5d58a7917621c445bc8bad0d8e371a7e9c80717553efe388881e99fb10c42208cfd152a2bd457c86090c3e2bf48148ad299fb19ac70989db13c22424218831507da33f481b81e3067617847df89ba99fb40e41be83610cd6384c4f089091312110c2208445062a0fb4304861b00f6409c56e81e3103e0cec38885ed19fa2baa03dcded13c224244c489db062a0fb480481e3103e0cec69580cb018e17842f68fd313761b9403b807b0d9a1b2c3b2876318453f4e4f089892076299c5558c011e9e3f4c469503b93c226244ed902914ae2a6c4418c00a07319ac70989e1121210c4220831507da298419b80c90c12409c8049037900e2d9a813c80715c940268048ded100e2e348138b389f933f247dd8b009f93110c222862f1f9229bc5128ab317660dfc40a903586fe0c541f689cb1392277467389211c26209c7eb8e4f1ffa0cdc2b681d9018e179445088a5110a26ec46088ef0daa04bc13483c89f931104214903306c20dfc1be8b411f922bb2819c66b1c2627844848431088210a418a83ed066e032430e8b411fc72bb45b783991f9108261048fe2a0632c94808c79716413f8630e8b1c91073f4c4414fb18f5a2c82441cf4f13761b8419088829e9f1b34365888084133d3c1048bb5100a3ec24bdc7a1175d052e1bb83e108620c544828ce7123e325449b83c50786210c4228485030a0afc2cd814b115a2234466897b035e183c3504fb1976e2c047d88b6507c20ddc5d98feb1fc13ec6402880b1756078c5598a2514de0c543178bb306fe3fac1ef83eb102a272c4e889c919ce24844498c1b192a0ce406380c915c63ec442288430d06166c8088b8b20622cdc7ac8189069540462cd85cd0d3e26ec36686cb202140c61cc80f70c0e0d6c275820719262eb2817cbb10f2a2eba7d8c42908822cdc1cc84a705ba08d4103835d01ee2f92104cf4f1f622f84104902d8c3e2bba815c5d10ba622027ecc1d304fd0826586820906fe2f741b28b4306ee2dc456690291f1d082658683150c3a2f741048b7108623f0452e8fca9f8324146738c9519ea21145cb86830c0232b407b8b4284132c3430e8bdd04123dbe0f18fca84133dbc1048e4e9edf18745ee83b1062a24146738c951ede2e5c7e08cf49edf0ec45668fd9205232b45a142098c3a2f741d88acd062a201c5e082091f8218245cb9029168632b47b78958995b24444f6834b108a036c65650298762409a7e0cfd91f1d08263178b0d0c3a2f744038bc107d60ec45668a3d15962a1c18a87fd0b9a17442e98b971fb2409c5a18209130a24147e042099836247c64a8349108a210c75d82090d1e4042813cee701ee18041ac835b0d46115c00a82249fb310a42208f9b16853ec67a78fb11fb140961f08ceca02f17345cc500f96e610ac5a24da79376369a7d8c8051f763ec41b0880506ca0dfc1bb837d16822b245b78aed17ca186c7e480f71706115c22c86010c061a8c27e8015002627027e4cf9b17c93ec6402900f1f7618747d840998132027411e4fb19f6210a42208b411f922f927d8d01d202e0c543178be50c12187c5769025108a210c34186910d1e18042ff80f709d62d045e490130d8e0fac1f48fb118f140865e4879717ad3ec65638a83147240844888bc9130e3ec2812c9ef13da242419c85e11aca2562811c11d0ca540865ca8ac71506031c0648aed1eb2405280fc2b9058608d2808c887110a231c458812f202140764058bbea0230afc1e5500f900a4044807501999ae248a808c43107c220147dd90112032393c673893720371afc2425019900a3eec80bc1e3101618745df5013862a2a0c5639013120a306c48f834b1eb202c41e25013862a3ff419b80c7202536564e489d51836225c6ca501395062b1c7ac901312213d661a58ebd1eb203aa80acfa71681404e49083c5115e0f0a808c62f05be2114218900e85bf0b7c807c61d16dd0b7e4f789091f323ff418a8c8713ea225c4f6892108620f848008483078a0f0c727833705be06fc063861d025e2a0c46288c7110a23d480282689bdb2a745488ded155940365b6879716d1402e0978c7d04d140261d8839b15ad401e2dc86c4a00b174436a88d299db03247708ced066d400e139873ea0030f840d284849fff17344694ffd862a0fac7fdc0cb066d3d164fa889713da24844f78909062a10c41f083c507860cdc24180ad025e0acc7a24ff9832612aa7fbc017002600fa7fac7310ac21cca7f9c8c311e209a41e480ad025d3fc63d08bca9fdf1d6c2dc87d49f63078c3638de10f5a3ec27f6c1ad0d893fae0f1888f1c9d3fa60f186e49fcf) (q (ReplayFast.packedGroup 6 0x294c5048ef3108a21045888429088a110c2188b15100e2c7c1e08a0120c10f064f089db124a190431e812b078216547a188d294030e6c54b8a5314120ee451b88291cc60a6478f83df07e22c9425484a7185a0bfc0d88c010b0e415a1c5cb1d0c3e3f84593905506c22c741c589ed13ba19ac813438ba0aa2bcc58e8fe107162c44220831b164e19ac67a8843108a2c64341860101b628044f089131f6a0d42500c829104a0fbc1f88fb087172b54593866b152e28241a18a0120ca27b44ee8829104a23ac1f783f107163c7c616891aa0cb33d44228b1920c71a0c7d35055963a3f845938a0120aa276c4ee8c9519ea211458c868320ba418630f8ad4a0bf0f9c0d58484a0bb3e9c588831b1959415658e8fe1164e187c82a50579532004c00b801513053ec658e868f0d222a5c5298a091f62300478f8c2ca0ab19ac4758b1515aa0ec4813c61b162e201c40f8a850e222c92500c61f14013c7e3b18ccf900e2c7a500c431162a11045888a9915aa40a4447c609163101ee10483ed062a01ec4478b0f1e3e384c4ed891f204e0f0c12d8f1f1c26276c4928ba9159e2a2c5208bb704ba173c667836106ca0dfc1bb837d168a2f7c5b98af108ae280431e8d670a5a2f54304861b103e2e645c380f70e221d1430185ad0f91409e5878429199d34ae3098b98999f2edc12e836106ca0df45a28af10c123e6c5cc488f80f608244478ccf16022a4c5278aff0cba416470984450882110c21889db124a325434488410b9e187c31e85950c3a22b448c838c999f223c03d820906ca0df4667902717362cdc5718a01108a198c6955027a0b22cd45708a011f4b19ac82b4d2b9a72384a667c88f06fa0dfc1b2807b062a08242228443199e29bc5128ab317362cdc5d98ae31402198c2e78e1313c2276c4698925192a18f432088410b2a04ac6008f4f1fa5333e447837d06ee0dfc1b2836100f6082421488cd0cd6384c4f089db13ca24944c08ccf0d1226242228429062a173c469863d0c82049c0958609100e207c69590271f4a2e32813c6c714ee3f127d2d0271f362ce2667cb3515c218247cd8b8894031a0c7d38f36919b110c2228315174a3ccc5418ac70b9e1a2470989e113b627944698925192a260431e86411082165439584bf024e2234453895711a214f40d6855b0d89223e03d831504120fb44478b01152628145278aff0cba1a2482c8e13088a110c4f089db1212249464a8e4f066e21042e780c711a618f40e19054911f01ec10488cd140218cc4478b9a8c672e6c5d98ccf07da0c547098815139627244908c95078a18cc4224a01973602bc447c6631c2628044f040af9766223c5d98ccf07da393c0ec8315066e3e645d98feb1736110c2228ab3144a29bc1dc8a371c2615b43338c2d1152300447b89a90d32350405790451f4a1d9c3ce8ce2815f248405748cd80f6082418a83ed119a41645108a6b155e19ac70989db123e32541e18843108a332c15f86911105416632e868920af384c6accd391089321e3358e1313b6325430e8d591089233682b84310886111418a83ed0cd6384c4f089db13ca24244928c951302321c7278ffd1f320cdc53081d9018e032482c86890b9e210431e88d30b2a1cac25f88cd148b14f44ab805d148a002a466c0530ab61b140d688cd115a416e4038a72a0b3201c5ce50578886111418a83ed0cd6384c30e89e113b62e9451c8a83158e24244928c950d12173c7278337108218f446981d9018e41562ca84bf1805414e15b823a815f02b405783c912b20af4824505182b6413e4478336a09b00544b8504b802a270277dc7231df53fce5fe88269ef33de45e846d583be0cea298c443088a0c541f6868f107e22c46008885185a3fcc29887550daa1cba824c72904d1411e07b8116a08b393c7cc8cfd83b2308a644c3151f320cdc44580ad118e04ba03dc20900f62edc5688b0f04ba0d941bf837706fa2d145ef8b7315e240a43048b9884bb19ac70989e1121218745308bdf100e2f0a03dc31504120fb467e807b144a2acc55a8b010e4a097403e8c8906ca0ddc1be8b3716ca2b8c8148b8b0b9a1a7c8228844991332244228a0113dd322618a83ed030a0f144918a01921229847e9425d8e4a2c0455a8ab3144a18bc18a83ed19120ac4500836506ee0df459b8b6515c640a45c585cd2086210c4f789ed11a627744908e13104e0f141e186730cea1d1c394825b04ba222c5d78c25118e1cfc0978743015216a44e18ee7002928065598a25062a0fb48218a011085410e3d68bac99131c945808ab515662894537862f062a0fb4644836506ee0df459b8b6515c640a45c585cd208641164f789ed11a627744908e13104e0f0c33986750e52072c14688a911ee09a2821ca6f144a2acc1f688431996229c04088ad118e23dc8208e13104e19cc33a88a10eca3f4a820c31513c2276c48488d3123e0f141e181cb0e5a09a402b81df207f04bc81ec0c70675322618a83ed1106332c500c9ef13da24244ee89211ffa3e6470983c50ce6371c46088a091070c541f688a7115a231c4418e13104e19cc33a88a11f320a34644890491070c544f089db1212247c6e383c48e4b2c0418a83ed17660dfc60589cb139227744908c95104e0f0c42187470e4a096c3c8873f175d01ee317831507da19ac70989e113b6242448f8c95078a) (ReplayFast.packedGroup 6 0x211467a8ccb1086061415f868315fa30044618dc71f622c244388af90daa0d8c5698fa715e90b9e220843115ea2be44388b09204a1a0c3468afd1f4e187c569423393ba244202cc38b015e01ec02c905907da0c547e48fa50d061a44347868d0cd6384c4f089db13ba244c64a884307820b9c555823306ca32b21e0c035006e292c53383511f4e295a173c31513b6247c1e182bf078a27844848f890102229c60088f7118e41042e9902b025e076481c425f93ba3eaa11bcd051c2501661f68315085210c402c8f090cd6384c4f0890904362b6c1d086091f362d8210dc37d1add0166220887100b21a0c3468fc90cd608cc10d8a4b14ae3e9c5334233951e2a6c7d38aaa84371104341868d046e0c541f68e1313c224244ed891f13c6268c4db883f043608cc12f876105ce1af43ed425f862a384c4ed891f07da1114065868f183e230c34480c7025e0f244f089091f12278c4d18531039617844694237967e2bac7d38b9284670cec11981e30d7a1f747e5421b862a0fb47c4868918f60cdc7cc8ffd03b2031c29841ad9a0a0cda02cc3ed1f923eac4ed89e5192a26044208f4500b2197480989db192a210418a89e112123e244f28981124a10c422184450b9e197c1e088d30c7a23447ef84bf0e56016c7a08c1e80b33eac4ed8c951082404c7d589e513023d144ed8c951082247c4f0890911d210c42218441088a0fb418a805900ae016c0ef83e90cd6031c30d81ad183e2234458906b1186258c44f88e30d8a04bc02285bf07921e5c173825f043608da0d6c79d0f562f1a02ccfab13ca26047a289db192a210418a83ed13c224247c4866b035a0164065833b03b2078c30d84b91fbe307a25cc967128240ac46984b90bdd06b6420831507da24247c484310886111446881e30676031c2f088d31e9e233c60f81ad0b1e1b12468cfdf11a23f2a7a2c66b1e893f7e3ce8fcb900e2ef27e4c3ed062a0df47d58fc593c23f064848d6e9f5719ac7094f89804a009c19d4f778ebe1f527b0c09d0fb93d1604f809b0d8934f604f8f2a990f28b47d546d586f23f8a1c5c0af1ec202bc18a807b100a2a1c56586d516e210c41f083771fc62bbc64386890d221a3c3468b971f820e2c7fe8b431e8a30446568921115d321e6628fca8dab21c45ec86d513de372464386830d1a2e5c4388bd90bfe13ac5e58d031f95321e4f689ef190e34f45774f6f8c362e1269ec3b1062a34f45e58f891686201c5e08e2b0d8e13ac4ac85cd17ee2e5a69ecdc9085211045a18bcb1f1e201c07b8bc106ba081c67d4c8793de242418a837d01923dbc19c46d590e22f6436a861f15de0e2c5a18fe71821302e48589971a051b5643886d517b12ffe4a484f891a33004453866911a23fb2466c5bb0fb91c9639e88370c9d1b567f388408c6710c4422438b8d061a341c543e9862a0fa436a438b9f4e2e5a16fd06d0c9d02be03d82df104221d423d80af16162ecc319837d06ca2d041c58ba5119a41621c5cbb30cd6384c4ed8c95123e0fb418a838b108a210c1e283c319961a0c34882bf1f910e2e1c58bb28c672ecc1f683152066321c3358e1313b6247c64a83c50786210c5ff8844815f0b7c30e8a6f144a2acc580837f015e18bc6058725088a110c81a40af815e18ca5ffc2bf206d0b7e5ff89ef19ae0b7c7bb8b0085bf2ffc03d861d16162f7416f836506ee0df45a08b6f10de2bb45b7831517ae2f243cb89ef1b9227b469e8b950b9a41d44ac42df97fe18745418a3917ba2c2c4f9898113da24f44f78909062a3ff416f9027174a173c32d861f12b218f4320812b02523f1480e42df97fe27bc03d861d16162f74489831505be1a0c8378f1f168211047ef42df961618bc16f886f17ae27bc6e4831517923e243cb8b4120de2bb45f28d3d87322f2407b8d3d20eb1b1c80e4d3d9a7a1bea837c9ef1212032419c81e32039197e32f906ea0e72f443648bbe9dc30f84770507184222eb2837c1270c8103a607485faa0db066432a4fed9e563fb2835c1ad20d3229c46850678a5a1cf2832c22306ad3f7e1a4821117913e163ea87dd05260bb278cc211102a307479a4eb7862a3ada5ffc07b1e322ed45d98bff108a21042188f8497ff1894580807b17fe3f7c5cd505588823e9c59b4bff95c61a0c5ff48af862a0cdc1e283c3018e06144574bff8c5e2fa47d38b3718222ffc7c2cb6510de3f6a6cac79717592ffe2208b0106fe2acc537831507c2052c5ff8d9510293c6603d8f191f0a409e344861d174940967d888409d6f0fac75b4f8590822114218861d1f09404e53f879714ed3eee2b68c2c9eff23c41344f43898a16942814f1980f60ee47a18f7f0c3a3c627bfcfbb0c3e1a3434786910c5e18745ee8b4108820d94608901307c23dfa7a1c61f1e8540860ec83389fc70c548124fb18f2e2c127a1cf43108a10c41c5c42907153e165ee8f7f96de21bc8104f438d063c7e30e820917c90e2e30e8fe28413180407b8aec80f7082403d838b1655398e3cf8f7e983f11142218c00946f1d945114a0186363e12393c43120bd0ef61088c1f10290e2e54b8a09163a0ee4335838b16361a242e7861d164e28044f789ed13e6277449e8981146e20a447586410c7a0a642b083f102520ef402e888b11a6255c46884bf0e4e14f42c486c50c3e06b2500cb1b0b9e2c74344866b152e)))) (q (q (ReplayFast.packedGroup 6 0x209a84ac4c10a09424e4c486dca1232564488508f93261bea846c3d7053e0f72845c3130d8e378472b8211130a0fdc63a8c1b0df60d341a48187125d42261f38a3e99231f546488814a10f0aec0e28266a10b0fdc1bb81e320fd420e6d99081930e26ca7a0c6c91e82387283fc989121241f636f907b8ffe0cd283cc46507a941de7a086dca0eb2ad400a8013138541be329865702e615d4038506d8d9a0c5c4694c2183ba3082721c2071c4925063b288268d731b3418b895889a31d6436387971282210426886f91a5a390c4c98dc9005215a44c389dd136a31c44138dc70faa057414a805d19d61ae44b184d30b791346363875909a226d44d9898913ba1b742f48824a0d70e541ab4ed1807241b2268c797128221042cb84d10072210c835818b0d8e1d646e387d5115a22344ae894d1da21b744c589e3104a159435c85bc9da3165c259856309f21a342de49418f2e1b1c3ac89ef13da27c44c48dc913ba26dc63886dd1a1633ec4a08825104e371c3eb8295037a15a415a815d185a22a447d88df05da30340f344d18f2e1b1c3ac84d1108227bc4f88989136e3b4436e44d18f2e13446e389b51312309a268c7970eb2134428587d489a300e43cb86c70eb226d44d989b11312277464a8c710dba342c412882710860a54268815d20d641b6616905ca0d71e5c3ac82c1056e33ec4c887d6a0d3065407f505d8b2e41560c58c00a0930d2c160834ca0871c3c820c0470a4d30a63678c28a073005400b803ca06f1a646894feb86fe3faa81ac695171940ce18284aaa04f173c3205025860a1fda80ec1bf051209a2809c60d15f93cae79589e2a023070c0f44ca39946276a7f6c12711553f9e36888d29fc7201c55b4fdf84d20ac43e44fd393ba198c7094fcb93b6249431e4fc98c1a2a0a7e3c90313cd3ee61cc8fb89f7b0b8c2414fb186f235ba7d2c6d112b122de28984c109c51a8645b86a09c3b078c70e4f998b9e32127c4c8411b621e5c5e24f7f900a2f627b0cd831e8b34446d84f419316232a795c9b70fa9388e019803714e637be0f182389b8f027c7b04d9b8f3e210a6cac4d31b05026604c81e3156d234636489ba913b1e544214883913601121f1c31507d640e2170c4d50eb63fa20d7c37f1a81048e1bf837716dd01ee03d81af16562bcc58e812311a20b844388b1508620f8c341868d163219ac47589e713ba225c4368ad51f4e41741b58b1087c721c458a8431163a0f8c422486d87061c9a1f1c9ed13ba19ac47542e191a2048c41081af16562a5c5298a09163a2bcc03d8877164a21b434186910d1e1a3458c83e3162e16ec6cd82e1115a36544ed8c9511050b863cf82e11139366e3468b190d0611045888fa70c522b526cacc891a0a2284337875f104934163388ccf87e220a21f1c5ff0c0213ac27f84fd16421e5c1f1842908822c441cd80fd01f6415c832898290db06bc5958b1d024623444368b2499130fbc627c761104d250667d87591b3631c2436d011108227b44ee866b100e2a121f2c23b04720a3c1784123835e2cac58e807b16522344436886b162a2c9421881230d061a341f28b18913b388c42143e58bfe13ac590879707c7210c4f78dc91a06333a091caf3162a2c741f18b15163a10c4175884513ea225c4f889b713da24844f78dc913122a5c5298a09100e2c8458f87970fb638ac3638fef19f636cc3ee82310eba322c2598123034a121c1f288a11f8621fc19188d2824716dc1078f2b1f420f94091832307890f8e218884513e226dc57982eb07c616ec80887dc87c710c442289f5112e2bcc1758489034a120c1f183e5128227c44db89ef11d22a5c5298a0920221f742dc8f2b185a2274022823b041e2c824a0c38303561222468c1af119f3ef458e4883a022210a3edc6d304161bea298c4c30ae6138a12ec689163506be03d8059161e06bc1f682e717be09741bb8b7310e22f6c2988bc30eb2209c4f089891bc22f32395cdef0d890976587825d176d163e530890d13ce3eaa298c2e7100e2f7a1f4c5cf0c790e2e4c086c485cf18745db41af80b22f84402805902973f1c5db40af815603aa02cc31500f602bc02c8a6f144a2acc58082e7176a0fb41c5887116ca10c41bb83e9108a332c42190430a62052c4f089db13ce242448f88971ffa0f14242818520d206ba0a5cab314de384c331814b14ba3f4a1f4c37707da0c544f789ed13ea24244ee8921112e3ff470983c5090a198c339817919110e2e02c807b015e0b9c5da8bb107160fa46ca88428a630fb418a837d04362414486891f13ce0f1470981850cc6220a1f4c3ed13da27741f441cb8396412225cc909066d0e2e03d80af00b20b9c5d88bb51602110459b838b0d0612e4571872b13c2163c82a8909171629bc5128ab3183e0fb418a85cd11a614c47e9458f8d06163a395c68308822cdc1f68ab3144a29bc70988270ce619d43b08f7b0b1f3e9c34e8b8a89730df453c8fd287170164057807b05ce2ed425c89db192a0e2a298c1e3207a3d3a25cc3ed07d3209c1e0c7591fa50e2e6ca884085cf2c045598a6f062a0ee4436886b16ca2ec421883e106ee313c49c8937126a24244908c951f32393c1e283c3108a332c42181d9030a0afc60087951efd0166057831500f60e2c1f680591526293c3358e1313c2276c484891f192a0b9c82c83c50786) (q (ReplayFast.packedGroup 6 0x31c05c4021804201a2015c7b310f500860178a1f1406008407a8065005a00ac08990a10c01019e06d8e408043289c008800f001a00846a840318cd635c2010c02f142e283c0188a43086e01940db8a1f14060c4c1b1802d00560044007800d100a044c4e280db00420d2a018ca1f140600bc033800d0022003c352895b144e283c1898a1706c6196c0188a3b100a201c86189c514560ecc1fb8e0312e127de18983632131243e13d83dc812b17f42914067812a019a1a3c5970df102565138011001e00344028d5080cf00bc03281b7064e019c008800f001a27142138095005e285c50f8a03141e0c4c1b1802d00560044007800d2186044c06d8347121e27021a3c02f142e0fdc5138a1f1406283c008800f001a0ecc4b8866b1ae20c4c1b189e113ce24244898897066a364c1a34095805e285c50780670022003c0068429085625bc1ea809510b900861fb89fd13ee0084488891313ba339c49c89ef181a35c419a90e7090a21144218ccb052e15b40ab82b902fe30ba87ac2cf0e7d43ce13d87449c7f244c71f50f185b211da487c90f069543be13d846707b943b61fb843706260d8c4f789f521d724244898897066a0d2411790e6a1d3198c34a8d591ae1439e1fb84829ff70a041ed40e786260d8c21a80e7069533f60ef8cfc9af30fd47fd4a3386c610ac6bc409585a602543de8280943f0044007800d143e28ca872c84519961a82517c31306c625e250fca0f062600bc50b83630022003c0068a27100a27144bcc3f7019219ac19b890913c235c2017c011001e00340188a3b143e00c451d802f14860044006800f21ca26b44038a2b145e25e430f8a26a1cb186c513508f8422423a517c3b10022003c0068a2f1f7f21c47df50e38f4e22b286fc449069642f60c488449da715a44124c4f87fa313a6e2c44901be0d2a6a6c689108a1904214811d07ad24a6201888b12512a264378d4c946718944e04a1f900a2712509c673104927364048d50805f283c008800f001a00bc76990bd138a3714214845508ba117c04a86ad0d52256c5448a1f0baa00340078011138a284c18d868313fa27dc0108f131466273451d8809100e260c51583ed0d9243764698f8c9b8b00340078011005e371442a50db896a14ea868c917069942f60178ed3217a287c008800f001a201430689c0a17b218c85e4ed3805e003c006801110a637164338cbe9aa318744e04509911624a4200402f8022003c006802f0a1232fe01889c097c704fc32b873b07b92736008800f001a2a32284c45f10ce215c3578069944e182450f40318c3a289a017ca0f00ca00440078069001a00c404982d30f7e154c01785091016173c4e6895b0d02193a503c9971aa11426008800d001e25dc5198ed30d9e203c4038959130627044e58dc4805f283c01887bb05a6117416682d700221efc03480930aa628cc0178ed30f2228ac008800d001e25dc00f8a0f21ba142451d402f94560044006800f003e00bc4e6c011001e00342e785cd21a11f661088373197e2052017c02b0022003c006802f10ae218c43389c513822f8c4e6836106e6436a018c791141e019c008800f001a02543dc85af0b5a16a42d187bd12ee0a043ec8a070022003c006801f12ee28cc3c88ed3006142d622a8a1b88160f52018c011001e0034018880b138900c6367874b0062286c4698959136a264c3ea850b0df13b4e008800f001a0c6c871845512dd00c6018802b0a45281e5078a330d9e0044007800d003e019c0188069005e281c4318a27138a1e345f186f31c3227844f18dc9136e1bec73990b51359281e032800d140d27fe22a88568fb302543de8a33001e08ac008800d12ee1ee400f85a90b5e1e445078065145627fc51d88670fb2281e42b90df08aa050a3ecc86710ae1154509831b0a131d24367802b005e4364469895920ee281c4da8993075e1be412a8717049e286c16e85090fb127fe04a87bd14660044007800d0f72007c5158749141e08ac2d485af0f2227fc76950e38022003c006831b062625bc50590e1880a0f52769c02b0022003c006802f10ae218c4e28be3139a20941b0837313c6281c4db8ed3049d2f8e008800f001a19643278a8893ff02543de87b900d2019c008800f145628cc115800d12ee007c2d485af0f22283c4ff806508aa284c5f1831b21ba437e008800f001a195c2e7895aa1bb1d24367802b005e234c4dd90d9136a272450387d7102a0b741b0824ea1b7093c50350d98f261b3c65750d7859a0c2a800c42f20013ae62228eb89abf218c6af50d58f3a1a3c42050d39392325469750d193ae1a944ad50cf85f60b6a866c2dd0b661f7a865c22108ae0d7285ac011001e003438790b512ed3af62238ebd1085432613d873ea18f10dc1a44dad83c636b440a50c59f8623640f350c380ca00b4015811b022e03d40db50c1936e1f5a85fc7971cfd42f642a86af0d5a117404a5047805a00ac82350bba176007a53aca75066d42ee2688976a1732484329811d1cf542de08d8117031e06da85ac21112e142ce43389cea16311544338856945f007c2688a2ea15f26cc4ee882ea15b032c855c4d5099e308a854c66b1051429e4dd89daa14b065c23750a38a06181a850c193036d427e0f28da88ef31de43bb8070a13b1c44295509b89ea13dc6015099885642441a5509793c2) (ReplayFast.packedGroup 6 0x2b144358e2e80bf2af40418085010e2ad454e91a51562018c3c88061152a0dac21b883d08f611dc3cb87a104222b145608e2f0ede21ac39e873f1592153c40a805f1392306c8988f3515422a62031ca9d00c22a541b58437156a11ec41e80a7014a02140418087159a1aec4998759158a094c3fa87f710ea018c40e8711157a2aa43638211132a1eac3d6809713de46946998d2f15622ab4341864f234617fa04bc437148e028c050809713f6244c6e490c7069e1bfc18e831f01b613b408c88851522037c45849959b7a2af2499ca9d00c22a5421b8933158a37046408db292672a745668061152a24cc54c86bb086e11ec41e80a7014a094c3fb880910e91aee5668a9d00c22a541b58437156a291c04b89fb0e8e26545648815139627244ea89dd192a225c41288271d7634bc665815d0cde1aec1fc8f870911265654e8061152a1d1c6db893386d6078c18983f71c023032129c79110862af44f786c704222652030ca9d014e0294050808513d22b146a1879100c22b2438987f90fea21ac3a38acd233e10dc12989e118191ade12c8257039e080a030cab5153a27a45628d430f220dbc40a89c9192a272c4c38813086e11ec41e8a47012e27ec0318abd0d8e1eac3d687a11582468438a8aa900c22b346c88ebb1a5e22b435b83f907f62282030c083010a021c55a8a9d234a2ac43b7873d0e7e153c02f8d4f0ca5017e041805f00c2006413e814280c302140308933028209fa8d2c6891a5d468e2628502a343029c05287f90fea1dbc43a4d43953a4684564836f19a6350a8d0ca9d086e210c4f48ac50e262a7421b80a5014202144f78253233f2a641d4825904ae07b411542539226242405280a106c60c4c898820704a6095c0eb83b31baa2a424f4ca9d233e27a26a1cd43153927a64f48ac8a33f467454883b31012463a8cec61f1569466e3cf87dca333055c242519786260cda8cac0190285464e1fd91918cea20a2876d0ed1a5d463e05180a100be046c08c80bb01ad46361b7834ea0df0b8c837518b8ec20ba43eb51818c7a20942969180a3131e7c2238842a30f203c38d51858872460e3d68842a3031d1c39e517f87ce209a8bec3f9090545ee2c6859b0fa930fe21b8c3ea2f3153c32751778f921cfa66ac36f19a927a61b7881513d227228bac293090545ce1af824506b145c60a083daa2df1d3c36f516d8ec620928b5c759158935ae3ac8d6aa2d3198c41251679316278c60751658cd638628b1c1410ca94586739866b1366277470c515f8b76134c3ea90810db936f666f8dbca2bb19ac6b64e0f814e02943a3874f1c1d456e1b28e56a0430294050820704222a541d7871304ad221e18b9020864b221c19251598236046405d8102a12b14a484a852aa2af1cf42d684c6a2ab0c1c3f95153883a30628a8c7490e5d453e5968b5d19a22d52008c01106b5453613e8742881f1034207807098631cd41558c310f15452e23391498f7e21726cdc2b71b35451e41288290ebe0fc44504dab8d92234c4ba89a11b55451648089f29e43059479051438b0605cc0384fb78bb63eda83dc989121241ec3704d918ec63642496c3ed07fa112c49688a0a2831abc89fc45f10ad44f622e8854a2772a7400a8013002e271a80dc86f060e1fea35bd01b0d6e20a280dc9e7112e406a89cc8431996430c15c8c009ccf2dc45ad8e6716851b9601480270dc944de02e89ab0ecd44d636c907aa26720546288d82a2630c4c1b18348a25f1e4c591512d95e62c845888b25162a28fc589506f85d230ba006c00d20dd40e600690388ef300343bc4ff7801a3fda78bc00d1e2d3cb60068f2c811700340454eed801a3bb278ac00d1e2902260068088807b003401e408d801a023201fc00d007d3c460068f10808300340204783801a1e0a3c5c00d0f153b060068ec099c300346704c9f801a327a61bc00d186d01c60068070986700346194c19801a306261ac00d186944ae0b9816707b1422e1b2908aa25315cc2a8512782ca050a892c6cf11a5448e14e827ea0ab05b40da449b86d20c4c24d8814a08f163482a4cd5886e335265fc3f7105d308626a84cf1841308e3638cbf1446407c8234a2398e2288c61150479f42300411a82931859407e107901f0df532fe0f08c2383b6308a513c00d007e00f41898315138e39344b74a0383ba0c5c19c4021872e0d72008cd5106b1003e389881e801b0044007800d197e289c0108011001e003430f86091406275c1d09046846f08dc63d512190c2215288fc195020144761f981e50679446e1f083151cad446634d8844a22f03f41af51158f662152889c0c90679444634e8d12a21f134400f50f5844a0b5c87a510d895212943f68872a2171e84421510989fe1492883c22506ad44166bc88a0a20710ec617510190c2215a823d047004143fe2a687b50e7943f636886d3110943ee32790f98b5e1cf287bc7bd0d522172861c17d02fe211284cc2cb06193e5e3cb89769c0721743f088569b270e6407b8cf89aa30b541124a4385d60fdc73f4a3b93ba24da515c31912b1287e4348a0e942f062c6944a0f88b621524fec2c113f9282e0e381bd066927f615a8482939b0c7c2e98958815702ac6114021944e0034008800f00422734505495b8cc620a205ccc951a6501a61f98f9680cb119c1ea402f87e60cd41478482805b))) (q (q (ReplayFast.packedGroup 6 0x40246f44f2181b617f481685cf0d8e3e6c717831313ee2d6c3c58bd30f261d248af90d920ee2e1458684c9208136ae1108356997706dc0dc8169008e045a3c5c05f04f61e2a637c5ab0b42169c2908a6d0b021cf2052c805176a2f2c0528c6f10aa1eec8e18f8e98df20145da8809165231bc8e38dab16e2117465d4daba38e0f845ad8467197746d43dc8f2110a531be40488051652204c4038bc10d8e2ed46d58e2f18de2f4c65d885305b21ee48da91af833643763048601172d32ee363819f197646d4790c6ad1f1d32ee341831308522b2c5438a3d1cc22d6c3048b970d4a2e9c32d85cf21b931be4098807100a2f043638bb51b5638bc4048b291a6e1ecc0cf8cbb236a398422e8c6f16e132ee40488051652201c5e091c50b4e2e5c39e87470c1646e2637cd37033e1ecc18986c708f60d8c237809305a21cfc3a38e57161a1c4c65d8e6d1e423bac5cb8aef0d4a03246378ba69b5710a44028acb150e28f44048b2908da116c2358465236a2dc45ad87b907c246bc18a8853172e1a0c35485a70b9a2e9c32d880311a6240c7c683c317a61f3e12d8744814b20145e58bb517b202943e78dab168547260ce916a9b5720146d58f8ea38311ac8dd4daba38a468c42a87bf23851f3e403880517821b1c4048b29062618245cb91c11b562c34108836503c6395c19a890b1126265c11a87cf0df547068e28809100a2ca48e091c3236a471e22f846916e20f845ad51c18f7e470442a8b5b08ba0f845b84dab900a20245948609172e47148e387bf238221545ad845d1b562dc28e3c809100a2ca48e191b508be11a45b88dab16b5471635687bd10a5470e402885723421abc8da51c188ce46ee3df88549b5710ac36a8aef1dd63dba052c807100a2f045e58bd9176a1b1c4048b2917a6029442a88570b5e1f1416982d71b563e3a8dccb851e430c4c3078aef1dd6456c5864dab90ae1a945d38dab06260c545a18b5b06be41e41ee80fb1e4136ae2e788cb131646e481640a5900e20145e08bd917a61d245e58793176a1b1c5658a87147a20245948813237638bc18980a5172e457c5c291bf2382214c34186a5033e2e9c8da865b0b9e119c6d58b5aa3830b643e251bf8d5a46f627f85fe814b0c4c21486c70b9a200c4658917131602948dc8aeea37710a43a487930d8e116c2328b7116b6432c8af86d5161a2e147758aeea37338746ca8b0d1dd62e128dbccbd14b946d602f8015002e004c4e251b38a0a46c629385290af2139a8d7c6ad101220145948fa7235b1b5457751aba2c22eea8d4c7470e7a3b928d3c19b18bd468e02f846d08d6005400b80131e214686356885d233f16b42ff519d971a2d845c98afd07ee1d641bb8e56a337011c12c518f808e095a8b5c2d71c1d45768ae860101fa03d45888b37165e25e456b515d96662c645c58b6106b203cc8a8c97915bd383e02f8e0ea247378457f492d87ee24b288fc3272245427e116911e80b30c9c02c4c3f86da30fa3e1c753213d1f0602f816300e119fe3e080930f8519ee33d806d0cfd24b61ff892ca24708b403d4d6d8d8e35b288fc83d00f530860138c20a13700e484d511b864e01ea02cc83d00b13c7e30f8f1e9f4300dc7d04dad86fe36b2868c6c922a1432e1bb911a92f30de44bc406986ee01a2789c5af1e2536963678da4a08f027c823505d80724172146c3972195072e14681ca9fb30b3c7ec509783a2448a834c0bf20d1422e293859f0a55408602f80150026005c4bb4ff786ee29e27c3c05f002a004c00b89ce9d9b02fc88f4e2f968620145a04cef80be33ba707c0151fed379e1c7845b06ad377e2208f349b6b03ec0084ad187ee2b361b18de6958b34147bd4ab99b36466a55ac46506ad2a9607b839306b52a5600d814280bf2ad402f8ab9100e377a548c3ed14e927a60648367066d025e3478d12810f0fb44134085862643444cd40838d8e457202fcdb5159a27a404380850106025c82b805f233a2a4455a918f0cd60d841d883b3154a2a541fb8cbf03c641fc4f04097901227a202fc9e900be2b1404b405f93d2017c568885f10ca45ac5664e0183a207fa6f6c89b008a08ea63fcc7f0a4513ce44284f30df1370613e873e9b7b0fdc84290969b6f3f0c4ac4d91843e0d5a6a7c01901ad350e4c589e31b192b1602f8ad10eb2383c5624d338eb2422a640c64d07ad0ade242848b056e0bba564c7b310d22b0622a8854957b00742734ab189ce14aa556c31306992aa62698aa18cd635aa54ec3f9104d06f636681bd0dbd2a6622d8d6092831eb442182c110d50fbe1f78940948f132436e405f80be27a2129c763185d02961898ecc8147372c423405f957a017c04bc8051599017e04b805f154a2ad40428083010e13443358ac510e2028c1b083a707360ebc1d89057153a2a54548831303c640846ea8c7710d5028e05280a3095a12bc21483df014f37dc42140978d8e017c5528ab5014e02943c88797012e2b1456688710fee1fe43a3871122ba2aa202fc05f04a627a24fdc1010021094e55a86090686094c55a49e99bbe2ad24cac29105dd24ce21d884490d71b1c37d46bb840a0752129c61f1bd9037e344884080c30e1440a405f953a018454a805f00c62af2050c75d1141018e21b86c70422337c37d405f80c62a740308a9506d6017c4f78cd7102a2b2455e80978f2e) (ReplayFast.packedGroup 6 0x479658991e3863644b28edcb1306362c428ecc5750aa5473e186888ea38f20242e685cf16322c6c8e1c6a50619363e1b18d8ea3532da45b28b6d16ce2d84363866b0eb245762e6912da14e2092891cb5716a22bdc5a98a9f165a296c6994e9796a2078c57b4cc7998e2bd2713c36306ee2bd269acb1516260f9c89648d7833611ba28ac6570c9e059c0a1430d900e201440485ff0c02155c40b851513ee437471385a51e861314295830d10ba066c67791a320720b441658d3501e2011c78881d5040a01bc15588d70aa534d602f85ff098a169430085571032205c40388051012471c02490690032094432982030aea2a060358680861b017c40288070bfe18042ab851513ee205c86e8e271e8614ac26285a51032219c06d84eb0be202944048791109a448c04780fd01ea06543e280490ca6151c39d86590d020f74035830d1a6a3a5c5408b249d2f201c8d388091cbe457470989e11d2e47643ac8b6ca34f2d5c3ac8b509a6b34d46e491cf20c2397c8ae8e9715b62d1c1b380c915213a5e489890907ee0d8c74b8acca24740e43df82d30aa601b40378575084e194c1ea85cb817e050a2abc05f10ae469c4294515814a47342ff84eb100e2014404886710321cdc4f085570a2a46a42d685ca8aaf473439b89e7112e27846e4860101b617fc27585f10b4a13142ab855100da01bc2bb842711ae1e44426873b0f7e473c1ea903901fa03d48919099962a2c4456a8b1319db0db4215905e91af217439f819b05a240e239bc8250e6e1d6458f8d7116cd1cde5928d7116d9172e30080a5100e3b9484c903901ea1d1c06d85cb11ad14560528e27239a180440c881710ce13ac4038805101220944f089891b9214543c488d721321cdc81c85ad237e1d144ef89d9238633b46f086c70dba1bfc103825109a62bea8e1cb251642309c58b47379b92180406d85f1033603f407a819510ba1e4439b91cf07ba448c6808b20a24724248e68e5f22ba448c8a5c61f15b5448e1fb8e4106c610ac19b80c915b140e602f8013207142663df885d05a21d1246bc05f239a180406d8867100e202458f8b6723b23e9c07a80f116723904214885d23421efc81c451580be202405288671c4e473441289db0c02036c403851517722c7c5b38b9d23b2173c7d380f501e22ce41898e41137610a421586cf23422d445dd914b2071145628a8809014a219c71391cd104a278440b84eb100e235c27f84fd0b92139c295805f1012029443391cd11ae180406d8989121237242e58fa701ea03c40239039104a276c84c8b2116d22cec58283f703c62b3284cc6c71a021e4442e873d08ce448a2e5cdc9014a4734433880923b6477c36386f91bd21e4442e873d0852468c5918b6b1c822cf228ac0a51c4e4734402867b0c0213ac40391c30b9613f428a9099033603d442e8791104a27846e491d91a02477a84cc05f00da2024402886700de02948e6867b0c02206440381b72396471c00c80fb0026080c84c85b30b0a132441289e123b226248ef91e18d8e1b728efcbad23bb187c57351db9762475630f8aeaa3a31b1c6b55099814a473440c8867101247544268467213233bc39e824f104a27844f189db131237244db91d91cb24744891d123225f2c948978b20a247397c4dd85cf22462e7a8ecc80723af474c5d551d5814a4734403885d0f221efc41289e113c637244db91cf23a2474e30f8ae4a3a3396437c87d5178d473e5d68d011755473633586631735471e02f90391e22471c07f51cb81e2035c08d45158a2a14642c251c7a34641922e5c5cb1a3616128e1d1bf0b3e140427285849c4f017c300881710ce02944038805101227dc86e86570c9e065405f81670cb23b7c34081430b06389c8e3852b09fe13f48e19038a38f017c43384eb014a201c40488d717722eac5de8b7b22c22eec39e914d229616b400b897291af235c5e391b99762020c5c04e2780be3b948d4914d229616b400b8f1091af235c676cbad126b186c5be48d78eb21b1c46b86c709a635aa46bcb1716be32fc4f08dc91bd21be47138b7e814b20145da8f6f100a02944328bcb126a2ed440b886716e22f6446b8ba721ba201c4fb88090a4214ac8e385a5098a14143008ced0ca6065405f91b50076472c036806f0286109c8dc51cb832a46d405f85530f7e21748e584670f1e01ac0a14ced8c0220144338b7110ca2ed44048b29100e204c2ba86810aa601ac3c791cb109a1efc39d912b236a2d6c07e80f507c20c547178aef06c610ac67651cb90ba1cfc0cd82d12369471e5da86570c9e3b7c0b391c7237e3e3a8e3cf8f0c0213f40ca80bf236a050c8e1c03b2373119c8d7c27707a9437679086570c9e059c2bd86809e4316742b885c893ef108c32b864f02ce26662bf868091af201c4028bc110122ca446b85ff1f1d235e46b8b431f1e3e9c81648d789d6173c363831320822f4c46b885d0d8e46bc2e78609172e180406d89f716b6119c8da861b237e2e1246bc4eb0b9e1e442d687bf0df246d44cc88d70c3e2bbc7908685172e3d5607a86009e43437406d80f50bf62e5a49ac807100a2f044328bd910ce2dc440c8817176a1b1c4048b291026213c4258f550d5a1a9435791b5174e173c79083590c0638bc27583130c3e2bbc4dd8935120a186c5c2904117a61e2c5ad8a5d14662c340d18ee8a083)) (q (ReplayFast.packedGroup 6 0x2014594825d164631bc82b81990326067c3c888ab0d061ecc4388b2b108227b44ee882907be12ac1eb830700f62c4a2adc80907d216bc4038b1f100a2ca412e8b2318de415c0cc819f11561a0c58a855b1622223c59287b31ac22caa447c809162a20145948807163e097459183e918de2c742ad8b110b5e415c45586830eb23d6c59586af111d3d6e4128d391a5d31be3df87b716422cac39bc4d11649156e4048b1507d216bc3c888ab100a2ca44038b1f0ab62c943ac873713c626dc6d98af3073e18dc8b5905705b20d5a31bc19d033e0d622adc34307d216bc404825d16461edc82b8b1d033a067c1ac861f14c90fa6404825d164620145948807163e156c3a387590e7a1cfc8e38b250b4e18dc82b819d1eb60fa4588835910360e6c1cf87f305360c221f4cf5b101220145948807163e156c3ac8b250e8e31bc59588ab0d060fa4589807b1de61c4c4f6915513ba23ac58a43e980be202412e8b230ab61d1c39e85a70c6e415c0cc852d238e1cfc4028b2918de2cac455868307ae09d41ef882913b632544928d2f162a1024038854707d22c6a7adc80904ba2c8c2ad87470e7a169c31b9057033206744028b29100e2c7c3ac8b25238e31bc59588ab0d0620644388359162a2c446b0cd2f13da277441488eb07be47ca31bc809100e0974591855b0e8e1cfc4ef880516522c7c3ac8b2518de0b3c163827b162601ec38987f3103209422adc809163a20244028b2918de2cac34188ab104a276c64a8845085218dc58c825d1646156c2e78b1b0d461a9c82b878b162610c4779807b162a2c44523c2211ac1156e4048c6f16561a0c4028b29115620944ed8c951082211416289e5130224944f089890c6e2c6454b8807163e294c30f861b15aa2c5c59086c70f2e344c8968b250e2247947ad86c50b66291c82b81770d4e22b458d895d0c7a156c2df4a478d8e16ac52385209eb7017c341880918de2cac4208b210f2e2c948f287111a26211416288ab04ba2c8c54b8a53218630044618f5b20ae169c3518f311e2a2c6c0238149204e01ec05a812c9eb7068c341819d0d4e3ba458d807b204e02d47ad51e590122114214825d16461e2c8fc8b13103221c47cd8472a3c713445904c6f9012201c58f8c6f10ca215459086c7238e1d1c7b5880923c617342e78b190d4a2c6a8e3c19f10120974591873d0e7e169c168905698df202458e8c6f0c362c5a637c809163a20145948807163e2c943ac8c6f238e2c84363888f23c7067c4558809100a2ca435691a320ae2c4423391e498df202459288051652201c58f8759163a22ac341825d16462a5c5048a5310aa219c40b881918de2c848e386c723c61a943578b1b0e6e415c4f089db0f1644b46b58989124a2c4c18d832309aa133c32f8b1114460d5c1108af2a3c72024867c88f16393ece12d873084bb202412e8f6b963218de404860916390976404825d0c6e22ac9018b2510ca20145948807163e1d3c36486a50d5a1abc58d90570b9e1eec73088551626468c8f18b108c6f20249018b2504ba219462e88570f721eec82b8637033617343008b1884bb20244028b29100e2c7c3918b2b1ed6097458c8b1d0cd61a349028791219d09764048b1d1ed6483430088091f6617fc27f9057032a2cac59087a1100a2ca44038b1f0cd648148f3825ca41b3dac4048b2b100a2ca44038b1f0e9e1b2458b84d316421e8436e8985131631844f18c670a5a4804412520b9c4234e48bf51e78cae194c296865918ce318c6b94fb3901220145948807163e1d3c58e91e710122c844048b2b241620145948807163e1d3c58e866b104a276c64a89e3134627846e4808f1ed61e848858c671b3e4814214852d16321a242ff8601163613f4327865702ce02fc3408515008201bc7d9520b901220145948807163e1d3c5958b1d0cd620944ed8c9513c237247b587911b3e2c8458c85ff09d63692904c4d31a593dae4048b2b1ed622ac3418809100a2ca44039205163d481e4ac89ed109148166f98d72915720244028b290cd62c72062c66b1ae6278c4d18c6918ce276c49289b713c226244f2874f0d9235ac6c486df0faa1f5c26781bf051216dc1598d3d180223c44a8902b110231b429d812b018a197c1f886c11155473e8e78b1ca40720244028b29100e2c7c59084d116561c8c3e6912f0e9e1b245048a53163a471c3358d731ad644b44f089e30992133c4c48dc9136e268c664886b0df21f5c6338c6903ae0704144820709d608bc296825b03aa131c0f3898311b202a443f52019012201459486590cc6193c58d50cf90122c8459187a1225e31745954fb384ee201c404880510ba0f545958427219e07541038fb2a19f073c8678204a3ff017c0a08139027e15342a3854f20ae01c44c1827918621cfc16c8f1b23fb0aa41ea51fb8f4234b2618c05f0a9e151c09c814100e230c404551f980be20243c58b131de618cc5888b1507360d5c16782c9094e12b40b58c32a3ef3dac59151f58a5a1d128f9c3d7162547c669c8632a3df1e8403151ed992a249442288410c7a0b142ca87aea3d70ec43078ad4a3d3134c2788d2c8c6f0b643c88429101220145948807163e34dc3dc8e591646415c3a7845f08d2065c2368b1516262c4418d83e7119626ec46989a313b6248c633882d078a14b431b86571635479e58b80831641) (ReplayFast.packedGroup 6 0x1ef442e524f872236aa926cb7b170a361c5bf4cb5996a23aa925c87b10a5438e232885c8f531ea487152499cc221543dc9038a27318745d550e78cc6191220cc7ed0fca0aba20bc419082e01c237ac6530c9e04e42a38070815710dc37a86d101553eee1fb893913c227bc8738485181a35c4149913902ae3eea626c91311a61b446264ebf87420e7c0244a0b88263afa055c3f706c60c4c42189ef13da27d4484891313ba225c1a4834b1ae2303401783371416056c2b680aa91231e844488d9684f309e400a52478d9e2fea80cc431102a40641e152458812101c0385243882a104c03852418a6630ba778c0911de148fe3648d870e9e385291ec44f06ad1ebe4218ccb0f5d45d614c9174a47709c41ea52398f6a1edc00951538e7a1d0c16987b52099017e02f9152a287017c8a14d5f80be357a006c05f00191de602f8778a053017c8144f1780be3c5a796c05f1e593c5602f8f14802b017c00a401380be004a00bc05f002d1e0e02f87829d83017c7604ce180be338264fc05f193d30de02f8c368093017c024404b80be012a62fc05f18bd01c602f80709867017c6194c1980be306261ac05f186948de91a8bc1100a2efa91ac80b100e2f72919c25d164e203c5df52318ba2174c602522f80be0f541eb8275027201c2916c05f10c6115442a883b07aa0f5c42b82d30b5e33a43248013028948ae0f28c7105320cd2661c39d198545be364916ea4530aa41015227873a3e6a825c05f002e412a72dc05f0d521aac72d4d6d8e9e35b2912c85522d60d7a911c36f102948865ed843716d9487e63a8c1b1b161ffc1a65071a0e22cda207c05f081d487615682ab0681486e3358d72a433017c60c873ea09b017c00b904ca42f16a490ac657191e193c761c1670b9533ce59b861d168133a60cf8ec2931f33cc645447d86ca084436381e30dc226144c78c75183623b4486886b0dfe0d241a6901f046a0cd419c8599030e0a4423e8159115a33a2909c8472423372c43540a38f2e028c67d520f8e861cf4169827ea41b017c00a8013002e25ba901c2d104fd3a964cb89f11d49003e1d78871001d48062d284c50aa147fe00e854b050147e607d835e8b9706542e551f3833e3daa8f5d10b1641479e09c83daa3cb09d439f51e3833618026a4c0f71a91463e38a918ea39f011c8ac50c18bbe1b821bac37516213dae0cb86529ccb0c6c73248cf84ba233a637c60d1631223e1fc82e90905156e47788a087d31ee4429436d85f21fda1a8c19b01810976404825d1ed50b0e4048b1c84bb202412e8b2307d2156c5928d3716562c844038b1f0d8e20145948a971412294c44787110c0217fc06d84ff09fa0db41a88c6f20ae05dc07e819501f2066c58883dd1e222c4c0dd82c298df017c404855b164a1c441f485ff09fe13f41b6835104ba2c8c3db873f0e8a1dcc3b8855118de2c4c8ff800d07b531be02f880904ba2c8c2ad8b250e220fa42ff84ff09fa0db41a887b70e8a1cfc3b885511d8234dc6378ad50c3e2c727bac28705dd31be4048f750ca63a8c0b08c6e9eeb05b40b88c6f80f622ae1d98eca86a30fa4300880904ba2c8c2ad8b251a6e201c4ef88ab06a2415c13d8279059e0b1c589898301f602fc588831b18de1ce43f9881923c90d461f4860101b6202412e8b230ab62c9469b8b2b100e2c7c363880516522a5c5048a5302ee03f40ca80f916223c440dd827d16260b0e220831b05861964331865316350b0e412912d13c2276c2e985d11226325444283511086332c16188b098df20241f48807163e1b1c4028b292402195c860912c91570fa4300880904ba2c8c2ad8b251a6e2cac4028b29100e2c7c3c88c6f0e76415c90080fd01f220945888f1113b609f464a8c1116250db61f485ff09fa13fc300880904ba2c8c2ad8b251a6e2cac4038b1f0d8e2014594874706da1cf43a1879118de415c07e819501f22c4432b8f11163609f42e78b131eea30421b6c74707d217fc27e84ff1012156c592871104ba2c8c69b880706da1cfc45589df239e3efc58e91e320ae09ec16782c716264796128807aa3c720244028b290cd62c541f4860104ba2c8c07e80f91e2209f45899099147623aa1b6c3e90bfe13fc30080db10120974591855b164a34dc59588051652201c58f879118de1cec82b80f501fa06540cd8ad516220f745898441063630444f7891306960d841b68fbf1629473e1f485ff09fa13fc300880904ba2c8c07a80f120ae09e478848ab80be202412e8b230e8e1cfc4038b1f100a2ca43b2876307d217fc27e84ff0c02156c59287111a6e2cac3638a971412294c1b088190fe21fcc2e282c7053615440389057029204cc07e80f9033622840068b111e220f5c0dd8b131f86110418d89591959223e44787471155471e4f68c10a183173c58d48ab9012201c58f8b1704ba2c8c1f4855b164a201459486010bfe3d0c39e8c6f0f6a415c07a862315a9223e4048b21100e2c7c58b84d30d8e0fa44028b290dba262c4f185ff104a3d0c90040ed81da02222adc8090ab62cac3e683e9239d156e40488051652201c8f18b1e87d3202412e8b23100a2ca44038b1f0d0622ac1f487910b5e31bc82b8b1d033e064c2ad888f164a1d646fa8b2b0d561abc58d8b1923d6212c74c84ad13c60b748604d61873618da447c55b10120fa42d78807163e))))) (q (q (q (ReplayFast.packedGroup 6 0xb2c16c809326a64d3c3fb884f0e224db422b849309321ad49b7c60326d702fc9b59068a6db213c43a536ba642046a9b4ce5926ba21144f789ed131227749b28ee526054d9e26892e2a6cb2f045e98c3917b14d8e7728826a6c32f845b98f0726ae4d7e5fe917ea6bb2f0c5c38be1179a3c1c0418bb6a65b13445eb4969a5ea39641c88969049e075c61d932d266603dc771535b8c3a2ed29acc62116fd4d5e77e8be0a6ab1394274801b14e14d4e28e857909d14d462bc87f6a69f144c26084e4a69b2d9c1fb8b1ea2cf2f0c5958bdb16e6459c77e534b97862cac5a28b0f179a2dcc783831306ca0fdc72b534386de334a99ac2eb16cd4c0699a845726754aae3158af08d773b949a18bc089c34aac00e93010d761bbc899934b002a04fc0cf86511caa151c13e84e10e7e1c1c3e4534b85aa4d2613b81d4a267119c23480148d774c04955801d08521324273842309ca01bc2bc914d0a3e193c0cf801519de09dc233846122661c5c3889347101a1aea9a3c683268b396499d933f108a27bc4c486dd1dca4d0e5e9874917b144ce0cf801508c20b2c233845104ee33bc899880d03aa081438a865510f20f3c41d5339879e1952899d14d1cb21a0c21492f526721c54899884513de335c40a861d06c2093c0eb9333175544ce5e18bd516e62f6c5a2836f22654ce692e932ea5e72f849799338a6832f0c5ea8bdf0d924cca99fcb0317722eec59c933da216372c668533b961e2f845e68bd517b62d1477e8211130a31d46145339961e01845b953018dd64c0299bc2d905a21cfa980c01d09ce108c0369300a66b2c3c5f08bc3179a2d745ea8b7317b60bac3c983e71bf14cb672c92f5265a4cce34186e1130a3254998c84505cd4bd697a8bdea65f4bb438d532d971a2f0c30692f4a65726144c58c9513a2211440a8bdea6034c04994c19f032e1942980c01926014c9e236846b00294c9698f932380f62d745a88b5309a22d5a990c16302853a96382870d00f62d245ae8b4b16a62d545a78ea516ad4c7e03d8b5aa63b2fbc98dcb830c232e543088bb2a63301ec5ac5317862a348298acee5010e2bdc7f48b50a5571bac9554169822e04640b480d6a6271b3c37d531196ae2db45928bb10daa2baa987c5cd17254c365ee8bd917a62c345a18bcb0f264c2e36787d8a61341c4580530788b6492a982c5cd16954c0e36e92c510494aae95580910846006400e84e700da4c060a18654a43f108c32a4371970e2c3c5ea8be117862e645e68b4515e213c477d821101c20dc490f8984a5f74bec97fc9ef10894bee4c48dc925f64bf672c92f8a5f72eec5c68bb916f613c46d252f98dc23bec59181e3160d4bde5e88bbf1df62f72249c49509261fda97acbd1177e2f245ee910b1a223bea979cc511df94b267be8842a5574aac00e92c925e31c4438284e4a5df0c24976c8750fed4bae1088890a5bb2e1496e8bd89a4f396477291fb25b23e244f789891b921b745dd8b8d1772349c5bd52d9976e2e1c5ea8bcd1dfa420473951fb9dca2f6c5e38bcf177a2e4c96c91faa5d32f045438acb17962c345a18b2908fb0c4c23e52e797c22e5c3468bb4a5cb4b8c26892cba5962e32971cbad0d1a2e3a970cacf15162c3c5e18bcd165634cc5a252df97b62e4c3468bb0a5574b2440392aaa5bb2f845cb8bd3176a2f2c752cea51a4d4b6e5ed8bc711222f3a96ccbc709e22e02955d2c925560074273842309ca01bc2bc85130e2e4b649694f81977622445dc4da397b22f845cb8bd317822ed43a486dd1a22368a72cce591f014b66351914d0caa0f4c96c880904094b66049868303aa081c114844f100a097496c8be117a622445e552d9a5624b0c4f692d79f124b5696a8b98a5931bac96452d58c122eda969d14d0cfe16c2968cb950d1a2eca967c301055d34ae5db8d2b17bd4b2621192c8a59b13445d652cb8d1a2eaa964c64f258f1a8c5f252c58cd62eaa961cb930c122ec2960cbd917c22f4c7b08bc0a57f19ac5c54d83971a2e4c6c18b90a5774aec30492bd8c1e2b8a95dcb8b2573187c56f52ab8dd64aaa95bcb31167e2cf459d8e73166d4ad63138b16a5670c4c1de52b19dca2774957cc0d255b20943358b64a5571aa4954c4230c9d4a9e37584e6a54b105403852a386c20da41ad913aa54304e40b783daa21f443c4b9529f8b061cf294ec57f098d4a6e03892998a8e3c5294bc73f0ee23b0494ac40f23cd4a4e0cd819507b94a460ca80bf0205281e036806f084908e60f18377047110fe503886a887b10f421f8c00a51f083c3d286faa4bf005492f50418d9e4102946cc37083619e44f5844f027e129c255839903694a2e3da87b72071149626c8525251315c42635287811e02443e25285864626ea941c1f706814a0607a90389ed3049c7b4527f8d5e1ab4707527d8e96290a841ce1d0e92420a93dc3ed010e49e67e383c4a4ef04fc810527581ee0e641ae52738f764482938c3ed1d6949be110835ea4db11ac2368016a4d708841ae526985f6093a92dd25b0d5e496c3568012a22f11b488b526787ee1212932c44f07ad498e64f883aa4c30b2c3fb525f8026005c4df525d8b5e067c16c8014a4b703ec303525988b233bc1c7845720720d6a92bc8dd114949562a7920e9f673ecc1ea4e7f85d639fa929c017002600544eb502391d60f1432c9022a4a3) (q (ReplayFast.packedGroup 6 0x4cce1f683e716293c665ad8b4317962f7478c8b0ca6032d444758b66a4c30b6493052c9812611e273bcb5b16862dc45e58bd9147e2c3269fd37f1cb52a3600a8013151930e635d8e7690a302440cb8e550cad11c65df8bdd1ad62f5a089c3710afe1324211934f26a6356c274801b0a3e21440898657100a34fc0cf8683186e11c400b84750b5e1a8c61c8ee3860a360a238c679186e0b6416592c90e361a0c72c82cb05a210a47718471193e0abc0eb9341108a27bc4c486e125c344e45df4ee38d060b540cf80930d6a3964165842908ae06dc3018cc306a6093c40681d726224d047c489ef13121b847718bbea59320cc3fb4d3f8d4a20145f2411386e215fc274851f1ab64d4c2118659085213240899391033e34fc00b92c70d461c449708a949a7f1a0c32c842924da1c4438b93011cb24b245ec93651a7e2f2a936c683085249b45e08bd317c22f7496086c90e2a2f2c5868891091e08c4999526d85960b64341865908521a040b8816d24da4bd42478ee506c21c543fb811b10ea115c793539186e2108c6ad801b2653214432b52e18d7649b2964c6bb085249b672c882513c2276c4c48c9526ae1b7496441138036214432b819f0d4a1aa49368681020605c40b68113257539de4c389dd104a4d92428c167032e050a1b8c6eb06e113869708bda86e339dc1b884e108464ca48b1864f27221cf442885af002e139404693932096187483a53938e221f229c8c2d917f2022a73bc6eb1ced4e36009938c9db73b6c0094e7786e2138473b532d977e2f7c5ee932d179139de2119329271e39dc789864e9cef108c73b538f85b21cf21b8c6eb06e14e3604689c10c4e41d29c5d2ff2713372c8855315988a4c5432753878026169c8b1527196b22f445ee8bd724e22c9a9c2cbd316862f2c6688b0ca7072f545f08b8717b62f348b08bb6a7030c5493d537397a24dcc5ee514f96a6453c57b537f8c1a494a9bec5cb0ca14dee4e589c913ba32544218b5d17aa2f6c9388b2aa6f32ec45d68baf166e4bfc580537796b22c9c18a83c4a6eb2d2c02c8b18a6e72e0c5d98bc922c22f5a9b7cdcb1b494db65aa874b16ad4d165ea874b17b536fe18a8dbea673044c1a9811aa65f01ec5ae532b96d6442c5b4446f812611ba990c7a110914c5672a84c301194b665f092d917b54bee74b8b12a43f2d141b48b2aa2cf1a8c00b80131e21040605f8100a1773fc45e9448d8a3a15e42e34371884612341b890bb102e123421183710c9e42ec427921f265213848b392b1a58e005a8b3c4230caa0504776cf111dd942ee99c883a86e3487c24684e10852132498a932106e24aa434190bb268a4da285dd31526424aa43418423265210a4264844f2176005c351880904ba2a54958916713da2112948c61b171542ee21184e50e2e125e32a8141103600f40084493938a26fc85d897286e31384246921f26424c541dc842326524d4c21484c90e221c4c27284e9009a005c03786550c9e1a8c2d78683102e1fdc1848497089e202424992911d464ba408892fb06e14c8698a8423265210a42649321265613249548683258e005c009904b22761394247871506e64132990d31508464ca421484c9089e4c84995c64f0d064b1c92f8017002626e44b98f61003d4c8626492a90d064b1c00b80131f0e412c2728715091e0e14826531588464ca49a784c908ca305489d8017002640e48da84e5137225cc647874f24a63bdc4c28c750c1a412c3888717003e413481092ff842230a290fc48d08464ca4214809305b2114423382cb08c2193c90f880d100a233c5fa92f78d064d3c35a8de525ed2fd65fa8b4106c62dba5facbeb17e94bde0a592ff1226335c40a8d811681487e9a984c9243e4bdc98a8717268d4bde3888715265d487e90f868326d1487e3fb881710e9123e9959357108a27bc66b881525ed1236211932926a61324246936d264211d490f8a710c9e1a0c35185af091e201461cc4291871123e4378d83091e20ea990c42326524c829b6c423265213249b6921f26aa29c432786a3258e1c4438b8a9510124c8a9b6c4232643305473bca710ca934ae30e8b4e94e3005c0098a7109cd2a565e08bd30d92368a4b4cbc317aa2e1c5f08bdb176e1b24554448da6a64d3c21184e10126023c16c82d50596195432793550a3e25a454a8d2b08ae360c35a88050e3639dc406883b245212341274e77892a12649b74d8390de1fda695c969100a023c21184e10caa25a43278a9508e24d543418093269e10a42648e77264230e672c8d2b108a27bc4c48d830c1a2efc5e88c3917ad4c8643c8603107605942e54e77817a10a438a8e590d6a180c1a985cb00d605940ff8341119e01ec5a88b591d2e4cca54ac08f08ba213c41d880d1cee059454a84e692d3023c211865526aa193c341842909924db49b9896908ae4c849a2c71726894c8621484c9262902f605e9320a62b1a0c9608ee51cb24bd4173884513de262436e913892d3108c32a864f26e6023c9aa868305960b5421484c912d21c5c72c9301108a27bc4f6898913ba4d9498a825c92d311c4211865526aa147c9a7842909921c6c4b48810a6e7023c9aa842908d61a945f2871726e62d6c5e98bcb17b22d0c5868b970636173486c5373823a3b9412e91231cbe49ea9b8c6dd20ee262c98289e322fd4db604793550a3e) (ReplayFast.packedGroup 6 0x513e6b88b46a89b4edc74585ad0a05512e4149447a666508c58943bd96aa2c1c1de8b3ca6732114a239338a893383c81c835ca88f1e84a1c53e38e961f5a782cf0527c62d52a22c60d16c1510e5ab8059164951065aa8059164550fe05f803ca87b01ec5a7500fa01e2d72a1dcb5b0cd62d3aa1ccb5308622da2a1bc437168d50d69688bdea867501442053e39b622d5a9c6d38d13594e869f18e2127422d3aa18c05928610936886824d095550c66088b10a1f7153487d542f85ee0aba1dec31b06e60ef29c8c2792721008601e803f004143e62a690f8a85b3e1c906863324bd4ffe04893ff0d4e194a9c8c73f22d64e443e44e558ca619543548e54a8570f0ca14c183025d34965d68d2516f10a4e3ee82930fa9509e1e483c5057a09a2a12cb4b257e384aa03c013026e501aa11c3f7168d3b160b28ec4a843088c1af541fa6262f4aa0ecbaf18522eb213fc06b026e022c13f541b894e12ac1d68e88a83342a49bc5417a4ae079a99ad3351605505618d8b40a8270c6c4ac40bb817600f2a08c6a517c9503e3358baca81b1cf41698742a8170da41c08ad6a8132d446088b38a80f21440385405a8061e5c59f8ef316ad500e5a98ef31675443e00991b520420054887925ea80307ac0ea53ff811e1f249f453fd96ae384c59248518f7e09bc39f4101820221429fdcbfd010d0406110835706be0e7408053f990ba4fcc32753f79672134459f53f589a22db29e3cd11278d4b360438b1ca3df1a0c960814b23de18745d592cd17614fce2d48e54a7e31c5427253ef968e10dc59651218f6644829f0c07b16b22d4457b92fb16262d4c1bf93e09fbb3f741e153ed87da0f221dec44107794fae13c873ea7bb0b7c2a3808f27d2194c0ce80c127ba4bba9f4c133027a4f7403853e79e7e338a9f2c68d19c54f8e5b98b611b3e2d929f0c81518a3314464553bf8c9e4efc32a53df80264134906904b20ae25cc9998feaa7bb400c04451db9cbe476a67acb91175e4ce467a53db86b20d5c01e822320714f660f18af4a7af356c27284e708461954036851317ca172c30153bf833202f27f8c80d00f5123e247836106823cfa247c48f102a4ce49df89cb1392261c64a8efb1fe221029e6cb59177e2f445ee8b410e9e3bcc6888ef4a557123c40a93c91396261c9e34f279e4e2f7c9558bb69e4f47bc9e68f2710294f565d993d38c3e2bb25f5cbeb17ea2c429e6c9cb1392261c64a93cd278e21129e8c44116814f3e5a48627169d4f265ad844116854f1e9e3844127914d5e5e18bd517c24d5c5fe8d72a79b2d6c5e58bd316861e8460853cb970e2f7c3138bb6a7934f245a853c7a78e2ce29e4cefb16a94f1e59e8f231de94f0e5a88b5525f61b2437053bf96a210c45b344e38a62138c2bf864ea77b33d48858baea76b2d6c2188b70a68f2d645b7843125e94ce65aa843116d547be5ac8b4108824bd278cc51324c13c4e17f87f69a7f1aa43558d3e9cdf004c0a14e4596b62f745868b4316e20dcc2158f1890a3383c81c835e8fc718745d7451fa60220a46b98e6e879f426458e41138dd6044a1b8c3710f2e1e545e24371978e1e845e7411382264ed43f188510986007428f83710afe132427487110e2e0f3c789806b1c893c4e2148c3700e204e40b986571e264d1a1e7c01d08ce11548f7830f0cae059c1e983cf00e20abc4048200a4db1c1438884e28a3f1bac28f4ffb85a20b2c1574f1388c23fea28fc113276a147c3f1c4c30e864cdc5fc83d30cae067c789451f86e24d4c3f193b50982130c08988510a3e498433f926d17ca4ce422880170d4616c299ccc37082611dc16885ff0c920f6a936c461277a2f92930d3b717c9147e08993b510a20dc42bf84e90a3e4d4c264926113ed11c65df8bd10d9211c2930d26d23df119c35480169dc72ce41b48b1e8fc74ed4261811306e2498461b87e313f709d43a147e3a4c2044c1b88c37082619e42bf84e90e2a147c9a993b50982130c00e84c910a227ec2288ee3002e20342d782010cae0f4c3f149fb88264f0c8f793bf08ee007400d8463036e203406b9339076e27ea8f7c42905a20b2c23082af03ae4f1c5df8bdf17a22c2c5e48b4123de2dba9e3ce5905ce4cfc3708985131632544e8932b00c24f1630e8b00a4c34f144fb47e388320abc93087e30b62005a9e2c113276a130c260935327860dc42bf84e90a3e13240cf926d266e2fe43da8016a4db067c963926d002d4f0e2338469002e1aa43dc85b0a7831c2438a84e290a3067c42853bfa77a11dc0cd819f0c094ef623185ff0d464eee00a9166a7731a949db8c5f10a54ede35285fea76b0dc49d9c6eb1ab54ec699b82750e7e1d0c2a687c8a75f4ea45ee53ad87a6195a9d5c19b20714e2e5ef8bd116162f245eb938b16814ea65e88b0b17922f5c5b78b27274f1d2c3c98a4282271bac08953a5a6ea2e629d1c6470e7a16bc3e453a19b3e2d2a9a0d333268134d669a8b28a73f2d647098b26a73b0dcc1de53298036153c994539b976e4e6630f8af0a72f2dd45c58b91171e45845c9536da72e4db441253979c262c9470c8b22a59302449644d1797a22f745d98b8317922f5c9388d171ce54e5616c8852a72307540454f138b5e005a089c11306e24e44323938f033e356c00e8f13002d4e4e5df8bc90d8e11c273bc3e11ced4d067098fc70785))) (q (q (ReplayFast.packedGroup 6 0x14c2546d2f106b9138e1ae8c9b022620142718f9f0c9d138e0898c9b1d1e138c3528ddb27ad138e271811319363a3c3758c810a63458c24944e38226326c74784e28a3b219488a44e386ba1c1464d87110a62458c4b9871312e225dc264934f1306078c6458985192a023404584e30d060b7c936806f00da37721aecd3f19364d3c08992a70dd60d7438c85130a3a4aa42b9924327ba3e5c6ed8a8c8a3b1bac1ae87190a26044c64d8d3f254e4f7487d851d22c64b6439e884b10762a3228ec11319363204953435d8226326c69f92a727ba1a0c9a792ed0a3a4f042b991630caa27044c183d106ba1d043c887b3290114769768113193634fc95393dd0dd64d3c38f851d18a14f768a6864d2905314626492a90ae6490c9ee87b31bb61cfc6288275081201c29eed2a90c9a0f7413a827b0e7601c4204816f18a24f749c352eda54e1a0c69f8c9b269e044c74792ed278201b4037857322c60b7c4e08983011602341ae8815139232546eed2e52536377492f52eda54e34fc64d934f02264bb43d98c810e794bb634192ed1f3f15cc9174f97a5521934a41868307ba09d413d807102de3e5c7cf93869f2f27047cb8982a7e3320496c4f97803e26fc1ae8f96a5db458c16f873d22a627044c189bf0f22514a954c65507a21d0a7cfc19d0181376e355814121de4e1a628c9c1130625cc4bb89711f5a078c6284d3fa5521bac9f893f319364bb47f282df1a7e3e7c375934f0226376c1ea8e9d1492526a6edc68309920f7c205814b28fe2c9c5e88b0b177e376c5e4547f9f5a272c4c38e5927ce51fc8fb86e103c62c143d08b06a7f32f0c5ea8d9d17c14fce375934f10214bb69548d3f19363e7c375811309c6193ca49851d27e609c41ea8413054a101c97652a98dd6326c7cf934f02264aa47f282df27f20f5474e89df29374b1c9a454998b9a32129fccc9b02264d3c3758f9f1a7e4aa47f286550272006438c82df27f2035c20583d10a261c6c0db949717ca1a8c301801520d20874765824b2691525e10f8357049607529fcc68309924b0478c936307be0f5413b92c700293c664f089db1312325477e8f1386e2210269fcf9f0dd6326c0898e55027e3c6469f87150a62305400a87bb04ee087417e82da9a7f3c6464d8e55027e3e7c375934f02261c7c289851d276e4fe43548d3f24e6005269fce55027234fc13b83d51e26109c03784e69e271eec4348f12a7f3044c9fc4f198dd63c6438c549597a22f746ce8bbe9f3f326c9a78113262a1a0c7f291631382260c4bb89b906ba3e7c64d93151fca458c04586a51a7d4c76351931ca927193c3298573027201c2a44cbeb102a272c4e889c919ae27744cb8c9529120dc4421948726262cf421b8b6aa9132b3c5208a8b179a2cac5ea8be129124c4a7cfcf9f137d0d7601e803f06c20da41ae89c6a54f193c2b992a69f2f3e5c6714cc19b621e54660549184e20752a47c3711be538563a58e151d69523642b88550d523c6c3e24ddb83c6048c3d0907b1bb5522e12082daa91352245ed948516e552263ca883f1f762db2910d221167d521e5b48437167552161fb8eb4a90709f41ee533f96722d9c21b933ea903338c4df547b96ce1d3c5b5534fa7664d3aa3ac9d1132e36929a7c809269d30e672c86bb18721b744c5898713c626cc9b18b0d17962f645e98b7128b31e4c6d94c399cb21aec5dc8bc1177a2c0c5b38bbb258a1e4c1758c3928b14f5e4e1860913ad4d3e3758c9b101a139408991fb22c61324a3a871528f645349a78be50c9e0b7c34186a3002a09dc1ea83df080a4bcca3f948127ae36766ce8efaa7af2f745868bcb16e21e849eb54818fc62f42a3fcbbf16062d9c7be93d6a8fb00541119348a69f1bac9a79260a8f72704a3cc61d138551d63758c9b101a4d3c8fd91630e362a340f6926117ca193c16f86a328e92a364e0803d011602340448493191e2a32a3bc941185d4bce9798bdea8eb4d2410e910ea8e718345c754718c1a2e32a37ce051d6951b63c98e7ea6934d2400a53d7870a338a972c7b325354b768a6808d25b31cf4a0687c8a3f71bac2114c9ba7ae201464d4eef81263bba693d2d925ba47ec9728d26a8d72f2c5e08bd9161a2dc45a194698f2e018aa33c4d116a142268448be0a78f016458f50cb961e2cac8658b7299371bac64d93d709ca1c4438b932510124f5a782d3c71e0951966c78af89bb3503487d8dd8a1132d745e68bdb161e2dcc8448b44a6fb4df43004c9b993620149eb5123a2462c4aa31cbb9160a2da452e8b20a8c339ac119c23311d5517e5818b6721122ce257dcb7f25fe2bea187c30f055d326e08993d709921bac27384e5269e01b403787110e2e4edc64d88671012215c42a8a070d56435c25384ab076206d264dcc9b28bb20247fbcff728b72d3c8e8c60916953fde7fb8f8f0c122e345c791d117253fde7fb8bb0993750ec4048c9aa1971d648654c9ba81e515c7fb866b17822c345b88b290d8e078c64d8a5c9fef2ed45d58b01163a3fdc5b252919cb21aeca079457252219ac5868b7117a64d941758793130e51664d987d6a5232ed45d58b0116ca30ac1f382eb1bf13e2e7c5929116e94afe95f8b969cef39dc5b8545797b219ac5d8540fa81e2f2a9ebc6eb27ad47c68f888eaa8ab23ac69c8e20a8a70dfc67154518c1a2d2a735c2111cd5) (ReplayFast.packedGroup 6 0x337461cc4d900e230e41368ea699bb13a4026806f1036202430180d7084e046c1ea80ff059e0d5a272c4c305be132400b86a30dd6139438b8d2689cb1a0c26182df002e1a8c00e8ef71036441a26ec35d0986195409c82df0506091408984e50d521a94433801719ba13746d1c7171f15137626e801d1b4513961ae84c30caa04e416f82830d06138c122811309923c6426e86bb09ca1c5c9c18e591f3e3e247a289ef21263fca272c4dd09c948ee3358b369e8b2f4c5c28bc11e8a2ed28f7c66b175d3fce5dd92c50f2a37d27cfcb810c362ec278cc6830992005c3518f190e2e1c346934f19803a3bdc1cd91069def132477b93830e164cea77bc4c91e2627bc4f689891b9227749c28ef70d7639649814ef789b63e2a6d1c201151a136438e4cdd880a0e9c3774c5198a23bd459144e5803a20242724c519dea3fa458346ef87aa0b1c25344e584021374264871d18a213641ef84e489bb1bbc26e8a8da48a13967f9807085070d742618283048a1c44382801b09c929c6425807b13de26249e144e589d201b477f86548507091440282450e0a1c44274806f06ba130c16f8a710caa04e40898a8d19ba1a8c00b8817101213941414cdd8e261ad404988171b452a3612287110e0a0d7426184e305be29c49ae871326a6396432a813907721a0c08984c910e220247c586a3002e0bfc272881b0fee0f543c8916b07be0d5c974884113de27b44c489dd25f24b144144a718d52320400b462d96f6188c5724283884e0f52126c8410f422a32122c35d0986193c1ae84c3003a006c089862d049a195416f84e31dfe449c035816110760a0c375880d2822132416f865526aa337443c867f0e3609149638a7099bb1a0c430886f0e2a052ca3f9318849b50441ae84c30caa18b427182df0d06044c26486eb1dee1aec960824d258e005c66e8f1923de4abc6c6924f163933769798d110c3a2d3c5808cdd16c9093600d8eff02c2449c38d887304993bde089835d0c5a130c27186eb0caa006c77f816100d60b7c89393bf0d0600742648d3f1f3e1c5477b81ff091f123c9a34f9f86ba18b4261865500363bfc3758f2780da13a277bd36116b934fe341910d1a7e1c549f0838f074a3c9a69fc71f060e12941b0839727964aac9e6424585f6129412282da90974ce4420462d86ba130c32a81391a7e1bac16f81130c5a1aa400b92730e321c6c26c807108260bd441d884b1f3d18b61ae86eb1dee136431687189e8b1b243ca915e9def0d742618655027234fc16f811300e2104c77b4d1197a22efc5eb87491e8918b61ae84c31a7e1bac40684e305be044c68884d90e3e48ec20592c70d6a49b4316868305ce2fac9269358a4770d7468884d900de130c2718d3f0dd6203416f801d022620ec1ea8281012648ec936cb830c362eca91dc6b50e3e48ec316d2270c5948ee437868317d648ec173924d902a272464a8ce3108a1e84a43523b90de2c8c5ea8b6b167a10dc97b4d1186ba130c32a81391a7e1bac40684e30d0613240388413107621bc2748715029651fc5e88bc9177e2c2c59387a103c621046888c8a9a7f504469f4f4597a22efc5eb8f451de93fce136942e9a7f34fc1ae84c309c6195409c82df0d06044c26486eb0e321364628807107be3bde7f983d49a7f0d7426184e305be195477b8d3ea3f72d0421b8b6ea35f2d9c6978b389def04e477b86eb1022101443a50b384420b6a77bc11302960f5412d8ef71cb213248598bdd17a22f245df8efb0e9e1e844c28c610e6142ce1ea90b309b245de30e91158c422de2859c0711fe709b49584fe58cd637d27cfc26d29160aba77bc6ef09b6137498e8071002e09b420c4bf397e637761b7837315f1368e00b83091541139616384e49a7f0d74261865505be138c3758139022634fc6d184d900e2103c1ea826d05362a8400b4da38d06044c264871f263a005c17e84e507aa0f7c207949527f215e43fb8791108227b44ee8621249934fe3758810993709b41ea4aa18b4216bc3fb4a8d96d634bc59e44e584da0b4c9a8807089c70b7c87d940d002d125e3048b9286bb0d748fd864e86bb0d744028c9b1542138c7f282df07be0d749a78113092e2a34354801519021bac40b948d0552139438b8204990321947304a8d9542138c1ef868309922a343758c519cb24fe41b8884113de27b44c489dd26c64d92278cb2b1642224459144979fca458c26489b9130602344e284970d4a275c278801f1a7e4d8c3a58bfd1ded125e7f2868318a2125a550c4e306ba326c9a78113100a2a8498a923b29252a862648fe522c60b7c64086a90d4a2a848d78014954326e44c189c51386275c278801f1a7e25cc3648aa09a7f26e400f874b01161c344bb87c512e21e4c42a8a43216513c6382871110ca25cc4d6897710aa1d3c27887911a5932067f282df0d061324978849707aa09dc00a86a30dd61aec6938e590e2e368c78c8825258a515c97c8985192a4b5a24bcfe522c61a0c4dc849322c626fc386849698a31c4c8b189b9137e125e4bb8971092e14c697589c689c70d7464d811309c614c4622864f0ca61bd409f83d10552314440b885698a315cc936854d272215cc936854d011645da298c35d100a044c64d93dd151a138c1ef84c90a62376c4bb801f138a1bac4b986c70eb23fcc36e45318226326c9ee86eb23f6)) (q (ReplayFast.packedGroup 6 0x4ec499b85470a9a01c481980129e07044c2af8983011a022c96e8977003e1f242a387970e7e210c13a8a4908521bd4038824b0cb205cc0b68d71221a273a285c9c9192a367c2858bcb17b21e5c42184290a7e27142afc54f098e1cf42d692d88a17367c4e48c950abe142a6cfd14d04fa07542a6873f05ae1f222afc9c9192a272c4ee81410a7e311432b8429266e233c32c854d1086004c6b884532019142e285854d22ae0232285d2d90a9e0104044808b007a25dc00f86070f2e275c6cf907489e33c741dc84f117be2f84285880f1655142e5ea8bcd17b61e4c367934514822b3c28589dd133e386475a9485189e3c0c398815d0abe22a447b88ff210e30a44cb8dc913a226d440a87d706fe0acc176450b932626cc4e586f90faa2054285837f170e1c3c5874d3b9a76210a278c80f09e14b062758dc9116d4ac627e84c689e313c43878f1d25624dca959c6530c9e04e42a18070a56313c4955c70f22ed4a9e2758de8a5232f4c6f48bd8a15319646d1c52d0c9d14fe0a08c4507ae195c0b985750d0113c678e853f0d063c4c4f6899f13ba368c1b884f117922f5c5ee8bd10d9e3ad43a583df1f6513c678989ef19ae37241b88ce31e760d841ab820725b613c41bf8b0518522c1a29fcf1d1b4614fc09f90a3a11a47da6d1c3711b46428c9d7453f8dda14fa68cceb5175d14fe78e8721022634645e48bd717ba2f449d490a32152493c8fb813900e214fc9a482071d3a30a41ef946ea49f101c74e9490a153493c8fb8141027242a44e0524f80de01ac8468a8d02823cf483550a38852113c9c54d198e420dc40898da3214647dc09c80711a3214fc9a4947d1d3a4c3479d83df13962744926c9dd132e506229fc5c10a7e4b4c8d7c4ff17c934661b88da323ee46bc68c51f7801a0f5a8d7c1410272022c854c0710a86428626384fd17c9346685082811a31428e1b88da30e4219fc089806f00d642340a090a9012609b454683d51f5a4f9c1ef82a51396274416d89dd132e081ca44947d007e428c883c4fd0bfd42a61b88da3211a0504850827103aa00541ea820707be101c7d693e7139627444ee8997237a428e8518bcb1b2e2f4a851d0a9283a4b7a850c2251e7a408400b9039209a26e41af86cf0fb244ea79ecc070119368e2148da31086113c79e50938d060054009905728a625c2819c19b206541ae009904aa06705c40604ff78a0617fa7f9d3371d5534fe69f86569f134cdc7a241fda3fa07f27a2c7b70f153c9e00b903921450bc645688f905e13c76383926d1e331c1c8bb4a8180de2a02782cd3f0c9d3bfe5db861b170d3bde78f8bb29b473cfc7d689c919ae32546d14ea787ae0f6c16882809d4b22144794e55a04a01c26d1d32b108647dc6d1910b157629dc5168fbb1795368e55f8a7b14623eec5e94d3f9e8617fa4e3c983138e25dc4e089711a4f0dcc95948b7979236945e846eb802e04fc32b4245a59646ba089cd27100a1bac122857f022622dc61d447d95062b1c5e48b0b08fa2efa693c6eb022627da688cb6f07ee2c9a62bcf09201d2fe6819807094e32f7c5ac945516dd144e9bf904a891f2c8c6b88b6a891b1ecc5fc435d808200f43024283a48a09d47478201060a4914157411385060914324857f02260d7424786a50d461a9c53885130e161c5c3019039091a2014693448d98ae123461b4c578d0205cc1eb4a71848a15fc37584e88e1b2c245e38b3f04224b6a260d24507b1123e1418805091e044c141835d048a19242bf865909921a04035816d02e61bac27487171b460f5ca2e448f850620141ae8283048a1a0c2bf81130dd63bbc27384e90d02007438b806b27460a04895870c86bb0a0c122857f0e0a1c4427442f9976a2d3c8f88b6485070d745f286a505060be4264848f0d0613046888bde89831a0c30e82e717562ec47b08bae891f136c8bb926c86db186c5c142f986ba0db408982450c92123c61b828317ca1f1c24682f90cf21304341857f09921bac274871518ae34fc5ef880d14e134fe34184c905ce2034a3f4c5790de327c25584a71e3a0434301448d8826315a1b6c245091e30dc14186a90d56218424680170f760db223ec47d1681123e1ae82450d061964264848f17ca1a9437586bb08e24b049ab882513b6325430e902f1081123e122857f0d0205cc0b6817100d60d74141801d0c921a0c32c811309922f9435286eb09d24d5c38a81ff07ae34fc2474a958f42481238ec74f1b0e137684289e086bb0a0c1228647281a1f1c5f24283a76609161ae84c3048a2014327828306ba130c27182450036044c26484dd0e3a395435586a51dfe449c03581610dd62a5438b8da310123fdc948943a9b47219c25590d710a92a5672a8f271dfd1c7626e82830d060d7426184e3048a044c54a86eb0e3a1c5c693c80926491c76264871d1d4e25a461c8f0526d130e635d8f4517b12a5634187c71b461c36264870d152a007477b822520d64c8a3e3c6a30d4e005a386c01d0e1a089426d8ef720d63a92272c5af0f8d13761ae84c30caa04e416f828309c6091408984dd09ca1aa435280171b461bac2648c390e3933768168bb489cb13741ae84c30caa04e416f82830d06138c1228113099213943758cdd0e2e349c753c39f1b55349e4b486bb26d24884a438f4509a23fca66ec0930d6a4284260801b0992) (ReplayFast.packedGroup 6 0x82c108820f006e4174040902b126225642258323077e3e8425d8c5a877710a44cf8037064e18bc1dd8c01013602745518acb091638843a783df1f662a7a1ddc99f13ba00dc8158959000e0ee41dd8d872769001e4a888f1000d1da600f91388583007c72c87cd225620841608abf14f628c45dd8bc516462c1c6d681e306fe1d1c40a89cb130e339c370856b099e308c5b5886f0ed20a147eb8c3716aa221e205883a8ed30dfc3b489a7135222a406588871aee0ce2611c1e306fe20544e589870dc2133c6d6856b13a2265c449901f13aa225c4e48c9519ce4bcc3d58c2308764bda611c37f115a269c3b4805724560c6461152f7a2ea1da44d389a9115a22a486183f509094bce0f1837f102a272c4c386e1099e27444cb8893203e0dfc40a89d1132e1f6c37c86fb139232544e58ce31086165c0c5905d1f4240ac51542c18582447e30e8bac91731a445d642c1803e396445c847b119e44e43d0862f223e0b044cb89d113e23cec80986251082418c56942c19526293c50287a11b2e081c97982c119c54bce1b08f3907020d6c56980f720250b066d285971b2e20544e589c9130e339c64a87c31b12442c0c582c11da202046008ffd019624c4501844b20564a8e1898958a23f1e841bf881519c610fc4e589d11392261c4cf8893132e32546d2911f221522e600f8fad13a2265c6cb89c9192a442c16087a127ce36942cb80371126272c4cf8ce7130e3cfc72c862f25e6342c9518a9715e62c5482e8cd10fb610c46c488f112a240ac4ac80079172001c29d872f0e661d4c84352a38582062c2cb80370f86447c5498af9115a020421b8d89114223940658a030431447e3e182c10b2e026488f8dad03c64a8a979cfad13a2265c6d284eb0f424f9c34185ff28e14bc630e86a09c4b264c4e589ed1b2e2054885820706c23892976c1e322dd4b5e5818dd316714a8e82e86e10ea223c44a884b3210e14ec62d50a9933e27746b990a918cd44ae00f8810a08b03ec7efc4fd00813f0692c83589f4b0e141c38ad2803f202c00f43bd934627c200fc3bd17be007c38792a2803f0ef400f912b179a203c5878be116ba2f6c5ef8a8b14822b3c595831506fe0fb482788151396032c06389dd19ce209c709875f0bca3e948224a698cea19cc45043bd901e0ef496b870f17062f7400f8b591fbe2c9c7e08a690c213f061f68315158e2a0c51c8361072e0e745b78aed0862345e7e08fba94d33f7c1de8b271a2e007c5ac8bdd22561ba453489ed13ba021c9cf87470cb2157c6ec90fb0a8e4ffc835933725d73a849ed4a699fbe4b5c68b8343077a2f248958bd70f2e007c5ac86e910863884420842916de1a0c75092eb14d2525c01052eb8a9e157c8bc92dd8cae059c3bc4d17877a44ac00f92d70e1e203c68b52db8dae48ca73fc3e71cfd3f7e1de8bc922562f5c3cb801f16b22d042208c1113de27b46e489dd12423a4c4078b5917ba2f5c5638a3924e22c9c9cf8c890e46021c98b91570ada1d1c0a8825b0e7e1d0c454854d11ee3f7a96bc3bd003e2d6402c880f164d4b4e077803c877b203c1de52c78da21be287cc60d0d41320e8bd8597136a37246d24b1796a62bdc5aa930b16590ef600f912b077a45dc387931f00f6141c3878c8328861ba45a98af716261e5c1bf8ce3102a1a0c4e589dd0dce1bb458b8e490c1a4dd2724ce490c01320ea2191db1e723cec4e889c9132e325460d8c8300b240c4a184c8394b62a7c5a98af7165a1e5c3ec82112312437c42086d1069a1c042fc85971905392607d80fd007a4e442a690f90a292c5e8bc855f0cb239221dec01f22564aac1de492d8c42159658b836916610ef698f83bd068601eca2094430e960dc45088a9f16a62bdc58986cf06fe20546488ce3139627449bd89dd132e062c75a8e19251e159449652a38c422e1a895c80f225547ee09b8652a257007c384912b263138e649189ef0786210c12d8e38a257007c38387092255455e1f68315078544ae03d93cea21b0dfc1c48ad4a0a7083c82946e98dd2044a63bcc77066d0ef679d89d11392265c64a914f077a2c8c5908b1119a22bca1dec3bd223e2c121dec3bd0f42304488f8af4a1272c14590911f16a5358e1f68d62803f1b9c00f504b908a21049108797290d0a8620382a107a939ce4db8e72a06747ec5ef5021a0422e12693c46908ca119c0098d26a04319ac5bc4f97a70e311278ec7bb05fe0b6a693c42908ce11a489d90212096413469390569e071aa41f449838f72216200fc80b003d142e2318461002913c61ee82db027e005200fc1131e3a13c4781850b003e157c4df8141206643e496c854713064cdc0cf925e8a17142c87c92d90a8e19347cb89839306103c1eb4f97a66e067c8354f03a29a09f46cf85470a9a1cfc0f980710f9204e499b94828a17157c81989c0803f203c2788f1d0a1643e496c86470a9e260c99b819f20424e1c00a801f0f2e424c387938c930743e496c854f0c8e151c7cb93f08a17142c78e881509e2044c2af90330dda4b742a68d9f13060224045803d007e4a8a285c4f11e3a044c4e48c950a16157c8198f03138a4b745e58bd904fa07cc2a387970dea01c4421842922553c0e0898f1d09e2142c4e48c95139627742af903325ba3c0c2a3854d04fa07cc39f86f500e21f2499b912aa067050429f8c450cae)))) (q (q (ReplayFast.packedGroup 6 0x27844ed86531b92247c08e800904d20f1a436c40522063fd460983d50a8e21b409f827b21fe005a881d0ff1b771144229906a8fef1ed42e184ff1d9d08265ee8b0b16de08243fb8b5923e219ac5d947f796162f745b791910d8e141c3e68bb30cd646648818ff500de151c2e287f70f221ed43db884120d627b409f89dd1b751fde43a87f6a20719ac5638a83147210a442289ef13da27cc6e489dd130241748c9805d185a258c71a85870f56018c5a0846308c241aa71acc010b7e0694362420997ba044c34182090a8e17142c28659286a308c32b811d10da2d6421883e711d651544ed8791123e1d0412d83c690db45340a089c084131a0c5ee919102261b1c5638a8314722ecca1a866b0d1e1a446119199220638d45ac88eb13c2279c48988971cd621b41048b409c6b3fd49158e34a20746444f789ed1b92277482e9102a4572b1c5418a390f221eb46008c2d029201c43409003188a27028ccc7631a860b028c8ca3717fa253a611c54f25611da6922922e82ff0c8c84d415da23e05fc00f815d0e3e1da46119138a1f301ec5a84c23a78a1dbc0898c229afb162c37c4c23a2fa308c6be89c9192a43e26becd7d1029308e3638061139627444c389971a1638948b68c22a2fb1dbc2a385c50cee161287cc845085218745b28c9f101a48bca1e4c238d8e208439187cd1846187487c501f8a8e17142c24a2ba45e282c9524769803e44e49e2916d0ed228ac6bec36106e60dfc1c4861d17ca2d9458e8b3715c608c47cd86a324b125764ae85be8fd71fac2914a2b82fe338c3c8815d145601b494c4a2b803e1c7c283817f0ed23f5c40a8ce30f5618340ae935b1392325442284290d8e27444cb8e251396261c68589dd1da628dc515861d163a35f45a78f7b199f19d46674fd78c3a2d923b4c17f003e057438f916d08f621d403083850f9a338c3b4879100de1dc42a385c50fef4bbc3fb82c70e8139567608e549afb105c7eb8c128ed311ec36389d1132e38944e589871a16272464a8723108a1da451b8d7c9faf0f5409c8fd68ed311ec4e8899720ba1b1c71289cb130e342c4e48c950e46344c42287691afb407c6118b288ed32774769844a82ff007c0ae86830ed205fc6be917d1fe22d4a8bec76f140a09d420990ff1fe649dc1ed4d7d8d0635f48be8ff115ed45f63b78a0504ea104c8b890ff1fe60f6c09f904c9afb45f46be8814a2fb0dfc40688ce9afb2744449917d101a35f28bec6c713a2265c71289cb130e342c341876f0c3a203403d8b1d169e4bcc502879123c943e64068b1c82ff05fc88f4a9d858230b20bfc17f2789253e3b28a9c82ff1a0c0bf881517ca0dcc1c4861d046105fe3b4801f02ba1c7c0bf837307121a0c30e8be704632cdc7d38ae282ff05fc9ad916d13a2265c82e86c71c4a272460d8c950d06141c317861d16ca253c66582310c1a43e459b8b8b145605dc58e85ff071e13fc27e925925d505fe23d887526b605fc8b6c61d156505fe4e58987146e3b4c4e8899720ba1b1c7128d0b13ba1a0c881817f0a2e18342ff8b8aa2071a3c3488c01185a19c41fd882882ff272c4c38a371da627444cb905d0d8e389468589d5112e272464a89dd0d0618bc8c9861d185a253c4218ccb0f2230040bf8489090a0b741f387f7169e1d1c3b988250cb21bd282ec20f0f5a21aa80fc429276a3fd6207922e9faf09d40384fb393aa225c4e589dd07f646644144ed393ba261c3b18ed323c1389601c80370dfd28ae36389cb130e0b0451b8d0b13a2265c4ee81e311721b8461688a1114a133c4a480091f8628ac4424dd79c621bfa4a7c6c7139232544e88997128220fc0c5886b0df200dc4a74d7d952e0dfc04c4a05986e1bd24d3c5470b090b96172917c929f165c87c48b987fe46422fcc66f22d917ce2648dd7022515a614e8e008897464c881415d82ba1f8a004c009041613e437f42c189aa1d8c36e423184221bfc1a785f903124bc20aec2c1003e08c45828bb902ba15a422585f28ad3272c4f68815108a0d841b9838908522cec5738f9b28e5112e4c389dd089505765dc862f0ad2272c0ae85f3901a2f2a2b4c683102a0dcc1c48b3b15ce3e9ca39415d945a29dc55d898713ba267c8b78efb1ae6361c14a856902ba017445089570776319c45c87a88777164c86d42318582007c38f862f0f421da41188a0515260eec42089ef1b9236942f4880d161917a642089ed133e27744f78989240a45bc77d8d8718ce15a414a815d0b22253c86d43bb901a0eea1dfc7a1102a10fc4e589d11392265c64a8da5221635f42cb84390316020445888e5129608642fb81c712b10eee34187a1161a42a44c98da509d617cc2ff8afc846339641dd880d06e61e841188683077e2a6c4d38aca84631e84420889113de08c44c48e24877f0dcc1c287a11cb2141c31785e9132627b46d2910b1f6626144c58c61077d17a64c389dd26b6112e77d85e91ae50efe2cb85f3077e0af462d8ff5097613e429d895112910efe2cb80390316020445889311296112c2fb84f9119612ec1df87329f67365c1188e25a2de4d6a4d3d0a91c490eee4068815139232544e889971b4a272c4ea88970f4210fc1dd8ce28bef165c2fb84bd09f10eee885818b0852165c4c38d0b0416084410782070f4236241dd847b134e2a6c6bbc38f06ad269e0c58597133e) (q (ReplayFast.packedGroup 6 0x1e442d4864b0f920f6c99b835717d64d8640a89c9192a4d6673c8d2aa6ab30445a04da39b4643421dfc3bf19c54d46406931ca69f3e9c5528f9b0d461a9c677531da63a2edc00f80070c3a4cb298ec01f263a001c89c932ca63b007c003931d26594d1e2688bb0a67717fc27e839726733a846c88492a4d30874934532b93be093a991c27d03a94c7688f935b09a24c5630e8bb0a61b0aa47f9530b972613445cb530388161144a0d83d6800f001c0a552859f864a1443f52f789d633fa97ac771116d05760ff81d102b94bce13881f108314bc613a83daa5df1b8464c8acc9ff3067c7fc52eb8ba63082668c3130d8e078c1b28cd125533f544c952a5a3ce04e494cc2d107ad4a5618a89ba9cdf24441a447878ede43fc3c3883b0caa0b7c954940d083a39ba931cc6113091e1e3b7854724c5106e3c3841b10754a3e00b90749fab261c6738fd512b14a361d181f7049d49de5be8e9116fd49568438d7ea47f490c41d4a89885210c42208b6f15122d028ccc11d1b7d44ae1cb8d911d420082878cb4f062a2c72544cc9f072e2a220abc157056d33161469166800f3314003871524d900263b980089fe309d48b882731381390e87f8e4300293bde00e92549c871edc9f54e35969e384c58e4cc5800e2b1638a9176953b050c329427383d609cc1574a518a9e2942511c35d01e2180250bcb5311d62da24afcb4911d62d7a45dc13d21fe39ba45bc547229921b62a3817100e11fde33589c28bd310a41ee43518a7e0d44009447d8a9e43fc7c486ea889701c420781710681072609c865682bb02142a38742810b4a540384009881a0c0c13a81f7055d001e00f815d17922efc58580090e8e001c3b78bd10f42021442089ef131237842df4085800e00243c38c3719c2057434185e90272194a003c15d17ba007c5df862f000e057400487cd1d82007c38f8bc9177e2c2c5ee808502921d1c3638ac7150628e42838bb31b1a19ac8cc8d4313c2276c4f28c2d1b9232544c0895f20ba344c225408582921d1c3638ac7150628e45d9868f0d2236348cc8d4313c230b46e4905d180100260ae80090bd205745e481c917a21e8458580851122210410889ef1682372445b84eb17662f9430f8bf715d90a0e4af8e34810b05740e48bd100122c2c5e48683050621bc205880d10762c9c61b8305286a4a343008b4101b633441b2821101090a0e341801f02ba2f240e48bd10f422efc5858b6f00c63bdc5a041c9803e1c7c004811322fa05740e4886f193e203441d90ff164e30dc02c82828393057400f871f001207245858bbf16de11f45ac8cc50b7f2034593447d803e1c7c0ae8009022645f441083b9101a2c9c2df847d1456067c23090ff20d516fe0ae8009003e1c7c089917d101a2c9c1dc882108fa16fc515447d9616048c5df81e316de2f245a0903308fa084418991311222339c2f6833883931a0ca1a87f7022645f40e4886f193e203441d807b186e0a0e1418b5883931a0ca1a8113184607242f4cff116b10726502841304ea45c44e08e8f200616fc1ed813f21e100260ae801f177e18bc5ee8009000f001c5e48bd10f422b1c51c85e91082372c45b4007803e2efc5ee8bd10e9e2c2c5e4800716de21b45ac81c9164e4fec6f041c98d0628e45418ac717922f440e48b410f420e3c854899313da365c721910a90db1a0c51c8a83158e2f245858bd103921e8436383b921522f445e48ac71506264c4f688b7251e442c2cb8a1683931d3c3638cd11326261c4ee89cd1df60b046b984cf0cea288a003c01f177e2f745e8874f17921e849058b59000e37845fe8c0c800f007c5df8bdd0d0618bc1dc800710da2e52003cbc9177e2f443d0806317ba46443638ac7150628e434e869f0b9a001c21c8c0111e222ec13387db039226f44c948bb8e9e1cc491f89a107f6262454e400797922f443d08bbf0d8e2b1c54192f5221613544f789ed1b92234c4cf8d97251e1f6c0038c0090db2f245e887a1215217fc4c984eb116d16fe231846120d615343da93ad0e8113ce0a0853f19720f74353827b0025112e60085bf21861b12004c00922550f1e8a68e8f0a8e4912141cdbb050508264f08fbb0872112a066c7ab09ee1be2004c15d17ba007c0898bbf17922c2c38f8209176621b45ac83c7158a2f946a186c7233219ac1938ac7150628e428385f118461a9c351906b0f6e4fac4e080a924ee27bc4f689671b922774682805d11162294450894d117600243d587db09e500263638009110a3f0c267861f019a17ba93bc8451de610a45a0838f1d412b165d98ac50c122e52562cbb31a861b1c8cc85070be21fdc93b8ac50f56344c4f78dc91ba621ac5a082071aed2b165d98d430d8e46645638a39253227bc4f689dd1a0a0174450894d15894a665d98ef31e3f3c7c5a052778be22ecc5638a39085221144f789ed1b922774682805d1142253456287ab1ba649645a04ac59b922ecc5418a3900123f0c4698f1f28290f1e0ae8bc9003e2efc5858bdd0e3e1b1c1048bb31a8621b45ac9199158e2a0c51c85070d0650d4346868f0d222b141e3806d0a8e195c2e58600958b1a3c5638a83147210a441f8ac5088227845a08dc9071e48ae4359103840e0d5a1e3c6c7078e1eb466f905c878f3004458894b078d350e51b87651a850f1e4788723185a052468283f10d02) (ReplayFast.packedGroup 6 0x1cf413e8f970a9e51e21dac0070f664b9413a929682bb001c40687b302ba2a0443483b50e7e1cf432388590826480a20fc869194a0d0425481ff0827117c72143b588aa21643248c1282bb05748bb42f581e200f20aeca81000e1ecc38a82f502ba104c0b8817321fe1cfc39e8e010c8e0d041da8e03264e480a0aec7151502001c0ae841300da059c0b9844b19ee0ed2209ca8125ca001a17ac7151502001c3d982f50e7e1cf49728e010c8e05c40b983411c060e4c99b88d70c022f921dfcb6511d62d3a118c8150c3a2f946ee86a504610bd654080070f663e2487f873f0e7a4b9413e86470a9e192c0b891f7056a0d442348512856b1a9451142af996a488a04ac997136e1e6c43582b50fad001e003814a803f031c6104007803e4b8404a800727a90a1686d895511fd058e3638c7118421b72077c5cd04810256003803f8c4a18745714007a63a007c00387190e36011c01f83ad02c62f245eb8797012a2f443a482af0d0650d41428fa701de2d048858c1108522d6420582f50c9e14b479090d1134226246e485f285eb30dc41b8301094d0abe3a48f13112233044f7820705ba0aba142c2850226001c0b18bd7012a2f443a48bc90f2e007c38d8719008e03bc74886830c9e14b479090d10a464b044d04285800e058c5eb809517a21d245e4801f0e361c6498e803f075a011c33b8c37193e0c0414292d11e2622444f78207055f2624725824e850b044c3a48797008e03bc2098e9103ae1a0c157824f1f4e092e16781d30455025604a8be484833d7c7c14095803e001c38d8719263a00fc1d68047012a007c003871902c62f5c5e4871b263a00fc1d6804726a2044c120824b050a26146ec8c751e4236e46814285800e007c38d8719263a4d4401f81631792044c1208c2317ae1e5c1d680471bb243ec79085470be64ffc4cb906b13e23fcc99b8b591f364d52120cc2317ae1e5c1d680470cee30dc64f830104e63fc44e08b5901e2045c08c8ea3036232e400985c9051a148c5a084eb1822372c68141638482447a04ac77b183219e40d9811b0232058c04a424b8816327c20e85470caa4efc2e581168483001c00f871b0e324d4480c824117ca011c082861d0f2e2ebc58e87491c7203bc40a8e9106d21a0c1184241803e001c38c931d007e090400f80070e361c6498e803f075a011c12582850ef630640d9811b0232058c5f280959972172432a865308460252142c24b2032007c003871b0e3200fc02393510226157c6ec90fb1e42151c29184eb0a0a340c9ff899713a220541d6861d050a2c7483a8369266e4194679424b803e001c38d931d007e19dc61b877d060209cc0898be52032007c003871b0e3200fc02393511846092c40a8285875a011c082861d13862c740788369023233cc11881b11989092e4e589d1130e265c68185f309d617242d085fe8483327c02f86770a8e044c054c5850b824b6201fc00701522f5c01f8bd10e922f241b8801f0e321c6c02380ef1d22442c34194351f4e40ca054c007003e1c6c38c9351007e396488f822d0a0e02a40238fe11fae384471c87490fc502a61b88ac314fe2f1c5b68b25179e0dec1df403fa6a24c7400f80070e3608b438c8723007e2f245eb8b6f01520f7c1258c350481092e3cb86c7164e2a0c51c8b5908620c5471089ef13da24246e488d3124233ec68184bd26ee0f0c05b81c50576222447288f70432407456642418226490c33b8547116e269c8b18517098e2702054c007007e2f5c5e487970d8e2dbc9a88b27158e2a0c98e887901521d1c60c81490cf23b245ac83151c4227bc4c488d318e24bac36e40a9800e2f5c5e487970d8e2dbc9a88b27150628e4391931d003e1c6c089883b186e19e4515828505ea157c5ac827308620f8418a8e21049627044f68dc911a602a44908cfb1a0612f41e181c505763db2077c9ef13e226246e489b718fd00fe98e8e871072001c80c8e8707be03bc00f87190e36011c9a8931d0c5e044c2af8dd91e42151c92182410f2e4d6401f9361083e05ac0b78ecaa6c30aa4152824ea6b3011c1b08815139627444c389970be5090655d8a7716d22c84a1c8b5306f60c5440a904f139627240658ce71242325471082411089406600393149d0f03bc98e800710f220ec3a39315223e007c00387190e36011c9a88e39102a3a1c1b08beb1f3603dc66191f319753b2609c8ec923cd3a1e6378e11288938e63cb89cb13a2261c4db899718ff1f542d985f293b3325482545f38d8e1e5c2f98c7e88271b1c3cb8c71130a261c63a89b30df23a1c3ea4241999622ba077d351263a007c00387190e3630dc33c877d04822764209829f054a30940778361073a20544e48c951c724d62077d315008e093c10380ef13de372466b8cfb102a39265b4837b164103be71c803f16d238845a9403f840e011c21f8beb043e00fc5f280ef02323a840c88cba9c7338e498a49d98482001c98e8c370efa19e400f87190e36011c9a88a2b262a38e417a8273055e27641278361073a4d824ecc007263a28ac61b877d0226157c167822b274639245f242f58efa276417a92190e8616a43e44e398f2240343cb903124322d4c1bd825b07c20c5480c4a2b986e1df433b93b11455092e21883e1062a38e2120c007263a30dc3be867926a2007c38d89df0482092c15492190e86))) (q (q (ReplayFast.packedGroup 6 0x21725f5c2311d15144e236885c8287044c042814310161c6a159c16500e1050e08980070286218c2894143800e050c3df87bd02262034159865322f2193c08e85470e6a1cec71d8beb1c7a36e48f98243106a215a6dcc8151396248482b8f871b7236fa121c133027a01c412180889a4f180469390389c7b483469394509c7738ec8b580132072449c1af884d107538ee8f9819522e50ace08980071066144a0bcc483090a0acc0bc900a98fb31f40974e39966e380e30f8ad68e4b218c42941438226001c429885d106620c4392865322f2305c8f9873f0a8e501c9f581429c033d8c58f4db99f0e10ac89d4b179c26513a089c113010a001c58b8db90dda38043908e030f8a3c6c5f286011b9600f427e93b69c0737745f24e01a556044a6eec5ad242d376e36884d69b9702fc71e86570aea194a6dccb1702261ba400387bd0f7e45dc38786ed17ca03e661186012072065407c80fd007a195c114873b03a9368ea128b18986730cc7938a811a4d30ce0038f27046251342a7917925ba3bda58bd35b000e0214562811322ee1c3c6198b17101e3cec46789cb13a20fb49264cc589fe4eda58bcb1716a62d5c3c98b54986745dc0428be5186613fc86e8ece9867001c4298c3310f51b9e2a686e70e79317e3678f0098673a2c6198600958b4c1c42e4a6d958a215a2f9c54d14d9044e08985f2958b0b64118860118be485c81c495f8322066c08c4495a602209441491a70eb20f9c5b64113a6b602146628789022639644af87190e36125488f87910d76437456289a113c2209432c9457258a368c3f54ac59b921be4562803e998b257c0038cc50f7e33da693c653032a180267bc03f17ca33ce9408600998b02144af8494996f2f1c5dc940f1c7532d69879413167d32962a3929e892b21ec38c871b000e217422e845f092a40e4300493b8c024edc2e584fd127531fe22f885c98f7117442e424383d607541218272986b117422f91b48c330c04252449590f6117c4269307092a126430c4c3388ba08c481c4ac5808e36e24afcbe5010a46f438c4619a39e186241cc95f1791021641c808517661c1c1b64a5988d214fc0444a2ba81e285a4e1c66b2895269e2ba865691cb3ed457948399e3202160038085134e20e44728e5b08ce49ca472c86110ae119c23488e49073001ca0880071c06021400389a708ce11a48358f03000e02144d3846708d241ac3dc8bdd17922efc3f28bb321fe2f443a7808310722e0a206c40d25e5269e4d3800710c205745f249a7810a001c4e18869134e001c4e18869010a288e22f845d11c9271e18d83ed22b5271676090fe938702145e480070a261f844e18e8b17c9270e5ee8b5916de0f9c5d9866b10522784489884f0c362e0c38a8b0b1cd63c7a4d3ce031cb625be3dd885492bf39ac5a048e59e0641aa46bc46b20d50216003808510d2144a45dc7bb2279021600380850a25214600a801712e50576352815c810b001ca0880070fc202148bb883997ca311c745860108ce46f481c47eba3de2f4a0aec15d0c023c0c70187bb27551df62e69294810b02142f9c513000d147e3dd851788d62152289cbe5276e1a942ab860084631a948f14085810a001c430823113962774271935a846308c48bb44e38a3e50ec96291ef0e9e45fc90d8b648463189438a82308833119c796808a84ff4ccc4134085800e1ecc2898084828709fc0a143cf8a9e138a100cc7b079d02165628085000e1c7c10084190f6621a42098e430be63bdc50f8f0310aa10a422e85168be71ecc43484131c8640942e18a1f10aa10a422e80170a2d106656480068403021400387b31f5a272c4ee8ce7040210642f98c3722421cfc8f98e43240517ce0428810883302147d689cb13ba339c100871f0226001c20c886122fa30dc91f4419810a3eb44e589dd19ce080400387b30be64b9409c84190d521df400388390832376c35586a91e7e1ecc3f583df0e7e09ec00b9057209a25cc5138a589073390c23494828fd7001c20c86a90d56376c42783d504f6005c8da90571f0e1fdc6b845f3800e1ecc76f85f31e061df669388548be7001c2f9806d25c917ce003807102721064427922e8833001c7018cb71a4d080600387b300d6400c2f9820110c23c0c42988550d561064323883b053e30ca20cd38f20ae005c7c38013241a454c52e89728403001c2f987b32006080421084191e06214c42a86ab1ff6005c00983b48833001c54085f308421ecc8018201083209bc3be86a90d5646d400b93de8efb45e470183b51ed63b6a2f9c0070f66479228bc013138d021600387b3010a144e3f2815d17c9112e22e8f1c883f2e14810895e82bb1a944294085800e1ecc04288690826390c562815c8827117c355885882bb001c042811302ba1c7c80f84170896107c0248ac900d63bdc3d984130e7d107e03583a501aa06cc20f444b810a044c0ae871f203e001c43487b31caa145c9304413a406112a042c41300d6001c3d9873f010a3bdc036815d0a26390c35593e90ca5144e13f94110ca5104e209803e8897001c70188551d163c3c3f54413958a001c3d9811302ba1c7c80f807120060414042880d0462272c4ee90ff0e7a21442a78413076b27143fb83b4882722ec00986ab0ca50ed64b788eb139d02160ae80070f660ed4036806b02723fd404290ef08d2) (ReplayFast.packedGroup 6 0x215c42987bd18691cee5848b3f196a423a392c86710ae214c22e845f0f7a004c428471997262e2c5ba875901051c169af8c268ddb219c6a946e9a8ce2d5a373c60b171918462e68afc87230e44300415d817a057469b87130e2220242c4c07b0ac72d3c30d8b488a27202405e44b799ea1e849d0415d817a1c14388815d17722eb45e28b7d17961d3c269847fa4362ff477a415d82ba02f4389847f0a262d6a23fc0bd0e0a0574389847f0a262d4223fc0bd0e260574388847f0a262d2223fc0bd0e2605743888f8b09a611fc25b8b550a27202403d44b78e9e1e84718920888ff02f4382815d16ba3c1c77e8bb7131619ac4f1882d07da0972210c60b1721104e26992fc8747378412e43918bfe3d0c0f9430f97321e845c842b5862a0972142cb7f0f422e1a121cf7d1785057605e886502ba1c447c5423198aa41aa09ed2870825044e1b28b2681f340246c540bd810a044c5eb80f917a204f45ee874b017a2f245f2860103e614b462f89a313c6203c93841f38c9e3b0c32b417fa15e36ca09ec80b017903e605e880b017a0214003813d02fe1c845f287bf0f7a1ba437680f882ff001c089813d0f7a1efc05e870f170618443878c32827b044c05e813d000e1b9c0bf8c7f20d505fe63d8006827b02f40898085000e05fc3de87bf20d608c48bc86530c9e04f409985470e6a1cec4e0807103e6203c2108243061d08c60038085022602f45ee817f0f7a1efc835879116b22dbc1f38bd717922b1c5418a390cb220a44f089e313b624246e489b7231608c45ca85cd050a2c2c4078e7f0fb62c9c3af8377062a3ff419b89bb114a031c368888484630214003823110f6215a0bfc08502fd0a16387931a82ff492c00340bd82262f2404280070e360e440bf80bd02262efc0428bd702fe2f443a48b59072211ec15a879117921b1c38d822d000e18bc4318e1b14da2d045ca831b0b9a26ec4699041119641dc4c289b1134213dc04a84d518e21f5c62f828f050905fe1c882b50226001c3de87bf20d6117c0bf818f90c6215a0bfc391000e044c15a87bd0f7e41ac22f81770f222f245df86c7010a1c6c5ac8bd7158e28e45ee875902fe45e4329864f027a04cc0ca85470e6a2704300917300e206ec5ca8b4106020c6c13983df104e27844f18dc908fe234a0bfc113177e02145eb8bdd0eb22d6415a80070f7a1efc835817707221e445e486c70e362b1c51c8659104a27844f18dc9136e1f5c16e84b7164e0e8c0c78b951c96025437c832102fd063e22f8601150206540c7800d094912de0428bd70eb220945e489e1131233240bb831503ba12dc30080f527a912de3ac882513c237244f18bc90d8e2b1c51c8b95225a11fe04a86f90bb2426a1c8c113010a0e443178bd716b21c6c1168b6f0a262ecc5df8bd10e920ad43c88bc9150628e425b86530c9e047429685a918be1f144d089a5133e0ac44c48909120626cc63887d70faa0a3c2df8dbf085e11fc7fe8d3c896f18bc089808517ae2d6438d822d16de0e4428986790cee001c15a893b0e310e461c8880d02262dbc15a80070f7e1ef48358b2717ca044c5ac860101ea03f45768bb3168211c621586d48723044c15a872316de2f245df86c7010a1c6c5ac8bd717ba1d648bf83e713c2276c0a18989123e332436e84b7000e1efc3de906b08da2f245df8dc90f2220441c8922a856b044c042871b000e0ad42c48725179202f65ee847b177e2f5c5e887490f262d64116862f215226cc3eb82dd08e21964329864f0a5a319c4d089a31312278c66492711d6a075c1d183df068202f422f818d094911c65eb8bd10f262efc3a487d70faa2f742388e190ac627844f189891346332462f8c69051e349a00fc0cb003d1626003808502262d643178bd70e3608b415a8b6f0a2639445df8bd10e922f242c486530c9e04742968c5f134a240c6df85be8b13044c317808517ae2d6438d822d056a2dbc7678513977e2f443a48bc90f261b1c5638a8314722f748bf83e71bf227844f194951c2a050c1748989136e268c1328cc90faa317c2b184b50b12436c4ab88e100ba223400581e7085e047c18c927a856b001c75287251d4a203408980071db6305c3298b6f16b2144c5a0842b063604748bc8bb317922efc3638ac715062c9c5fa83e10daa2bb446b86c717d6180415a93eb01b6172c3a3834b029224444c38ce70dba31c400f833691af392c49183c48a27144c46b4edb9d4a3b3e003883310a53a960898bbf010a2f5c5ee875916b2001c42e8ea5182e194c562811d032e2d0472a906b08ba2dba752c85d177e2f5c5ee875916b21c8c5e486c70cb2329441293930be627844f189db158a262448f8cc9012a3a945b78ec988ba117c8354ea587ce12da743c66b22b9395618d83e722fe10ac93c48d791ae217225bca8314722d0418d842b078a0f0c46981bf203a12dc05b8ea49c973ffc5ca414385c61e6c6fc41138226202c0a14e3d9b662c523becb05160e1b3c57e877d15e538ee2d485529a4f16241318285850a0bb20a1c0850286349c38c8e3d0ca6193c2d48e3a92772f946ee893a9c7b349c089800717ca20cc5364d27810a1c640a18113000e214c42e88631066194c3278d2708de38ee5f286010b9601b42ff84fd0aa5349e003811310a620cc04287191b722f948df8d2688df02442374db988d6)) (q (ReplayFast.packedGroup 6 0x18041b180db1f76244c6c74a6186f2345a25cc4b91f75253e2698d9c84a702fc5d68bb717561b1c3f78b65176a2d3c5598a6f144a2e2c2e68809163a43c47af88d313da27849d091110c664abc8c9894f0f5a1a7c12945e7863625644888c3e817f1fbc4048a61017e2d4c5e58bcd281e2da4a1c8a1716420c544bc89dd15ce3e9c59d8363195905865b98beb165502fe53088090fde0be405f8b5b17c22dc49da8b29062a1b545778fa716860d8c65686531242466205fca6110121fbc17c80bd0cd6512c4f08989103e18042ff825d0ca627dc32783911d4602fc2e58195098a16941ae806d029205842a98e430bce1d1c3f38b511bc214ac30f8af7008e2b62530c7ef14c23486a078e7694c320243f78a6116b62f045f08b9725ce2dc459486c7196717343198f5f13d9298640487ef05f202f4530881f0cd6512c7c589db192a247c12e93a1096e194c4fb864f23a21e448bc811d0a9a0c549f6850504b614843f3873e94c32d745b98bc3202e2cac18a866b1ae21b1c85348f596be35b45b547ef90121fbc1b083af07360ec46938bb517562d3c5db8b1d16022cdc9848a61088232cc79a48af8c0241a432947ef90e20efe05e881e85f322bc43886590c5e23d43f78bb514de2acc5d58b4f176e2d9417c83bf0d8e0f9c21894550b3627844ed87ad123e348440490f09a430f1446981850b9a1a8247ac65917962f345b494391cee09748ef86011f4e036c7208b3a8fdf22bc4388659017a1fbc404881904ba0e442ff8601237a13f40f985750aa61a040a4817102da179c5ad8b4728960fdc4f089090c3e2b647d38ecb165a4bec56645e780f60c54765881d0bce2f845f58b728bcf1b1c74b8f091c6a3c2436383150e4618bca25934113c2276c12d88d3192a247c2e98eb91cf2348409787910f5a231c39f88f50e8e40742f34e978c0203ec07e835d27b611d46778e4308520bf4128874703ae179c71ad1ad16e1179e18a944b266644b44f0898912121b8c2f3833a8fdf22bc4388a810cb202f4404881913ee474471a807b1f16011c84e85270b861fbc2828259003a080a71ac81d0d8e38d45f08b7315e22cac73fc31512f138d671a83151d9d38d658c8b291cfe2c525f5c97915e122be5f5825d1012196405e881f06c222bc84983b318f922be05e881f06c219643178edb0c02036c0f985750d0205241008bb514de2acc5a78bb716ca38d417c9333086251544f089db0b36242448f88ae84030d84317820116b62d1ca2583f713c2242430f8ad91f4e0ecc8ed8e97066908061b0807b07660e7c40e86c704022f845b98b45201e390276dcedb1def3bdc03d91d09def0ecc95d4edb976a2eac5c590f11c6a1b1c2e690a69d9f3e3c743d44b13c2234c2e6915116c12fae12e8809017a207c1d7839b0762424c74385ff09d601ec5a88e9715ee2b6459686c717d53a1e6938d3498fb2d4c5e58bcd175a2da4a1c8ae7142e28ec82f42019e1208045778b710daa2ca2100cf0923b6512c99989e113b6279c48488d3192a247c44b85d322163ae442183c3078a426410087ad203a3ff463e4e7f8d1a47c273bcb5317962f3497191f116d1399e5d58bb7163a2c045d78cd1166d394671e8e510d0138f62c18e3c9ca305cc0b684ae9c7b15ec3fd4d35a57a2e2a693c07b1873187c56c4a6d971a2c645b08afd21062e420aece3d15e502f605e880502b92696910931090a351a4693481d96ce2d4458f8bc317562b9421886d48a272e1c8af8bb684ff2e443048bae82bb02f4403827f0a262c8440e8bcb16a605745e380bd281e384c4f08909126a1c5c5be839110a124d65dc8b21160a518c53c86ed06ca2cea428c60b171d207613f8b530a2602f45d6807b0e2e24d213fc0bd100e09fa39dd039002605a2392c1dd02f109fe289815d017a29b440e872507221c5c30080db0bfe155c4338d350e7609fc4d28bbc8e7739dc5ad427f9a6a476c8918c390eb209fc4f0898912263784a328af48e4b144c40e91db14da057405e8f8b0e2e1c945ad8bd917822c345cb8b43165217341b282110e7621445b88fcf1ccd1cee7a08bd28e4b02f438b91db0e762ef45818b39171a173486c8bbb0e4a269239dc0bd0e2e448c8ed873b1ca2214c3c88e7e9ca3219c7284e7f8eb21b1c38b8e7f16322bf44e38b329cff17344ac89930df63a1c984473b8d8e2d5c767873b10ce36ba40eca6d017a144c0ae86ed103a39fa767c6c716ae4c3c5848b2516da0c548db481d817a0e4430080fb01fa17fc27f84fd0aae40e41ae881d08d6419273fcf8b1f2239fc761cbab1d4b18245c64e7f8e2e30e43ac8e5128762bdc5a38b13210a278465f4e518eb21c5c13f89e11ca239ce58c83152339394636385cd11a618248784c3996ae2c24a2b8b2516da078c1bb823694db02f4536871707223e2a470c8e12706515c61c84d1258937e636384d1170e2aa45db4cf59a4e4c7c3748cf521962f0a693d44317b533d626893c691c31aec9c18c39104a23844f18bbd16f62eac7398bba996b0b541154c7f97b21e5c5f04c7b977a1e5c5e14c7996b62f845da8aef16e22ca49da86d4986b182c5cb4c338b061e3a5f5c0c918f129b6289815d26492696a2f8b50927750245e1490386e21e4c5ea48e1a70613448dc47058eb213445c3870516e5235e79588248dd31ba45ae485190ce) (ReplayFast.packedGroup 6 0x3be68c900b01de20145ad88070dd103be68c900b0d0620142e680ef1ffe2ec47b68bb681df31fc0774d19a8b6402c35486ab10ce4aec1d88d1924a6117442a82cd0f7e129c1ef880517222e4c5c58b97257e1d2c4168e6b13c2177c40389890dba2e3268cc8050b9a0c54433901f17622ed494783ed08ba26ec42a89db0f7e346280fcfff0149406622e91baa0174aec7c5900987623efa801d28f0c12494a7ffc5cd1cd53fc622e8fc590ca25ba7dac0470e2e3cc435a819d03263ba2743c5e5066d26b63c98c3e8efb004c00b801513590e9e7c183a70efa32ce4028b5a915f1db499b477d9f060e9c341877d100a2dc45cb8cb317c11df67c180a5074f516c1d38807062a46a43be930f0b9a2e343ac85df26e11df618a8e6b13762ec45d589db181d18462be85c8874f516c3418315074e18442e688d31cd627bc5b28633176d184641092bf173247c45b043a7874e1aa435588650f662154403877d115e1734a128b8b16c22e344f0861b12122dd452e8eeb0c2122be18a89bb1cd6276c4828b65251e2eac9578a5d05961d1c58087130fe51df618a8821064e1df42e692bf1d0e2e2a3bec32726660c544dd8e6b120a22ba1d3c31510421df41d3880709c51df64038865062a208419384e313c2276c48488d30b9a2e4495f8b8b16c22e343a78e8714ba020c3be8eeb16e907e618081f91ccd3e5e4d188ca9f1f137c038442f885e36fa7c1c0bf17c91e162e287849edb1e5c1204f6b8eba07946384a6187ee29827b1cc89228d3c761938f1c9b6b00646da4f5f8d4e459a79dc5cf21cd00b618c802c92071f34481435182820d42055c03701553cae17d93029e3b0c549a049f98dca27e2178c09d05e13c6601390c48ddf11443774f09832a4daa780c017221d30c639c8c309dfb0c9c84f42138da6084a77bc6a524293b6e205922c95230c545484d8f8626363a016c5d300593b3e1c9934e8f0f21bc3c344198f7e1062752c30125193a5e18a93ec9cff4ca48bc4c578772315a20dc86f08350eee2ae83ba97eb0c9c5fa4e79812647fa73bc55d21b5130e26191289ce70ab48a14e6b862a19ac8538e129ccf0eb48cd4e418136027424542138f36084c37d4e3b8f3627f437d4e358f3230026b7c7a5042e4c4a690c76d21fd345e853944a817f201405f4cc7975a2f1c5e28c3f16f931f672c895898cf180482285fe98bb2bc459586d516e530fe3a4915e95af399c5d640bf900e02fa54ecb371cd62c02532c2651afd24d65b98b2b17c22d745db8e7f15e122be5b28fb115c51c9e1d9881e896f1b3c85343bfa81a425c3a143a793c2276c64a84b7202e44945ea42b590122c92129c3b1103d02fe05f80a5017e0ad4433885708521bb412983bf06c20e9c1d783b122461c9ca2b940f258a19ac91d8759163a271c5804727a246476c5328a8513c224244898935198e3cd41088af315a60fb46b743bf817e0ad443383be856b0ad405280be8bcf279c44b8cec856b202412980bf061a0ad21d5cb53175a2da45908e7f15cd0ad612982b517562eb45d88b6521e22e2c58e86c70b9a429c60742b584a602f415a8b5316d232dc5908b8f13c20c544bc860b12122b9c5be820128c50ad615a86c71d490ad612980bd07560ad48e843ab8cd6512c4f088d3260a17345c68e7316321c641008e86872b0c6c8488e6a84a702fc62e87bb0f2234dc72c88651e06215c40480a504a6065c0cd845f08da195c32991db0a5a15d471d84c5191e138c4f089e311a6268c2e68b8d18ce2e42129c013002e145471d806d0aea2a7205fc0bf04a618b41ca87271a410e5631687ef07562d6c5f08b71276a0e5467a88af16510e561ca83a928d50eae31687ef0dd20eac67a839f0766476c4d2881d09a205821d5c361072a0ea41d585e684a702f405f87ef04a621dc40f47ef976a2eac5d69347176d18b61d383af2649094e12980bf10120be484987ef23b90be63048b8e84a702fc404932504a62f0463f8b290d8e02fc5ad80ef0fde40b2077cbe1172e4b9c0774253817e202499280bd0dd2094c3f7862d15e22f6c5e18b2b01921d646fc831515220be41b38b448c5b02fc374866b0c5a29943cb8a8509a234e449d4a65a3b62c9459f8aeb27fa0fb41b38fc48fdf02f410083908c5b02fc9928fa705f23e7c6fc862c85f318042ff933b01fa13fc27e8457221d094e7c592bb0403011c4fb90dd0a5502fe17c87ef017e094c3938201176a28945378ab3169e2edc5b2843107ce299458e90f100f629841d98ae294cb2edc5b2839507522cdc5808e6b21722442393c36117962f34a079439142e31f44ee8fa70756476c6568b3a8403094c05f87ef04022d6c5e08be116e24ed43938b29263e22be36a83b315dd1c9e3638b5b072a0ea45a18b0d1cd6084448a89971bad080612980bf0fde0be44578201265e187c1d98af0840319aca2589e7112e278448983610c02036c1008b1516261c9c5008a64915f0e541d588ae8bcf19ac2f38b73168a518458745e78cd6452c47589e113ce244c44b872715ae39ac5694253817e0d843f78d2104a62ed45128a6f15662eac5a78bb716ca2e2c36384310b9a179c58e90f117d7234c7dd45e7872a0eac59b85e715c5094e77b83ab257502fe3f780bf176a28945378ab3169e2edc5b283e70862094c4048b1d21e229845718fa7166e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xec09e8807146e18240078ad6946f3ffc01d813d019a3e2c227839b06b20d5c8048ecd21460f748468eef1c1903367ff803b027a201c3e68805116e3b5c2e3825d08f617343048a6f17562edc5da8b3716024c24363831303c60d944ac88cb11ce24444c9898b0199171e4028871060e1c4c1d78eb11ca2072437a865300de01ac3b98407027e3e243fd84af1c1e171c8c781b4819b417451b82350692033422482f0916f00ec7ff844f07360d5c1ac876900da01bc3b888b7253643d494587131d622f8a09ec809100e00ec7ff83b920ae4114433845510ae04f442a86a90f2245ac55a88050d7618245d68b1d14de2acc5d58bb1176a2cdc8f48d3316f22c0477592baa0af201c01d8fff100a411443382f9083241363558609251d411640288070c121fba55ac39b156900ee404803a9d872f8485d8ec2a04b2ee45b38b03178251b45dd4fb59f6a2ef2810c31f11093ed65dc8bab178246ac5bd499193222f3279ed33f1785395e13e8e57252e1ed400a813f07b64bd42074ec397962dc45e08be1161a018c5a14ea787be37da72bc7b704f64a5a726d46b17c13166652807098671e3c6198c589c0f153c6ec855f281a4e8c4fb4df3859e09426acc40f00e204e4753499196e62f845ed8bd5168a2c3c9a2890325fe26446d94d259902219478186ab24a51c6620c90f70e32494a68cce0f2072393489d4ca3a11a0a0227ac4f5258d31ee44d88a1008a077c11e4c6586260d8c68c81008d571aac603c46910ad2fae18988d28077201c402803a85c70b8c3eb403b8076433a52cc4690e31106620c814121dd1c6609f9483011e1aac52c853b8a9e1baa20cc7bf04f610642a7874485f31aa487b854d0f7a305432b8a8118660f4c3a0403b9f2200ec29d87ef25aa19ac17c8bb916ce4b2c63d85d79be635c217cc2f90c124c2a29dc03b0bae3b0c7ff86a913ee4374317853b17d64afc5c78b8b17261c646b8875913c2421430f8afd15be1c5c100453b8b0e2da45b28a1514be46a45b686c70cd60c5c18c83130eb235ac59792af099e119487189e113c6002c92887911312268c4ab853b16d52fae3048bad17621b1c5f58c0f08ca438c4f088570f2216b46e488170a4234922ebcec30076175c95f8b8f17162d845c987191ae21b1c3ac89e113c635ac8428989136e132457e8cc90c3e1c5c0eb8adf008e0ecc12c90cd0a55175e76b803b1ffe395c5f584650c122ec43ac8c0f13c24214580839f156a0d6411085d697d71b1c2e6860917622cdc60789d78626429a38eca811865176623387bf0f15175e81c86ab0fed039e6e489130626039c46985d70bb2426c44286f90f3222c2187c313086e0d8c0808ebb0696210c66580b31eb10916422884108521e447964101862610dc1b18bea80773ffc402825d0076040404982450d0616bc96a830f257e2e3c5c58b61171a2e5c6b889db192a187c69788451d222b7c599842917220e841ab8f2d21fe08943a38fb501062dd2187c80504ba00ec122810125aa169c3418fff061e271487f81390e8e195476f83d708523e4426ecd59255d0c3e6518ed71c0e395c1fb8609175e3a4469c8d86848b0404402803b04ba3ffc4fb824503924b5426e92bf171e2e2c5b08b8d172e2e446b8830f0e9e27844ed8c650106262464a852d16ea378430f910b0cae301c57e8adf0852050438e89d689bb201401d81011ffe072496a824519463b5c26e8e578c122d9226ec25d1c0e1df426e8f8a8efb19648f7864f0f4214b463244dd84ba20147ff89f71ae2276c64a860f277a10a429f860909ba3cf4571871d876636420e4c54d03922712122c10101260244402803b04ba3ffc23b90a30272271472c8245176e405c5f08b451e0e19ac189912c820300ec4028fff02021ad47778ce9033206740cf8edf07ba423432a842700da05bc060877c8203201401d825d1ffe1fdc72b92d52006118478790a302023e4426ec71d257e2d845c68b9115fa35c43a784dc8e3b3b5c38e8e0796ce4b2c9628bbb1c0e3a4238ec60916ca2ebc58083f70e39395e7ff88050fee00ec12e8e5720063c3c122c2451f21328e3048bb4848b091495f8b8f16c22ccc6b8830f086e328a122c5cd048a0c4c3048b369e1f3e243b98ec10dea3b7c95242459cb226ec4ac89db13da4abc122874f0fd6123a72bc03b25a925ce4b98082836f06dc0b592a4944f2dcc5a2836306260fdc5e18bcd161e4d2c72b89738e8e3e223fbc08f027e194c32b85751dbe2a0434083db02e20d443bec77d0aa60074140477d8a9e09f4044403b84ba3ffc6408865014a3c0c3fb86ab0026005c00a925300763c3c305877d0e2246c23fbc8651902215c69b913308d23964009801724a6289c4b989b90fee17343a7912ca03f4c2c5c64f53a7ee2d0a72dd3f516cd288e18d8f5292df21a45118f031cb63b244b74a2390d2288c42b4fff9ffe2f92805c25904aa0b241154fff81de09727e2c46b1f893e0e8bf92ac8a7743446c4853a81df03bc5f24f6d873a49aa7abc3af1d09346605590c68e4f1c4c39340ef81de34645c78ed78c122eb2758c871075e0c1c76b86b5033e3ac2736cb912032494a6d1c8071719346636388071d850e9e3fc8e6d0fe503be0778b8f16a62eb47ff8805179503be7c18683064e0e9c8058d1901de2e645c98797108227b44ee8da31ead) (q (ReplayFast.packedGroup 6 0x2ce24b4ca3d246e2dc45a18acb150e42ec5e9843706260d8c51b8cad1faa256410a898719ce07947e18d892209123e247921b12d22d9a517c713100a00ec409825d134a1a0c35186a7186628bc1d9841f069d30ce5b48bcb281e2b72517ca2f12e62d9459b928f086e3e2426ec74709b925ce3358add16be2d9c4b98f8695bb35c44ed8c951a5e211489d84291e8928be91b8b7116862e148da86c709a63d1413d82fd1f1233bc760825123ce075c1ef92ee934b3c3c4d2484796722b945178b1e8efb00ec42391df0076012c1cf8c31100a202453089a5108e201c20f877c956b1804530c39f1862350a4d2c1c90fee3c9a3becb6517562ed45bc8b1d175e1df46b648f596ce19ac47a4969904a35c4247874f163d214656e8ae91ada2b92423c39f09d22ad20b0c161165509361269487108920764f689dd0c3e2b540188aee8e0b17fc300824909fe331a20fc61b0c3e2b721a7ca2514de2acc5b28bb5166e2b8c58e843706262982066c5290a4e15e42e4404b869e012c066841f069e012c0668807101225a487c807b21262bdc4288b2c883f2014844434f8096033405f86830076107c40491db10ee2694619884713de24244898dc91692201c40e834f06c21c14742434fa3b60d3c68184eb0c06036c71c834b140250da619cb5d201e31745db4b49969e2d945718b1d07c23ec24ecc5e1066d211ea02847327de211a43bceeb0e0b201443b441f819a20144038705100a033405f86830096201c3f7904b13da277430d841e932332dc5e5470596ba2f345ed8be10e0a2f0a1a7c34f16d11c365d58bb116f236545d743ab8c362cc2025c0cd0076201443b804b0e1a202498f89910756201c67a499181ee0e844c886030a36207a386c04b009a033401d880913221c32025c80510ee00ec06680bf0d4e1a8c1cf880711c23c04188822106b603dc025835705a20b2c16c93370e8a093c155864d1865264676780f7074236d40b4496980f62d1a386c07b169e2d243148ad8869f50e45738b210daa2d4a166c8070621088e166870c819b2014066803b0446201c35d87ef12d23b0c1a7868313b22642663d06915f7195c8ec8652869f3cf4404834f269525a60668805100e0c443f7822310ee00ec775880904ba0a94341896917c22d140b0c31302c125a635d89d920590a9630091bd1b96373a111c0cd100a21dc33f803b1012201c3f7831111c21aa41118683054a2f345b98bc317b62c3c5ea8afb16550a9635d837123ae3f945e98b2916e22f648418b0c844717fc3008c6709fe03f4285801504ee088c1ea82a505b523861cf8e84862339644b48fb511c20dc466342a5854a0c426a1c6a30d4e4eea618c4611b5523969c48da48f1f1d246d9434f86e20d3c3c788e506c60dac5794afb9206420a1a7c3710f1e0d3c472cb69162a2be46688b6a8f1f2c4459e8b2f167e420c57a434f886e180406d878f0e3223941a7478f86e238fa38cc3631b010b7e0a086a901f6118406083d702de0362166c61b15f62df2124c5ff0c0213148348656819b20240668807059a20843f783b90076092416f878f09261c642708c310d061a8c35389d9002a1d1c7034c3185be18048de8dcf01ea40e4154871d0c9e30c432942a99b3e3fcc15482048e3300ec38c871d1a8e18048de864f0ca603f461890389a4b1c74329864f027e15346188f268493201c06682cd10421fbc01d878f1a8634943a3871d04923c146a3c6a30d4e51f4155820484930ee427082491e091e3e40382cd1a8e00ea124c68313b10336166882110ee201c01d80cd1dd63a141cf8d4705be3c4413e8dcf0d461a9c00a821d28020754703878f0afa16041244e07a66e4f726e7c601237a1fdc07f42df89e6050465c8dcf0d4e0b7c0094dcf828232e43008c450fee3b7c38e8ff3207103361668807104200ec0668d471a86006401d8d250e3a373c78286a30d4e140c7854dcf84fa0e7c99c821f0a16500435186f49a8f20842a78e070e3a45e432a87c7027209ec3a282d907aa0ab42134d43892613cc0a08cb90a0617fc30186a720720b7e13d933722e20ab461940cd859a208440387ef00760ecc16f80cd09d234943a3871d1e0a1a0c4ec8bcd1786020c5c349d99b1a27644ed4d2584fa453439f854d1e861f2416c93dd0bfd13a607b8d4685bf153c703871d22f2195416f87c71d4606dc08a85fd14aa160427440cd819a124a55acfa71f3611847af42cd900e00ec16688050fde3934354902c8e3300ec703871904fa367c8a6873f040a153498687c88e33124c6338f5f08c213ca354cfa701ee0e847cd86a30a160042166c807059a201481687ee8b8f33bc1ad42cd8766201443b8e85170a186c3f740cd81e205043018cb90a0500ee7ff803b019a2e3c2e3886708aa349442b88050d5621545c986a9257e2e5c38c916b0f8a39b49cb8ab5059a386459989e11b924bfc57e83af1dd622de25684a702d606d22e3c25d019a2e2c01d8dcf100a2e5c5c78807171a171c5c8874f01062dd480492b88b8f03345c58b990076373c4028b970f9a2e3c4038b8d0d8e299c23d8fff116e2ccc18985c715fa078c6a1836504223f54473899313da08d4435905d1d761eac1784dcf819a201c5c68b99171e20149854a379b9e210a09ec1ad10510336404803b027a21c47ff80cd1fe23c0c82640cd819a) (ReplayFast.packedGroup 6 0x114417d827b0f160f543b483dd0f2245ac1ef84a10a8e3a8c12888ab25b2075c83487470c0613ac1e7866b105e27844c484e31bea2f32271cdf517b633245e143cf97962f8491b8bd9181615ea1e3c03b0402201c0258805001e0ed635386a30d061fbc780851308a21e2c27193dc8403201c01d804b100a0ebc1008f05076a0f3a100c8070076012c40283af00421c5c8de8fbf0c02080483490a308a6114478043b58076012c40283af1e0a0ed416fc807009600ec16f8d2504fa45341e3873f0a9a11443e440d98182102406c457b96522d0c1898b2916862bbc2afc3671ba9144e3f78f0108a209ec27984930a9e30943a284e38e8e1e442718bcd1796503c6fa44e389c619ac6fa8bdb17861b1c28944e397822f645c286c722bd0f3e18883b590e20c1c3898e50869f0244047813f01121bac140857509810b7e01d89f700963c1438e855f09260586279814108a6114465c8f2680d31a0409c86570c02153c01e40219012012c227880500760e6c67c80fd1d420d5c7cd880700421a8c2fe944922d64f6c16482cf0f160f541ee92450c9a3a2426384ad09b221c418840218042012c2278805100e0e6c01d8f9b19f203f40b08cdd06ae01a472c90a31d12081c188887109520f7c3f589e1131237246eb8bb908262df20b0cc67237a419400a40698ed201bc2a386f50b06453487a40218076012c1cd8cf901fa113c750835714c230c46c88e0f0042152428086570c9e04e440286810af615fc2c185b114aa19fc43883070e261fea025c03b00d2201412e8809100e0d3c025931f00f643e4849932f168e2cb43638cac809700ec03480bf0d062024402834f02c2201c12e86a70d46012c40983b3076a39641e784e30d520b7a1e7c9e113b6244c64a8ef9285a403c5b9935d079e2d12354c96917c10ed68ed862f0e460ed43548bca876b05841da891113da3be4a16900f16e62d1477f83cf85fa44c4103918e876b277449092af28961d1c32c943b1c860f3c62b9157076a096c91c873e8d532f8491b93b516b62dc45a18ef90d8e0f841b18a2313de27b44fa85d31212248444b8ffd1c9e00bc6df872507850d3e404803b00d202fc35386a3069e0c3c26ecd2728790c3e07b83a1061d0d3e40288071012097401d8069017e1a9c3518683073e1aa41108357069e0d6c07b893518f2331c271434f88521aa41a7893518f2137499b46a988ea51222e3c2fd091f088412b434f81ee0c3e2e38f9a85bf28ac5e542a5969e2a745b24161926a31e41a78ef913da27744e14069809600ec0b0880504ba202440382df061e1a0c35186a7054a01a47618ad7049a34e424740698d4e1a8c34189a500d10a964288be080d31c8c1dc87cd186601a4152866b15ba25cc5978af916ce273c18981e306ca1b1c1228fd513d901a65b88e2700d10c3e16f8805100e202412e803b0e7605840258d810bfe1c147618ad709d604149a5848f13c237241878b69165e2be45b5821119b50c3e4f089891cb217c4656830f16762bd447a8b3c85bf2014403880904ba012c39d87110076058435480490efa2ad43418d4308c20b7c65b84fd0a4e13244118b7317c22f545e183f71b39208e66e8cc70fd64abc1fb882316d635cc5b34cc793b632548ef8e91175e187c5744cb7a3623c442fe9420956b201c404880518ce46f43fb850b28fa277c8fe82048efb1df46a18d80952b34e43f5448f8cd6123a513d29907b526962a787c70f6e43ca4b9c4f3002610a413d88451d4e45c240ec9f70c02308c17a4069979628f45948b71161a2b2c5a192e917820c4c10884d5218e24444c38ce71bc235e40348fae8e770584025803b1026201412e8809100e1cec40e8cb726b920761dc81b7134a1a0c35186a7103a2146513925e903b0ee40db82a512e630ca39dc805100e0584025803b0d52337440e873b100e201466e825d07ee1fac4f0898923be21445808baf175623d63a78de090a319ac30f8850903b2024402803b134a350c3bec4611e891cee47a8b68854b2d9459b8b0121da2c720dbcbc1170a134c9744161809600ec3be88090e762edc40e8805156a2f845a282a502c21a8c35381b6903b1cec5db803b00961df44048805156a351c6638be08e77201c01d804b0efa202440e8805156a0a9434186a30d4e06dc1a78a95205906de40483b3008e1cec17e81b7231e3ba408d82cf01e24a8406b42a5900a202415291bd0bfe18041d987f709fa03c481c8f1105fa08748c74a959cb219ac6cf8b6916ce2a545b54d9f8cd6211c7018cad1eb636563a78b22903b00ec025877d1012201412e8ab51a8e0d3c6c086830d461a9c816881d1f0e3d147c4842909b9360678791bd0c021fdc81c4d47900a20241d980471a8e3c3c8de87f70e75351e02386a30d4e1cec7a282fd19de463a55ac39f14c22ad461891bd19eb03f481c4b879e2203fc746481d9c062074697477d9012012c402877d17c22edc4038bc3179a2e1c041874726ba00ec4d28f8921fe1a9c92f4cc782c22d123bec8090ef928be4ed8c9504991fae41488270fd61d3c962477d8efa201c02588050076204c517825d196f396465b8b69167632b45e54cb79cb225a462e8cad11eb23d45b24cad86260fdc21b8363195a277467389591d0e20a262ecb39166e2cc47918082861f276c64a89e1122628a45398ab7061e))) (q (q (ReplayFast.packedGroup 6 0x270e1f08fea937f0034a0849b99c3a2d9a16fc2dd05bd269e4a384f892ef2ecc5938b5917ba2dbc576939f14763b824b9c7fb0cad25c6234885c92d311aca1045c7873a011c2e34099952e0264549494f85fa42ca49ac759164923d65de8bab15ca2c0c99a8a4d16cd22663ac86c7113122de7028cfe90a302442a685148cff19fc42e482f97ea2fb4593482388d649ba1bad40b06ea2b523fdc5a5098a2bea3fbc3ad1d350aa62338c9a80cb0aa403247eb8e5e318c9b147c98e96278c4d18c5e8d4b1a945a947c7933e0c423beca5d16151da61b28b408e77296483547379d16214c22f887a8e3b50a41e44705991228ec44746eb860607dc12c4491892241e2354c01504ee44cc1ea46a596420fb45e5467f90a6117443d464da59a2d3a316c1b11c6d16265e88bbf0e9e2f722a9c1f30aa62bec03685ca8af706a4242454386ee2b4a29fc3f702c106b61fb8cbf06260d8c0d6403ba69a00ea29dc989199114c65a38b5715ee2d545ad927d1625144e2a7851489e304fc23484f08a071b2461f44f392261c62278c08f0941138e6fb884089c30a6c14044dd96e210dc5a144a199460f72249caeb0c462e0223ec2750ee61cfa203c141080e3112209c06d1db9101e4d38e16877b1cbc1de8842879f005c00a835c878f2c7c1898b38876b40bc5db4285850a2df21d3c791014d0d461cf8c30869f080457743118d9e1cc2187c3131ea10b7e12d82da859b3a5442242c98556080a154cc4504ee09b4959808a85432d445a98b5d16ae13445ad4249920a2b32111d01f171d081618989e884032b9c57584d115c9072672d8b68836f430c242417f968a3d4c59d416186260d8c09e40d9817e04fc29f9483011102fe04780910a75012e5a18b2f167e2bd491d817e80771aec8128bbc801b00ec00686a5017e42c440288092386012c43293b910ad012e04887f6801b00ec025800d017e1a8c353880901b20584804800f09b90586403880904ba201434188130c5a3c040b093250e2e0bec0db8bcd132234e4a0141b7a64a1fbc0db8e5f16ba2f6c5f08b4517860fb43358a8513c226244848cc913d2075c7338af0836f4c943f7943313de27b46e489dd036e48dc5ec902d1a06011c27580cc836f19ac3748a8527f90586187845706b20d5c2fe8221059201240668817116d0366404800d00960364007858881b3201c40287ef1ede186c5be8b811bf22dea034cb2116562ca439b8b1e80430bfc22b88b6801b012c01d8813004208044028069001a06dc34186a30d4e0974404880702c221c48048711009203645c3801504ee114417f83d5248a101c1888eb281b31a9c351801b0282004c8d88a270bfa03620b0cad707721aec0b0866b09c2523c41241b7807600344028069040200841dc804b10261c142ff8601201203d440384eb09fe13f46e590391cb21aec249845104ee0f541ef8405080e081412e9349040e0584270882706e227844c48dc90e062ee45e38b051c3a2f120b0cbcb17c248dc5868bd319a22d0a006c069100a080401083b9009600ec026800d0d061a8c353816110e2202440381b70542089c0e4801b0f8e114417f822305b60e9c40d86ef095a491420483d1036a150c06b81170caa17f494e42238f220b4c11183d48393140c12481c885430ee40db801508a209dc1ea83df080e08149a482071cb24d743f58f8113c2276c4c48c9525f2134c93b424990e205040098a2708a20bfc20483dd05a60e9c40d8603095a03c40da422387be4d7454a8840839326fc4b889b90a6225da0b0d3831e2627bc4f88dc9136e4de49c28223256d003640282010042012c01d8f05150220244038205001a0584228822903aa0f4c69f4161801a00740348807077208040108805101206dc12e803b1e0a428c09c85ff0d0213ac28185590b0e2b5c0b08bb9178a2df490d8bfd0825058656b935d18ba058412483ff07fa112422380ff0392486c7028da4839328c453d8abf185d03fe5148a73156e30ba006c80500763c145408069009603fc22984511e4e0a040068e8306b900360a0800d22e103fe03488070402008440483b9100a06dc02580ff10e200ec7828a810a7e0d3c851835d027217fc34084eb0a02005c17f8e3d10361bbc1ef81c884934d74472861b16fd07260b08bb9178a253c5be41619cb24d743f58c5d13c2372437f8da504222c1a07fc805059a01a64028021009600ec03482a1201203fc35186a7134a05840e48f1081ff18048de824920d20b7c851801908a603fa150c03b00d22014100804b05421a8c35381611012201c780845104f61e2c3b4916b00de151c1028743269216046118eec854317fc30084ff09fa0b7c13e92931012201c780845105521e2c1508311840a3c6a16fc35d017613cc228835080d32014025803b05be01a435186a7134a058477681c9802a11447a241618d4e1a8c2798451002501a601d816100d200740e48ff680d300ec03487710bfe11f402042df900a201c025803b076a201416f4069807601a47824201901200ec0258805075e008440382010d461a9c1e383110e2e3efc33f8f0108a20bec1e784a104ee087427844a1970e050484683dd040637ca1e7c0471cce095c4ef81cf079d0c460078310879f48a41ea43c78076080435386a30d06201c0258805075e008440983c70e2e3a147df87ef1e02) (ReplayFast.packedGroup 6 0x2c9c1f68367019204f2118cbd7179222645df40bd89e22ecc0c78bdd0cd6019c5ac8be500ca26fc5e882311bba3a2c214823f191e3bdc2968549179202f417c8bd712de2dbc23788eb07ce496c07b835306aa279c4e08aed12ee225c0d5905f090e0e0c16e8b0b03da094217cc7c922c908fe5f289bf00ce08c46ee8e8b09e22f445d9818f17ba19ac03284ff0b4a4dcc5c18657179225bc6b690a5047e2efa118c4f1176626fc78f8be5137e0194278906b080e3a2c5d9818f17ba19ac0338b590462323c07a8aed0f8a25bc5b785e711d508c6278806716b20c6c5f289bf00ca41ac2038e8b1766063c5ee866b0f8a25bc5b788eb07ce10ac4ed891f078a04744b9418f89e2019c5d98be50462063c2a68ef7048f13fc1b6418f80ce13c45d98be500ca26fc835818f101611b4745879101fa323c2758bc91c362dbc5ac8bbf0d8e3d54576880d222e0d64593820706c20f84064831518ee1bf20c7d06b16b22d041238c8f01ea066c576818f101a2dbc2388b26848f2d045ac8d5f16de10ac8358f550aa508c6278806716b22ecc5f289bf0462377474588530852218c5b7846f048e323c07b8552848f3774419423189e22f9403289bf20d6101c2df406789e22ecc03289bf00ce119487188570f2208c45ee881d17a2091c3dc8bd710f62f248b2874b0d9e27844f18dc913461cc412d86a90921091e4df806500ce13c4118881d079d08c6232885721c61dd448a867e80cf13c403289bf0462091c03389710e75019e12386d709e22ecc1188bdd0cd62d045f289bf05f225bc5b783cf0f723a2c214880f246634445fa8d7113ce225c24182dd07a6019c64743d38b4a167c04286570fea04e43c142f984622f944df8e53233e26fc72980650f89091e11884f117ca0194123873b0f7a153465c90f705f231ac09c814107a625a44e0424789e208c45f289bf079e17fc5df84ff08fd08c62788bb317ca01944df823110162efc2ff8bd70eea2f443648bc909a626b427f8b82847f26fc6ee8e8b08b602f4048806509fe1694280859f0a2a193c32b81f31502357409b87830fea1bcc1848247047e0d6a3fdccb9182e214409b87fa92e31ef46908e5292d33b04612446f9bba11bc74544f189e22f946629176906716944198852922b16a4419c8330c9d22be5e58e13164113c64df806519ed0a961528bac880f066c0cb8973191d0f3e5f28065137e101c27883ce8b7f16fc7454837825e06fc1e44835991229a47b1402b90ba00ac42b44198f3610623bac77520d611a45f18970903b0d0c23290f701b234623fdcca50d011dd63de88530a9a3054502883704ea1d023a6ce67039e08aa355c12f07911aa6103931289e313c409f801d15f519fe87184650b7f44043e2423190c21aac11844d38f8a25c483544c585d21d343eb4419842e21aa208cb8309a62efa1c8cc091755019600689bf13ee01945d98b9507222f74208896f17ae117442e87bf17a22f248b289e11b921b3c3c88e3288230e444df841108d601945b7839117662f7433589bf13ee10442338b5911d6279c44b89db123e278448983e705b219fc5ca88530852023c5a0831b078a33b408e8aed0ca6106473f88af1ab602f441c8b0b0c362e0c023881d0a561f9c72144198cae1fec2ff441190ae21743dd887a872326fc51d8065082226fc4fb8b95011e024c1c88db908d61efc8b591f90a2a25a426285fe872327dc0328b9508321efc74583910eea4cda1c8c9f700ca2e544df85ff072226fc4f48065176627dc5ca841116de2d6405e8bbf09d618040f98f21084614ac2df8b0b008e4f4a2dfcbc9168220e41088915132e33fa2a9caed0daa16fa1c8c065137e27dc5ca8411072110660328411137e27a44fb8b951766202c5e88bd701262efc3648bc9135a2e0c88385530c0110464df846710ae21741698411106a41e2208c065137e104459389f714562dbc5ca89e917662d045fa8313139e242c6bc880b16822f5c5e4841917a21e4c3678093080e2b1c541808f177e1d244d68b83220e17fc57d808b09d604743548de91a5a18041ef899b01b62b340168c20939f01944fb8bc9172a265c52c4065937e29543df8db914c2216c03285138c3a2cdc9118b6480cb01946958a5514c21efc28989bf1b72216c5f28e8b0852272c4ee8921150a187459b8b650636273a542c9c918361efc745842910b636e45a18b7106360dbc1a580db0c0129864df8a550f7e144c33f49cf87ce408a4b4c0930aa625a40454513937e019452a87bf10a6144c047809310624faa289c5130f7e217442982d1139e4cda289c08f0a26022a52ac065012626fc52a8be494bb2d3c59b842b16c929568bb93b70c0213f42a94065937e119c52a806508ce023c04989bf17ca3a2c42b916b05a621ec248861d223e119c4df8065083227dc1588a2515662e2c5da8bb1166e2ebc61586cf10ae1f6443d847b14ba203c58e8369102a272c4e889dd136e386445c8c4f27c619cc4514a5d976a2eac85489931c6237a2032c467137e215c41a806494b3202c2338e8b0f2226fc20c8e591c6529563dd885c949b0dbc5f84a3b88ba063a518c31b18f928ae233818e93ef17c45f24411882201924f4c7bb18a5019603282a9186d273e90c883723f505ae25384ad248a105c156816b084911fe5d98b8317ba1624269847f17a1)) (q (ReplayFast.packedGroup 6 0x15dc2a84c23861e34ba60bc3f7222530561cb8cf8921f11844874c0b8cb62ea2604c00d1e6d2ff636384cf09aa00a46e485cf19f61e5c68188d31c4a21040e389ed13e224f44cf89b7204e18f46e380b50b22221447989530a7a1d246608c691ace31b2117cf6b0eba08ba5f8c61b16ed2e0630d8b80832f0f6c1ea819708ed2fb63048b6097c711a4233801297331a246fa455f8626157a5c3d179188a02222aac55517952d5613e83da962f19747e58e9895f71b447d14add88be11740094a7194e22f7201fc03f27a92b5e4128be08dcb1b94514408d88a6004a045c79517ad0226044808d0116004a55ac0f70c063ea4300447f8d764db423f865d0c992ac61088c92953b01945c44a9997ba138c5ef4a9597262bac30a8bb095230a6c1854a8596960c6c5994a7587263e6a534c5cf225929865b9806516c5296649289da8327011c7d380f71986064c65d4a55833e3d5251dc6af0d5a004a515c035006e2ab452b42c590820b144224a138b76197446b4a0597022bac7758b0893ef11b400949e9812611da4e7cd4d17b527063048b88937f10a47cd49ad9e6203324bbcc95124a35324b9c86712e340648e2896fa282004a4b4c7591d3124a619c833502b20a6449448839a261eac2cb87008c2f1ffc18b8319110a3e8445887ad0df50396655807a81c3272460d821106e627444cb86fb0ffe0d341a481870da21c043ed88930c2e0384072909b10fe220c82941a791f2069c15b49158a8e1dec33b87871bb1240e3318e0a83ef1a0c7794017862626ec4ed8d70802b10dc1b1831303ed004e801801700260054788489980d609d490c48518cd62f82419c5370f461cba415c68d0d0a2d140328b3481bf2cec5a2879701bd20765f08689174d1fee5c58b970cba2e223e4cc9523491f162e68b8a8f13405c03283548eeb403c62b93ee8e9b3c8c5a147379e0e2f82375cb9d174e1d3c5d046b58cc62dc2358cc571e69188e1f3882a8aab2f8463f884089f7088454c44f39522508c53a44ed9a5e10dc27989ee81431d6c05044b99bd612647cd448f83c61d6483f447989da13bc601441f896613e2117cc710fae06f4147822f282d0d768e68ba70cb62ed210fc41f16f2188c571420399ce256435c833d063221fc1fa88a083ef0fdc25c41ed833a02ea081c1f91f1d03c612b82550602080a020c3ad008e1d3412b403d807a0eb402381170eea1fdc06881b101e207b408181f70082123c84a8527019a15e43758070808300f402383ad022e034407887f7036207b408181f7091e00f43fb8047075a045c06881ed0362040c0208017051a087a0fbc60509fa0d720f6c0f1007a241c193825d17c903c6406804701e23cc438787150e2e1cdc3568be481e300f43fb81b1008e0eb408b80d10176040c7ef803d0fee06c4078410383da49a400a40f18c0602ee35880650d6900f640680bb03ee13ec07a80f102061c5c0038775028a03dc1d680470aaa11e417d82d5049e3a940f68071007a13642a292b088f340e423c84ff080a0f6c13a827d00e200f426c8dfa8aab11748df903883ef02ec081871709f61c3c07a80f10e2a0eb4023878903ee1f1401e41f78eea13ec07b81030e2e001c3878047003a13f42aa852309b2105c03881f71d4a3fec1154775875a035430cc1b31d9515569a984c70ae216742aa40bb89f603d407883ad008e02ec3ba84fd0a464a2430c46fd97ae2f246148bd08c330eb430c8ecb03661bf230cc3ad01aa041c30c4775807a07b4934903909fe148c2d091bc817713ec07a80f102061c5c38a870f075a011c05d810703661dd481c86fd09b200f40f69268817713ec081870f0e2e03d438a83ad008e3b2c06a861909b202ec3e2c1ed24d240e43bad1bf0e6f4cb433fc61d0fdd001e032800689f7040c247c71717c90d562e785cd1711040e0238103012203d44078355003a46ca1aac3ad020606c476580f3008e087e19f900a8207040c39b8809043e46bc81c421f8e6e0eb402382fb1cce095c0f682210cfe03c427e85fd06b9040e1d6804701a20354083821f01760d5429384fb09fa40e408182fb091d087e00e81ed101e352c00a821f09fe46c21aac0bb09b2105c038830106a9186620b861900e10d5639d8257094a0d54115473b8126023c17d825719de129239bc3ad008e3b2c2948527036615e437ec417250601c233fc22b0126023c33f46a984462e6210fc03d020607b410f82548cff141400d81028bcf0c9c12e45bf8b9e2ea22a9c80517c1145677c8d39289513c61fb84371ae23eec87589e689a711ec58b449192263eea23fcb4d010e2c6a0bec903179905ee0be817b069511c630e8b3688df434c9114407825e509a1e9c2e9052e1f5a1e7c7bf1b710be64de8e6e84a3096c188423f88ca215a118caf907122b6a0c7c80f156103263af8a12817b23cc4a9925480cf11742534065801a2f944df818f017a019c06480650bfd03263de87fa80cb02f42788bb3031e2f74335806716b22f9403289bf20d608c407e846d0056341c59383ed062a3d5457680c919e204f2118c06509e241ac5d9818f17ba19ac0338b5917ca26fc5a0823f046225bc5b788eb13ce3d5444b8ced15d908c627584f11766063c5ee866b17ca26fc39b8791046108fe278806716b20c6c032906b1766063c5ee866b17ca26fc7aa8aed101e) (ReplayFast.packedGroup 6 0x32ce6898b0d19662dc2689cc9b1a262d9c1c283772465344e64d874f16d632ce1c2837719650e266898ae50712326a69fcd95163d344e5868aef07130df41c48cb384ba1622572cae90e9e2b9262ec30500e12fee4f789ed1b92335c4ee9385102a16244124b5796ae065400c4b57a87e06540a243479a261eac1a34b4d86d20c4c86f4add90d21ecc42a88530e7a169c56e49338d3624ca5a5c6c7130e27744ac8cc9065a209a54fc5cf17f5296e1fb895a8dd3134c6958b58892b198c24a45638b4e3172269c80709a632cc56c44d389a62d745a9800d0dd22d1c5a685cf16a21b1c5088a9f14b6201412e8b4b02022d6a269c00d169a173c5a98b510d8e158c052866319662b6412e8b4f16960c4c46989e112d2134c5ab9009168d32ce30f8b4e8dd3158c80486e9196534860ee8d210d710ae62cd82b9115934e676994768ebb1d741f981e520f930e63cf843910852d2e6958b59169e2cb45a58c3928b51bb643386ed08b621546b08c44987334e48d186ad1f4e30e269cd1a11a720d6440c86010d5e489269cc0f718712d2e6958b59169e2cb43048b4b187234b61d080f71f3600343018fa70b56067c3594d27873a064a692c319018e0ce2690c7fd10023f52266cf4f0dbe1b740ee84cc99ef021c7e3915698ff135c2f74c1792123ec25a4cbb916fa2f2c5548bac845f016c117449186c612423f5c7230fd521de41088768fab1b1c3ea491580ca245201dc82100751ac61a186b0951343c45a44833900a2a220a0c379182d04d63678832811304d4044413b8276022207dc0fb0111033e067808881a3034404440d78282022200dc01b01ad051600d8144803300640a2446d88da33ba603c66315fd2e6643d885495d74d6c5ee43cf8126023c05d83ce952b058454a4555903a155251ac16115d5137626e8be0940b33dc58849cf84f60b6a47eca3b180e004a22fc8672032214c42b87bd08bd21de7c1943a90a310a425445e390a22eda2c1cc7f179504de09b8088854f1ff441285e30db905b62c184a9094e05b41538070892f17c4342849725bd05860b08f9e82d303dc1d0804d809a36d44048168892f01945d142b78cba2e620b0cd2102c22f1c08282b7167e125c12e46e58422239c488899313da08d486f905d11060bc224bc313064e141c5618a35100e20145de8bd90d8e173c331895911a644b447389ed12ea27843b1876512b622e49fe83df114a227c0228497140a219c4e78bb0892f08441b28dee856f05841d882b704b90ec61d8886708b60d5c42b88551dce16bc8b542b7900e0adc193816125860ec440280f719f24c9215bc1611dd6219c5d884b9092d058669283b302c22cfc3728bb082c3201c12e8877178e2ef43638f7f001a2e8c692822d16da29fc51a83f706260d8c6b8816114da27844f380c303ca0774469889711563edc0d188fd056d21de69086631efd1246248913086d70dac18988769a4b2c247bf8b6d178e2b0c53f8a35100e2ef44048b2507ee0ddc0f19191001a2e8c2e7895b0cc62784536890920da41ec18c833da15a0cf2690c00d174521de0f1887684930c4c0f189bb0491343e18981e31b4d29b6687833490ef3eec1fb8ec6897347541938bdb0766201c5de800d17461a2432d85cf17021c5c43b8e85008e12e459f8bc706261b1c6428959144623545e789ed16ae24041228d4d2452402a372c193092d14c635d882513c626dc298912f02b914c635d882513c2262472c803b0dba1b7c37289db124a078c57f8af9160e2c145278a9307ee1e4c70a861f018a173c00f8ad30d16359c0d686090a622bd453684651f3534665d6897b92f62eda67bcb15086e2caa415cb3710562cca0c8c4af094e064482a4af385aa08a2578c31309e30ddc278454386ee303c1fb848f13c10a7e182829f1ff107260e48b70869f0d3c578438387062b6c2a18ad487070e0c1be837915f10e0e58a838315e533c635683e899db452c5b24cc78f7a1efc0094cc597562ebc3a48bb09987169c39e44e5a4fe139229bc5372481330618a88d4997739c4009419d847e0e842328359033a492265bc5cf173d32ae2e78b9c994b173c57f441b80de01ac33e841a994712740d88a031b05030606080889583139c2904a5388824c824d8d035173925564338ac08b271d246d989b519ae01848418b270b26003458d4593a106164c21c843b14a62a5c3a48db31366267c63490d10a6e30044788ca303c2076c13345938e9236cc84189b1192a47aa1ddc59304ce23dc4aa80810d360eea651c6c90e9236cc6d089b488bf117c0094021811e0082647c2ff08ba12b2309caf307022b4c79f8f3906c2184c57b807b08b6323a309cb0115e60e045698f3f1e720d84227861287b3277449e88290c820f7c08e83d899372c1c3a78b028c273e6c3094c8f9f36404a309c61315f93226622885498f30f740e982cf044931de4f58b4098d747148e08e5d0025319e58c8f470d1a01945954c63a28a190262ec19f0175315e18487f481a7034c0444c458b5e02ea185c4a9095e0b2c1854c3f8b5606740094a038f6a1edc009456ba23a0ce4501833d06320fd4855420386ee078c363898719ce3784370911d067215ac2678801040530ce7e588248fab1e646be87d493d302444f444cd910213346164c2f86363612612c73f0b521d0a2a8c73f0e8a)))) (q (q (ReplayFast.packedGroup 6 0x495c5a44bcf90422f3a605c85519521ef40f64bd580fa04ba5e7c35d1c252f164ee83ed1f56256c0068b9a96ff2774709866b15652d2636c90109657199c7054b0f954a35447cd4ae986822b5e40781fe957704fc6214aa9800e14aa520c5e315ad271e17a80c0936313e42c885970c7922be19089ba8f471d544d8426f8f6e1cfc137929a8d7741743d6843919bd1a963b18d69058115be3208759104a276c64a89e112ce210442282c50f3a060c60089510ade1574267853c8adf35ac2f780ad1e9d154e4038b0f178620245958eff0aa62edc0068c0b17522f340f18acf14822a2c19e8b730a762f6c804939a8a7714ec4b4433d83c60ddc1fb8d711b7a29b44f0876506320c5c484833d20f514ee29d89e089970fb409e44938eb239f446b83f70d690e8e5d38b6315fe1d6452142b587aa118c2308012835734b45f58b4483272024595417d899615ba01dc9c706e205f405289c706e205f4032879110422aec01d81ab12aa20243d184d3225e1a9459d88af13c224240c9820515cd064e01d89c706e205f415a81ab10ce094a01dc371138e05f40328793174230ac01d85cf09a6201c5a4825c80771e441b889c702fa255435d8c2b00ca2aec404912f1ae227843c98aa915d22e8401d85cf07662f3c5bf88071cb2234c1898b3d0c12064c5c841ab978a06ac4e38bc50e960dc40be8c2b00ca2aec15a879104ba0e8c1d98cb7179e124c40380471cb239ac8968b5306262cec232835121c60d6461f89ac979f271c30d8c2a87472c144e386bb0a86201c1d141ab938e1e4c573837102fa01945cf8c2b101206aa5a4ce591cd52aee6158f0d0cba1e4c5cf41aba25e271c32e8aa90f2638644f289e71302225c5b4837903552aa65918b6b1ae20de44f289e71302225c0d5c79107ee06ac933848b08521f4442e8a0f8d061b124e3c04b17611e8e4338a0e8e171b3c89646dd8b9e26f235dcb6d16d61e4c5b442b5900a0ad21d1cbb917761e4c5de42b5900e0ad41d18e590926301c35d879317762aa461546bb9cb22d22249cb7d0f262dfa1d1c2b502c2124a15ac7910e161c5c1b88e59180e1aec1d18bbd02c22f3c5ed8b09178e01243d287a300ca2e8c55d8b3f04221b744aa84d3138e0ad236ecbb10cba28d45618a7f0a0e2db441281ab13c227944c48dc913021b7430a8cff099213ac25984f90a4625342d9888d0d161b1255dc37115750e8e38586bb180e0dc438b8c2f17aa2eec5e28b0700ca2e84615896913c226241d14c2f8e16301c1b887170f262f345dc8b0500ca2e7c615896913c22624976825c980f2f2c5ec879317a52aee55d80650f222024403825d102e0d7428b885510a6116c2328a3b09a61e2418a8e591a2e029255dc17d17b50dae5b48a77157628b459d948706d52b9607b8f9b002209f4285890724ba2afe2d38744956f133c3704a7b8f6e1cfa530c79521a11d3e342868d14c11d363498697116114c6429885508ce28ea025c61f146900ee1fb847b064e20843e6874d0e964e9c75a87931526293c60389e10e9e262466b803b1c2213446648ef516162c3c00f81ad1602012c30f853107422b4a3a6c7cd07ee11ec1938b070e9a0ddc2a18e0b0076201c5e8474f93c2335c70893a7100e2c2a3a6cc070cc62e8c9d38ba08e0b150c582455b8cc635aa194c66711490be63cd8e3484ff10a460789e113ce44b44c48897062a0c4c93384d3065211946648b3a84d30f7c1f683d509a5090e3ac917e833b0d9412e415386c61c14617895911a626ec10b8215126e248c4f0890514660f0c606833702a609a43af855a809b090ca3d882105f21cdc55b858919562b94026874f157e29ec72c8d45001a1bac2e7819d10422adc2c482f919562b94026874f0e9a34b413f42f990422adc2c482f91ab632ac572804d1dca1c44121947b1cb2019443286eb0e4e207c12e85cf19360e841fb82490e9932ae30f85e6836f10ec0db4c8190ca320461accf111f90be630d85e68487208455b85891dca179c17c8821156e090c2c445c7808e171c6e181b11f4e3cc40094ab78c3a179a4d8c7571d22442c7688da492df3fc4678896e8f970c4c65e82048f931f244ed46e790320d62210c7f31daa1f2a17cc7110c36356a121c2f915ca090c3148d5a85f33b94438825284873b94804861f15c901364098ab7145229cc77288211cb201343a682f9001e1c9c5b38865001a32ac39b819d8202202469f404d9026208400686eb0cc606740268b6704860e261fb9232809b0e8477290091ab60134210424390421cdc12184e30d063e9c4d8404d9dca03dc026872710ca34b20cecee510ca00346558e59101234fc0ce84d31cd62eaa17cc8210b1200346558bb91cb2326c1c48bbb1dca1d3410886e70e6e219440483c7137a0be44c984291bc64b5a373cbb910421d342c4800d1956396464d8f7d1ba6264c40483c712b1179e6ae8baa87131b9c61a8c9b0bce16241b9874d19660e246898d471a9245da6aec74f175d344e61a8d5d0bce344a6aecb910e9e2e322f3c5e70dcf30d41c48cb30d76326c69f837f0b120d943a690091ab6352c210c6e70e9e10826adcb7f0e9e2dea6a5d02907622ad261accb307121aec5868d4b16520d941bf874d0b1240245c28c352052029455a4d4b8bce4d6c2c4445988ae11640094d47a4b229d2689c60d0b11) (q (ReplayFast.packedGroup 6 0x20345938099179201dc363807310762b745ef809b122a15d42bf8fcd0e7a1d0c5d985cf0f221ed45018689013a09f46dd83d7214204ea04ecb59062a481c04e93d0813721bc3b78805101a2c9c03b80731076026c39e87431406027c61b8abb053e03bc0f98600813f21bc3b78805101a2c9c04c807700e6026c39e8a030f222f2456e8bdf10761b1c7e6841b0b9e01c45d981670d1202745a08313240e10a422083d716b1027677393d2813720145e4876f10de2034593809900ee01cc56e8bdf10761964363852d01363f342e7841b00e22ecc0b386890c7a25d448088d319820c4c63b8b58813721bc3b78805101a2c9c03b8073107630dc33c89c504de191c18280131aae2aec30080ee8133208491b4077900a49b2039cc9f0ede20142e2880b177e01cc5858715203501ce4028c9f08162d6404d8fcd0b9e0c5403981e300ee26ec686407783c601cc4028c9f01363f342e7840b16b20c541ef8077172a26ec482833501321da204dc6770f0d026664f85c5100a102c5ac831507be1dbc10d833b15da030c6518fb880ef20145ac81e3062a17344dd89050bda0cea03ac71522a901ce4028d6480a7097425c8bb080a3277c164873e809f013c55586091565013e8b68ac701fe0264549916d158e01441d48a97073e2a6c18983b3151e0d840278aa307ee027460b893880a345b4563800d155e2acc32d8051009e2a8c04d809f100a097456583f71ae2064c4f28acf13022194507830c80a345b4563809900a22a4a027d16d158e026454983af009e2b3c433805195663a1430d8aa6809f072c5658099152645b4563804f001e2b0a027d16d158e01cc03a805100ee013c0298c8709a23f8a0e5d16d100a2b1a0d7c2d7008106ae18383ad231d022604480708327026c04f86890cba1cac4144099813245b45634099813203fe4028aca8133026412e409d87ee390204cc09915863f8c039807500a201dc0278053190e027404f81e30eb2332484087de813301cc03a805100ee013c029822d03262a8c403825d101203fc0f181ab154e4024547837d0132239c6738fbf0abe0e6c54d41ab8c362aca0c9c25d045a0c9c1bb83f71c8224e447488070131056e7628b5682a3366c176412f800206ba05bc003029501e603c86670cca22a203cc829104a0fec3b188a8800720140018bdb179a4e6c96a880717861b1c00685bf17522edc5f0896913c206ac12e4003976e4e640c98553001a16fc40285e3001e2dcc5f08d7113c24b544038bc31ee606aa000cbcf223601e41168bcf000217ac0138b7f124227741f68315176e32340438829052e15b44458c2f118e256405b8003000a06fc38e4079979e00044ee8d05176d00064ee8001045a22e4097400180f227741f680011052339c1938f3f1dfa1aaa097c9dd0002021c1f688290ada17ac14b802716fe248418a888b185e231c4ac80b7088a10c452f83290006001441b40b793ba0fb441485eb1242455c98b81bf0c6a000a03cc9dd178a000404383ed105215b42f58297004e056c5bf8921062a2a0c5b7843122ae4c5c0df8151115222844d48db7052e1b64394876680032f140ad8001150617ac0138b7f124227741f6808710520a5c2b68079016e455c0df812f03c644dc39485eb004e277404383ed105215b414b8b7f11420c546db412f93ba021c1f688290ada17ac14b802716fe22945e28a83062a30bc61f800312b102de2f5802713ba021c1f688290ada0a5c5bf8835000201e4445891d020a11ec673831508823bf4617838d066e17944ac4079978a19c45d94001906a17ac0eb8bc51242339c4ee83ed062a0c9c414825f000219c433381511d6e3bf41e283610c2610a418381cb1736001c7cd8e6717dd00064ee808707da20a42b685eb052e009c5bf8921062a222c45288a9118e237447b8059045a30bc4ac80010652000c00281bf07860f24222812e800717ac4ee8087052e0fb4414856d16fe009c45488f7114a237444588c712420c540f48d87284e02dc097807d0306337a000c00100f2000c53781e9191a361c203425f82b6097c5d84835906a27741f688290cd61894571483593ba2f147d58bb28d573adc18a8b7f0bd6009c4ee83ed1052021c2b68c2f12b2339c74343298bd62774043829707da20a42b6802716fe30fc19445eb99ce0c541f6833b13ba17ac41441cb86d22cda0adc9dd16fe2f140ad8a39179e20d447788c111722f7c7e983ed1052021c4908ce7062a3bf45ea833b0bca031c355895903960f120adcfd302b52f5601389dd010e1d641f688290ada313c75a8b7f12420c5444588a9185e231c46f88f712b207a465980b717a9056e0ad802713ba021c3ac83ed105215b46278eb516fe24846738315117220d445488c111de237c65986ab066e0dfc0f4800517ab06fca1546ab93ba22e41f68829010e248418a85e5018e2564097818317a9056e4ee83ed179e20a4043856d189e2dfc4908ce7062a0cec012815b111622a445288c711ee1794063895917aa072c54590fd1799072e221844503961aaa5ead157262e2f540e54c3f93ba0fb44148667010e15b45bf8921062a30fc6554cdfa03a455a659c3ed062a0f1474b82bd203932ae61789589953129c503816a99371b1c5c64c03950628e46014c438f661cfa61fc6351f6e06fc74b4bcf93ba01945e74c2f852e) (ReplayFast.packedGroup 6 0x7440fa808500da001c5f485f108e200e401e81050bfe3d548de84eb0032004c1ed821b09d611740c7885d0ffa329465b87910fb1063e22e885d102a07ec3df8a31139500de4348cf1006d051e0dd801907b61acc2d385af0e8a0a2a042c00717d202140a3818f032607c40d886b304ee3cc20f8c18f17d2180c0c9818f17d2001c0428147007a0e9407a86b31e6216840848521068207dc1d28341000e01ac151829d16ae12941ed92c88327063c2ff8be8831f2fa40038085028e20342388039007a0e9440984eb09fa13fc0c78193036601c4300810705ea07c41a04193902617c41d28105101e086c30080f50026114425484a505fe21ca0c7c3a50d6617f40d8819f022a12a425280d518ba21ca0a3c3a503261ab451d86af08ba07fc0d9807105ee129c43485c9021613f42fe82a9028e094c087818e84a70d040f880c08217180c08589ac83ff28ec22e86ad007a0e9425484a510d20bdc2e4807101aa04541a085fd0a4207de4078abd03fd064e01e83a50bfe3d54883860109fe004c407885b08ba139c2e4852b0216129417b90d710b902165f4803d102602140d981b100e2064c0fb85ff230e13fc01b41f7836601c401e83a5102628ec17b845d094e21a48c34193807a204c8c381b1000e2fa42f88471007200f41d281050e0e0c140c984a703ee1acc00985ff08a213ac10d41f789fe17fc0f982ab1541064e182870700722fa440a89c9192a27444cb89cb000e06c4238803d074a04143f284990fc2064c2ff86830d66169c0f9829d0e8239640fb83d5229d07de18d8ef30b7e25620f9c25f0681064e3f087070be213ac27f821b00261034136822705b502164068be9074a204c04284fd09fe146c11c8119023603d406a801300e20bdc0f884a5095e3fec22e87e510e502164068be9007200f440a89c9192a17fc1d288130d06021451d845d0296461a042c085029610a4998414b89521fb425240859026052c43988511089001e4098007074a07dc042841717d220341298329032608e414f8013007200f42ff868303e60bfc252842905b209bc03880d515d109be0328a51101e20544e589c913ba3254422826e853f1a8c2ff419397d2203403281f7010a105c12983290be211c401c803d074a041400e81bb101e139c290819305160bb414f432981ea329a176c5c30b4617ca14fc5c90026390c17f87e7095d0a2e40a89c9183632544e88997139627748a780b304df1cdc52041939576064c6a180130b864372129c06517d217c42388039007a0414275880f04362aec129408583ee2034409806517d217c42388039007a0e94082806f010a21cc0f9830b080a0a2c2ff423981a20bd408a408580de2fa41d28813010a171411c84051576064c1298d430a4215fca4942398b8a204c042806517d217c42388039007a0e940828239022a09bc290828b89d6203c10d426f80da172c2b9857f0ca908e62e28813010a01942f88105101e086c27585290212180a10dc04f006620544e589d11392265c64a8c1b1c1207ec18d8c111de6110405990df0b3600147ac41fb96a62d445588af68167013c019892106363044779844114023af486f859b1eb2020405980b111ee256473d83cb051640ea0fbc80d102601945f48471007200f410d8085047209bc27581fb020e203c40a89d11392265c64a8e090c0207dc37441fb83622fa427f801305fe13f42758813010a08e40d9806508e200e401e83a5053e105c0388341243a07c40fd86e905ea045c40a851913a227243fa8997192a1e446088e08853f2fa42758813010a08e40d98471007200f42e2829f0d0618040858aa90ae615fc9be429f80ca203c374881513a227244cb8c951de63822137c085047209bc2e2852904ef042c301426f83660e9420b868100e2097c1a081f10c06042c2e582f51e4a149a12fc1070c0508e60d8825304be350c00985c30471097e202803d074a114451383d504da09ec13b8d5915d2035c087852484a7101427e84ff0026114451383d504ee035a11cc605000e042c294421b901a0194407867e83e72fa46a1868300ca2034409887300720e940f9881300ca052c669943283e7101437741cb858e2a420c9c45107aa0b1c252403980720dcc238409d809e00cc33185cf0eb230cc41289db192a24946d8856e807300f49e2403790b6004a019ca77007200cc363905a806b21544299337147500ce01c8035006e00cc71289931336261c476819314e6072c0f98a4f013a388c11c837d14be094c52541f3839638940c98a731336245c4c98987007200d40f98e8514c62014543881f184e1c4c53f41f386c20e7c51541cb84ba00e20c9c807007103fe1cc845b1f3503be3568982813f0e742744035806a00e6541861d14dd00d64038a7300722a2c01a809f14fd00d612e80391516201c53986c7006a299c4028871150e297c537861f195a292c6968a568073201c53980370072019442f886514d62a1c5378a7f116e25a201ac0ef14d6175401b80350072183454180ff0bf625b44cb8cff20b504ee027865d1d3220a431e8641053215840a7913681ff1a1453740ef801a3f2204fc4d1013d027604e8a7f14e6293c6f08759013f2014543409d94e61b1c388871314c6293c0f18c7281370c74810409998ce2c7203bc27d04ea04ec098854500e101ce3b7880510de))) (q (q (ReplayFast.packedGroup 6 0x2e8c4038b9d0ece208400f8aff064e38741d18985131631844f18c6908fe3ad412d845504d10dde00f8aff100e2e744028ba710122c6c3d18b630ade007c57f880916361e8c5b18377100e2e740f18805174e1d9c4328b9b0f6621542c784d308ca2cd41898ad1120a2e7c60d851c8b1f0ddc2c747a38ece21944b789c117351d9e0d68b9a8dd70594487415b873633e4227815b24c915be3758dbc835b204c7e681ad174e0d740018b35003e2bfc4038b9d1442097418981e306ca15bc53683fd0ece1f345cf86c71faa168a3b3cba7003e2bfc12e8807173a202403d8ba3066e2e7a0d6c9c11a5a187c570401f900a0d743d18ae1003e3bac5bb861b1735007e5cf8b9b17e2007c5d188650006201c5ce86c70ece21c45d38b9b0f462b8412e89c116c6349c6568b34803f1d9c5d38b9b0f462b844038b9d0eb22e7c268808300062ddc4338b6304ba32fc4f089891992478400f81ad1382349c59a47a9a422210a3d1c61f17351e1e2298a0283fb29240fe474f847e34dc3a7456390aa158c39e476992e6116c605476790263f323a7d1c110a611d442b408f8126023c05d421984be238c10c474d857207d239bcc9f259d14de13182610a6d1cae4a5825e88eb11d43de86e4802303ec008451d842230f486384290a3a000a23acef108e91c4e10887128e53024c3dc8c56892f125c5c9471d8176004c9ca88568e2746946e690c68dcb11ac4fb4509834a142236cc6cf0f2e320c42089ef13da37244cf86f90b22317a045c03b01151aae0ef83fd09351a865e88b2306d22cf2340c04d1049022e0458bd08cff0c4c9ec42e38f360b8a092c94d12923dac0ee805d024a0a72338c86908b62162334c0851375197e3ab875503e9191e5d98b95286a1a140328ba48c6b197c29b41139e722c2c0898b408c2f30f40f8457b87ea15ea302cc9b171d027604e8bb88a330d8c20d89130a3117ee13781f48be7094c0fa414b99b2052a0a3c147177117ae7f9819681372c142688b0280f30b7492284a6806700cc04d404f809e01e22f1c04f1805172e02791368b93013c7a645c38066013c3a645bf809e1e8a2d3c033009e439219ec04f00660cf20a9c04f02a50be6019804f05f114de02780330a6d1336027803309990ae602780330571168e01986e48b4300cc0278d288aeb013c0198d38892300cc02784908adf00cc0278af0877700cc02783ba845f013c11740a1809e02822b6c04f006633f2101c033009e080a23cc033009e11e22b5c04f006615aa070c033009e03822a9c04f0066185a2a8c033009e42aa00ac033009e00522a2c04f1251149602794168a43013c451451b809e31ea073c033009e039a080c04f0066040228cc033009e3192284c033009e41ba278c0332509007e0278033003d058e027803302c513a6027850885e300cc17842098066013c10444e780663c62141c033009e0a0a25cc04f00661a82055c04f0155117602780330f5d10f602780330879112e019804f1ed1106e02780331f75105e019804f0f511036019804f1899031602780330189101e0279230879300cc02791ec875300cc0278f5c872b00cc7db43738066013c610436b8066411a19fc04f21350cde019804f1a650cd60278ed0865300cc815432580663f0a185c04f0cd10bde0198f4e85db00cc0278c1e85b7013c0198f7a855300cc69e42a38066013c7ac429f80662222005c03300150a7601988808517013c0198f8c84f300cc0278f9484ef00cc442426f806621fa136c033009e300212fc033009e22c2129c04f006622b211cc033009e223210dc033009e229a040c033009e02020ffc04f11510176027805c83f7013c45241f7809e30b20fac04f114107ce0278fa083e300cc43e41d58066013c49741d18066013c6b341bb809e30120c9cb650e9e2d820c7c04f0066287458c8afd16c22e5c5788b328297013c0198b1f16720f1c5148b67160613c45e0414796422c141b58bca822b21dc412410f80660c92084c109177d042e5268e2882132f243638bc916b22dbc585839516810216a0a8b5880cf2f7c5ac8bc9177e2d043638a2280871d142d385508073110464b400780722034003804307be0d74705935a8087001c4068be90be211c401c803d074a041404280430682042c27584fd09fe03444078067021e04243008115028e33a4357821a828f004c3598869191d045603788130616205443989cb13a21abc4cb811480cf13ac0368067102a272c4e88997022a06c407a8118822b277403680190026289c78d86e913220c6c0dd8c7d04f21d142bb93ea80cf0454300811903621acc009886905fe019a08ac4eb0be2041407a85fd16ae004c42d8a270435042e1d28043068202145f4880d000e0d7401c803d102607cc2ff86030d0604240858239101e46c408a8523099216042b9871b029610a4579925d03aa1cf41688a3b26ae2fec42241158b8a1c6a085c4d92512148a021c08500de00f456b81d703ea07440e7818f067e02140368007101a2fa42f88471007200f41d28105032600640a383db1476117422586e9063604542fe88130e36205408589ad139627442528043130e277444982dd132208f45848b0d19922c0a08ac44b08ba045430184eb102a272c4e889dd132e26440dd8c7d0f7e406425182da83771ff46c58ca4832706c407a8114831f) (ReplayFast.packedGroup 6 0x2c746878f57160104060558bb10d8e1d6401d8507144a2d944128d6b225a27844f184cf09aa0c7418f8033131237244db826f12c21f5446c85bd1c8e1f7c17489f881f3007c8e6880901562ec43ac803b163a040409089e1181e20b45b283ed01f1048658e89891212378458088e1061a219c6938a3b06a22a22080c5cf01562ec43638759144a2e2c04c860f15c60ec45b28c0f07ee44b46b58b4b13c2276c0a183170632133c4c989b31312249413b81630faa1904090825e81f305a426940ab807602ac403825d175600345d686c7003e173c07c8ae302022cdc18987cb13760fdc4828b650abe21c47ab8c408203202401d80ab001a007c2e780f918962b8c8e68807175609743e68a25020221c45b283f706f235c409e89e113ce0c5c18c89671212225c2f78141223a133c0f1837304de069a080c03b0e2200348e688071756097451288e1103e2c041cd833d16c903e63888bad100e2eac12e900916ca03e459b83a11a5a219440f40f987ee1b1c512810104922edc58088650e4d02ae01d87110f8a2eb40558bb710ca201c12e8bab0d8e34d48048eeb103e2d9458083a107ee092459b40ab801a473404c803b04ba4aec80480ab16ca1e442eb40ab975a201c5d586c704ba20f45c5800d239a007c3e28099007628948048b6523e20fdc8748d711846138c2698429087610e44f08b3712f61eac83688d307423cb412f831906b24b4c25882768077003401d80ab04d2201c1c88bab043e2de400f85cf054a2ad4007825d166e2c040ce8313175a4c240f1898f0d8e143c07c403b807602ac11f8b7884d300ec0558b791762117c5db823f92e6124a01dc2a5175e087c0558807175600ec4388809001e2c745808d4b166e25bc5d68cd1000500ee40385e717562ebc0558bb100761c344c2898b18c2278c634825b047e2edc0328809239a2c7441683ed04d21154269423f88be2ec20b4c95510ce0e6c11f923d19f216bc8e440ab843e202458e8469176202ac0b482a589262de20b4c8650e4e05a464084d3054a2f1448840ab80063e2c0558d2d166d02ae4048b1d16ca289421b8cad092202ac5d644938c162e2a234cb65163a201c5d58c0f13c226245bc8bab184e2eb222fc83d0f9a208435440a5900a02920a9c5390a6609842fd40a59f2200340528bb5103a1d9c2e7880717822f2c363845f17c209740a9800f16e2187c611846915dd054e12e8327001a02945da881d0ece173c4038bc117961b1c22f815317c24c7c24988d30c3e32144f78aef17a6211480484dd07422b92249c25d014a337418984699a5a2d0a22fc8091652117c5a18313014a2ed44038bc1179600342aa86c70ece27bc2e788d288bf3e440528d2d19b9103664585ed04050fa649982c504d9054e0a98b84841b1e7c1068a3686ab33ac129895c858716f402e8962832716ac1ad819f19dd054e30d8bb481cf264c4d98d011d261f5414e8bfe8133201c40480e70d060b0c0a9800310ce27fc26981930d1a0d540328f670d92473470c89db0f124a5404c42c3858620f460442c380060194073868303261a3443887690585054e0a992ca83271a0c073845f1811054e9b3835481cf201c0068f370326039c234815310ca0d547b38543101202621e0c8f104d90d5624b8bb081cf003407388071ecd039e279822d001a007c0a98f3710ca064c3638809152a02643ac8c0f07ee27844f189db028626246e489b723c23324685917b03ba039c5c5868b04be09b41ca835517d613cc10c86fe86ab12cc14e83191375039e6e485d50d2e039c469821906320cfc37f427f818e032c2fd415382a61a0c13f868d1a6e3022161c4d304ba0c54161427f801a054c3418f3704fe1da4269427f8d06054c79b827f10120ee48ed82c38e46201c1aa91cd009a3964896427f87d21b9442b41538326208434183c10586134c1f381530e4600ec2068065003e13cc3678a95100e3d9c3f5825d10ae1864318863909261b0413f44f3975a1a145c7446996021a1457e440d82a61c8c01d81930586134c1e0920b0005054e604868d081a1a145c78a1d092e064c16184d307ce0f04410868300ca215c3a7801f0ff610a44158a850c4620244f089e718ce2424489889706c613cc9c08a6d005e02b431d861702a510360c982c309a60f043418a25171611a4001806510ae214c00f84290f7e11d45d685d50d2620ac18d8809163a19341b1840d13c111a616184d30782064c7ed920a85870f0400686831e6e007c6d7885710a608fc234882b0e3a1ef434687a317162eb42ea86cf239a44b418982c28f47007c24b86850d16201c50e80c517191a365d7868517210f0634683c117611a3624b87591b461a1634686850006019400f476990ae214c23487b90e391aa640387ee8c332ebc0328b9b0d0620244038853239a43c402687911339163e2808e80831b0dfc0c6456f8e2a1714295451d875a186223fc22b049629ea1d1c1ff11fd06565cb8b8d17261aa44b48a9c831b078c64e4119831a065408c43778e5613e219bc01f174a18745cd401f9e9609743b383a308fe25cc5c483771746007c57f8807173a0cdc2698a790c1e0d9457083b116690cde1d1876708fe117c43383771746007c57f8807173a0ee45cf8769066e2cd223fc01f15fe201c5ce8b6306ee2e8c2a1825c874709741bb803b1742)) (q (ReplayFast.packedGroup 6 0x406492902681f3211c5b340cd8156005c12e809b001e0034032801f0b9e00ec335804b16720f1c5818bbd21b22eec4b991c5013a2d9c51f84d30a621efc47e404b801e0034032801f0b9e00ec335804b0d8e1d6429d867f225902ae00b825d0136003c0068065003e173c01d866b16762ee45e383130c361d645be912d1cb2477c4b98eeb0e0a2da204dc25d002e003c0068065003e173c01d866b0156033404d40f19cc230d2066cc811cbd02ae4328065003e39644b98d370f661a0c51d8531006a215416894470e8e1d14416852d1f95026e0068065003e173c01d866b11a6278464084d307da20b44328747009a1ecc01a40998b9e19ac4b4861b0eb214ec4f089e313ba44b46b581c11b9226dc04a831f099e1354005829d0faa039c4ab826d0f261a2c29e8b16802f003c0068065003e173c01d8821100e005c3e6860916662c640ca860513ad005e95d803b02c2005c04c8b612012186c5ba4017900e003c0068065003e173c01d866b002e0266304803a802f2ccc58c8605002d003e055800d001e1bb404c8065003e173c01d866b1012201c12e8a950136033404e895b13b6247c492863d0a5a03c42148465109a134c73591570f9e3962078c5cf0cd6256c4ed89250c8218f44f08dc913120d5c103861b0c1218145c78a1d171a33fc160853b097604944d8409d87ee4d345b4809d0eb21b1c196912c819b026c007800d019a02e204dc8071012003400786ed01560e841cf809a819b003412e88070156003c3768065003e173c01d866b08521194372846b09a639ac78e8e5904b61d3c23a8abe8173215c31b8c8881570034432800f1f161c4440f83a1257502765b68b670a762da204dc00d00ca007c01d809b16da2d9c5b48b1515f2078c29d409b87060034032801f007619ac03489e113ce225c025906107ee187c47a848f15a501a674c88291ae224d49a6400f801e0034034809b0bfe155c432830c81370274006806901fa1ab451d85fd0dca3f141ab822122d6012428b88170135027600680691032206c75f835310ae1ab451d85fd1f8a026e066821e80d3180435686af0dca1b9c912400f801a0e8407b8fa71f360d6c356846c801b01a4007803b000619ac404825d0136134c006801f0d12027405580ad8d12173c33588211ae20fdc4f089db09c6259c64a8925108a0b14499863d0c8235342148595023a104c129826d211a24fc461895100e201440a485ef025a186c25a855d0632135c468853c815733b46968bec813b134c006801f0b9e0d0c23d887102b60f7c4ad84e313b632544928845058a18f432081830b2a168204dc25d00d21f3401d866b178a3eac4f689db0136249412e8315100e000c75c89bb001a396400f87230d1218f432083c9058a12fc09580970d8e1b4c12f8a2904ed026e2e7810080d300ec007861f0006208440382011a5a02aa007c807001d0146056814d0259003e007803b00a2003400f83ab0076000c34485cf08f619ac03489ef13da277449e8825105218f43208561029e0a64029861b14322df40ff86c71256234c5118313080101a6001803b0d1221043c885cf0cd601a404d897513c2460204dc03b00a6173c30d8b7d0d8e234c189825c80d3186c1424051801e00ec08080510006186c59891a516bd014e30d8b7a80a319ac4f689dd1052186c5af83f704b9003e02880530076003c00188210cd61824404818e80a3014c01d800f00a2402495d4053900e00ec007805323a600ec007805323ba00ec0078053101200ec00780510f9a000c006801f0b9e01a423d8fbf04ba0d8471c86c70cd60c4c4ac912d0c3e1d9456981e30b4501a605c906080a701443e68003001a007c34485cf104219ac8048809028e052c28a80530f5a1eac0348025142a283429f8a0880d31b1c33586890a2a173c0348845140a026c4ad89e111a60c4c57a833d165d026e36383f707fa2cbc57c831306ca078c4ac85a280d31a242e7866b13da277449e882512b617e4320829907be04740a783d7144e07dc23b817704d9014e34484e310820f7c4f6893d0c8204741eb8a2714aa11da028c003001a007c34488210cd6201c404817f00d20c4c028810502c2026c1b2805309a21e5c10887131bea28a42718841146e1d843af83ff13e6111c22485c905520e2a029ca2d01390146410861f069d003e028803b0006201c4108053001e02ae304822280a7014401d800301f2003400f868904ba0c9c40387170cd602ac1d9804700a628bc34040538b9e014c00e824504fa46c44f6850513d20f62029d00b24520b244ef85ea80a300ec00180f9001a007c34485cf04ba0c9c403866b00a227bc4f689dd127a187c6b888250d02256c31e874707be14b48a68053001e2da45978b670d8e2faa029c717104208040e483b3008e03c47f9822a80a300ec00180f9001a007c344825d064e201c38b88410f220484122814120960ebc02980510f2e402c02391de8283000c344812110821e441938717001e02e41d9804700a2402a05cc0b922950486789800f049903e612e803b0006134c5e289ed01f21a24080c00d035903e600180f9001e3be207cd433000502e63358d710f92380a055c003007619ac5f68d710c3e380c4ed80b915bd00ee40380ab17622eac3ac803b104200345d687ef003e473436385cf01f22cdc080880910ce) (ReplayFast.packedGroup 6 0x270c5864195806a01941ae410b801a0ac423d8e4502163ccc32e8bf3102a2d3c0ca8b368217042c0068b59161608cc41c410b88f6042c5f988151be24f3c5088b4f16a22d4c57b8b2d1c16274c3b287630a0e08441fd898103ee324c21f859905050a6e0d68043266d06b63d98a3b10ba06b414d91e30025042600681088537003402182c708f602443d984ff0b4a167c38f87410fea0a6c39441ad947617fa08ac9dd00ca0cdca238c8d169e2f3c58e4043801a045453e8065066e024401a8747035a04541b28be900850d965f4800d17ba2efc5e48f33172a021436383638baa44b208ac00d035a1dcc3b88747006a0b1c04887b300ca0cdc19e811517ba2efc5e482470d8e276c02185cf0cd10456032811501ee180c90087451fb245dc1a9c4ff0dca0d7a08ac47b06a2272c4ee811526b50d4630e9223166d0d3e0068810869300349e94247a2fe3a645a741ad8ee202440d6824701e21f943f383490d5a45dc27f910715810d263d98c4717c61e2c009424797d206b60068091177e091c6b281ac848f01942e78336835b003401a8bdd00ca0cdc3a38bb31d32276c4928f330ee23b043d9912d061a03c43f381ad16820c4c593840f061221745f183490e72091c2d8434987b604748fa8644861328ec4278eaa835b438c0d686eb14750b1e0068091006a1ecc0328337058e2dbc5ee8bbf143e00dc5ca8bc90baa1b1c184874715920034799808522590c26184800d058e2b245b74309801a024401a82c7177e2dbc5e486c700ca0cdc01b8b950baa1ecc50f808511aa240483381a6806b1dbc43087b318a600d42b142c79fae00dc5f4409186122fa418487b30eda1cf4048833d058e45da080cc471b8209ec0098a3b02010c2600693d5001a1ecc3b6873d012208945f282c78e0e019401b82c70ae2167490084c320861bcc4078a48858f1fd4163829b0612011c294852b09fe130a112c00d24d9069e0068065066e2e542ea864717ba3ccc31e41018a96169417a860681231db46214043801a2ecc1b687b300ca0c3407b860309fe13f4372885d06be28ec1678042811f00346e48cd7102a1bf200ec00d003a41e4232834906be0b3c74e8359044a0e7401f401d88ca0d241af801d03a60b3c1e884a0803b11941ee834906a200741a782d3069204741ef846506be0b5c871868300ca0cdc8e688290202276a00ec46506be007411282d7011e438a00ec00d08ca0f74032801d034e02440cc850518750d46006846506b2208c1ce8a7d069f28ec3004349861a03dc19ec00d007d0c360068be485bf019419b835d204d0b4e0068aea834f0f540d383dc83fb1bcc40781fc8113022439f40c1819e0302168c00d1731067e5288c588337067c0cd865710da0302124c27b08c2253a093c00d14722d645e8812b024e092205cc45b0172215c164835705ae28ea164c8530a2e28ea162c065066d0b060d48508856b1cc429b872e854b1b1c853824285470f04133428b95f226e45b5417382e6109a142ce99104e2c741fb8b6484d340dc1f4425d834a10ec242424d89a62d62001c00317bd092629c85330bf5065e7f987430e7e065c2d482b4847f3fbc0fa40b3845a0edc8818d96800b332c18d80b3000a0a8a118ca750dca03dc3568906845313fc0094227863209da111c6fb0e021b4427c422190c625c210fc72b0bed080688382f4837706ec55641c98b723dda0e0c447230500de4348037117628ea01bc869227e00da010c021147506b683c90e304f628ea0d3c1650031067642e8f55198d06564ea88971392306c4e5892108560c6c1f38e691e5e0f0c10382de81bb28046e280dd0375022639e807784f609d403b80130a8239e4044408d88a202320c7cd491a8d060e36383470ae905fe21a826c82f700046a0416991f20bba0b0d10118aa1b920adc6d304ed044626786db006626ea052c3ad019e0442006c00d0149052e6448d52828f234c14541419f9e20e2090cfa5046103e610b8433069103364ea88971392306c21a817b0909030e1c28211102a30748c640238046009c11e40ab8f7e28ea04ec08111fd026e72b8b86813314cc330863c80d30eb476c4051900a3de441e805080a712943f484a880a3187468c404b886e124201dc933206e094a00fc27712a5006e00d82f4802f089c1148af305ae3cb2007c6c701310036404880700760034032801f001e005c2f8825d0136014c43380510b9e19ac0258b3b145a2f1c5b4831312d2186c3ac809d0a860d8c29f897900d227844f28b7d14da2c1406180cb018e2b9c36686cb1312244c4c081e51156133413f81a30156401a025c03b001a019400f800f002e17c412e809b00a6219c028866b0d8e012c07c871700d20c4c18c8b3f0a7635ac0eb8e3906e60ecc02381492016353c85b4069801a019400f85cf007619ac30f912d0eb228d2028c5cf0cd62ee45148b39078e2d9c03483630a7e25e44f089db13ce031c48988d3124a225c36886d3053a09dc45e88c501561904028817b086a499a028c0eb1b1e0142055c8bd0d0e1a2c13680eb2091014e04d825d001e0034032801f007602ac066805301f31b1c07c89e112d22e0207cc5cf11a60c4c1d540cd819a02ac00b825d0136003c0068065003e173c01d866b1eae3bac1868683147603e43638e6b09a614c42ec846705a61a041ee89db023a))))) (q (q (q (ReplayFast.packedGroup 6 0x124633c8336891f192c19b413382660cda246c649066d04e609c8336827f04fc19b44878cee0cda23bc6a7066d11d62a6833688e71a8c19b446d8a9e0cda235c547066d08be22a8c1518f20d7a02ac055045d008e011851a88d310dc28c420d888e0832233c7ff0c2d00a6014856a88c31e542c9414b88b6052a1bdc37b0eb9117e1cc8cba846708cc18640998b9e026213fc06f0e6d0096012827e88af0e4c58744518e2a171a013c0270ad9040e3878102884f00a42a8441388ae291a16bc38f1f8105b6739816c84fb0b5c27241f98e1e07e203bc27d00ed0a5e14b8b48882351140d6440f9c920192200c56501a50fe6771804e87d3487c00143dd8c26091a1c3c51f14750e061c3837b16ca0e043138b5e87b3193c19b43cd8ca20cda1c0c38706f60e0456d8f3f079a0eaa1e8c657066d0f366938be8870f2c7458a838715aa3cfc1d58c6f1a4e4ad21e4cb2901ca0dec5b8435b81ee0e741ad43c782e6091446680d28563000c03287970372019c30d85d1065223ec4a484f90b163e12058d1db0756093412280ad035a065423983e109da37444f689f51242225c15883c30af6120c058828702f307140bc43c181ee3db21dbc173000601940278e2f088238aa1d9c7f50fe20bfc08540c185ea03021abc3e11fb902ce1ab838f072e01ea006c00d01650ec60068f78828300340a043af801a1a821d5c00d105d044e0068112874f00343234085801a02121d0c00d0bc5019e0068066873f0034839439b801a2a621c8c00d18750e2e00686fc87070034208402b801a00aa1b9c00d0b110db60068e4a86cb0034562435d801a3b221a8c00d20650c260068d1085df00345fa42df801a4dca163c00d26590ac60069376855f0034938429b801a4e7a142c00d2631048e0068122849300346b24247801a2c2a122c00d176506e60068a38835b00345b7419f801a21e20cdc00d17a106560068b4082e700345eb412d801a21ca085c00d10e903960068bdc81b3003443d40d3801a2e0a05fc00d172902b60068b26813700345764091801a1c82032c00d1791013e0068bbe8087003438d403f801a1c7a01ac28d08ae0392019c00d08f600243e68bb317ba000c335830d007e2f240198b5914e247c421883e711d6166c3d686830d7e1a444f089db13ce094c7d38913123e225c47c80851072121c7ba83c2806700341868bb31792002401f8bdd0cd6000c23d87cd00660cdc2e78689006a010c4f689dd127a20a432083df023a0f5c6748a270d6611dc2d58bf6808700345d983370d120ee423d91a5108a2d042148a75015a2c9a01ac00d000600d48d29014806b003400186890b9e0ee43358a3908f61c8c4f789ed13ba24f44149193027619041ef83f90bf21b1c08e83d703ea234c51388c1016a3e9c096817708ed00ce0068bb317ba19ac00480030066344441489db192a010c7d3803520660e9a021c6831a862694122884504f6035c2f440339cae00cc4d280d701a2271a019ce57006a026c5018a81006500d60278065170e010c01a8a8102e60f5a032cdc11e2e09f423e813907b639cc37a4035970e010c54081730069013e04d8e571502010c32b85471fea103c01a40438272067c06b40359972289c650819b002500ce06c813f017e066a004c00d17ca1ecc0218247035a0654163803500660024246858e8067311c5f1801310ba43bc341811d05be25d466b835080131ecc163847b0086091c019810b0012019401a867b0d5a21746238dc10e7e1cf404483cd0a82040403881b901a605d2019c00d048e06b40ca810b045a00d4163847b0122019419b87cd105e09246a0800d08f620bc032833713ba013c0198bad1a622c82027cb111a622cda019c47b00ca0cdc4ee828519ce20f4391803310521974333866519b2289458e8765226a0c4c02781fb135e0a6a019c9dd130e11ec0328337107a1c8c1fb934d07f60fe45048e010ec6013c0fd89af05360c740198525156d0a6e40a89c9183627444cb895901f20e5410a8e93192616643d84249801a11ec4178bc117962d0c59486c706262a7a08ac1151a81091e3e68091006a0b1c0858195049208b423d8065066e0a6c1a889cb139227544c389dd1836225c1578d1d0612091c1588765169e297459b804f07ce0c6c1b788ff090603e41774309812200d4163847b021606541248065066e0a6c1a889cb13ba0abc3638b5b1cca2d0a158c2c7021606541248065066e0d444e589dd0cba23ac69542af975a2f2c32e8a1685372f045a88b3919b20aba124c47b0467003401f8d2722ed06b608587b321c6092451d4195801a019401a8091177e2ecc08582c7066e06541b6800d17ba3ccc0068b5911d6276c5e486c708f6173c3348d27007d065600687b3032a1a0c42e81ad17c5065600687b3006a010c5ee80651e6603c40ca885d17c600340d6cbb30c3646f45c1419580ca0cdc51d830904f643bc1ef8741023a20a42968a590c85042e3d981ad05361e2c00687b30536217434181ad058e00d40488065066e1f340858195046629d41588ae317662ed45a783871c510ac614d87cd00ca0cdc3d98091006a0b1c0d6885d0d06042c0ca823314ea0d243158fa515de38a456c4233801a11ec1198b2716522c4c79f8e288467003423d8233289627844848cd71f5a2efc3be8b58846700345ee8b5b1782) (q (ReplayFast.packedGroup 6 0x91412382a3009e203c91b923306121d5c3aa866b1052048c53689e1027a0764802802485470a8c126819b00ca023c122832b065a0cbe6c98348865b02fc1d3949886570a8c12682470336019436783b1011e09140ca8211059610a42248447195e22446cb85cf0ba617442e6868f1326266c136825f0742339c4cf891712a222fc6bf825b037e43840568113155a157c07542cb848e01940ca933d03350a8e41e8029009e203c03d425d857a0a8a047c08f0353026c30f8244823f00a4407804e81a31244068408f835200a402782cb023e091430d80d3061a03dc69392db048e01940d6819b062a0974091824d01ca11940b0835f02e6081c17587930716023c4cd8939136a23b43ee82350d860cb424542cb8052013c12281a900060ec44079237246619ac184831309c609c40ca420184021802138c6830179097641088010ffe39ac0e2c313049a00740ca41a9805206a41268315246506a6014811f067a364c186411f832a0c4c919403f90021a2463188408053091436b83730966047c126803f005221bc406840b015a0c4c0ca8109028b0e641a44109889e0f5491e86ef094e3a742704029807e047c0cd810900061b5c1b987530ea21b2412281b9035a00a40a28313062e06540e289ef13da27d46e4899f112e09c4197832b0196009412e8483090a07fc0fa841711ee31b43998535097606a403289fd19b509c60d6824503720c3419e861b01a6349c0328203048d051636b84cd06e5034624380708033051400c80d0838b442c03240bd9f4e0c32014c00303360d4419e84cd035a10ec21c8429100209140dc831706320c3430d80f7244e3e6c1af824706c2081c0f181c50f4e1a3c42089ef13da259c484899f017a19b406580290bdd07160f1810504a60e8444d84cf008a263c03240bd83fe07d447b826f04ce14d462d403f8dae0dcc08f824d0336042400184b30d921d1c03283b1079600fc2e680bf017a10a40868351067a03dc9138a751f360d7c12380ad06c2081c0f192a910d50436437880d0816082c50d83d70922121c4ef813f091a01c4546924f060a004c06b84a7095614040da810d0c0d02f601f85cd017e1d1c0cd86d706e60424001811f049a01941e584b3017a06540e2886f0816082c6c989eb089e12442438e8917f1071605e8195007e17442e9819b0d920424001811f00ca0ec41e587530372442c4f789ed1b92267c0e282470fb621ac680827711e6254c8438c5b0b2235fa0e2c03f0b9a02fc08480030762019419e8d270596034a05ec03f0212000c1d88065023e066c3a98245017a1a3c42489ef13da37244cf9213000617442e983b100ca066c0dc821504ee23cc8438c5b0b22369205ec5d10ba61b241e58753048a06e40e28691109227b44cf8271042a09dc05e4271848a1a4490941c58372101c9c48d96807f042400180650dae0dcc08f819b09661d4c364874711a627bc8858003048a066c1268065076232143478691074e1a0c36486d712b2264c46989a1079610a401f81ad087209b4478827104ce07146cb427184da25443648c5b1afe12ec6d2403f8336000c03283cb10de2034205820b14360f5c248848713be01c4546830504e21084a0d80d7220e00fa1e5c2450d123e62105c86f110d047e36b810909660dcc268811f101a02b41d3824500061a3c348868303361b2403283b10416109c4f7910b088206541e5807a884f000c1d880651b9238c46804357837209b41d081f703ba0f8a105c1ad1c4210c41f089ef13da234c80289210ba60f0c13182650741081623b8473002506460ca8441077206b41ab8ef8823f066c36b837309660424268800300ca0ec40c8880d032a1b2452989ed139a24844f790051b922424220920713ea1d4c3a881b9015a3344123820b064a00940fa83eb1cf608141e1811f0136098c9098d01040e11e406981ab0985082e364826503ba085445941918dae0dcc0dc819b048a1b243a98109000612cc26883b109a6019440680ad09e6082c40192951196481c4868985132e10a418681910796091c0f18c8b10d60f8c103842724ea34941bec37d0135082e23d834303720914364875309a61d442e680bf03220ca4192891b03ea082c12383cb109227bc4848ffd0c3e0e32105c1e307c6242c4c585df19150646364826503ba0644123820b0fb622cc4cd419184ca21bc18383cb109227bc4f688b51242267c10387330a5a06421e5c397060e21bc2148833095a01b4913835901fa06d20c8c39707960f0c08e83df066e0d6c0c844f3815a091400183b9035a212c03d843113de1b541b684ed8136139669384d78c36034a269c5cf0cb6234c90389750886111431a863c89a30c54266c80d0159130e05681950756465a165ce1f017e21ac103835a835306a40d285f282130b1436b83730966218412287470b9e0c3419e861b02c200dc07880d30986214c42a8a3b05961fcc38a81088987218467887bb097f28ec679402181fe19c41c78869004112ce0cd81730e92013a1c3c19b0e9605ca109c4f91292253414e821304710586430838702c10d4e1a9860285e7173c853895a85ab1f5c2b387dc82a32a9416a8a7480af0544179405580ae0152044cdc1011112c6317867c803318bc00c41458c5e051219bc655066d125e329833681af035c19b4137826e0cda249c549066d) (ReplayFast.packedGroup 6 0x2fc1d381338b9a019a067c13916aa05d4067846d066d014e3c181b30812014a043c417010e0da4467401b808e1fdc0d1811b0026006c0b7873a810f05f420b811307560d84056831306ce026c0d083e902660c1c3bf87830f021db407281b3091a0ebc04d81b90e8e0594046824d00020fb4043938119ee27b416689e1030a09941318843199609b4396832911a505960d983070e8e12941ef882713b632541d88842826706841f48417015a0d9c04d831302fa1d1c08983ab06c205cc40580e5048a04b409981b10366004c3bc82fb075e022c15b816513b6325475d8db104361a0c0b5816d0aee0f620b2c0e5104e0abc1ef808d094d04ce40581a1025a0394056817d0e8e0eac1b0813313da27740008827049a0f7c151413390160684096824501ca05cc1f48417015a0c4c0be874702260eac1b08ebb02ca0bec009821b02da12a40998441049a102492287790aee0ebc0458db1056e1a0c1e64133848a2274422819b0d061a243bc8133092d086e3a38429011a22744228843199609340cd86890f3e086c13683ed010e4e0467b8779118e23c44f0901d0292242481f4165848a12bc2568e73055a10a40468845084a1a0c3448165092d0ace3cb8064834703d43fb41a190160eac0be835d02260d840d083070f0221a40b541a1875605f420b80ad06ce026c08982450c22122c0d08a3b05f6186c069870f1cce1bc41de41a183461d1c0b983610756044c0be8417015a0d9c04d835d048a122c07282c51d32278c4db861105660b7418082fb0946004c07a81a1078216041de8d9901a50f063e08e9f10ba1e441e342b382e60eac089817d082e02b41b3809b06ba091424580e507820acc009806522920ebc3c6916103f2034a159c1b10c5a03d415682b303410f060b9811302fa105c05683670136091430880e50eee16041d783bd0802034a1dec0470e1e14aa0d1c74702e60d841d5811302fa105c056836701360d74122848b01ca068c1de89ff05ba32a20d1c0e50e8e0b1474c89e5130219741ae868314761abc17d84a7095a05ac0d18a070d8a14c42dd916b01a6011c3878256877b0b1474c89e3136e05cc754885882fb1d1c0be83bd1016105c467836901ca05cc12284d7082e233c1b4836701360eac16281130e1e011c74c89e3136e024c02082dd0c121f7c05f85b309fe14a21dec17d082e044c1d5836107d20ef414980ad06ce026c20e80d310161c3c02381f90e8e0394096866b1b1a276c64a84930f1a0f042be85812211124e3bc81b3092621147798429049a102425444938d061a2423a8ecb02e20f6220ec29302fa05cc1de83e90e8e10743bc84930d061a2423a83d102ce0f62249c5bb1bfe019220ec3bd02fa0a4c0b983af10160394200d16100c90f36214816d07b10a4e30e83bc80d31074034417d8e8e105c08983ab060e1c243bf87830f021db40a483af02fa0a4c1dec245082e0da458e429387d20ebc089870907560c1c049841705260dd4020840085270d8405680e506ce026c0d98293091a122c23980650762442c3678d3b13da0ef432c80010a5a0f3409c824c891b10a422084a5248a0932245c609017d0a4e1d882b682fb161c3a38361058a233c43487b906d205ac6aa87f903720394214845501a616cc12682450cba3a6467b938113c609941308263024e04ac094826d074205f40fb409d8272125a02bc6910d1e20fc3ee82931b36027402b447788d60f62200c6270801046607a81b112be046423b81a088f3472c3fb401b9a9e006a213c7f701ea011c39d804100260c0484584ff00e215e4294442382363a8c19b84231e42148a0d7c1ab0e2a0c1c0d744218e2a0c1c0498040882f11c40ca43dd82720cda052c04709b60294081437f864e0dfc1ee43c1833605cc07283a71d5d0e265a1801d16b50cee0eb83df14d90cb604683d68657490c1eb40d781ae125a181c3d504990bf645784f085b3182c06942c98c1602fa151c08d095109f6749832483b30d9c04d408f904248d2014c029011e0e1c91b410b90c6386c22d82c904fa49d2047c10b000600a40cd808f03b1047e014804f246a023c08580030546047c05642a3858a06b40cd80650d9e0a061fb82f283b3019436782c5009e203c91b81d9006e0c320ecc30905e502960d980a4821720f40478029009e09140cd874700ca0ec40ec832b05460cb440580e502160e1c335870905020bf43f9833b05b20f7c053835107820cf2140c245107a0ec40cd8065065a013c40580e5082e1c24335810b08420c0c140838907be029c2148351244e0cf220bc04f0cd620f440783090c3e029c04d809f06a10e261c48d75014d0e261c481ac86771c2421087f305b23452151c029009e202c014804f011e0764151819b00ca0cb4195880f015a0ec412280e506760654227839706b230c46c880fd01f608142508013092604e428083d91332131a19dc6cf0372105c4f6910b012e3aec223823904a609b44ab865f11720ffc06589e113c6242480288d313460cec19481bf1afd105e3aa8757037227744de88b90cbe07dc19284172216025c75d844704d9105e4f78dc91d250cae1268029009e023c151819b00ca1b3c1d8824510160394335880f015a0a6c73583ed13c6174c2e884e3014e268c348868f088608e41d0895714c90a8e0cd83cb00c907660cd808f0052))) (q (q (ReplayFast.packedGroup 6 0x404125825504ae0bec84b40a98362068a051c2930146022c01483af00da03940b98175082e03b40548eae81db141c05683130372019412286cf22ca19ac348868f13c234ec89684071b92111c10f8cda81470a4c03680e5014602a6335824481470a4c036883d058e028c03681750526017c0be841702260eac38781f90dae03940b9883d008e141c05681b906c201943cb8d63049a02a44218429048a04b41d3868901da06cc0818071211611ac96c40ed895210240af40a9862627bc4f68dc913ba313c45c80c9105207d40fd8333128e250c04785f70ffa0c9410a870281471c8c149806d01ca05cc41e81750a0e105c056831303720c342f882c700ca1b5c3cb884113de27b46e489dd0002313c45c80c903ea07ec477894712860914335839b06660cc404787fd0ba20c9410a81cd0e0609ac03f84f8811f259c4698ddb0bdd01be2e78afb18fd01b60be811302ea0a4c20b80ad0626017c1d58361104209140368c9f011e0fe4051883b10c60fa4037848b015205cc0328133008e03b40d9851d0fee108c751816a81db011c038815f060212640b78273020e1d0c08b846d05e902a612280470d061a241d383d9092e046423a8ea30402004c28e8ff3232901be1d5805f00da327c051883b10c60fa404783f902ea0a4c0568417075e00a41cf808b00de05cc2e7801e814701b41d5811302fa05d41b080a901460fa2054c2c5096206cc0b88eca8147023c1fc83ab00da0a4c089817d00be05d40238173082e02b41898361015212440388301024e05bc13f81eb01461a0c10040a3822601b4248807100be0eac1b0817d02ea011c180808f024e05bc13f81d707f20a4c03286c702e61e5c08c80a3108227bc4c490c08147017c1d5883d0526028c03380ed184a004a093c3ab022601b42488071060220f4047817d00be05d4023829302e60d8405f83a70b9a028c033816f0237309413140ed892201c4049826281530594122408f8526023a051c417052602b418983af073e3d446d8406f87f20a4c0b980ad082e0ebc014839f0116033a036c1270756046c43183e90526044c0be8175048a20840238173082e02b418980650f2e01b4341868907b23c842b9846b077a148c1d78029073e48dc275801f208101b61498065024e0eac08d886307d205f40898175008e05cc20b80ad0626017c1b0806f0e1e0fe409980a900da132426c8573017e3d8405185cd033645643fb8067229a03b2099c5cf1c5902a60328863015a0c4c03680bf0b9a32140cd846b0151028e1d588630526044c1b08499094605bc50d813280db0194431806d048a20840238173045a11ec2f8815f0932128c0b78a1b049a3bcc22083b713e2028c4db8217042a0ac20b7c24b2655041e751810707ae180c12684eb076d057e023847880df0a4c41092350756046c037806d022605f40ba804706c21adc24f84a3084e0c3208dc11b024f121c2e78293075605cc093816f05260194122882102e6105c056831307d21a247169236824f0a4c03284870b9e19642ac806d048a105c056831300be0eac1d780290f261b3c46989bb12ea268462f81251db60f2c1f441258a7200a439885cf03720934132826103a2049c012868b056a1afc1f5815e82370eac02f883b081601bc036811302fa05d4023829306c2046c26481030ae60fe40328125077e1d0c907824b1a9e093c24e8eca824b1b1c0ba8507052605cc20b80ad062606e41d780290f2641dc8f085d30ba217344c380e68237017c08d85850a5a0a4c1d5883b08160934089817d02ea011c0b980ad00ca04941d7802918be26846e492a70a4504962968245104211ac91b85cf0cb61b1c66089010c7a1a241d382210005046e1d5817d00be05d42d98f210b82046c0d88013281a0a4c1d5805f02ea141c0568125082d046e0ba85c10756044c0be805f1e4216cc1498507015a105c1b0811b024b0ebc03286cf02e61e4c014883b081609341228821246e37f400182c506ba049442b88550be24a1c05d411b9076102c037806d008e483c6a7811a84c709d44fd808d091e130212cc27b0f7e1cfa112c3951fce09da10dd18910820dac42141a183421cf20eec73d08fa06862358070811304fc5018088810f06bc03a405f82fa044c1d58361010e017c18381a1125a09141d5811302fa017c1b08087060e068426b41d986c602fa034c30719c221bc03441a1808e1c5435b82ab04b105f620b837503b202b202fc05f02eb0a4c112416d90ba176451d405f852602b404383f90e8e105c283805f058a09140b683af073e05d42f8812582e601943c983130372173c32d86dd1376235440190772082264c4c2890109aa133c4d8838b1d261b7c4a48345024a00b414e41758526122c122416d8756017c0b6816f84420c320b6c293010e017c20b83f90e8e02b418980e5058a091432e82c500ca1b1c534405f87d20a4c0b980ad010e0fe43a3841700be0ebc045839f019e173c3a3801f8a0e06e42e685d30ba2019436c80e7130e267c8f086df14c2077400f8e76819f0c4c4ac89bb119641dc4d989ed130a268c3eb8db118221b7c3e1873114c2366c0ee83ba80bf0eac0898417010e0fe414983e9058e05cc05683611832017c0b68491019d05b6122831302cb173c3448e2d00c9033e0d98047019e05943fb84231e1205ae2fe849682cb) (ReplayFast.packedGroup 6 0x35a0a0c47106de3f5a06bc0d7035a0914001804f032a02b434485cf02e9035e17380d708e211bc7eb40d780be1c8c3e6868916ca2eac59b8b1d0b9e0c4c9118437139627244ac86c7049d027630e8170805f202c0068055013a06b41228003009e00bc0a6824d0862203405683150daa026c06b81410246091c03288450d8e27bc272836c8283053412683e1062a000c2188065108a1b1c12e89ec81af02741228003035a0154006802f029a0934218880d015a1b54138809a805f02740278003035a00343918351032a2034056805f0626035c0a0824d07c221140c889ef13da27d44848921112e09245668d79005e39ec4e6872482830154006876f02ba003402a876f0112065c19593371999035e04e8195101a02b4189805f06a2013c0018245035a06e400680550f9a1a0c347869102be01943638197049a05041f080d7124624e44f783c30906388415f8287057205a20cbc76f0112490c978811e82bf1a0c13940d79226234c20386b0813b187402a800d01ae05345a7833d061a08cc03d809d017905363b78089029a0576243816e829b243c92183d707b6118c13a801300e211d424883dc823f09cc24b849100e1035e18682e70be211c47eb836f086e035c374831b0c3a2eac5d6922300da047c4e440d788e20b9c21b800d00aa0b9c30e8b3726861dbc42188450f221a0c0768dc101ae12440ee411f992a306c86f85a681d701ec374400d90160034001819b009e0e7c08f8245035a06e403283b10c3e18240ae8351032a09ac0a6806313de27b44fa85d10ba6177c4c48913133e225c3718311037e0a24194827709ce22f447982ef0e3244c40759001210d0576186833d017a2fdc34184eb26de3a420a6c80d015a000c0ca830f04d5003600682e6816302c404ec1510409003613289c9192a003430e8f71175d003604e86890d321a5434d8b65175e2e2c2e78bad1a32057c66a814d139627444e489bd132e3254989910b230a081c0e3842904320d7c406800c829b2d940308262813b187404e40b1954a03dc10392f70c0d02763418b65175e2fa42f88bad013a10ec21c880d09720e042cb94751029027647284eb0721015640581e700ca080c0b982450372057439180b7009e0274058865b0b9e210471689ef13da27c401f80b51312259c6e48bfd127a26dc67d8d030bde18f47f78055038e089c0a684bb148902c604e830d03ce09140d6815d0e4602dc40680ad032e093414284310daa13b4058419782ba067c0de824b2486065c24883dd0e6a20ea125c77b08d609cc23992d8813b079c0278065040605cc12281ad02ba02dc34186890d1e1a4440680ad049609341398197092202720cbd24302ba30640cb807084e7121c23b424b8d8e10c4710831507c227bc4f689f111a626244848dc9124226dc2e885d31ed633ec1e18fef05760d5a101c1e702e60acc05b41e790163f5c05b880d0702187440a89cb130e34744e48c9513a2265c5d88bad1fb62eac58e8c391a421b1c21f8c97068e21043068f6b087610dc25c81f90496032c10141bd9132068424884150272125c513820482bb202c0de819b00ca1b3c05b808b005205cc12281ad0372013c28186d9061a17c40ae89ef13da27c44f989891b92267c4db8ef51b121b7c6f48c290622317c3c787d7098a06fc20f82c11292236c478895103ee0c2c0f390871cee032c1fa8fec82bb02dc0de81ad061a05cc0cd82450116013c28180d3005209ac710880d02ba349c19e426b86a2210a130cb65244601841308b36837b202c0de82659fae20541c2861d04c7057c130c233160106f67eb80b7262a18741b889c9192a38844e88997136e272c4cf8987175e2eac662941d098a06f40b5419784ea065a12ecce713b22562006c0f70019095e6728fa6849f325460d89331d7a1172125c933206e30e410c42278d32164431e421f83c6103210ec489132a1212100c2fd03e9074616a81d083f309b412981f7014213548f041eb8372261c67386b91a4a0bdc55b83a082bb05740d6819b009e1184123415d9f5a3cfc4e589d11392261c67389b7192a05745b58bbb16462c1c628837b1b5a078c17084cf0ffe1b34012833882bb267c4c3879502ba1f5c14582e9266a34840b541d185861f720e6c80d00bd068660c81a082d736c444e879522f6062c0b541c3862e089a0d1c129085d05fe2168fbc82fb070c0f8800b053a0bac4d582f90fae0b543b540f98832312407c41758492308a0b8cb651a5e2cda0b7c46b01120cda0b5c25d18d105965d78bad1e522ec20afcbb716ca346466a8b3682a710cc0bf41278e4600a41d0811904ca1f1c4c941198fb60e8208bc723005206e439781530e61041e23a83d8820700a40cd800300ca0ec474886cf262636941a3872f06221a4415d84bb06ed04063318a6880bf0c3414982450526017c26b40ed88da1cf2036c4470f5a085c3d4405f82260eac0368307052602b402f817d082e0d8438a81af035601d40208e670fea092c10e8cb510d221bc21085c507d2039400d92290e7e0ec418180a38002471a00dc71503f201c40d9801a80db105c14980ad062606e402f817d02260eac1b0817302ea011c03680e50146000c16285cf0cc6091418685f100ca003c027870f015203b4735912d049a00a4663873f02021cf2076c0650d9e066c663873f0e7a)) (q (ReplayFast.packedGroup 6 0x7c1238315033601941d88de1130a325463a8c611376212482e81350bba176c222812680ab01440068073048a21bc043824d028a0152043c08b017e175402880870019022e028800d00e600a4122801f048e022c1268315033606e403283b11bc2261464a8c7518c226ec68087db0df61cbc2e985d1065216440f982ed0d222122045c00d10de102c22789eb00aa04e409f839919c206d410584ab060a0342043c01f048e01cc014929500d326146f0806480a3202c06f8245003e091c006804f00a2218c70d880d015a078c0348029073e1b7c4c28075017e042c1a4407588b621542d782c50be217540a581ed252a0664117824c80d3003470d886308b621542d782452382117c1a44051901a037c001804f003e091c0b980ad050a028412d8051017e00ec045819b1c3a498c634405181be014200fc01f061901463048244803f2034405801f00e20034437833d00d2021c77f800d003e21bc19e8069010e45dc03a833d001a014400f886f00d2021c72c80ad0052066c12280cf00c9021e05d8086819f013c0dc80d30706482477a84ef130a325463a8d97040e0d6c0ca83131376101c3488449109101d600f800d00e645dc00683070e2a21bc3c28c9f0ede01d45018d571ff21802038c03700190156006840b0211007e406880b01be05cc006801f00ca218c4b8819b0f260b1436780ad01c606541898029048a013c2e7865b00aa234c4dd907704b625d44d084d518be42d4092401f9016037c0b9804f000600ec045819b048a140c069800d003e00fe05d833c803f037c0b9804f000600ec045819b048a140c069839f005202b40ca831300ca039c00f80ce8077202c01d80df048a00fc06f800d065e0a1201fc0df015a00ec123804f03c6000c0b9805f032a0c4c03282110d8e4aa467d403b9016037c001803b015a09140068065009e00fc038824d067a03dc01a82051f4d00fe36380df02e61e5c00686890b9e196c0738241007e093408e89ea8077037c056805f032a202c06f8173000601943cb8313048a06e402786c701ce00ec12684411fa228dc4f789f1042a262448488d3136e3dac7fe8325047d039e344813281bf2034011c80b01ce0034011886301be116c42a92871c363114085833c81cf003401180df10c631ac5f440e3801a218c1cb80b881bf4c5430e805f0046003446782c517562cdc5128bad0626173c3638be90c4225644dd88d30be208844c98985120a26846628baf185610648f08f6b026a05946c48de91d26107c4a488f103ee3ff4133402385ce202c4068022814300342278a1a80470cf4011800d014201ec06bc30d22ee02ee07b8bf701520a3411440a180460cf4374800d00ef364c5f44071801a113c4f58a0b143609ec03b813f0272004c60c80710e7a16bc1394023901a008c02f8815067a04148ed89cb1392325460d861d166e2d3c5f490df088230442f8800480474c5489c880d0046017c1dc88151396261c4cf89d1136e272464a861d175e0ed46628b1d0f8631a46d481bf02d5008e011913880b7001c8bb4023839a0cf405d861d102a272464a89cb19ce0ee4082800d08f6208459b8a251602203458e831303c6008c3ce8ceb19221d6c2a24023902a272464a91891836274444989b71396261c006847b10420c4c5a681e3031a094c24d8159124e100c14880a100b608f43ef8fe90a22008a05dc1cd007620544e48c950176037c59b40bb8c3a02ea01dc00d081600ea035c20500d502ee4068be9102a272460d8c95163a2d341898a2513a2265c4e585f10c422eb43638d0312b227341a384bd042502be2e7865b12ed00ee05d80af1fe601ac1028ce9188a00ec44c81a080d7041c24b813f002500ee006840b00d604e41ee811f08ea00ea057c0bb001a20c460c8f2b015e0f7423a8012817700342488487183201c413a811a815f0034205845310760f5c0988c18801b202c00640559f2e1cc2006c00d101a233c1628055037206b412285cf0cb60c34057800902c202ec0cd839f032a09348ed842b07c204440a389370d7e28ca057c2450c36034c304861f061a0cf402781ad119e05cc0a688e7015e349c07b82470246078c1758235040e0d4a057c0650d8e0b142e788cf032a017c18980af197a35e2057c0d7062603e44d9899312fe2444162865b0372038c15480af0d0e1e643628d010fba12042758de50695038e189899312fe24dc488865b0b9e1a2c0d284351af61b141a587d10fa606040718d0101ce058c25d8985124a18fa057c65b0b9e07e4154826d04a6097c4c6898903ee028445f889509aa23242f7852f018e02bc0dd414d80ca091430d80d3061a0cf40d681b9119e261c0a68d27043e091a0a6c065119e1b1c16285cf25460652088c065032a0c4c36e40d79ed6326406b4055901a0e040888fd70466015440a4111901a0e0400688cf058a11c418985cf0c3a3d245d540f195f6056c4ac40d783ca0fcc56640bb90c203c201dcce9017500be088825e801b2084017800d101a035c0d68245000602b4344861f01360c3430d80f701a6349c0328247024648dc0dc81e3007627bc4f68989081900ee0f186bb0b9e24cc422903704d200ec21481eb11360d7c47380451a11035e406800d101608cc7eb8fad00ab272c4c38d1d0c3a261c58e8bab1602087c5d6400d901600bc02a800d101a) (ReplayFast.packedGroup 6 0x2dc02f83ad045a18745128fdb175a2ec459b8c97102a0c4c2238429139627444e4805113ba26dc64a8c4f0072156403c82d4807307dc290821b0fb900d600680b700be00e401a813f00a7047464b811e8073017c0068b2116222c9401c8b12806b003405b861d1fb62d3c0518b368047116c1d68f9a802744341be80ac801b004c0118009119e0b1401a8381001a103c184807500a6066a01ac01300be008c43483610171008e1868061048a0d2402a806100ca000c05680e50026017c01a8045035a0c240198022808b041412280e5068611ec6c9824d00b24164000822d088611144f6838d012e094c48c4035848a000c07283610cd600d40d6803300520ec44df8d3a806b000c6c98035049a011402c403581ee364c01a824c80c3018419e406b89fa13fc22c912a80c33f84009805f07020dfc2289176808b027c183870901ee08143038f9b08b216b4280859f0fea1e0c09b80c0808327746828eb90305004e0098009008a066c03286cf01ca010418488cf00ea0bcc16240538d9e0bca022c0450097187408d4045a23e01140208013119e002416287e30d9e11c418982811fad01160098041119e00241628233008a0494098811d021a1b3c03085cf01bd01160098009003a0452020c30d006e004a011c065037203940cd802907621b3c60689e313b6268c64a8311026a1cbc4998e9122160af429c863104be070c4ce401b93ba325444b917f22ea442c2e5401380aa006c03d801301ca02b4001824500ca09343358023035a0c240198d71033600a41d889e30d9e34ec15b84e3134610a434183110e5e096c29683d502720f62011c24d048a06e4072830d0c3e186c19e808701a6364c383804113da277401180291b1901060ca80d30e0e0394335824700ca06e404b8ebb0082066c01483b105961b3c6c68447225a27842e885d31b920462020cebb012e084423d87cd0046239c4888c3d088e094c44d88f9008a0f92011c7230cd61b5c3e689dd127a20a41ef80230b9e1a2409d40238082061417f820480270b9c011801b00f618745d68b1d023628945a78b6516020fdc030804b1c16272c4e889c9166e19d433189dd132e325495791850b7e2ebc5f3803b121e03c4009402385ce006c03d87cd0c3a2c7440a89d11392224c4cb8c9518362eb4580811b08f60c34312862101162cdc98481c1169a1aac441825305e237b200dc02301ca000c122866b003606b418480330c3e00a41d8809b1a76138c2148351244e0e9a00dc01b00a901063b6804107be4914536816f03ae15fc3794041807606145aa8473040a11fc04687b7139d006e18382450e120c3430d833d01a60eb40d58e67008e02240e7822b0126006c26f856e80470b9c020861d175a2c745b28a25023608cc59b802308d1004e487806b002604e423183d680830c34669817b0c3a064c68c8055108610a41dc83070e1218948bb833d01160eb402081af00a6024c0c685c50035064e30e80550e121db41dc83070c4a45dc19e808b008206bc864418580760f4423a832c82f7187458e811b02f62d3a025c211009502ae0c2863c805747142988be3015600aa0c8cc15082633d2006c00d0791063600683b2830300341504033801a00ca0bac00d034d0076006801c82e30034168416b801a160a0b4c00d180d059600684dc82c700341cd4161801a1ad20afc00d25210576006941e80570034015415b801a0dca0acc00d0fdd055e0068364829b0034169414b801a0b7a0a3c00d058d051600682ae827f00349e44139801a3b7a099c00d147904c60068bd2825b00340964127801a2d0a072c00d01c904960068b7081b3003406c411f801a2f6208ec00d1795046e0068bb4822300345f0410d801a2c32085c00d16b504263378df081f300ec1eb8a27011a03c6102847507a103ae3138044810320544e48c9513a2265c4a089cb1da61b1c4c389dd01ce275444b8081218610ec7d983a30439020636383471282060c04083fb11fe055c70540e78eca209c14a86de81c720544e48c9513a2265c4e580e307e22caa071c9dd07de1b1c1a38ed30aea0b6c88c40df801a272c4e48959252a0c4c1c440d18ebe19946f840cf96ca2cdc21b841a819711b43a240bd8b9e03c2050c07f1b360742045cae31b262d3a044c33d08a20c32043c315062609346c9819480eb003418a81c480e719cc352407187fe19d4065813c80ab00341a7405187fe4144705403b82723b0404440238bc20052006c80d0019007e02d833c801b202c1868023015a01440ca8313003e091c006804f00760b14431807112e2173c0b98f41033500ee1868023001a0154039803a80ab008c001804f015a01440ca801f048e066c66880648047202c5f4802300aa0b14028801f05ce11c4043807501d5021e00f87e30c3a2eac5808b1d19a22eb203ac00d037a1e1c006840b021a0f5c09c8ce080ab2fa430e8bad0b9e2c740288b3706262eac00f8b0103c6008c0388a2500be003423d88210d8e26ec6878075130a24141dc86e109aa1512028c80d1016003402a80511b260cf203ac2e700b21ba2028c05100aa058400f80ea80d30cf405e8bf701ee0e640c98f9c80ab2fa4006805110de007c1238073015a013c014839f00aa000c0b08e1b017e01d4034405580a20034122808b00aa021c197824c810f1a2400680730052)))) (q (q (ReplayFast.packedGroup 6 0x8c05f8065001a05cc0728013061206b400a88cf058a296c33189e113c6279c6e489b7112e183c04d803f049a11940228791198e13d48c5817701e6011c1ac82f3027a0e743698025048e0bac16a404789ea1ffc18b83191c761be427b83a0808b004c0068170807f0054162801701ca198c01180bf119e003400981ad14b6278430789e7112e276c48f896b0baa01940b9830903720d0c18a8079034605fc17980c70da21b4c112833f053a170c45e80e8807300541628017004602fc2ea8065119e00340cd8075003a12dc0a2402781ca1e6417c83a111e204ac80e8e9680470034009801701ca005446781ad058a296c4f189b700ca05cc06c824518d6187c1c3819b0296026ca2c8d27048d005e0138f65002a009c0068023119e384416285cf006a004c00b403593a2265c08e8015119e00340b4815f02ba1bdc06f4031802a0b1446783f700260e044814027802a233c01183f700260e0448182c48047004c2088015001a004c4678125070220544e58001168e007400bc0d918d500560068013016e005c07281b9015a06b4184817300ca1e5c011819506a211a400a85e5014d008e00680b7002e05cc0328797048a03940098309061a187c335809b20c6058a00bc0b700260e0400b8023004e1874512826119ae033a013c013001a05940294023802600345908a05192e2c9200bc33d17d2005c05b804b00260e0400680232062095a011d3c500260e0400688151396274466b89dd136e4abc0118c4f0ebe009c5128b651fb63e4c671858d0411009e40a89cb13ba095c009800d0062403200bc01717d1008e009800d176200c45b6401780260e0400680b7102a272c4e489dd192a489c214884302d63f6c80680312061004e186801700be004c07f80350351004e01a8065048a122c01a82450006005c02f80ad0046004c26b4023848a01141a44013806a005c02f8013007e0a12009c01700be00d46c9801300ae091a00bc03500ca00e416280e5048a19742e78023002e0c32011c0ad01ca003402c401780460154013833d001a00d40b9803908aa0b1407282450cba02b40438d93002e011c03080d30122176451d885d24a21e446638a1301ea1d1c3038d1b03f901868df85d9097d009e19e803501ca0034011803908aa0b14122805502e60eb401380d300c21d1c3bb87791d3249140d989e3094a26dc16e8d98804f11540548cc702d9008e01c82c5006a173c07282450cba00340328173015a06e4126829b062a00041f6823700f239ac4f089db00e226cc30f80c70da21b3c369891f0c12026c112829d017e23cc011824703be009ca1381c902520be2011c0350372019436986d1053e237c14e80e5015a00044d98245001a05cc1168023052e07c40ca828f05121f7c8ab85b7087901661c3819b00ea1c2a023ce8f06764c8a01cc035048a122c19e85f1001a00d401c828502e6019412380030f2e015436b8245015a06e407280871b260654108820d146e1124038861b04221e5c02389ef13da37244ee87db1ba6313c06486d1004a01ea023c797012e011c12f8059129627846e48222807300d4122848b00720cf203dc66b0f2e01ec3af85b911ad01ee3cb81f503ee07ec023894313de372413e808e80f30c542654039806a091426b803501ca06e4056800d02e6000c122805500ca021c05d80390329011e75d8078807301c4335822d0f2e11ec02389b313da07248c480390ec20ff485f828f14d9011e28380710cd61e5c36b89dd189e016406481f503f6250c023807913de3724749832512b2023c368802480f3462404b826c808f011c38783ad045a11ec03e8ebb089214844f789f1146e244c4db820706961f7412a80db0b6607bc05283bc80ef111488c405d88b23e7202ccc4f019222e40fb4035806a0cf202bc44f032244ac2398e82806b012c01a8105001a11ec02c811300ae20f416288cf0c3a28945d68bb1166e2c04984881501a21aac189939d025e272c4e889c900a22bec4db8893132e306c0ff805d069a24c44a6818703aa1134070870100fe3ab482984f90a1a1f72030c25908aa28ec0ce40578226003403d80b700ae2c745128fdb175a2ec459b8b012612338c40a8c9706261aac070818b13a227242238051132e32543808883066a034425c40578226003403090311642015c59240618226018403b879700af4f9402b407796762c141898815041a01444e486ab192a3aec86a8c870ebe042202bc113102a1e5c64b89d11392338c4db8997192a1a3c34887970c4e1af455c805704be1684108894b04450186089800d178e2cfc5848815062608449ce89d113921aac22484471126265c64a888304be0bc444f80eb0475016602c80ff17d1016601a807b00b20dfc03b8b1280b3003405b803500f60d0c082847b00b22c745128fdb175a2ec40458b0119c6205464b8b8b0d3e272c4e889c90d3a16844ee89b71126265c64a8e63041e414c62784f50e0214342a980510141016603b800d016e00d4a2190930f2e325c9f284291f3a4e9201ac04b006a233c06b805f00aa003430e8bad17622cdc1898051058a0344512881513962774627805d128a07ec4b286d70c42198c03780c7017900d606b805f045a003423d80b7006a05ac08d811d023e325c40a8ce313a227244db8c950d7a015a01acfe108f6035c01a800d025a) (q (ReplayFast.packedGroup 6 0x65403689ed1d760d5200bc0050002091400186890b9e019c30d80d3067a0c346a4805c802300140a6800303360ec49024001800a05340018245000219ac00889ed0c12277405f801f0d0100460028031002200ec00f80351a4602fa008c005029a01940cd802907621a0488589e30852268c12883d4800300141228065009e1b1c001824d0002065404280270a0e00941238211002e27bc4f686091b92234c4ee8dd30dfe174400887ab134d009e00284d6804b00f419e4011800a053402785f90021005e0a68005000e013c363807300da110475c8097108a094c11c894d002227846e488d3080e17dc67f4011800a0534003804f199e0fbc0fa4001861a00140a68065009e0094122866b0be200040cd868113c2278c4ed8dc9134632546b68102800300e400b802108b21edc0009065059e032c0084025829a0014122804f00ca0224069808302b60b242098021002f1ed401240078372001619e804b17d2004c003801701b200140238027005600740164027802e009a023c017058a009a000cd77000101166f38000801b0034087403d807a0002020c00d09d100fe683800080730e3c000403598260002018c4050001005e000880f0096005c0048007000a0074162802d809a45a44f08cd70a25005e009804b22ee0b9c01680170062198c0038bf3102a37c470589cb13a2272414c8987132e325468e809d2272187434d8fd7175a0fec0c140318cc600041c98007000a2fa47cd8ae5085201343f18d3b1be21e840184017800e00b400b8bf3102a272c4c38d1d13aa225c4e48c1b192a27444cb8fd708e210dc6978fb3199600d430e82e5175641c45d6918d031215d200bc001072600145f48f9b08ae005c285402d80960b9c0168007045a00d63e68fd70c3a05045128bab01022eb2016c0070465006600083a5080a0b14658845521c215a40e58341094a03540d88018803f000420280f8800b0cf400f802d0009007e8bb801f00362fa2016c33d0002016c000801f1a0e03dc5f4400797d245dc000818f000d007e00f802d000b05040024031960a0e145b4402d803e00b45f48001000a04840a88a751cea3e9a016c233003f007c5f4402588e611d41e8810702ce3c52010c00119ea0b5a00fc069003e000200ac6670029005e2398fa6800b0cf40a68001101e005c00282c5102a272c4ee849522ee000416280071dce006c8b48747009a0f3c663845f1986055a00dc2310001005e02580131a820014004801713ba013416286e91be245fc0b04017800200145f49177067a001c000886908b6379c683802101fa03bc8b5401587e220b2002c001101e0012009c80f000100161868015002e00c43ba800517722f0c5b38b511452006a002c015002e00c43ba8005179a2d745b98b450d8e0f9c18d82f3102a272c4e489d51f66261c4ee8921139a306c44b80e71b0e0f0c1e281791e69001600a801700621dd40098005145a00945b44005802a005c01880130eea17c440a89cb13a227244c389dd132e325460d8d1d07de0014020802d004a2cba009c77516a628445a38b2d002620548c880c3139627444e48fb3132e325485e8182802f00542f88016805b110418d8c9518363bcc75e8ccb005900c60008015003d00b686f84b88037325c40a8e29139627244ea8fb30ce6006a012c3e7102a38a44e589c913aa3ecc33989dd192a225c1f786331c4206dc3a68482802b012c40a89cb130e277468e8015005a00c4173800113a2265c37480e301620cf200ad13905ce009440a89cb130e34744e489d1132e1ba488f89dd07de32544c38ed30d8e005402080e30f2234647ed80350e8e3b048f082a70292133c100403580020e3c07680110e7a1cfc23a81d308b202ca012c025046500c69629300805b2eb43358a16804b009405b40278c3a0562012d1390dd220544e589871a3a447c40a89cb13ba0fbc4e48c9513a2265c20980e3008208142ff806b2229001603b80e3206e2ce449d831b0882377c0028afb01b9005e08581110236049c09f88151396272464a8c1b10863ae43158004802b20544e48c95087e210c10384290165004e0c08b5314222d745a887cd010100361938001801a004c00a82c5119e00041d5801701ca06e40d6830902e601940ca831300aa1b5c52d866305e627844f189e70a7e29b436886d3122626dc44b80c704de0a7446c80250da600b40f48467004e290a016c88f2316009e3cc8152804b1d7c3b08024802f00b47b28015002600041d58055005a0474006811f058a173c01388cf1c2200d436b81270626491c4e58afb12b200c41f08017021500c63698e1113a226dc18981330936033482780c7053a05f417c83d2805b00c4013c01300020eac02a86d7002a233c162800d024a2da45b68a15165e205418980d1139601444b289dd189e07ec4a18161017a1884063806e80471e4c3a583111ade3a4c13340178026003406c802a800300544678017004600e401f83610026048c0d683790136011412683150e4602fc032800d02e6039418482c505e6296c33186d10da627844ed89e71212247c49281a3004e0004095802d0bea409a000c0e5002606b40068173000226cc8c586d30da206e413781f107c607d43af82e311ae16d41d04027862a1e6c3cc8027207a0e82022c013001a11941ac817101e6331a01fc039002e) (ReplayFast.packedGroup 4 0x5340018005032a0b142f8800f801e0912006c01300060004002814d000e002416282450cba116c01f834300ca013c29d875912d21b1c4ed8d6b124a13240088247008607840ed8017017e05d42ea8d1f0aba12d4896844b016a003200bc00501ee03f404d8049198e21742fe86290a4e034a008c003029a00140278009058a091432e80650d8e35ac264803f08b600e427d8d91061a03ec2c78020801300040028013028d000e000800502e50006009830d000a05340038011032a0004004802900ca013c122800301060b142e7819b0cba20944f189a3026a27846e4898913b606b43e685f1002e1a2c8b78d6f005e3bea00bc14d000e1b3c080831f063a173c32e882513c6268c09a89e51302276c49289e11b922c5c04c8539053a252414184f90f4a085c3814011800a053400080090052019402782450106034c19e801b0915000e18680370003004c186833d029a00141228001035a013c0018065002e091c019866b0762004403186831f4e065200bc005029a091400081ad009e000c032801706a200cc3358029076234ea00bc005029a09140d68d270066034c0148082800305340038005000211ec027800300ca1f34122865d0d12005c1dc80310c3602bc4ed897d1b1a17e44ad8765008205540a7833d061a1b148138d93127a))) (q (q (ReplayFast.packedGroup 3 0x4c0028009001a01940cd86cf001e004400280bf048a3e2c00c8615007a026a008c003000205340028009058a003c05f85d500ca00340cd87930d9e0e1c00e8045049a081c1c5899313ba267c4de801506460c8408b400f800600142f8804f00ca00340cd87930d9e00241628011032a0014003814d001e000a008c00500020534001800703360e1c162801d049a173c331824522d203144ed868b07510036009800500ca003400b8009009e1b1c0088019800605340028001017e013c3ac82c5048a197430a81d901360064042401780260014032804f001a002400880bf05b2001405f803d013618541224011800e) (ReplayFast.packedGroup 2 0x53433185cf01563cea007c001000a05340018007028e0b140278759001a065400481ad00ca0934042824307ce10ac72a82a513c2278c4ed8143131237244db891f18e21f541e181bf04f100360098001000a019402786c7028e0b140068005029a000c02783830ab500361868001000a051c00d833c8013)) (q (ReplayFast.packedGroup 1 0x1b1c162800f0772198c0808d6b104a0c7c18e84cf09aa27844f189db053e002c6e489b71346025449288f712ae1f541d080110a7a1e4c26280228023) (ReplayFast.packedGroup 0 0x130002001c002814d000600340ca8009035a019402781470eb2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2465175 : (runProg 6 (evenMask 217) (s2465175,get4 s2465175 0) p2465175).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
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
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  intro h42 h44 h52 h58 h59 h61 h64 h112 h115 h122
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2465175 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z2928 57),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z895,Z3903,Z895,Z895⟩,Z1502,(R (R (R Z2219 u105 105) u108 108) u123 123)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3319,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1053 u69 69),Z3972,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1595,(R (R Z2381 u106 106) u112 112)⟩,⟨⟨Z522,Z3555,Z522,Z522⟩,⟨Z1200,(R Z4040 u112 112),Z1200,Z1200⟩,Z1783,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u7 Z697 7),Z3762,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1391,Z4109,Z1391,Z1391⟩,(R u70 Z1950 70),Z2791⟩⟩,⟨⟨⟨Z35,Z3158,Z35,Z35⟩,⟨Z929,Z3921,Z929,Z929⟩,Z1529,(R u44 (R u42 Z2237 42) 44)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3372,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1093 70),Z3988,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1629,Z2404⟩,⟨⟨Z584,Z3591,Z584,Z584⟩,⟨(R u57 Z1234 57),(R Z4057 u115 115),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1846 u108 108),(R Z2698 u115 115)⟩,⟨⟨Z735,Z3805,Z735,Z735⟩,⟨Z1411,Z4135,Z1411,Z1411⟩,(R u71 Z1993 71),Z2817⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z981,Z3937,Z981,Z981⟩,Z1547,(R Z2299 u61 61)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3441,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1127 7),Z4006,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u65 Z1670 65),Z2444⟩,⟨⟨Z625,Z3633,Z625,Z625⟩,⟨(R Z1316 u89 89),Z4074,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1881,(R Z2750 u125 125)⟩,⟨⟨(R u1 Z800 1),Z3839,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1440,Z4151,Z1440,Z1440⟩,Z2038,(R Z2853 u115 115)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3292,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1013,Z3954,Z1013,Z1013⟩,Z1571,(R u42 Z2334 42)⟩,⟨⟨Z484,Z3496,Z484,Z484⟩,⟨Z1170,Z4023,Z1170,Z1170⟩,(R Z1741 u106 106),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u70 Z661 70),Z3691,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1375,Z4092,Z1375,Z1375⟩,(R u6 Z1915 6),Z2768⟩,⟨⟨Z858,Z3876,Z858,Z858⟩,⟨Z1482,Z4167,Z1482,Z1482⟩,(R u44 (R u42 Z2121 42) 44),Z2890⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u122 (R u121 Z2976 121) 122),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z900,Z3907,Z900,Z900⟩,Z1510,(R u44 (R u42 Z2224 42) 44)⟩,⟨⟨(R u71 Z308 71),Z3325,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1063 6),Z3976,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1612 u64 64),Z2385⟩,⟨⟨Z555,Z3566,Z555,Z555⟩,⟨Z1210,Z4044,Z1210,Z1210⟩,Z1800,Z2686⟩,⟨⟨(R u7 Z704 7),Z3778,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1395,Z4123,Z1395,Z1395⟩,(R u7 Z1962 7),Z2800⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z949 u115 115),Z3925,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1534,(R u44 Z2241 44)⟩,⟨⟨Z368,Z3378,Z368,Z368⟩,⟨(R u70 Z1100 70),Z3992,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1636,Z2422⟩,⟨⟨Z596,Z3602,Z596,Z596⟩,⟨Z1271,Z4061,Z1271,Z1271⟩,(R Z1850 u108 108),Z2707⟩,⟨⟨Z755,Z3816,Z755,Z755⟩,⟨Z1416,Z4139,Z1416,Z1416⟩,(R u71 Z2000 71),Z2821⟩⟩,⟨⟨⟨Z188,(R (R Z3237 u59 59) u61 61),Z188,Z188⟩,⟨Z991,Z3942,Z991,Z991⟩,Z1553,Z2306⟩,⟨⟨(R u42 Z437 42),Z3451,(R u42 Z437 42),(R u42 Z437 42)⟩,⟨(R u71 Z1142 71),Z4010,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1693,(R u57 Z2493 57)⟩,⟨⟨Z633,Z3644,Z633,Z633⟩,⟨(R Z1344 u59 59),Z4078,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1889,Z2754⟩,⟨⟨(R u1 Z809 1),Z3858,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨(R Z1453 u61 61),(R Z4155 u115 115),(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R Z2061 u112 112),(R Z2857 u115 115)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3299,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1027 u5 5),Z3960,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1576,(R u42 Z2340 42)⟩,⟨⟨Z495,Z3510,Z495,Z495⟩,⟨Z1178,Z4027,Z1178,Z1178⟩,(R Z1745 u106 106),Z2579⟩,⟨⟨(R u70 Z670 70),Z3713,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1379,(R Z4096 u115 115),Z1379,Z1379⟩,(R u6 Z1923 6),Z2777⟩,⟨⟨Z868,Z3880,Z868,Z868⟩,Z1486,(R u44 (R u42 Z2128 42) 44),Z2900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u122 (R Z2998 u106 106) 122),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z907,Z3911,Z907,Z907⟩,Z1514,(R u44 Z2228 44)⟩,⟨⟨(R u71 Z312 71),Z3333,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1071 6),Z3980,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1617,Z2392⟩,⟨⟨Z574,Z3574,Z574,Z574⟩,⟨Z1215,Z4048,Z1215,Z1215⟩,Z1812,Z2690⟩,⟨⟨(R u71 Z720 71),Z3784,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1403,Z4127,Z1403,Z1403⟩,(R u7 Z1971 7),Z2806⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u122 Z3195 122),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z953,Z3929,Z953,Z953⟩,Z1538,Z2278⟩,⟨⟨(R u1 Z379 1),Z3385,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1110,Z3998,Z1110,Z1110⟩,Z1640,(R Z2430 u112 112)⟩,⟨⟨Z609,Z3611,Z609,Z609⟩,⟨Z1280,Z4065,Z1280,Z1280⟩,Z1858,(R Z2722 u61 61)⟩,⟨⟨Z771,Z3826,Z771,Z771⟩,⟨Z1420,(R Z4143 u112 112),Z1420,Z1420⟩,Z2005,Z2830⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3257,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z999,Z3946,Z999,Z999⟩,Z1562,(R Z2324 u105 105)⟩,⟨⟨Z450,Z3472,Z450,Z450⟩,⟨(R u71 Z1150 71),Z4014,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1705,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z642 6),Z3663,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1348 u59 59),Z4083,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R Z1900 u69 69),Z2759⟩,⟨⟨(R u65 Z824 65),Z3862,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1462,Z4159,Z1462,Z1462⟩,(R u57 (R u42 Z2072 42) 57),Z2869⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3308,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1035,(R Z3964 u112 112),Z1035,Z1035⟩,Z1582,Z2345⟩,⟨⟨Z504,Z3519,Z504,Z504⟩,⟨Z1187,Z4031,Z1187,Z1187⟩,Z1754,Z2586⟩,⟨⟨(R u70 Z677 70),Z3733,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1383,Z4100,Z1383,Z1383⟩,(R u70 Z1935 70),Z2782⟩,⟨⟨Z876,Z3884,Z876,Z876⟩,Z1491,Z2170,Z2906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u122 Z3091 122),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z919,Z3915,Z919,Z919⟩,Z1519,(R u44 Z2233 44)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3341,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1077 6),Z3984,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1623,Z2396⟩,⟨⟨(R Z578 u108 108),Z3581,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u57 Z1226 57),Z4053,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1832,(R Z2694 u115 115)⟩,⟨⟨(R u71 Z727 71),Z3791,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1407,Z4131,Z1407,Z1407⟩,(R u7 Z1977 7),Z2812⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u122 Z3202 122),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z975 u52 52),Z3933,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1543,Z2287⟩,⟨⟨Z391,Z3410,Z391,Z391⟩,⟨(R u7 Z1120 7),Z4002,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u1 Z1650 1),Z2437⟩,⟨⟨Z616,Z3616,Z616,Z616⟩,⟨(R Z1293 u58 58),Z4070,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1869,Z2736⟩,⟨⟨(R Z790 u112 112),Z3830,(R Z790 u112 112),(R Z790 u112 112)⟩,⟨Z1428,(R Z4147 u115 115),Z1428,Z1428⟩,Z2025,Z2840⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3261 u125 125),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1003,Z3950,Z1003,Z1003⟩,Z1566,Z2329⟩,⟨⟨(R Z473 u106 106),Z3488,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u71 Z1156 71),Z4018,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1720,Z2548⟩,⟨⟨(R u6 Z650 6),Z3674,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4087,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1905,Z2764⟩,⟨⟨Z847,Z3868,Z847,Z847⟩,⟨(R Z1478 u125 125),Z4163,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u57 Z2080 57),(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R Z3315 u112 112),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1043,(R Z3968 u115 115),Z1043,Z1043⟩,Z1586,Z2365⟩,⟨⟨Z513,Z3545,Z513,Z513⟩,⟨Z1193,Z4035,Z1193,Z1193⟩,Z1768,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u7 Z688 7),Z3756,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1387,(R Z4105 u112 112),Z1387,Z1387⟩,(R u70 Z1944 70),Z2786⟩,⟨⟨Z884,Z3898,Z884,Z884⟩,Z1496,Z2188,Z2910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z896,Z3904,Z896,Z896⟩,Z1505,(R (R (R Z2220 u105 105) u108 108) u123 123)⟩,⟨⟨(R u71 Z301 71),Z3320,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1055 u69 69),Z3973,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1609 u64 64),Z2382⟩,⟨⟨Z526,Z3559,Z526,Z526⟩,⟨Z1202,Z4041,Z1202,Z1202⟩,(R Z1795 u115 115),(R Z2620 u59 59)⟩,⟨⟨(R u7 Z700 7),Z3763,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1392,Z4110,Z1392,Z1392⟩,(R u70 Z1951 70),Z2792⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3178,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z935,Z3922,Z935,Z935⟩,Z1530,(R u44 (R u42 Z2238 42) 44)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3373,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1095 70),Z3989,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1633,Z2419⟩,⟨⟨Z586,Z3593,Z586,Z586⟩,⟨(R u57 Z1235 57),Z4058,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1847 u108 108),Z2700⟩,⟨⟨Z739,Z3806,Z739,Z739⟩,⟨Z1412,Z4136,Z1412,Z1412⟩,(R u71 Z1994 71),Z2818⟩⟩,⟨⟨⟨Z141,(R (R (R Z3233 u59 59) u61 61) u64 64),Z141,Z141⟩,⟨Z984,Z3938,Z984,Z984⟩,Z1549,(R Z2300 u61 61)⟩,⟨⟨Z421,Z3443,Z421,Z421⟩,⟨(R u7 Z1129 7),Z4007,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u65 Z1673 65),(R u44 Z2453 44)⟩,⟨⟨(R Z627 u69 69),Z3635,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1322,Z4075,Z1322,Z1322⟩,Z1883,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u1 Z802 1),Z3840,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R Z1450 u61 61),Z4152,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2043,(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3294,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1019,Z3955,Z1019,Z1019⟩,Z1572,(R u42 Z2335 42)⟩,⟨⟨Z486,Z3501,Z486,Z486⟩,⟨Z1172,(R Z4024 u112 112),Z1172,Z1172⟩,Z1742,(R Z2566 u58 58)⟩,⟨⟨(R u70 Z664 70),Z3696,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1376,Z4093,Z1376,Z1376⟩,(R u6 Z1918 6),Z2770⟩,⟨⟨Z860,Z3877,Z860,Z860⟩,Z1483,(R u42 Z2122 42),Z2892⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u122 (R u121 Z2977 121) 122),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z902,Z3908,Z902,Z902⟩,Z1511,(R u44 (R u42 Z2225 42) 44)⟩,⟨⟨(R u71 Z309 71),Z3327,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1065 6),Z3977,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1613 u64 64),Z2386⟩,⟨⟨Z558,Z3568,Z558,Z558⟩,⟨Z1212,Z4045,Z1212,Z1212⟩,(R u44 Z1804 44),Z2687⟩,⟨⟨(R u7 Z706 7),Z3780,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1398,(R Z4124 u112 112),Z1398,Z1398⟩,(R u7 Z1965 7),Z2801⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3182 u61 61) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z950 u115 115),Z3926,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1535,(R u44 Z2242 44)⟩,⟨⟨(R u1 Z370 1),Z3380,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1102 70),Z3995,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1637,Z2424⟩,⟨⟨Z599,Z3603,Z599,Z599⟩,⟨Z1272,Z4062,Z1272,Z1272⟩,(R Z1851 u108 108),Z2712⟩,⟨⟨Z758,Z3817,Z758,Z758⟩,⟨Z1417,(R Z4140 u112 112),Z1417,Z1417⟩,(R u71 Z2002 71),Z2823⟩⟩,⟨⟨⟨Z189,Z3245,Z189,Z189⟩,⟨Z992,Z3943,Z992,Z992⟩,Z1555,Z2311⟩,⟨⟨(R u42 Z440 42),Z3456,(R u42 Z440 42),(R u42 Z440 42)⟩,⟨(R u71 Z1144 71),Z4011,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1694,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z635 6),Z3645,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1345 u59 59),Z4080,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1890,Z2755⟩,⟨⟨(R u1 Z811 1),Z3859,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R Z1454 u61 61),(R Z4156 u115 115),(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R Z2062 u112 112),(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3301,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1028 u5 5),Z3961,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1578,(R u42 Z2341 42)⟩,⟨⟨Z496,Z3512,Z496,Z496⟩,⟨Z1181,Z4028,Z1181,Z1181⟩,Z1746,(R u122 Z2581 122)⟩,⟨⟨(R u70 Z673 70),Z3719,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1380,Z4097,Z1380,Z1380⟩,(R u6 Z1924 6),Z2778⟩,⟨⟨Z872,Z3881,Z872,Z872⟩,Z1487,(R u44 (R u42 Z2130 42) 44),Z2902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3052,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z911,Z3912,Z911,Z911⟩,Z1516,(R u44 Z2229 44)⟩,⟨⟨(R u71 Z313 71),Z3335,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1073 6),Z3981,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1618,Z2393⟩,⟨⟨(R Z575 u108 108),Z3575,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u57 Z1220 57),Z4049,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1828,Z2691⟩,⟨⟨(R u71 Z721 71),Z3786,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1404,Z4128,Z1404,Z1404⟩,(R u7 Z1973 7),Z2807⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u122 Z3196 122),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z962,Z3930,Z962,Z962⟩,Z1539,Z2280⟩,⟨⟨(R u1 Z383 1),Z3386,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1113 7),(R Z3999 u112 112),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u1 Z1644 1),(R Z2432 u112 112)⟩,⟨⟨Z610,Z3613,Z610,Z610⟩,⟨Z1281,Z4067,Z1281,Z1281⟩,Z1860,(R Z2726 u61 61)⟩,⟨⟨Z777,Z3827,Z777,Z777⟩,⟨Z1421,(R Z4144 u112 112),Z1421,Z1421⟩,Z2011,Z2834⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3258 u123 123) u125 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1000,Z3947,Z1000,Z1000⟩,Z1563,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z453,Z3479,Z453,Z453⟩,⟨(R u71 Z1152 71),Z4015,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u42 Z1707 42),(R u57 Z2503 57)⟩,⟨⟨(R u6 Z644 6),Z3665,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1354,(R Z4084 u115 115),Z1354,Z1354⟩,(R Z1901 u69 69),Z2760⟩,⟨⟨(R u65 Z830 65),Z3863,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1468,Z4160,Z1468,Z1468⟩,(R u57 (R u42 Z2074 42) 57),Z2875⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3311 u112 112),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1037,Z3965,Z1037,Z1037⟩,Z1583,(R u42 Z2346 42)⟩,⟨⟨Z506,Z3521,Z506,Z506⟩,⟨Z1189,Z4032,Z1189,Z1189⟩,Z1758,(R Z2590 u113 113)⟩,⟨⟨(R u70 Z679 70),Z3735,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1384,Z4101,Z1384,Z1384⟩,(R u70 Z1938 70),Z2783⟩,⟨⟨Z878,Z3885,Z878,Z878⟩,Z1492,(R u44 Z2175 44),Z2907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u122 Z3093 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z924,Z3916,Z924,Z924⟩,Z1522,(R u44 (R u42 Z2234 42) 44)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3351,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1086 70),Z3985,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1626,Z2398⟩,⟨⟨(R Z579 u108 108),Z3582,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u57 Z1229 57),Z4054,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1835,(R Z2695 u115 115)⟩,⟨⟨(R u71 Z729 71),Z3792,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1408,(R Z4132 u112 112),Z1408,Z1408⟩,(R u7 Z1978 7),Z2813⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3208 u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z976 u52 52),Z3934,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1544,Z2289⟩,⟨⟨(R u65 Z396 65),Z3417,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1122 7),(R Z4003 u115 115),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u1 Z1653 1),Z2439⟩,⟨⟨Z618,Z3619,Z618,Z618⟩,⟨(R Z1294 u58 58),(R Z4071 u115 115),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1874 u5 5),Z2742⟩,⟨⟨Z792,Z3833,Z792,Z792⟩,⟨Z1429,Z4148,Z1429,Z1429⟩,Z2028,Z2841⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3262 u123 123),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1004,Z3951,Z1004,Z1004⟩,Z1567,(R u42 Z2330 42)⟩,⟨⟨Z474,Z3489,Z474,Z474⟩,⟨Z1158,Z4019,Z1158,Z1158⟩,Z1722,Z2551⟩,⟨⟨(R u6 Z651 6),Z3675,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4088,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u6 Z1909 6),Z2765⟩,⟨⟨Z849,Z3873,Z849,Z849⟩,⟨(R (R Z1479 u89 89) u125 125),Z4164,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R u57 Z2081 57),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u7 Z294 7),(R Z3316 u112 112),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1045,Z3969,Z1045,Z1045⟩,Z1587,(R (R Z2376 u106 106) u112 112)⟩,⟨⟨Z516,Z3546,Z516,Z516⟩,⟨Z1194,Z4036,Z1194,Z1194⟩,Z1773,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u7 Z691 7),Z3757,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1388,Z4106,Z1388,Z1388⟩,(R u70 Z1946 70),Z2787⟩,⟨⟨Z889,Z3900,Z889,Z889⟩,Z1497,(R Z2196 u59 59),Z2911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u122 (R u121 Z2973 121) 122),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,Z3905,Z897,Z897⟩,Z1508,(R (R Z2221 u108 108) u123 123)⟩,⟨⟨(R u71 Z302 71),Z3321,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1057,Z3974,Z1057,Z1057⟩,(R Z1610 u64 64),Z2383⟩,⟨⟨Z527,Z3563,Z527,Z527⟩,⟨Z1204,(R Z4042 u115 115),Z1204,Z1204⟩,(R Z1798 u115 115),Z2684⟩,⟨⟨(R u7 Z701 7),Z3775,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1393,Z4111,Z1393,Z1393⟩,Z1952,Z2793⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z947 u115 115),(R Z3923 u112 112),(R Z947 u115 115),(R Z947 u115 115)⟩,Z1532,(R u44 (R u42 Z2239 42) 44)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3375,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1097 70),Z3990,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1634,Z2420⟩,⟨⟨Z587,Z3596,Z587,Z587⟩,⟨Z1237,Z4059,Z1237,Z1237⟩,Z1848,Z2704⟩,⟨⟨Z749,Z3809,Z749,Z749⟩,⟨Z1413,Z4137,Z1413,Z1413⟩,(R u71 Z1997 71),Z2819⟩⟩,⟨⟨⟨Z163,(R (R (R Z3234 u59 59) u61 61) u64 64),Z163,Z163⟩,⟨Z986,Z3939,Z986,Z986⟩,Z1550,(R Z2301 u61 61)⟩,⟨⟨(R u42 Z428 42),Z3445,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u7 Z1130 7),Z4008,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u65 Z1679 65),(R Z2459 u64 64)⟩,⟨⟨(R Z628 u69 69),Z3641,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1330,Z4076,Z1330,Z1330⟩,Z1884,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u1 Z804 1),Z3841,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R Z1451 u61 61),(R Z4153 u115 115),(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2049,(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3295,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1022,Z3956,Z1022,Z1022⟩,Z1573,Z2337⟩,⟨⟨Z490,Z3505,Z490,Z490⟩,⟨Z1174,Z4025,Z1174,Z1174⟩,(R Z1743 u106 106),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u70 Z667 70),Z3708,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1377,(R Z4094 u112 112),Z1377,Z1377⟩,(R u6 Z1920 6),Z2771⟩,⟨⟨Z863,Z3878,Z863,Z863⟩,Z1484,(R u42 Z2124 42),Z2896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u122 (R u121 Z2979 121) 122),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z903,Z3909,Z903,Z903⟩,Z1512,(R u44 (R u42 Z2226 42) 44)⟩,⟨⟨(R u71 Z310 71),Z3328,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1067 6),Z3978,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1614,Z2388⟩,⟨⟨Z559,Z3570,Z559,Z559⟩,⟨Z1213,Z4046,Z1213,Z1213⟩,Z1806,Z2688⟩,⟨⟨(R u71 Z714 71),Z3782,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1400,Z4125,Z1400,Z1400⟩,(R u7 Z1967 7),Z2803⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3183 u58 58) u61 61),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z951,(R Z3927 u115 115),Z951,Z951⟩,Z1536,(R u44 Z2243 44)⟩,⟨⟨(R u1 Z373 1),Z3382,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1103 70),Z3996,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1638,Z2425⟩,⟨⟨(R Z601 u5 5),Z3606,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1274,Z4063,Z1274,Z1274⟩,Z1852,Z2713⟩,⟨⟨Z760,Z3823,Z760,Z760⟩,⟨Z1418,(R (R Z4141 u112 112) u115 115),Z1418,Z1418⟩,(R u71 Z2003 71),Z2824⟩⟩,⟨⟨⟨Z190,Z3246,Z190,Z190⟩,⟨Z995,Z3944,Z995,Z995⟩,Z1558,Z2317⟩,⟨⟨Z442,Z3469,Z442,Z442⟩,⟨(R u71 Z1146 71),Z4012,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1699,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z638 6),Z3651,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1346 u59 59),Z4081,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1892,Z2757⟩,⟨⟨Z814,Z3860,Z814,Z814⟩,⟨Z1456,(R Z4157 u115 115),Z1456,Z1456⟩,(R u57 (R u42 Z2067 42) 57),Z2859⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3303,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1032,Z3962,Z1032,Z1032⟩,Z1579,(R u42 Z2342 42)⟩,⟨⟨Z501,Z3515,Z501,Z501⟩,⟨Z1184,Z4029,Z1184,Z1184⟩,Z1749,(R u122 Z2582 122)⟩,⟨⟨(R u70 Z674 70),Z3721,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1381,Z4098,Z1381,Z1381⟩,(R u6 Z1925 6),Z2780⟩,⟨⟨Z873,Z3882,Z873,Z873⟩,Z1488,(R u44 (R u42 Z2132 42) 44),Z2903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z913,Z3913,Z913,Z913⟩,Z1517,(R u44 Z2230 44)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3337,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1074 6),Z3982,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1620,Z2394⟩,⟨⟨(R Z576 u108 108),Z3577,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u57 Z1223 57),Z4050,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1829,Z2692⟩,⟨⟨(R u71 Z723 71),Z3787,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1405,Z4129,Z1405,Z1405⟩,(R u7 Z1974 7),Z2808⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u122 Z3197 122),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z973 u52 52),Z3931,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1540,Z2283⟩,⟨⟨(R u1 Z385 1),Z3388,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1116 7),(R Z4000 u112 112),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u1 Z1647 1),(R Z2433 u112 112)⟩,⟨⟨Z612,Z3614,Z612,Z612⟩,⟨(R Z1291 u58 58),Z4068,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1864,Z2729⟩,⟨⟨(R Z787 u112 112),Z3828,(R Z787 u112 112),(R Z787 u112 112)⟩,⟨Z1426,(R Z4145 u112 112),Z1426,Z1426⟩,Z2014,Z2835⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3259 u123 123) u125 125),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1001,Z3948,Z1001,Z1001⟩,Z1564,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z459,Z3481,Z459,Z459⟩,⟨(R u71 Z1153 71),Z4016,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u42 Z1710 42),(R u57 Z2505 57)⟩,⟨⟨(R u6 Z647 6),Z3668,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1365,Z4085,Z1365,Z1365⟩,(R Z1902 u69 69),Z2761⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3864,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4161,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R u57 Z2076 57),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3313 u112 112),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1039,Z3966,Z1039,Z1039⟩,Z1584,(R u42 Z2348 42)⟩,⟨⟨Z507,Z3522,Z507,Z507⟩,⟨Z1190,Z4033,Z1190,Z1190⟩,Z1760,Z2607⟩,⟨⟨Z682,Z3737,Z682,Z682⟩,⟨Z1385,Z4103,Z1385,Z1385⟩,(R u70 Z1940 70),Z2784⟩,⟨⟨Z880,Z3886,Z880,Z880⟩,Z1493,(R u44 Z2177 44),Z2908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3096,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z925,Z3919,Z925,Z925⟩,Z1523,(R u44 (R u42 Z2235 42) 44)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3352,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1089 70),Z3986,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1627,Z2399⟩,⟨⟨Z580,Z3585,Z580,Z580⟩,⟨(R u57 Z1231 57),(R Z4055 u112 112),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1837,(R Z2696 u115 115)⟩,⟨⟨(R u71 Z730 71),Z3801,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1409,Z4133,Z1409,Z1409⟩,(R u71 Z1988 71),Z2814⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3211,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z977 u52 52),Z3935,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1545,(R Z2297 u61 61)⟩,⟨⟨(R u65 Z399 65),Z3424,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1124 7),(R Z4004 u115 115),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u1 Z1655 1),(R u44 Z2440 44)⟩,⟨⟨Z619,Z3620,Z619,Z619⟩,⟨(R Z1295 u58 58),Z4072,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1875 u5 5),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u1 Z795 1),Z3835,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1434,Z4149,Z1434,Z1434⟩,Z2033,Z2846⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3263 u123 123) u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1006,Z3952,Z1006,Z1006⟩,Z1569,Z2332⟩,⟨⟨Z477,Z3491,Z477,Z477⟩,⟨Z1163,Z4020,Z1163,Z1163⟩,Z1725,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u6 Z653 6),Z3689,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1373 u123 123),Z4089,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u6 Z1912 6),Z2766⟩,⟨⟨Z854,Z3874,Z854,Z854⟩,⟨(R (R Z1480 u89 89) u125 125),Z4165,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R u57 Z2083 57),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3317,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1048,Z3970,Z1048,Z1048⟩,Z1589,(R (R Z2377 u106 106) u112 112)⟩,⟨⟨Z519,Z3547,Z519,Z519⟩,⟨Z1196,Z4038,Z1196,Z1196⟩,Z1774,(R Z2617 u52 52)⟩,⟨⟨(R u7 Z694 7),Z3758,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1389,(R Z4107 u115 115),Z1389,Z1389⟩,(R u70 Z1947 70),Z2788⟩,⟨⟨Z892,Z3901,Z892,Z892⟩,Z1499,Z2214,(R u57 Z2926 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u122 (R u121 Z2974 121) 122),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z898,Z3906,Z898,Z898⟩,Z1509,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u71 Z303 71),Z3323,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1060 6),Z3975,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1611 u64 64),Z2384⟩,⟨⟨Z554,Z3564,Z554,Z554⟩,⟨Z1207,Z4043,Z1207,Z1207⟩,Z1799,Z2685⟩,⟨⟨(R u7 Z703 7),Z3776,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1394,Z4112,Z1394,Z1394⟩,Z1958,Z2794⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z948 u115 115),(R Z3924 u112 112),(R Z948 u115 115),(R Z948 u115 115)⟩,Z1533,(R u44 Z2240 44)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3376,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1099 70),Z3991,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1635,Z2421⟩,⟨⟨Z590,Z3598,Z590,Z590⟩,⟨Z1269,Z4060,Z1269,Z1269⟩,(R Z1849 u108 108),Z2706⟩,⟨⟨Z751,Z3810,Z751,Z751⟩,⟨Z1414,Z4138,Z1414,Z1414⟩,(R u71 Z1999 71),Z2820⟩⟩,⟨⟨⟨Z187,(R (R Z3236 u59 59) u64 64),Z187,Z187⟩,⟨Z988,Z3940,Z988,Z988⟩,Z1552,Z2304⟩,⟨⟨(R u42 Z431 42),Z3446,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨(R u71 Z1139 71),Z4009,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1687 u105 105) u113 113),(R u57 Z2490 57)⟩,⟨⟨(R Z630 u69 69),Z3642,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1343,Z4077,Z1343,Z1343⟩,Z1886,Z2753⟩,⟨⟨(R u1 Z806 1),Z3854,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R Z1452 u61 61),(R Z4154 u115 115),(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R Z2059 u112 112),Z2856⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3297,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1025 u5 5),Z3959,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1575,Z2339⟩,⟨⟨Z493,Z3509,Z493,Z493⟩,⟨Z1176,(R Z4026 u115 115),Z1176,Z1176⟩,(R Z1744 u106 106),(R u122 Z2578 122)⟩,⟨⟨(R u70 Z668 70),Z3710,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1378,Z4095,Z1378,Z1378⟩,(R u6 Z1921 6),Z2776⟩,⟨⟨Z866,Z3879,Z866,Z866⟩,Z1485,(R u42 Z2126 42),Z2899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u122 (R u121 Z2981 121) 122),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z905,Z3910,Z905,Z905⟩,Z1513,(R u44 (R u42 Z2227 42) 44)⟩,⟨⟨(R u71 Z311 71),Z3331,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1069 6),Z3979,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1615,Z2390⟩,⟨⟨Z564,Z3572,Z564,Z564⟩,⟨Z1214,Z4047,Z1214,Z1214⟩,(R u44 Z1808 44),Z2689⟩,⟨⟨(R u71 Z717 71),Z3783,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1402,(R Z4126 u115 115),Z1402,Z1402⟩,(R u7 Z1968 7),Z2805⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3184 u58 58) u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z952,(R Z3928 u115 115),Z952,Z952⟩,Z1537,Z2276⟩,⟨⟨(R u1 Z377 1),Z3384,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1105,Z3997,Z1105,Z1105⟩,Z1639,Z2427⟩,⟨⟨(R Z602 u5 5),Z3610,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1275,Z4064,Z1275,Z1275⟩,Z1857,(R Z2721 u61 61)⟩,⟨⟨Z761,Z3824,Z761,Z761⟩,⟨Z1419,(R Z4142 u112 112),Z1419,Z1419⟩,(R u71 Z2004 71),Z2829⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3247,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z998,Z3945,Z998,Z998⟩,Z1561,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z448,Z3470,Z448,Z448⟩,⟨(R u71 Z1148 71),Z4013,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u42 Z1701 42),(R u57 Z2499 57)⟩,⟨⟨(R u6 Z641 6),Z3661,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1347 u59 59),(R Z4082 u112 112),(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1895,Z2758⟩,⟨⟨(R u65 Z821 65),Z3861,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1457,Z4158,Z1457,Z1457⟩,(R u57 (R u42 Z2070 42) 57),Z2863⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3305,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1034,(R Z3963 u112 112),Z1034,Z1034⟩,Z1581,Z2343⟩,⟨⟨Z503,Z3517,Z503,Z503⟩,⟨Z1186,Z4030,Z1186,Z1186⟩,Z1752,Z2583⟩,⟨⟨(R u70 Z676 70),Z3722,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1382,Z4099,Z1382,Z1382⟩,Z1926,Z2781⟩,⟨⟨Z875,Z3883,Z875,Z875⟩,Z1490,(R (R u42 Z2142 42) u58 58),Z2905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u122 Z3089 122),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z916,Z3914,Z916,Z916⟩,Z1518,(R u44 Z2231 44)⟩,⟨⟨Z315,Z3339,Z315,Z315⟩,⟨(R u6 Z1076 6),Z3983,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1621,Z2395⟩,⟨⟨(R Z577 u108 108),Z3579,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u57 Z1225 57),Z4051,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1831,Z2693⟩,⟨⟨(R u71 Z726 71),Z3789,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1406,Z4130,Z1406,Z1406⟩,(R u7 Z1976 7),Z2811⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3198,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z974 u52 52),Z3932,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1541,Z2285⟩,⟨⟨(R u1 Z386 1),Z3390,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1118 7),Z4001,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u1 Z1649 1),(R u44 Z2436 44)⟩,⟨⟨Z613,Z3615,Z613,Z613⟩,⟨(R Z1292 u58 58),(R Z4069 u112 112),(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1866,Z2730⟩,⟨⟨(R Z789 u112 112),Z3829,(R Z789 u112 112),(R Z789 u112 112)⟩,⟨Z1427,(R Z4146 u112 112),Z1427,Z1427⟩,Z2019,Z2836⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3260 u123 123) u125 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1002,Z3949,Z1002,Z1002⟩,Z1565,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R Z472 u106 106),Z3486,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u71 Z1155 71),Z4017,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1716,Z2541⟩,⟨⟨(R u6 Z648 6),Z3670,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4086,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R Z1904 u69 69),Z2762⟩,⟨⟨Z845,Z3866,Z845,Z845⟩,⟨(R (R Z1477 u89 89) u125 125),Z4162,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R u57 Z2078 57),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3314 u112 112),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1041,(R Z3967 u115 115),Z1041,Z1041⟩,Z1585,Z2363⟩,⟨⟨Z510,Z3524,Z510,Z510⟩,⟨Z1191,Z4034,Z1191,Z1191⟩,Z1763,Z2610⟩,⟨⟨Z686,Z3739,Z686,Z686⟩,⟨Z1386,Z4104,Z1386,Z1386⟩,(R u70 Z1941 70),Z2785⟩,⟨⟨Z882,Z3897,Z882,Z882⟩,Z1494,Z2181,Z2909⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3103 u108 108) u123 123),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z926,Z3920,Z926,Z926⟩,Z1528,(R u44 (R u42 Z2236 42) 44)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3353,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1091 70),Z3987,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1628,Z2401⟩,⟨⟨Z583,Z3589,Z583,Z583⟩,⟨(R u57 Z1232 57),Z4056,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1841,(R Z2697 u115 115)⟩,⟨⟨(R u71 Z732 71),Z3803,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1410,(R Z4134 u115 115),Z1410,Z1410⟩,(R u71 Z1991 71),Z2815⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3231,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z978,Z3936,Z978,Z978⟩,Z1546,Z2298⟩,⟨⟨(R u65 Z405 65),Z3425,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1126 7),Z4005,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u1 Z1659 1),(R u44 Z2442 44)⟩,⟨⟨Z622,Z3632,Z622,Z622⟩,⟨(R u122 Z1315 122),Z4073,(R u122 Z1315 122),(R u122 Z1315 122)⟩,Z1880,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u1 Z798 1),Z3837,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1439,Z4150,Z1439,Z1439⟩,Z2034,Z2847⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3291,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1009,Z3953,Z1009,Z1009⟩,Z1570,Z2333⟩,⟨⟨Z480,Z3495,Z480,Z480⟩,⟨Z1168,Z4022,Z1168,Z1168⟩,Z1731,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z656,Z3690,Z656,Z656⟩,⟨(R (R Z1374 u89 89) u123 123),Z4090,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u6 Z1914 6),Z2767⟩,⟨⟨Z856,Z3875,Z856,Z856⟩,⟨Z1481,Z4166,Z1481,Z1481⟩,(R u44 (R u42 Z2119 42) 44),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3318,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1051 u69 69),Z3971,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1592,(R (R Z2378 u106 106) u112 112)⟩,⟨⟨Z521,Z3550,Z521,Z521⟩,⟨Z1198,Z4039,Z1198,Z1198⟩,Z1777,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u7 Z695 7),Z3759,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1390,Z4108,Z1390,Z1390⟩,(R u70 Z1949 70),Z2790⟩,⟨⟨Z894,Z3902,Z894,Z894⟩,Z1500,(R (R (R Z2217 u105 105) u108 108) u123 123),(R u57 Z2927 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2465175 ok2465175)
