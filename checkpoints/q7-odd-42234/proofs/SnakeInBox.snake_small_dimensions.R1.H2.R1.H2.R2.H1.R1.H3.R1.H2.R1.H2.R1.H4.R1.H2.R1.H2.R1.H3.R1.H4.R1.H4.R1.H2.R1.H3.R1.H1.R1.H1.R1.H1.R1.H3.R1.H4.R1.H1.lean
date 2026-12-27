import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3350935) (lf 155655) (lf 155655)) (node (lf 88858040197222780681601030) (lf 12886089792) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 35738356228129) (lf 9298167940976408625308)) (node (node (lf 9961593105864873607174) (lf 3424567) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288719403) (lf 126456051843126) (lf 3288719403) (lf 3288719403)) (lf 113812943986883) (lf 7315693637)) (node (node (lf 10805764245) (lf 3391845) (lf 10805764245) (lf 10805764245)) (node (lf 103366442524836) (lf 15705260138) (lf 103366442524836) (lf 103366442524836)) (lf 6375989323) (lf 130307900350669)) (node (node (lf 6375596055) (lf 14228168788) (lf 6375596055) (lf 6375596055)) (lf 68723839311931) (lf 12617969311018801217558) (lf 141303956054201))) (node (node (node (lf 1089541) (lf 3244303) (lf 1089541) (lf 1089541)) (node (lf 2751782949) (lf 15704662122) (lf 2751782949) (lf 2751782949)) (lf 9445602264933595545776) (lf 123710025162911)) (node (node (lf 1187977) (lf 3375425) (lf 1187977) (lf 1187977)) (node (lf 12819226791) (lf 16644522042) (lf 12819226791) (lf 12819226791)) (lf 48933703852103) (lf 13208364209366475784230)) (node (node (lf 972878684649324680) (lf 3342701) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 101717107859607) (lf 138553766936676) (lf 101717107859607) (lf 101717107859607)) (lf 53331750395977) (lf 62129856929871)) (node (node (lf 10625756950164884652048) (lf 16912449541) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 106115557187741) (lf 119311441764553) (lf 1794235))) (node (node (node (lf 1368199) (lf 3391773) (lf 1368199) (lf 1368199)) (node (lf 828759099802157192) (lf 14631108648) (lf 828759099802157192) (lf 828759099802157192)) (lf 111063963566275) (lf 12986944728738600517664)) (node (node (lf 1220629) (lf 3342667) (lf 1220629) (lf 1220629)) (node (lf 106114751766697) (lf 117661166649416) (lf 106114751766697) (lf 106114751766697)) (lf 58829040083011) (lf 7583899689)) (node (node (lf 981871590655615122) (lf 3375485) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12416639157) (lf 139654889193596) (lf 12416639157) (lf 12416639157)) (lf 8855446076609906966672) (lf 132507192058031)) (node (node (lf 6644097059) (lf 12886007872) (lf 6644097059) (lf 6644097059)) (lf 9298023808193998979228) (lf 15101272265) (lf 210015244501054))) (node (node (node (lf 1286277) (lf 3457321) (lf 1286277) (lf 1286277)) (node (lf 7315234859) (lf 123157382692916) (lf 7315234859) (lf 7315234859)) (lf 125908377182403) (lf 9445746397715736690848)) (node (node (lf 1237015) (lf 3490135) (lf 1237015) (lf 1237015)) (node (lf 3959840787) (lf 131955623329876) (lf 3959840787) (lf 3959840787)) (lf 7315497029) (lf 68727060930667)) (node (node (lf 10805813397) (lf 1089543) (lf 10805813397) (lf 10805813397)) (lf 16711688377) (lf 12544200349672429731860) (lf 141303419363565)) (node (node (lf 125905692565667) (lf 16107233392) (lf 125905692565667) (lf 125905692565667)) (lf 96114251527134608588390430) (lf 139103322218715) (lf 141304224555201)))) (node (node (node (node (lf 548899) (lf 3514795) (lf 548899) (lf 548899)) (node (lf 127004935774371) (lf 14228267092) (lf 127004935774371) (lf 127004935774371)) (lf 11806208975238779502624) (lf 53332690001951)) (node (node (lf 1302663) (lf 3227961) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 138550679928886) (lf 3154468903) (lf 3154468903)) (lf 127007486189767) (lf 13134568224772871192612)) (node (node (lf 14563942551) (lf 3408231) (lf 14563942551) (lf 14563942551)) (node (lf 846777897163456660) (lf 17047437438) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027448523) (lf 132507057823917)) (node (node (lf 12819112095) (lf 1785989) (lf 12819112095) (lf 12819112095)) (lf 68723570860077) (lf 122609976533143) (lf 16711876792))) (node (node (node (lf 565253) (lf 3178773) (lf 565253) (lf 565253)) (node (lf 3825541157) (lf 2031761) (lf 3825541157) (lf 3825541157)) (lf 9445602263833815416992) (lf 140202699612375)) (node (node (lf 1204243) (lf 3522881) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 116561118134336) (lf 1450033) (lf 1450033)) (lf 114912455614661) (lf 15503769766)) (node (node (lf 1270031589472165906) (lf 3457393) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 101167352037526) (lf 16644882534) (lf 101167352037526) (lf 101167352037526)) (lf 101553901283135817486237712) (lf 69826572574767)) (node (node (lf 123708011454623) (lf 1187847) (lf 123708011454623) (lf 123708011454623)) (lf 139100906021045) (lf 136904298930391) (lf 208915598770268))) (node (node (node (lf 13490266249) (lf 3277089) (lf 13490266249) (lf 13490266249)) (node (lf 58827831877675) (lf 128654135607336) (lf 58827831877675) (lf 58827831877675)) (lf 46734412128323) (lf 141302345490653)) (node (node (lf 10182981046450943836164) (lf 3277139) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7084346957107568115856) (lf 126457259802696) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 120410416439491) (lf 61030211084387)) (node (node (lf 4093878299) (lf 3473789) (lf 4093878299) (lf 4093878299)) (lf 136902151184567) (lf 5839151171) (lf 131407411994799)) (node (node (lf 11476967587) (lf 14228185172) (lf 11476967587) (lf 11476967587)) (lf 69823350956091) (lf 999920078253801626) (lf 141304359002361))) (node (node (node (lf 1679517) (lf 3309867) (lf 1679517) (lf 1679517)) (node (lf 7315365933) (lf 131953475846196) (lf 7315365933) (lf 7315365933)) (lf 125908377247941) (lf 6778806339)) (node (node (lf 10256777031044682629126) (lf 3277151) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 33538661834773) (lf 14631485526) (lf 33538661834773) (lf 33538661834773)) (lf 15906480331) (lf 68726792478765)) (node (node (lf 14832345237) (lf 11275378728) (lf 14832345237) (lf 14832345237)) (lf 34638576115755) (lf 121510599237829) (lf 141303419347153)) (node (node (lf 125906229469349) (lf 16912539772) (lf 125906229469349) (lf 125906229469349)) (lf 140200686117051) (lf 121510733455517) (lf 141303419248833)))) (node (node (node (node (lf 1597573) (lf 3178765) (lf 1597573) (lf 1597573)) (node (lf 127005338427555) (lf 1786001) (lf 127005338427555) (lf 127005338427555)) (lf 106115691421857) (lf 69825364418591)) (node (node (lf 1695903) (lf 3440955) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 116560715481146) (lf 7449468967) (lf 7449468967)) (lf 127008023109831) (lf 15369535652)) (node (node (lf 12416360585) (lf 3309929) (lf 12416360585) (lf 12416360585)) (node (lf 34638307581975) (lf 131956428636256) (lf 34638307581975) (lf 34638307581975)) (lf 13893198023) (lf 139104127590573)) (node (node (lf 12819095703) (lf 15301910628) (lf 12819095703) (lf 12819095703)) (lf 68723839311925) (lf 999917878962077846) (lf 2072811))) (node (node (node (lf 1613957) (lf 3162391) (lf 1613957) (lf 1613957)) (node (lf 101716168335525) (lf 17046839422) (lf 101716168335525) (lf 101716168335525)) (lf 6644342851) (lf 9371954918370892693662)) (node (node (lf 5570207763) (lf 3342661) (lf 5570207763) (lf 5570207763)) (node (lf 62125695672361) (lf 125357211287616) (lf 62125695672361) (lf 62125695672361)) (lf 119311039013061) (lf 6913040457)) (node (node (lf 102814874558611) (lf 3424627) (lf 102814874558611) (lf 102814874558611)) (node (lf 35737953558581) (lf 16644915306) (lf 35737953558581) (lf 35737953558581)) (lf 132505178595529) (lf 69826438291535)) (node (node (lf 15101075617) (lf 11275395112) (lf 15101075617) (lf 15101075617)) (lf 139101174472877) (lf 16711885015) (lf 1711436585126035516))) (node (node (node (lf 630801) (lf 3178789) (lf 630801) (lf 630801)) (node (lf 10994520702001000833058) (lf 139649252048936) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042054213) (lf 123709890961617)) (node (node (lf 99516339626131) (lf 3424597) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691421747) (lf 138551887888456) (lf 3691421747) (lf 3691421747)) (lf 1679437) (lf 13355938164705535475786)) (node (node (lf 6241394717) (lf 3383707) (lf 6241394717) (lf 6241394717)) (lf 106115288703145) (lf 51133264076883) (lf 9372022478413690945710)) (node (node (lf 29139809902627) (lf 1785991) (lf 29139809902627) (lf 29139809902627)) (lf 69823350956079) (lf 53332555767837) (lf 141304358904033))) (node (node (node (lf 385041) (lf 3375413) (lf 385041) (lf 385041)) (node (lf 11879686309) (lf 102266795671606) (lf 11879686309) (lf 11879686309)) (lf 1630279) (lf 6913024035)) (node (node (lf 12282224791) (lf 3408225) (lf 12282224791) (lf 12282224791)) (node (lf 31339638464533) (lf 128657222615126) (lf 31339638464533) (lf 31339638464533)) (lf 14832738501) (lf 68726792429645)) (node (node (lf 2214846491) (lf 12214902838) (lf 2214846491) (lf 2214846491)) (lf 11584825526706189451290) (lf 120960776315028) (lf 1085498367919390896)) (node (node (lf 8412526040113556504708) (lf 11275477032) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200686117023) (lf 139103322218653) (lf 3162371)))) (node (node (node (node (lf 1335443) (lf 3293453) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 15302008932) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 141300197728433) (lf 140202833862875)) (node (node (lf 139273) (lf 3162431) (lf 139273) (lf 139273)) (node (lf 12819243183) (lf 125356808634426) (lf 12819243183) (lf 12819243183)) (lf 1646665) (lf 7449927779)) (node (node (lf 14564139169) (lf 3457387) (lf 14564139169) (lf 14564139169)) (node (lf 11437233557518980268054) (lf 126459138850916) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 16040845519) (lf 9298226494919463764140)) (node (node (lf 1318945) (lf 16107044869) (lf 1318945) (lf 1318945)) (lf 68723570810909) (lf 48934106603593) (lf 2089179))) (node (node (node (lf 319495) (lf 3162395) (lf 319495) (lf 319495)) (node (lf 828759099802173604) (lf 105564391079976) (lf 828759099802173604) (lf 828759099802173604)) (lf 97322144410151951708749891) (lf 53332690051105)) (node (node (lf 10134659219) (lf 3375433) (lf 10134659219) (lf 10134659219)) (node (lf 106114751783085) (lf 16644571200) (lf 106114751783085) (lf 106114751783085)) (lf 972888033719779464) (lf 6912811049)) (node (node (lf 120407194820755) (lf 3252619) (lf 120407194820755) (lf 120407194820755)) (node (lf 1405158271937331240) (lf 138554572243056) (lf 1405158271937331240) (lf 1405158271937331240)) (lf 132506252353741) (lf 132507192090831)) (node (node (lf 2885984291) (lf 12214919222) (lf 2885984291) (lf 2885984291)) (lf 9298023808194401697964) (lf 136903762026697) (lf 2089087))) (node (node (node (lf 9887797121271134814212) (lf 3227943) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1053937981860438178) (lf 109963242962996) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 112713432342723) (lf 9445746397716005191888)) (node (node (lf 14295474325) (lf 3359063) (lf 14295474325) (lf 14295474325)) (node (lf 3959873587) (lf 123159530176596) (lf 3959873587) (lf 3959873587)) (lf 5436448837) (lf 16040960235)) (node (node (lf 85837127663781805736280084) (lf 3506559) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614280873) (lf 46734814781461) (lf 62129856946225)) (node (node (lf 55528894341157) (lf 15435874311) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705567) (lf 68725718556701) (lf 141304224751841))) (node (node (node (lf 647175) (lf 3506485) (lf 647175) (lf 647175)) (node (lf 15906218149) (lf 117659958689846) (lf 15906218149) (lf 15906218149)) (lf 47834057990211) (lf 1876069)) (node (node (lf 118208171532435) (lf 3539297) (lf 118208171532435) (lf 118208171532435)) (node (lf 11363464594523139899412) (lf 139652339056726) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1695823) (lf 132507057873125)) (node (node (lf 2080595991) (lf 12885991488) (lf 2080595991) (lf 2080595991)) (lf 1548349) (lf 1761367) (lf 811091)) (node (node (lf 56628540153895) (lf 12215001142) (lf 56628540153895) (lf 56628540153895)) (lf 9371810785588751483038) (lf 8265136760400524181660) (lf 3227907))))) (node (node (node (node (node (lf 286727) (lf 3416479) (lf 286727) (lf 286727)) (node (lf 88859811084653856798556166) (lf 13422362641) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738356162593) (lf 1826911)) (node (node (lf 1302673) (lf 3506487) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 128655075131446) (lf 3288719399) (lf 3288719399)) (lf 118210990497987) (lf 7315693605)) (node (node (lf 12416376981) (lf 3424613) (lf 12416376981) (lf 12416376981)) (node (lf 103366442524820) (lf 16107913328) (lf 103366442524820) (lf 103366442524820)) (lf 6375989319) (lf 130307900350637)) (node (node (lf 6375858207) (lf 14362001413) (lf 6375858207) (lf 6375858207)) (lf 33539064504365) (lf 12617996333166656798742) (lf 17181909208))) (node (node (node (lf 73733) (lf 3260687) (lf 73733) (lf 73733)) (node (lf 3288670247) (lf 16107044881) (lf 3288670247) (lf 3288670247)) (lf 9445602264933595545760) (lf 140202833862863)) (node (node (lf 1319057) (lf 3408193) (lf 1319057) (lf 1319057)) (node (lf 16040452263) (lf 138550948364346) (lf 16040452263) (lf 16040452263)) (lf 5436416069) (lf 131407143297191)) (node (node (lf 972878685320429704) (lf 3285391) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 105015642742935) (lf 139653278580836) (lf 105015642742935) (lf 105015642742935)) (lf 62128917192781) (lf 62129856929839)) (node (node (lf 10805829789) (lf 16912523388) (lf 10805829789) (lf 10805829789)) (lf 139101174472891) (lf 136903762043093) (lf 1144052859522465978))) (node (node (node (lf 1630343) (lf 3178785) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 123156577386536) (lf 1400875) (lf 1400875)) (lf 1613893) (lf 12986944728738600452128)) (node (node (lf 46732801122323) (lf 3178833) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030833321) (lf 14631370824) (lf 132503030833321) (lf 132503030833321)) (lf 1486230763086635074) (lf 1621357445350457416)) (node (node (lf 1286173) (lf 3391869) (lf 1286173) (lf 1286173)) (lf 136901614297269) (lf 5839167571) (lf 140203907735759)) (node (node (lf 6644129827) (lf 13422362631) (lf 6644129827) (lf 6644129827)) (lf 1564735) (lf 16711950553) (lf 1720444884026638398))) (node (node (node (lf 1417349) (lf 3162411) (lf 1417349) (lf 1417349)) (node (lf 3288703013) (lf 125356405981236) (lf 3288703013) (lf 3288703013)) (lf 117111747322053) (lf 9445746396616225063072)) (node (node (lf 47832446984211) (lf 3539287) (lf 47832446984211) (lf 47832446984211)) (node (lf 1482805) (lf 16644735060) (lf 1482805) (lf 1482805)) (lf 7315628109) (lf 62129722712141)) (node (node (lf 12684894365) (lf 1089553) (lf 12684894365) (lf 12684894365)) (lf 16711622825) (lf 12544182333624451366932) (lf 132507192107217)) (node (node (lf 125906229436579) (lf 2031623) (lf 125906229436579) (lf 125906229436579)) (lf 106115691405495) (lf 123709890977949) (lf 141303956250849)))) (node (node (node (node (lf 9518817198302440767492) (lf 3547567) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100617059377319) (lf 14362001425) (lf 100617059377319) (lf 100617059377319)) (lf 11806208975238511067168) (lf 69825498701903)) (node (node (lf 1433735) (lf 3277113) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 139650191573046) (lf 4228243499) (lf 4228243499)) (lf 127008023060679) (lf 130307497435301)) (node (node (lf 14564139159) (lf 3424615) (lf 14564139159) (lf 14564139159)) (node (lf 1499191) (lf 125359358771296) (lf 1499191) (lf 1499191)) (lf 14027448519) (lf 139104396091597)) (node (node (lf 14966595743) (lf 15033171973) (lf 14966595743) (lf 14966595743)) (lf 68723570860061) (lf 122060287959238) (lf 140754200232120))) (node (node (node (lf 1122437) (lf 3195157) (lf 1122437) (lf 1122437)) (node (lf 3825606697) (lf 16912449553) (lf 3825606697) (lf 3825606697)) (lf 1597507) (lf 122610245099679)) (node (node (lf 1543675923) (lf 3547567) (lf 1543675923) (lf 1543675923)) (node (lf 62125695688749) (lf 117660629778496) (lf 62125695688749) (lf 62125695688749)) (lf 119310502125765) (lf 130857387475110)) (node (node (lf 1270046982769172498) (lf 3482023) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 855785096552431766) (lf 138553901154406) (lf 855785096552431766) (lf 855785096552431766)) (lf 114912858317001) (lf 69826438324327)) (node (node (lf 12953329821) (lf 1105937) (lf 12953329821) (lf 12953329821)) (lf 106115557138605) (lf 15101272279) (lf 208915598770236))) (node (node (node (lf 7379454313395251101828) (lf 3293473) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 58827026554915) (lf 131952670539816) (lf 58827026554915) (lf 58827026554915)) (lf 55531042021443) (lf 123710025179345)) (node (node (lf 10537312403) (lf 3342675) (lf 10537312403) (lf 10537312403)) (node (lf 8855234388183685070992) (lf 128656283091016) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 129207314768067) (lf 61030211084331)) (node (node (lf 6241361947) (lf 3506557) (lf 6241361947) (lf 6241361947)) (lf 12416639145) (lf 5839151123) (lf 140203773452495)) (node (node (lf 11476983971) (lf 14362001415) (lf 11476983971) (lf 11476983971)) (lf 35738356211759) (lf 1810525) (lf 141304358969585))) (node (node (node (lf 1679533) (lf 3457327) (lf 1679533) (lf 1679533)) (node (lf 11879686315) (lf 16644472884) (lf 11879686315) (lf 11879686315)) (lf 7822338331541218279556) (lf 6778806307)) (node (node (lf 10671546515) (lf 3318163) (lf 10671546515) (lf 10671546515)) (node (lf 29140480991253) (lf 123159664394326) (lf 29140480991253) (lf 29140480991253)) (lf 14027432133) (lf 68727060930661)) (node (node (lf 14832607389) (lf 12080021509) (lf 14832607389) (lf 14832607389)) (lf 11584834534455804051498) (lf 119311307415701) (lf 141303419347121)) (node (node (lf 125906229502117) (lf 17046683655) (lf 125906229502117) (lf 125906229502117)) (lf 106115691372719) (lf 123709890928845) (lf 9482770506747171700960)))) (node (node (node (node (lf 1204359) (lf 3195149) (lf 1204359) (lf 1204359)) (node (lf 127005875298467) (lf 15033171985) (lf 127005875298467) (lf 127005875298467)) (lf 141300197744829) (lf 12913153249393488019486)) (node (node (lf 1695919) (lf 3506491) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 117660227125306) (lf 7449600047) (lf 7449600047)) (lf 7896134315035445444742) (lf 129757741613220)) (node (node (lf 14563844233) (lf 3359083) (lf 14563844233) (lf 14563844233)) (node (lf 93694038668630720082395158) (lf 16644833376) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 16040714443) (lf 9298240007368016167116)) (node (node (lf 14966579351) (lf 15435874309) (lf 14966579351) (lf 14966579351)) (lf 68723839311917) (lf 122060220711062) (lf 2072795))) (node (node (node (lf 1105927) (lf 3211543) (lf 1105927) (lf 1105927)) (node (lf 101716705222823) (lf 98967321215016) (lf 101716705222823) (lf 101716705222823)) (lf 5570617411) (lf 9371950412022486253726)) (node (node (lf 1812127763) (lf 3162439) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446953) (lf 126456722931776) (lf 62126769446953) (lf 62126769446953)) (lf 114912455598217) (lf 6913040425)) (node (node (lf 120407060603027) (lf 3473779) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339772813353) (lf 138554169589866) (lf 31339772813353) (lf 31339772813353)) (lf 132506252353743) (lf 69826438291503)) (node (node (lf 8265006124671624773776) (lf 12080021511) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139101174472861) (lf 123709622493385) (lf 1711436585126035516))) (node (node (node (lf 368669) (lf 3227941) (lf 368669) (lf 368669)) (node (lf 10994736874783114616866) (lf 100067638165556) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55531042086981) (lf 141302345474265)) (node (node (lf 117108525670547) (lf 3473749) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959857203) (lf 139651399532616) (lf 3959857203) (lf 3959857203)) (lf 5167996997) (lf 13355938164705535475754)) (node (node (lf 4093878293) (lf 3408255) (lf 4093878293) (lf 4093878293)) (lf 12953526453) (lf 48933972369429) (lf 1974385)) (node (node (lf 55528894275619) (lf 15033171975) (lf 55528894275619) (lf 55528894275619)) (lf 69823350956063) (lf 68725987057741) (lf 141304358904001))) (node (node (node (lf 647185) (lf 3391797) (lf 647185) (lf 647185)) (node (lf 12685025453) (lf 105565330604086) (lf 12685025453) (lf 12685025453)) (lf 47833655337027) (lf 7181459523)) (node (node (lf 14429708439) (lf 3440993) (lf 14429708439) (lf 14429708439)) (node (lf 11363464596172608782372) (lf 131955757547606) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 15906480325) (lf 68726792429613)) (node (node (lf 2214846487) (lf 12482723845) (lf 2214846487) (lf 2214846487)) (lf 11584834533905444192282) (lf 118761551593620) (lf 9445818464107209818288)) (node (node (lf 1368103) (lf 12080021521) (lf 1368103) (lf 1368103)) (lf 105015911309487) (lf 139103053717709) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 3326221) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 15435874321) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 141300197728417) (lf 123710025195679)) (node (node (lf 270353) (lf 3277119) (lf 270353) (lf 270353)) (node (lf 16040468655) (lf 126456320278586) (lf 16040468655) (lf 16040468655)) (lf 44535120453701) (lf 7449927719)) (node (node (lf 828750302433935496) (lf 3178861) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11437260579666835849238) (lf 128658162139236) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1712209) (lf 1957999)) (node (node (lf 53330676293663) (lf 16107217008) (lf 53330676293663) (lf 53330676293663)) (lf 95507501207548606221221916) (lf 53332287348809) (lf 2089147))) (node (node (node (lf 581639) (lf 3195163) (lf 581639) (lf 581639)) (node (lf 792726454291169416) (lf 109962437656616) (lf 792726454291169416) (lf 792726454291169416)) (lf 13356277955) (lf 53332690018385)) (node (node (lf 10403094675) (lf 3408201) (lf 10403094675) (lf 10403094675)) (node (lf 106114751783081) (lf 138551351017536) (lf 106114751783081) (lf 106114751783081)) (lf 972891882211819656) (lf 7584129097)) (node (node (lf 120409073901723) (lf 3449251) (lf 120409073901723) (lf 120409073901723)) (node (lf 1405158271937314856) (lf 139654083887216) (lf 1405158271937314856) (lf 1405158271937314856)) (lf 132506252353737) (lf 132507192090799)) (node (node (lf 6644080675) (lf 12482723847) (lf 6644080675) (lf 6644080675)) (lf 9298023808194401697948) (lf 14564368585) (lf 69826438225983))) (node (node (node (lf 1286289) (lf 3309863) (lf 1286289) (lf 1286289)) (node (lf 1053944579064430763) (lf 116560312827956) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 117111478853827) (lf 8302034753247350751392)) (node (node (lf 14295670933) (lf 3408215) (lf 14295670933) (lf 14295670933)) (node (lf 3691405347) (lf 125358553464916) (lf 3691405347) (lf 3691405347)) (lf 6241787981) (lf 1071986469458493610)) (node (node (lf 10805813403) (lf 3539327) (lf 10805813403) (lf 10805813403)) (lf 16711622837) (lf 51133264076821) (lf 7584211025)) (node (node (lf 88255274378863047984037892) (lf 15436144742) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823216672815) (lf 12839366271999003951132) (lf 141304224751809))) (node (node (node (lf 385055) (lf 3522869) (lf 385055) (lf 385055)) (node (lf 15906349229) (lf 14631223350) (lf 15906349229) (lf 15906349229)) (lf 56630687883331) (lf 6778806309)) (node (node (lf 118209782145171) (lf 3162467) (lf 118209782145171) (lf 118209782145171)) (node (lf 11363464596172608667668) (lf 15034171488) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5436465223) (lf 132507057873101)) (node (node (lf 4228112411) (lf 13422362629) (lf 4228112411) (lf 4228112411)) (lf 35738222026805) (lf 52232641372183) (lf 811059)) (node (node (lf 30239724199971) (lf 12482723857) (lf 30239724199971) (lf 30239724199971)) (lf 9371806279240076607646) (lf 9298167940976811344028) (lf 3260675))))) (node (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (node (lf 96218610196643) (lf 13422960712) (lf 96218610196643) (lf 96218610196643)) (lf 11806208975238779568176) (lf 53332690001999)) (node (node (lf 1433745) (lf 3522871) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 131953610063926) (lf 4228259887) (lf 4228259887)) (lf 127007083520195) (lf 6778560549)) (node (node (lf 14563860629) (lf 3457381) (lf 14563860629) (lf 14563860629)) (node (lf 101167217803412) (lf 2031834) (lf 101167217803412) (lf 101167217803412)) (lf 7449731143) (lf 139104396091621)) (node (node (lf 10805829787) (lf 14362386518) (lf 10805829787) (lf 10805829787)) (lf 33539064504349) (lf 12617996332616565440534) (lf 17181909176))) (node (node (node (lf 172037) (lf 3293455) (lf 172037) (lf 172037)) (node (lf 3825541159) (lf 16107315312) (lf 3825541159) (lf 3825541159)) (lf 9445602264933595480224) (lf 140202833862815)) (node (node (lf 1450129) (lf 3440961) (lf 1450129) (lf 1450129)) (node (lf 16040583343) (lf 139650460008506) (lf 16040583343) (lf 16040583343)) (lf 5973286981) (lf 15973802182)) (node (node (lf 972878685320413320) (lf 3342703) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 104465954168998) (lf 128658296356966) (lf 104465954168998) (lf 104465954168998)) (lf 62128917192777) (lf 69826572574823)) (node (node (lf 12953329823) (lf 17046683653) (lf 12953329823) (lf 12953329823)) (lf 103916399665325) (lf 14564384981) (lf 2072701))) (node (node (node (lf 1122313) (lf 3211553) (lf 1122313) (lf 1122313)) (node (lf 32438747504683) (lf 125355600674856) (lf 32438747504683) (lf 32438747504683)) (lf 46734143692867) (lf 12986944728738332016672)) (node (node (lf 46732801187861) (lf 3244369) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607917) (lf 123158724870216) (lf 132504104607917) (lf 132504104607917)) (lf 1486246156383649867) (lf 1621357445216010280)) (node (node (lf 2214830107) (lf 3416479) (lf 2214830107) (lf 2214830107)) (lf 106115288719529) (lf 5704933443) (lf 140203907735727)) (node (node (lf 87650737709102135901454371) (lf 13422878792) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 35738356244535) (lf 16711885001) (lf 1720444884026638398))) (node (node (node (lf 1679493) (lf 3195179) (lf 1679493) (lf 1679493)) (node (lf 7315267629) (lf 126455917625396) (lf 7315267629) (lf 7315267629)) (lf 125907840344261) (lf 6913040483)) (node (node (lf 47832447049751) (lf 3277149) (lf 47832447049751) (lf 47832447049751)) (node (lf 33538930286643) (lf 138552693194836) (lf 33538930286643) (lf 33538930286643)) (lf 14027432139) (lf 68726792478821)) (node (node (lf 14832378013) (lf 1187973) (lf 14832378013) (lf 14832378013)) (lf 1531963) (lf 12544200348022960848916) (lf 141303419363537)) (node (node (lf 99517413531813) (lf 2031751) (lf 99517413531813) (lf 99517413531813)) (lf 106115691405487) (lf 121510733455565) (lf 141303956250817)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 127005338443943) (lf 14362484822) (lf 127005338443943) (lf 127005338443943)) (lf 11806208974138999439392) (lf 69825498701855)) (node (node (lf 1695879) (lf 3359035) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 105565599039546) (lf 7449468971) (lf 7449468971)) (lf 127007486173379) (lf 15839568068)) (node (node (lf 12416458901) (lf 3457383) (lf 12416458901) (lf 12416458901)) (node (lf 34638441930775) (lf 126458870415456) (lf 34638441930775) (lf 34638441930775)) (lf 14966989007) (lf 139104396091565)) (node (node (lf 10671579287) (lf 15033475168) (lf 10671579287) (lf 10671579287)) (lf 35738221977645) (lf 122060287959190) (lf 140754200232120))) (node (node (node (lf 1220741) (lf 3227925) (lf 1220741) (lf 1220741)) (node (lf 89462576903014139050622984) (lf 16912621692) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 4765294659) (lf 8265145767599913156766)) (node (node (lf 1812111379) (lf 3391811) (lf 1812111379) (lf 1812111379)) (node (lf 35737416622121) (lf 14631305280) (lf 35737416622121) (lf 35737416622121)) (lf 110514274869385) (lf 130857387475110)) (node (node (lf 87421711769747) (lf 3359091) (lf 87421711769747) (lf 87421711769747)) (node (lf 104465886920854) (lf 139653412798566) (lf 104465886920854) (lf 104465886920854)) (lf 123709085573325) (lf 69826438324303)) (node (node (lf 15100813469) (lf 1187975) (lf 15100813469) (lf 15100813469)) (lf 106115557138589) (lf 136903762043081) (lf 208915598639164))) (node (node (node (lf 237585) (lf 3424547) (lf 237585) (lf 237585)) (node (lf 58827831894059) (lf 16644374568) (lf 58827831894059) (lf 58827831894059)) (lf 46734412161093) (lf 123710025113761)) (node (node (lf 12147925139) (lf 3375445) (lf 12147925139) (lf 12147925139)) (node (lf 8855301943827497320592) (lf 131954818023496) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 981897982156300482) (lf 59930565173291)) (node (node (lf 2214830101) (lf 3539325) (lf 2214830101) (lf 2214830101)) (lf 136901614297257) (lf 12470386349580669698066) (lf 140203773452463)) (node (node (lf 93469629776035) (lf 14362402902) (lf 93469629776035) (lf 93469629776035)) (lf 35738356211743) (lf 53332555767885) (lf 141304358969569))) (node (node (node (lf 918828892453732484) (lf 3178801) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11611234469) (lf 138550545711156) (lf 11611234469) (lf 11611234469)) (lf 8412634141899923931268) (lf 7181492323)) (node (node (lf 12282159251) (lf 3342687) (lf 12282159251) (lf 12282159251)) (node (lf 33538930286629) (lf 125358687682646) (lf 33538930286629) (lf 33538930286629)) (lf 14832771277) (lf 68727060930637)) (node (node (lf 8117414157133615939732) (lf 12080685108) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11584834534455804051482) (lf 121510330671253) (lf 1153054011731837136)) (node (node (lf 6641602578041397330052) (lf 17046757502) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691372703) (lf 123709890928797) (lf 9482770506747171569856)))) (node (node (node (node (lf 1335431) (lf 3244301) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 15033573472) (lf 127005875364007) (lf 127005875364007)) (lf 141300197728441) (lf 123710025195735)) (node (node (lf 927837191354318982) (lf 3522875) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 91277957943850287122169894) (lf 14631256122) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 8486430125394151096454) (lf 129757741613220)) (node (node (lf 12416458889) (lf 3391851) (lf 12416458889) (lf 12416458889)) (node (lf 11437260579666835947558) (lf 138553498501216) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14966972615) (lf 9298240007368016167084)) (node (node (lf 14966841503) (lf 15436128358) (lf 14966841503) (lf 14966841503)) (lf 68723839311901) (lf 1777753) (lf 2072763))) (node (node (node (lf 73735) (lf 3227927) (lf 73735) (lf 73735)) (node (lf 101716705222821) (lf 100066832859176) (lf 101716705222821) (lf 101716705222821)) (lf 6644359235) (lf 1843297)) (node (node (lf 5570224147) (lf 3227975) (lf 5570224147) (lf 5570224147)) (node (lf 91882494582086001678942224) (lf 128655746220096) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 972891882211819716) (lf 7584145481)) (node (node (lf 120409073885339) (lf 3506547) (lf 120409073885339) (lf 120409073885339)) (node (lf 35737953558569) (lf 139653681234026) (lf 35737953558569) (lf 35737953558569)) (lf 123709085556937) (lf 110620845065368920025317422)) (node (node (lf 1335331) (lf 12080701492) (lf 1335331) (lf 1335331)) (lf 139100905971885) (lf 136904298930389) (lf 141304224653501))) (node (node (node (lf 630813) (lf 3309861) (lf 630813) (lf 630813)) (node (lf 129204361715875) (lf 102266661453876) (lf 129204361715875) (lf 129204361715875)) (lf 97926090784102505085681668) (lf 123709890896033)) (node (node (lf 117110136283283) (lf 3490133) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187619) (lf 117661971955796) (lf 3557187619) (lf 3557187619)) (lf 6241755211) (lf 13355938164705535279146)) (node (node (lf 6241361941) (lf 3441023) (lf 6241361941) (lf 6241361941)) (lf 136902151184565) (lf 51132995625029) (lf 7584211053)) (node (node (lf 29140078370853) (lf 15033491552) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705591) (lf 68725987057693) (lf 141304358772929))) (node (node (node (lf 253959) (lf 3424565) (lf 253959) (lf 253959)) (node (lf 15906250925) (lf 109963377180726) (lf 15906250925) (lf 15906250925)) (lf 47834058006599) (lf 7181459491)) (node (node (lf 14429905047) (lf 3490145) (lf 14429905047) (lf 14429905047)) (node (lf 11363464596172608782356) (lf 16644751446) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15906611405) (lf 110016382146554406048989228)) (node (node (lf 4228128799) (lf 12483338298) (lf 4228128799) (lf 4228128799)) (lf 12819341499) (lf 120960574849172) (lf 1153054011731607728)) (node (node (lf 30239321546787) (lf 12080783412) (lf 30239321546787) (lf 30239321546787)) (lf 105015911309471) (lf 139103053717661) (lf 3195139)))) (node (node (node (node (lf 1597603) (lf 3162383) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 15436226662) (lf 1384489) (lf 1384489)) (lf 141300197630113) (lf 123710025162959)) (node (node (lf 401425) (lf 3309887) (lf 401425) (lf 401425)) (node (lf 11745452199) (lf 128655343566906) (lf 11745452199) (lf 11745452199)) (lf 48933166964805) (lf 61029808365639)) (node (node (lf 972865490509791368) (lf 3195245) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11437260579116744491030) (lf 131956697071716) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 53331750412361) (lf 62129856929895)) (node (node (lf 53330676293661) (lf 2031621) (lf 53330676293661) (lf 53330676293661)) (lf 106115557187765) (lf 53332287332425) (lf 1925339))) (node (node (node (lf 1122439) (lf 3244315) (lf 1122439) (lf 1122439)) (node (lf 828755251310133384) (lf 116559507521576) (lf 828755251310133384) (lf 828755251310133384)) (lf 13624713411) (lf 53332555800609)) (node (node (lf 10403111059) (lf 3424585) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849705) (lf 139650862661696) (lf 132503030849705) (lf 132503030849705)) (lf 972891882211803272) (lf 7584129065)) (node (node (lf 120409073868947) (lf 3187075) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115288719541) (lf 16913465468) (lf 106115288719541) (lf 106115288719541)) (lf 8265082710607389065360) (lf 140203907735783)) (node (node (lf 2886000675) (lf 12483354682) (lf 2886000675) (lf 2886000675)) (lf 9298023808194401632412) (lf 16711885013) (lf 210015244632158))) (node (node (node (lf 1417361) (lf 3408169) (lf 1417361) (lf 1417361)) (node (lf 1417261) (lf 117659824472116) (lf 1417261) (lf 1417261)) (lf 125907571876035) (lf 9445746397716005191840)) (node (node (lf 117110136348821) (lf 3424599) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691405331) (lf 126458065109076) (lf 3691405331) (lf 3691405331)) (lf 7315529805) (lf 1941613)) (node (node (lf 10537361557) (lf 57349) (lf 10537361557) (lf 10537361557)) (lf 12953526441) (lf 48933972254741) (lf 7584194609)) (node (node (lf 99517145063587) (lf 15704342535) (lf 99517145063587) (lf 99517145063587)) (lf 69823216672799) (lf 123709890978005) (lf 141304224686305))) (node (node (node (lf 647199) (lf 3359031) (lf 647199) (lf 647199)) (node (lf 8707709976289488486564) (lf 123157516910646) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630687948871) (lf 59930162520133)) (node (node (lf 118209782210711) (lf 3195235) (lf 118209782210711) (lf 118209782210711)) (node (lf 103916265447589) (lf 15302606948) (lf 103916265447589) (lf 103916265447589)) (lf 6376005711) (lf 132507057873069)) (node (node (lf 6375596059) (lf 13422862408) (lf 6375596059) (lf 6375596059)) (lf 35738222026797) (lf 12617996333166656897094) (lf 679987)) (node (node (lf 56628540137507) (lf 12483436602) (lf 56628540137507) (lf 56628540137507)) (lf 1581121) (lf 9298167940976811278492) (lf 3285391))))) (node (node (node (node (node (lf 548883) (lf 3482023) (lf 548883) (lf 548883)) (node (lf 100616656707747) (lf 14227767313) (lf 100616656707747) (lf 100616656707747)) (lf 11806208975238779568160) (lf 69825498701911)) (node (node (lf 1695889) (lf 3178809) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 16644489270) (lf 7449485359) (lf 7449485359)) (lf 118211393167559) (lf 59930162274341)) (node (node (lf 12416458903) (lf 3506533) (lf 12416458903) (lf 12416458903)) (node (lf 103366241058964) (lf 16913219708) (lf 103366241058964) (lf 103366241058964)) (lf 7449862223) (lf 132507057823949)) (node (node (lf 10805829783) (lf 1785861) (lf 10805829783) (lf 10805829783)) (lf 68723570860085) (lf 122610110881991) (lf 140754200232120))) (node (node (node (lf 303109) (lf 3326223) (lf 303109) (lf 303109)) (node (lf 3288670245) (lf 2031633) (lf 3288670245) (lf 3288670245)) (lf 9445602264933327044768) (lf 122610245099727)) (node (node (lf 1712273) (lf 3506497) (lf 1712273) (lf 1712273)) (node (lf 8781505959783715651750) (lf 109964048269376) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 99135164195684672269221896) (lf 15973802150)) (node (node (lf 1269787) (lf 3408241) (lf 1269787) (lf 1269787)) (node (lf 104465954168982) (lf 131956831289446) (lf 104465954168982) (lf 104465954168982)) (lf 101553310987325458780586000) (lf 69826572574799)) (node (node (lf 15100813471) (lf 17046741118) (lf 15100813471) (lf 15100813471)) (lf 103916399665309) (lf 123709622509769) (lf 68726792364093))) (node (node (node (lf 9740205138888510980100) (lf 3244321) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 32438613270563) (lf 126455112319016) (lf 32438613270563) (lf 32438613270563)) (lf 55530236715075) (lf 12986944727638820388896)) (node (node (lf 10182836931262867980292) (lf 3342673) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 132504104607913) (lf 125357748158536) (lf 132504104607913) (lf 132504104607913)) (lf 120410416455883) (lf 1925227)) (node (node (lf 1946378261) (lf 3441021) (lf 1946378261) (lf 1946378261)) (lf 12953526455) (lf 5704933395) (lf 131407411994831)) (node (node (lf 11208532131) (lf 14227767303) (lf 11208532131) (lf 11208532131)) (lf 35738356244527) (lf 14967087323) (lf 141304358887647))) (node (node (node (lf 1417373) (lf 3260715) (lf 1417373) (lf 1417373)) (node (lf 7315234853) (lf 128654940913716) (lf 7315234853) (lf 7315234853)) (lf 125908377215173) (lf 7181475939)) (node (node (lf 10256632915856606773254) (lf 3342685) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 31339638579237) (lf 139652204838996) (lf 31339638579237) (lf 31339638579237)) (lf 13758980293) (lf 68726792478797)) (node (node (lf 12684861589) (lf 11274616837) (lf 12684861589) (lf 12684861589)) (lf 33539064487979) (lf 12544200349672429617172) (lf 132507191877809)) (node (node (lf 125905692598437) (lf 16912449543) (lf 125905692598437) (lf 125905692598437)) (lf 106115691405471) (lf 139103053766869) (lf 141303956119745)))) (node (node (node (node (lf 1335429) (lf 3211529) (lf 1335429) (lf 1335429)) (node (lf 127005875314855) (lf 1785873) (lf 127005875314855) (lf 127005875314855)) (lf 106115691421873) (lf 69825364418639)) (node (node (lf 1433759) (lf 3391803) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 109963645616186) (lf 4228243495) (lf 4228243495)) (lf 127008023044291) (lf 15839568036)) (node (node (lf 14563942549) (lf 3211625) (lf 14563942549) (lf 14563942549)) (node (lf 31339772698647) (lf 128657893703776) (lf 31339772698647) (lf 31339772698647)) (lf 16040730831) (lf 139104127590605)) (node (node (lf 12819095707) (lf 15301640197) (lf 12819095707) (lf 12819095707)) (lf 35738221977629) (lf 118761685827734) (lf 2089213))) (node (node (node (lf 1351813) (lf 3277077) (lf 1351813) (lf 1351813)) (node (lf 97318121824421) (lf 17046683665) (lf 97318121824421) (lf 97318121824421)) (lf 5033730115) (lf 9371954918371161129118)) (node (node (lf 3422724115) (lf 3178821) (lf 3422724115) (lf 3422724115)) (node (lf 35737416605737) (lf 123158187999296) (lf 35737416605737) (lf 35737416605737)) (lf 119311039013063) (lf 7584145509)) (node (node (lf 120407194837147) (lf 3391859) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515577) (lf 131957099724906) (lf 1515577) (lf 1515577)) (lf 123709085573321) (lf 69826438324271)) (node (node (lf 123708011454621) (lf 11274616839) (lf 123708011454621) (lf 123708011454621)) (lf 139101174472885) (lf 14564384969) (lf 1711436585126035516))) (node (node (node (lf 368657) (lf 3522851) (lf 368657) (lf 368657)) (node (lf 58827831861283) (lf 138549740404776) (lf 58827831861283) (lf 58827831861283)) (lf 55530505183301) (lf 141302345490593)) (node (node (lf 14295408787) (lf 3391829) (lf 14295408787) (lf 14295408787)) (node (lf 8855301943827363070096) (lf 16644636744) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 1053955576194228418) (lf 61030076801067)) (node (node (lf 4093911069) (lf 3359103) (lf 4093911069) (lf 4093911069)) (lf 16711622839) (lf 1744981) (lf 9372026984762365821102)) (node (node (lf 1351717) (lf 1785863) (lf 1351717) (lf 1351717)) (lf 69823350956087) (lf 68725987057749) (lf 141304358969537))) (node (node (node (lf 253969) (lf 3211569) (lf 253969) (lf 253969)) (node (lf 12684992683) (lf 139650057355316) (lf 12684992683) (lf 12684992683)) (lf 8412670172895966150788) (lf 6913024067)) (node (node (lf 14429642899) (lf 3375457) (lf 14429642899) (lf 14429642899)) (node (lf 33538930286613) (lf 126458199326806) (lf 33538930286613) (lf 33538930286613)) (lf 15906513101) (lf 68727060930605)) (node (node (lf 1302559) (lf 12214255621) (lf 1302559) (lf 1302559)) (lf 11584834534455803985946) (lf 120960776315076) (lf 1153054011731837104)) (node (node (lf 8412490009117514285188) (lf 11274616849) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200686117047) (lf 139103322218701) (lf 9482770506746634698944)))) (node (node (node (node (lf 1597575) (lf 3260685) (lf 1597575) (lf 1597575)) (node (lf 6715398561535624495238) (lf 15301640209) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115557105825) (lf 123710025195727)) (node (node (lf 1187857) (lf 3277117) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 123157785346106) (lf 11879702695) (lf 11879702695)) (lf 8486466157489704943750) (lf 1892455)) (node (node (lf 14563942537) (lf 3441003) (lf 14563942537) (lf 14563942537)) (node (lf 11437260579666835947542) (lf 139653010145376) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 16040714439) (lf 9298240007368015970476)) (node (node (lf 8191210140627843104918) (lf 15704342533) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810925) (lf 53332287348821) (lf 2089195))) (node (node (node (lf 188423) (lf 3277079) (lf 188423) (lf 188423)) (node (lf 6789194545579406164104) (lf 102265856147496) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5570650179) (lf 53332690051161)) (node (node (lf 5570256915) (lf 3342663) (lf 5570256915) (lf 5570256915)) (node (lf 91882494649641645491191824) (lf 131954281152576) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 936859236700815496) (lf 7584145449)) (node (node (lf 102815008776339) (lf 3539315) (lf 102815008776339) (lf 102815008776339)) (node (lf 35737953542185) (lf 16644964464) (lf 35737953542185) (lf 35737953542185)) (lf 132505178579145) (lf 132507192090855)) (node (node (lf 2617548835) (lf 12214255623) (lf 2617548835) (lf 2617548835)) (lf 139100905971869) (lf 15101272277) (lf 1153060608667254972))) (node (node (node (lf 630829) (lf 3162407) (lf 630829) (lf 630829)) (node (lf 837765199746654370) (lf 105565196386356) (lf 837765199746654370) (lf 837765199746654370)) (lf 97926681079912863791333380) (lf 141302345441489)) (node (node (lf 12147990677) (lf 3539285) (lf 12147990677) (lf 12147990677)) (node (lf 3557187603) (lf 14631469140) (lf 3557187603) (lf 3557187603)) (lf 7315497035) (lf 13355938164155175485482)) (node (node (lf 6241624093) (lf 3473791) (lf 6241624093) (lf 6241624093)) (lf 12416622761) (lf 51132995624981) (lf 62129856946257)) (node (node (lf 55528894308389) (lf 15301640199) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705583) (lf 68725718556749) (lf 141304224751857))) (node (node (node (lf 385031) (lf 3473717) (lf 385031) (lf 385031)) (node (lf 12684992677) (lf 116560447045686) (lf 12684992677) (lf 12684992677)) (lf 56630687899719) (lf 106993846205060452603936802)) (node (node (lf 100615985488019) (lf 3514795) (lf 100615985488019) (lf 100615985488019)) (node (lf 11363446580124630417428) (lf 138552827412566) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 8707854109071898132676) (lf 110016824881924623227781164)) (node (node (lf 6375612447) (lf 12885426181) (lf 6375612447) (lf 6375612447)) (lf 855787295844155546) (lf 990910679573102740) (lf 1153054011597390000)) (node (node (lf 30239724216359) (lf 12214255633) (lf 30239724216359) (lf 30239724216359)) (lf 140200551833759) (lf 9298167940976811344076) (lf 3219847)))) (node (node (node (node (lf 873787397950718084) (lf 3211535) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663461) (lf 15704342545) (lf 26940786663461) (lf 26940786663461)) (lf 7121298999747529801888) (lf 140202833862871)) (node (node (lf 663569) (lf 3350935) (lf 663569) (lf 663569)) (node (lf 16040452267) (lf 131953878499386) (lf 16040452267) (lf 16040452267)) (lf 4899528773) (lf 61029808365607)) (node (node (lf 972878685320429716) (lf 3309933) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 105015777091751) (lf 16644866148) (lf 105015777091751) (lf 105015777091751)) (lf 62128917192783) (lf 69826572574827)) (node (node (lf 10625612834976808796176) (lf 2031749) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 106115557187757) (lf 123709622509781) (lf 1925307))) (node (node (node (lf 1237127) (lf 3277083) (lf 1237127) (lf 1237127)) (node (lf 828759099802173576) (lf 117659019165736) (lf 828759099802173576) (lf 828759099802173576)) (lf 13624729795) (lf 12986944728738600517712)) (node (node (lf 84672462880915) (lf 3162443) (lf 84672462880915) (lf 84672462880915)) (node (lf 132504104607919) (lf 116561655005256) (lf 132504104607919) (lf 132504104607919)) (lf 1663051) (lf 6778593321)) (node (node (lf 837756402579759250) (lf 3219847) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 101717107974313) (lf 17047683198) (lf 101717107974313) (lf 101717107974313)) (lf 8855378520966094717072) (lf 132507192058063)) (node (node (lf 3422871587) (lf 12885426183) (lf 3422871587) (lf 3422871587)) (lf 9298010295745849426076) (lf 136904298930377) (lf 210015244632126))) (node (node (node (lf 1679505) (lf 3424553) (lf 1679505) (lf 1679505)) (node (lf 3020251173) (lf 14631206964) (lf 3020251173) (lf 3020251173)) (lf 125907840311491) (lf 9445746397716005126304)) (node (node (lf 7822230220957683957892) (lf 3473751) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959840803) (lf 128657088397396) (lf 3959840803) (lf 3959840803)) (lf 6241755205) (lf 62129722712165)) (node (node (lf 12684861595) (lf 1105925) (lf 12684861595) (lf 12684861595)) (lf 136902151184553) (lf 12544200349672429731908) (lf 13577312605488510795824)) (node (node (lf 125905424130211) (lf 16107044871) (lf 125905424130211) (lf 125905424130211)) (lf 96111964126363120197550110) (lf 123709890977997) (lf 141304224686273))) (node (node (node (lf 647215) (lf 3408183) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 125356540198966) (lf 1433647) (lf 1433647)) (lf 98531217785703672605851654) (lf 59930162520101)) (node (node (lf 7896026205551422750854) (lf 3375461) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103915996881045) (lf 15436824678) (lf 103915996881045) (lf 103915996881045)) (lf 7449747535) (lf 139104127639781)) (node (node (lf 4228112407) (lf 14227767301) (lf 4228112407) (lf 4228112407)) (lf 35738222026781) (lf 12617996333166656897046) (lf 203416228479026)) (node (node (lf 56628540203047) (lf 12885426193) (lf 56628540203047) (lf 56628540203047)) (lf 35738356260897) (lf 9298154428528259072156) (lf 3326211))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30860f98314982b0f5461e4beb850e102a5cbc3cf0f7d25ee0f986a6901323543448809120d10061ad8784862326741888401188915ee197878688030c444ce857b065e10044bb87e70fb61f3c3f2898b134226944cc897b17d6260a4bdc32f18d921e640287a888030cbc63689830f1216542de85c50b8630544bf897b1316233c40188f110f226843eb87c9133226942928c7b0c0e1004322487987223122402cbc5128115ee4b58311065e26743c485950b8616c44c589830af625dc3ed87cf0fca26844d289990c0e2012188c99d06222e5c4b5887313061e140138025069e25bc16882f710f2202446a8783182b16542de8c4290e716c43c14311933a2e5c4b580e118420c44439898b0fce1f643f187cd12ee26844cc89a5182a0f0c62e4873862221cc4bb87db0f9e1f944d089a513322fae30387890b2a2012439cb9712d6009c0128beb10e616f42e2897f12f6303462f8c5111aa200c4d0880911e21f5c3e488791332269417d852518f6181c1ff864497d71654439c78906232e5c4b58027004a0d3c1b0836312de25dc4b382d105ee21c4439880d1006253c42e88a3062226941e78beb0f7e07cc0fc871b0d4e264a188c02700461f2c4cc82b3045a0c443e48c6b080932063038c7e98bf00a4013802518bd31461c885cf18a130864ce8983184231b2628c027004a3142610c5b1172e25ac0708027004a0d3c1b0896f12ee0b4417b8871101a253c2c6860318fe30844d24c7f879e1f0263ec607187a31de5d7857c98e724ec46e4b9786b62e5c3c24c7196ea15f246cc95111b12e5e5cb897718e20d6c3f387db0f9e1f944c589a1134a26643038c770f1220162de85c512fe25ec60685cf0a4a2344402863e972f0d6c3c28c7718e215ee1ad8029004631cc4d28b970f921f2c4c589a113321e242de85c512fe25ec60685cf0a4a233c40188bb11e2129c2bd863e98e70d6c0708c730f1231ee2de85c312fe262c6068b6f187931e61ad878c98ef165463ac35b0f1131ce1e183cf181625ba638c98318df0d6c636c5b10f11226e04083df1046248c44d4c6b87222682634c6f90d1d319e1c0836c985f13f46174c0580520094602482786a20b1c20f48018102200441347fd90461ff4474861298cb0e1c1b64c63919e25144784c61865e1e2262fc873119e0bdc3be856298bb0f3c193896e98b70d0c3c44c598e0e01b262bc7310f79217e49d885e98ab0d343c44c538b2a1e22628c2fb189f312c3d6470d88ce1a32385c70b0e1931361f78be098972d4c43a4c498b9e30d46064c4796a62342622c32f0f09310e606897e98830f8c1934c3f841e1a9a61ec6070f8130ee24586a497ab083c5ea4c39978a23ba61bc2a10129201640288f2986b23543d6880912952dbe5b7894e986730b44514c318c8a30be27f87bc985b25144394c2b8c2a1632480c94512011c36386806c98530d7c3c44bad975a1efa613c72b0d4121f643e8951114120e649e8838984b16543c14c238f82141c3df483b927e20ea610c629130d307e2dc8788983330644384c1d8afa14143de4c1b8e4e1ef260cc80d129e1f0260bc2c7084d3056013802507220bec4388873182a21d2606c029004a303260ac80d100620144a788a3128e1efc20287590f55304e1a18784982307a43474c0f88d201b2606c5430ac5302e1a1832698130e043d64861900e2182388c71100d9301e1af8784980b173c2b34c03891e164a600c94512852ffe2d48bfd8fce1e0a5fdc5a30f112fe61a68bf497ef168c3c34bf5841e0ca25f9c7cf0f092fc63e78bef86aa1e125f6c5ad0f052fae013802505a20bdc18a8be996c621c25f3c5a917cb1f343c14be38c0616325f0c33d064d2f7e315859297bb1c6c3534bdb8fb61e1243dc80b10f52f66163823e97af20344a787be87630ec40364bd5867e0ca25e9c80911a92f462b18bcf920a24ac4694bcd91aa2f2e47b8878979325144674bc786b21e225e2c951129d2f0e0f48300978316d43c14859927221625dfc7db177b0d243c24bbb86d62236406888c9773009c01282f6976f0d243c34ba789162e9a5dac46709791fde04087f7103d2ece3f9883902512ec62dc87828fef1fdc41d8128975f23745d6c93b12a92eae1aa8ba98fca1e1245ac821127222d25d3c5a10b1d2e9639e877497470d0c1944ba18b522e7e3f18782973b122c3544b9b907e219e491886697330b4c1c382f2972f1f345cac5c30f0d2e4e1d5806c9723168c2c648bf917e24f44574b8f8d221a3c279870900d92e36348868f09e611aa5c1c51717052e2e3a6851701292e2633386df0da52e1e33386e50da12e1633386e516ba1b44489c94112a2244a5c1c2a501292e063578b1096ff03940718b7e921b24ac4864b7f83fa07fc5abcb5700152df6060856096f7110c3464b79900e24125bbc5c515892dd65b788d896e7200c43982f496e31fdc06187f500152dbe40688cc96cb002c0ec8b6496db16bc2c74b6b903e2da602c87f710251fc63f8800a96cf002c5b2c0590fe224f44084b6392a221f25b0c3d50f7d2d7e3758b5d87221eaa5adc48b0b152d662288ac4899313242204b5781021fd449f881e96ab207c0404b53900a251a5a8c34b02452d3e07a858e969b122c5a5c20f0d512d26024823c968f07a43484b45963e2ca43578b3696872b8c57a85971625) (ReplayFast.packedGroup 6 0x240a2b4c05f00ba333438b8a25010a016c043874f0d4a32d430085690b721a346818a04996b353c2bc89ad010e16fc5028493087632d268bc0a7014a1dd439e8a311a2e170c50a4d179a9e28b42e586071a2d358e36089f09ab31af44f84d4f94221e4c6a74d578d6a289265ac6bb1969353e6a78a29141a016c02f85a30b5218026a7cd5713f228b45068a29142218a42e5858d01c2353c6ac89f49ac30f3c6ad4d598f3a1e8451089fd1ab20e1c40683d50e3e356c5128a011abf1f943c14d4f9a9e346c5144d5d880e21f418b4d4f8c5228a45088d5713f228b405380a300b6017c2e586010cc21f8c3e687e7144a28c450083cf1a9e1efc4a98945128634cc6048a210f3e27f26a7ca250e3e353a6adc2d1197a0cc46a54d57941a28a46ab85a91a11355e5068a2900b6017c6ab86009ab31e645184d578b46342245ec93b117935562d08b5a9aa71e845084d5181ea16326a7c79d144135363d089fc9a97251c4408316910b22ac4424d4983d208da6a3c35d083d2f2e4a28bca9a8b029c05089ad010e12ec25e845b092d33be2cd8cee9a87029c05286dd0dca1dc439b8a209a8308243534d3f8e361efa5e5c9430f512ed605380a1176924a6495892891ab23545e582f49a7b0f243df4d3b8d76289269cc72508ee34de63b87bc96ff0c5c5bf8314904320840404d3581c2046a47ac8f711e934ce37087a89a631aec5024d2f839e1a42696c9130da534ae230868c9a531654693c34f0f11346e05180a106b616f468d4d1f8dba1a3a662c7cf014a028c1f78349084d18a66628d1f0c52021c04187990c5934961c387ac9a4723644774cc5998a34862ee8a109a3f18a46628087010618c42ee86328c5318a46628d1d1451345e05380a51a2d34762d187829a231eb40eb894d10f60bca314c629010e020c6884d1b81b6049268cc8050f59345e3bb87750dba1c6c68ac7a91a2720143de4d118c92171c3174d0f8f3e2882686c6410f5a342e60088f09a13028c05080f51a0f0d3c0914d0585a20bca645c0f519150ffe1ff8640998b017c02d8cc50b8e17e2681c6bb143134063578a18916b22d40404cff814e028424585ad097533f62d6878899f71674677c5250c7d33166628cee99f30f3c63f831519ef2554440c93b1101242e49d890a99eb03d41a3812299e703d40914cf191b625144974b758a8611dc228857d16ea157a677c0870106017c02d85c70bfe1e3c3194ced86f21eb2675cc71199533a60eb82fa997f1f243c14be988e22fa265ac68d14312fa625d8a04979f1c6c3b849058a86157a469c799142120265f48316900f0294050834d1969200e38f87bc847708ec51086670b2a03044018a2d1012282451485b10b8a2834502854308a2158c4698807120a1a2436f8a250fae32fa401c6670dca200c50488098b7a28a2401ca290b2a200c5e785c5142a283450285cf08a220246654ce586b21e12665c5430ac12f3e4018a150b2a168c6658a090d12173c5e74ce184261aa25e7cbcf0acd200e2d48803141922a650887931459202e40588a899ab1c7c5e8c6070f79200e2ca85bf0b6a2814504854308a22f44344423b945208ec0e78ce113e2171466a43a98f921e1211dca290752200c43f8ce5140208ec1ad89f484770cbc0e780a50142075c4f8834d047627e40f982d1062a0f141e789fd19cf1e6c5184ce5945233941af835513e2075c4fa4ce59452073c67089f10d7a1e143f28a2499c70b6418b4ce1814a02841204b5396a6240a66fc3430601337605280a1069a090266dc33d0851336618a821f0809335e2a487f0999f0f1418b43a9875228a2666c7931421233e2a2854716cd0ea666689f103ae27d44a1892f119e073c34283a9199e28342d68cd4999f16546678a090b72335635f8a0499a71f5c3c24ccf8a86158c060830487530d0c4fc86bf140a16e42d68a09141a150c1d44cbf814e029436e86df197d0ea651086670b2a158c060830706f2333c4fe83a9145a334637287aa999f0b643bf4ccd839e02940508a2906c60902665c5ad0b4628142288a08975b0c545d6888099931c6c35247f5927e1fd25b5cb6b01011b5e168831689af1b5c36984d709852e5e3958b96998f0d64120481186f6101a314c62914211fce40880588fe31fcc3f84cc58c2a2842661c4770af9330636e86e1197f1ddc5124cbd87221eb265dc0f516d90eee21e84e708dd0ee61dd806707710c860e38321060932e6332866716521cdc598480d8f5a2504406894f16c132de1a28cb5841e08fa1d8c3b3076132ce27784eb0d1932c63a082110d4d32be1a28324995b2c7c3a986bb168a122c5674c5d89223172655c4f108d532a62478ca90d4a164c3a0873f01fa0252654c01d091e1a943548741042d329e6538ac50b522b02653c5ad0b7e2baa652c4f108dd326e64d8ca514761af45634ca58d821aec5224ca38e821dd2650caed0d5e2bba64fcad30d7e2c8a64dcc9b16393276017803112fa1afc348899099372b3435f8a4a9933326456486bf148d326635886b31475325e3c98b04992b1634257859299270d740d88122992317043304c8f875e0c0a646c4890d49322e2d2858e99130b1c2104c87857608fa642c77705361db2641c1dd18f7081411e4c6b8b5e121c2c74c5f890e164262ec73f0d4931462338c498dba1a32621c4670aed)) (q (ReplayFast.packedGroup 6 0x23de4de801e91d7274400f48e1935a007a465c9ab003d022e045801e8113022400f40438086007a020c041003d00f601e801e806700cc00f489f92be007a046c08d003d00fe01f801e80b3227c02c400b913e002a040c8eb0101212e475884a902f248c40b47ff92461ffa3fdc9230ff51fe649c87f8911324e444448539272214a41ac939106920b649c882c8cef24fc33b48c9927e2472432c93f10c920ae49f882a904b24f44124899927a2262431c93d10c5215e49e8856906324f4418484f9276213a0e2c93b038922ae4a2892e8873251421c4159928a0562447c945111d21364a8884c903722ac40d489591562252456c8f711c10a5649582948eff24dc3bf486b926a1dfa427c9310efd2136496877e908324cc3bf467791fa19da412c8fb0ced1536464854c9047232c2a64439915a10e214ac86b0529071642681c49037213c0e2415990820562040c8250101205e411808080b3206c02c4815902a01623ffc81700b1002e3ff800a8ff71fec00547f98ff2002a6e5c4670d2132a600b8ca89b37010c6cd4c278cda309a6e0c3630f15364e1b18dc097170d1c6c9452780862e2a074c03701d10ade04e82b6856b027415a419f8136067a0d0c09b0341032601280c883b7009c0ed40e7806e039a101c0390405080601c820088ff00ec23f44578052115a22ac02908a9011e04f85268047008c0234529813e14a2063c025018d37261368dc89b630d446d84d89814e3622684c5b11a1132ae0188caa994b00c465244978086125a249c043092512560218494809700f4025453d814e14f22a0c0a70a8114fe053853e81bf00b406f42cb814a0b2a164c0a505910b3e05282ce9707010c5c142178082085a07fc03f01fd11ae018846a859b029416641b3814606ca10dc04104350866020821888df00c4237446d806211b20f8c02f03e107be01781ee83db00bc0f64d91805a372a6b5c4e71ad5363e6c88d8e877700c41dd43c180d60f02703c049024538160d8865e9c0706ac2144e018a3214343ba4dff8ede143c3bb4dfd8d5207cc5d64dfb8d762afa6fcc049097537de35a8abe9beb30e43224df386be2ea248cc92b123137c61ed87be9bdf01240924ded8c6e1ef26f5c2f310eb24ec43a4de383ce1a3a48ac9451229207e0ad8422902737943968081103e24fc4098de30dd21b9c02c4de98a72197a6f3c6fb0dfa01b240ec81d010137962ea83990f59378e3d587a907320e5c2e9805885230a4c14883149bc30f746efc60d0f8137760aa82f48ffb1ff4040481980b223ac40c4ddb82d2196a6ecc6e10f55375e3b784ef0ee9375660088da9ba716c43c34dd1900a34ca6e7c1af08491fd63fa800a9b9b030417a48dd927623742bf478b8b8a1e2a6e5c0bb02ba037a6e4c1c903e1371e024811a9b8b1c6c6e1c4710d49370602485c5024536fe02484bc9b7b17143c44dbb8e561ef26dcc45d0d1936de3578ae09b6b1fa429d87749b6725543de4db1873a2f0a62cc4650d191c563848c588e271c4c0358714916724f44594daf841e0c926d6c2d907aa0db26d5cb610f7e36a61e48a729b4f084c1964da589121aa26d1c94711e617543d6814f0c8136861ee8d9f8c221f026ceca4316222c5c54b82b3079210126cdc4930a16145c3b845f38bea17cc03645f18bde17c40364d998c0a191427d857c9b2f06541fc4d958b2e24126c9c3ed01e20c9a6c8c7990f422a926c7cb090f362a526c6ca9d07022ad25c6cb8d1b1700c43484d8989de14f26c3c3351b0b0b641e28314925f24bc3bf449d893a126c31f4d8383be1a3a6c0cc99163235fe56386b9148930de0208c369afb11445614d7b857a1d143ba4d79805a00c42b94d7793a202526bac2d305a229c26b9c5a30ae135c64f280949adf1ac455f4d6d8cca199c592481d927a20726b5c43d099d35a658285b9158533c63bf8cf10af9353e01680310ae9234e4698a309a8b02040738823124620da680c2d305e515a650887930ad132d61b087848ad332d42de8d01144a15a45188d178f961e0a2b4cd01144a172c5088d4f0ad232d42ee8a151a2e28742bc8d45140a11dc2cd8a2d014e029405180a10c0e35a43b8871b17a22554346893b0ada23742c180e1023935a636e86f914421cac6b3c87917a1345e2bc8d171431359637287a89a2f28743588d169a0332d46a785690af2340450e86b51a2f35145024d01996a15a450e85b90d6a281265ac629014e028c02d805f0c0232d42e18660996b353c2b48a1d0af2029c05089ad010e194c3f18a25196a281468084bd0976117424b4cb58ad2355c50e456994221e742b44bb58b722ed25f4c6eb08a2253e3d48943988e157a468c93b11a115a62b48a211a9e284402d805f0b962fa45168783129e1f8c3f28601140232d44a98945128632f4681cd1b13e932d63f18a150f9628c43f28a01196a30f24a7ca210ad22fa46a78a110b96253c50485dd0f3228545168a250dc228c430388791005253e510856917d228b451286e100be284402d85cb0a9e18043d487cd0fce25045188a0112a21c7c4a78cb50f7d2fa66a78a11014e02842e585e10bce285450487830a86165c3e487d71462289438f86070f7a25544a7893b12a22374477857d19de2fa22b4cccd00b6017c2b486530b7a180265ac3c91a9915a66668a111a2e1e642b449039276) (q (ReplayFast.packedGroup 6 0x11263f984490fe93c2e33586690fe93c263038eca855f39c4157879316293c1e19b837b07920b4c4388c2d111a2f14451836d06d61efc3e0840702fa0a342838f05828a3c0e40e8efb9086068273dcb110e3e2c3a157ce7b1df60abc5a04eff8a8a151c3fa4ec98f3a2cca73cc1cb04ad38ce1ec8e32855f293c1578b3d06662a2419b8e78855f293c59e8eff15760f244398af7187a25544a9895b111e202c76482ae9e0321c46168bc5187a1f0457b86030b62163477e80f515113bfe65a8b3c9dfb21fc4a983170f822f8e0708be29df71e4c7384ef98dfe1a3a77bc54315f13bd655e83c51515235646a8cca9de720f441f87f90ffe17342244ef181ea3bbe2d7848b0b1d3bb610984911d793bae2a78e8116853ba64e2852888931514224855e9c630c5c1488e3101d13b9e6a88a869dcb30bc31f4227880a089c6804ee39d9e094a770c9f91a1334245064edf9dae2bc276ec72515652e6e0948b9b04a53b6e58e871f16353b6655a871f156d3b5e1b08dd29c9f17342ab87f31c9e213a76ac2270ebd3b4e5558ed18b62390a157c8751d8a0b4c5dc888107920dec2028d0105ea0db41b582ad055e087c0e880c30252385c41e883f10ce094c76787f9116626da767c5450ce6213a766cc3305e93b2e2a1857e9d930dec0cd84069d8f150c4274ec585a60e14761c0c505e9387e4ad880b12a6223c4aa887505a60f241bd836d06d60bd420280ad02520a0470f4e7b9ce239ec760c79316793afe0c584249d7b005c00980409d770bd40a3836c9d0f1a4434681c71d0d3ae641d886504a60dc475bc0ad02513ad60cf86429d630b4c1e4837b1d6139ee738879315ca2d0473d86071a3a2bda73dcae5149e3ad475b8e7a9d6b0ccc75a4eb795ca397471f8aba9cbb256c4058953111e255443a82d307920dec72e4eb59c8a2a22759c28d0fed3ac617a836d080a101c0568145055a032441688209d5f02b472d4ead9d460db2755c7370d493aa638f8b609d4722544ad4e719d4639c2753c5d10b9a2da273fc2d31cfd3a960e881d5119d3a8e4398b049d43110c3484e9f8a8a151c3f84e9d8b9a3a3274dc6bf15853a6607a811e9d2f087c70b4e95943627645b54e9392a20d3c5454e918b4a3542747c19f0c8d3a36290863e9d17073c347462f9aaa2e9c61d8519032618ba744c6910d1a3a1e13c81ec9d0b32cc29e4e8385661012740c0f5064d39fe1c18e7d83aa0bca458c5970a8625544ac88d118e622c44274e7b8f8227541e48a891cf32ef455d4e71960a2c247388a5e9cef1f044ea8e758792294c739cbbd14ad39c670d8a4119b21e12737c4431a5d336619782d306ca0d3c1b08a7b155a27846d4837b12aa256c43a8881101633646804e6d842e39ae00e81c7171939a67348ad90b322b12734c5970b362afa733c80b12b5399669c8ad09cc71c143474e619c8629e272fc2b3066e101272ec2f506da101c0a280ad02e2396e09480c9105a20f272cc3d5062d395e19882f49cab19b439588ab1ca7254c3de4e518a2e124a727c8630fe219cc1294e4d8a1614f2725c3d907ae2daa724cbbd1559391e16c8e2c9c8b16f4721c34f0f0d39063fa883301cd38fe2de8e349c7b20b440a48b580760f5c3de8505116a11fa71dc09f013619126bbca111aed22c647a857d115e18fa22bc2b3127d002e22b800b116122be21a84fb0ac2157c061849b09b222ba71cc5c50f0538de16988aa9c6b0d843c348b3869e1e12457c457115e22cc3f8867108fd38ce1eb8d449c6320d44104e2f93aa38b645589529c4f19ac33486650076157c66584510186389a715c19f1c531ffc4244e2788fe002c45b4e258b9a388e229855e9c43210c0cf4c19879230644af4e1f90762d5270ecb551056031a4afc37b12bd386e5848afb1c33181c5744e1785b20c5270ac50d0a2a12ea709c3c50702101228fc5230a3e2daa708c4b10ee1383e06e83ad0605383654186e514fd382e14f82a30399382658f8cd1166117f603280610bfa353a6e4c043007e163a4f0cd8b13c136a61e483d514e5362e3e089d51b512dd659a86e5164527b64ea8a8510062a0a4f4c71d0da1279659a8b23157a0e0466849e1951a31fc53849bd937a2cbc3728b1c93b700bc6c549d587aa1f024e8c08f0c612736017802d0609272604680890c61271635e8b1e9383028402549bd8dc21bac58d49b9933e28a403649b5949a2a8453589ad163d05a62b981690add26c607d8326935b0e1c375899b18961eaa4d5c04300821ab24a2c1c91289268e1a78a529337075c5cc4969869e29fa4b2c305060609dc0f7495f85a60cdc0eb82f292a30f1419a8404928b09b40f6493f85b20f1419a81f9062a24f643e8404927716645ba401f9336007a49cc985127124de4c08936926b25e449a493392e224ca498c9a3126124be4c6892e925b267c496492b934e24aa491c97d124524764b6891c91fb265447e48fb92d223ea47bc97511ed23ae4c488ea91c3259447048cb92c6232a01ec02b007900ce4b08032913f008444f4095805e3722025c02b0095008e04c80350045005e00b8094802b005404a40138026025200fc9e1003d24e64e6801e926f272400f49359382007a499c9b9003d24c64f4801e925f275400f492d93ca007a495c9ed003d248e4e2801e923b26d400f48fd93b6007a47dc9b1003d) (ReplayFast.packedGroup 6 0x271c1b888631ae6094c4e586cb17a1008e513838705a6008c4a3887505ea03044cd894b11ea25045e2888d18e60f241ea88611e8b16545718a8715722c7c2b9846713822b3c2cd834715ea3d0e07a8120936b205c5aa882f1d72032405880ad109e1b3c1b84861870e0b4c17a83c907aa2a1c55c88610baa053432083471e25218657183871a0207444cd82d305ea39fc5dc89b50b96174c43049b587aa2a1c4f183d707b20b4c1c38e7101022d544888b691d72227431f87bd1006148439586c2913b180c3038e9115e9008e16983871a4a37942e585d3144e008c43a8c7305ea0304430859510df15c45714861944e0b4c5dc8e7f0ffe20bc1c382f501822da41eb83d915c6278c5aa860b0ae2203e57180c9016202ac2d2857f15e90ade4aa88911a4a174c6f283d707b20b4c1c38d011cfe3c9c0e88b6910320dc45aa88690c16094c40987bc804722744f1899d12aa2f4438d86070af234942e985cb070e1eac6f283c907ae0f641b28f3d0b2a2d0c2cd8acf1e822c7c4da81d713361bcc43b8b6910c2203c4378b5500460adc62b822d12f62ca27a0c4670add3cfe6808e7f03a22d9a79ec60711220f241eb83d905a615ec1f08b691cfe0984438837111b204a479cc54b016615fa44ecaf507920f541e18f3d113a26fc79c89b69e7b25dc4b78f39868e3a0279bc4610add3c9e1698e7f05ea1ffc056883f025122761ea8a8707b20f5c4aa889d1e431ef46ccc8130a9b1e745984009800a00242a643e192aa23cc42283e116a922763018e9115c515ee4aa88f3107e20e440b88430c160f86617819f0c89060e16982af070e15ec58b89a513d628bc52885cf1a4a251c4a0894b11a231cc44688f51e420ccc19b8b3f157a3b5c57c85970a8636546658f17109e10c4062818306da0dac0e187f9107a04a430481710c81060e2cb83e10306212e0ba864087c3165c66580c51b2a10c478b854305a60f841458371025220f441c88350ff2210c073866b033e1604457864687c30f8444e884b0102067c6cc4f218b9e34944a3887511a20e1c680899b167e073c591887315f23bae7508d948af70b4c15783871dd615ec4c58a1314862c4c790807b1e4e0cdc5578ed715d6150c3088f390f813c9e16983871e6e1f044aa895310ea31cc600888f05ea34941b685570ab605e42bf8f269e6f1844793c87315d53c865898a431e6e3c84509898b05a60e1c79d8f270f7d3cee1698387051a0dac448889510ea2534680899b0f56073c68f8b0a9e6f2c4c79b8a429e7325544a9884f1802223c69287ab06d6175c2ec86cd0386098440c886904a53cde4e9898b14263cc4790c337155e0ccc7904f3585a6251c4a08875109e22341b6836b03861b3c129805303aa04a4799c0c305f13cc616983871e3a308c793c95512a621d4600888f1d8a39fc692836d0bae3cac41c87f29e3b0b4c1c38817103a20fc78a8d250f56175c2ec87f3177739fc1308bbb10e13c561698947128221d44468f2b06d9219e3ce8b0e8af70b4c1c385cf1a4a251c4a08875111a2f141b6836b0f7e1f0461e828d0c0618343058f291e2a165443389ef135e205c41f857b1e55219e4a3838710ce0ccc19b8f1d14e63c667978aaa90cf0a3443a82d31a0239fc17a8f2b03a2154c41f884f10ce1b3c1294f158b9e34944a08bc50f82182c30687bf070e0b4c446836b051a0db44a588f5128e21d44688c01180a3c5c78a89ef135e205c5aa883f0252031417c856103723bfa78ac8d10f82182c30686030f7e0a3461e887505a63c6419983371e4e3c545394f2d818a0be2793cf171e5a3cbc505881716aa20fc7934f2f8b623542796c9bf1dae272a78cc8d11e2e1f0430686030f7e0a3461e887505a634047628e7f1e56074441e883f1e32219c2d882531dfa163476780f5136e1fe2794c60b0c1a180c5268ee78b9e34944a388750a9e0e1c79485951686278c5138b5510763cac1998ee69e570b4c76282f5018604a2794c5cf1a4a251c43a88d105a60e1c60289e3144e2d5441d8f171e4f04a40628f2585f21584791c1d11dfd3c5e2a380c30ac13bae15783d507923bac78b8aaf1e432ef453e4c1d8c1e307278dc60f18ee315a78bc3c907ae0f541ec83870b9e34944a389411296234443a8c73178a23d478d8a351e2e3c7c4d789ef1ce2207444383389e2f0f2451c83d5146a26bc4b389ef07ae0f641698d011d8a0bd40618f171e3f16547214f17978a3c5c0e981d91dc93c6e78d88b31b513c6e1ea8f1b0b2e3c762ca8e609e37173c692894711a20e1c6028941178a252c47a8e71128e31cc43a88d107aa0b4c78b81d70d7e0be40618f1b0c0e150c2bf8e3b006e38ca78dced71cc217145604f179e2e181c2a1857f0c7e15f44268037115d3b4e7308ed31b51398676b8e609e33272c5058ee49e2f2ef478aced714f13bae5268b1307920f5c1ea83d907861e941b285cf1a4a25044a58bc511ea3c4419789e3144e2ae45438eeb1e2613fe32087bd0c7e066427f8423084e20741398843077e050c0cf4f138786181c7408af49e23173c692894b11ea25045e2894710ea23441e483d707aa0f641e182d3070e34047628e7f17720bd40e880c313c6289c5438ee51e1f2ae41a38eea9dcb1124738c60b1dc9112640e844916a90abe73882af0f2629b2786ca670e3e29a273ac3d51ce9)))) (q (q (ReplayFast.packedGroup 6 0x2f1417a836d0f7e1f046118147015a3cec0be87f697ef0b4c1c38d250f56138c5dd8809029605541b682f510ea22425b9c3c9155e0f5453e8bbd162520262ed87ff11c90ade0c182d3055e0e1c15b8809147a27bc4b38b7317ee1f044aa895310ea30044478d251bca1eac1b6836b0ba6098440a882d10a63d727afc01511f53d761308f5f01920be40dc8f5c9ebf001405682f91ebb1a0c0ed4bf7865e181c51f8bf714992dce4b389ef05a60e1c75d8b730f8225544a988751802223c68082f51a4a0db41b5825f037202b42e9881510321ffc4298869107e076c0948cd11e7301ec1294b738c0e28fc68e8a4c90130b4c1c38f3910120cbc199833716e61f044aa895310ea31cc447836d06d6300416983871a4a37943d585cb0ba609847a28433950e26744f18a27157220543ff882d107e35c457a84330b2a166c5678f41163e075c7acc2f9015a03226b8ca291d223a04315862707d635c27aac01512592dce7a2889d913a2a1a404cf3905a60e1c75d8f4f1eba000675d82d3070e34943d585cb0ba62eec00087c112aa254c4ac8875111e23d45dc82f506da030405685710b2a38ec71e40019a4a172c16983870c0e3d54188800113ee282c2d18d731dfa03045b9431186222ee4404896e800318341c387ab177634942e98ebb05a63d4c3ff8001006e26dc41f8317025221fc447836c9eab181c3018f551eb23a445054f598c0e180c75d8f531d22272a75dc2d3070e3aea7a7c2d3070e3d7416983871a4a1eac2e98bbb144e3d644ce8f4e9ebb251c4a08875111a2f1417a836d0f8202b43068e5a9eb720b40644f598f8225544a98875111e2ee417a836d0ffe02b441780c89eab3a444c14f4f93c63d4a79ccae31e9e0ccc19b8f5514ed10ce79c80c902520be40bc81d10b0615fc21987f89e9f0b4c1c38f4f14ee3d5c75dcde5128e250443a888d1d753d5e503897f05a60e1c7ab87c112aa254c43a88811802223c18b8d2506da05e42e98f269eaf271c503897f05a6181c7a98ad518023d462d88efc9e9f3d442ca8f57187a3d3a7abce5d176e2aa27aacbbd15513d4e305860d05a60e1c69287ab0ba62eec5b4881916aa247c7a987bf12aa254c43a888f1e4e0db27a9c2d3070e1cbc146872906d61bd4448887513352eee1698bba9ea3281c4bf82d3070e3d3c3038c3d12aa254c43a8c73180239fc17a8d251bca3ba42e98e3d9c7a03227a7c30b10c22b543018ed70f82397455442b787aa0f2415b8a3514722ef45264f47929623d43204e8d8ba63a32282c79d14910f8641983e116aa31cc2828c458b0615f405a80e69223180c3038e91147d0ade0c182af056e31144884f458b7a1e325a9cb530f553ba6055854b0afd36665b486c316a924461578183056e0cbc1e483d707aa0f641e182d3070e2b8c4f18a27150e22746cc8f47128e25044a58875111a2f1447a8f210b96171c4888af500aa166c5678f4d1002231c697867903ae0be40a68ee90c8534be5718b1f1e8a119c0608d2f05f124461ea8a8715c60f5c1ec89111e9d3c862ca8a871d022bd42cd8acf1e823c8458f4f4f913a289c4f18a29133e26742f285e900da09745b48f4d16a9244602b8ae307aa2a1c44e87bd10ea0f2451389e307ae0f641698f4d136a0be40eb89109e9b1ef4396854c936b205c4da882f000a0322488c9111e893d2e16287768b8f171c7484f498e562ca27a3c59515c60f5454383c3070e34942e58e8115ea166c5678e099e821e747044d99855e0d940c182b715c60f54543889d07922ae451389e3133a0cbc1eb83d907860b4c1c387a50a4221d4639857b1282252c5e288f509fe172c2e985d51b313c860eb82f9018215c22bdcae30a4231cc43a83d5150e22741e483d707b20b4c1c38d251bca172c2e98f2111de2f142bd87bc9e43289c4f1899d15c6366643785bb159e36644158b69101e3b4e0ea82f89b3321145aa819f18631474322486f90de2446060889384520be22bdca2713c626741eb83d91b3114861ea8a87113a289c4f1899d07ae0f644a389551e410ade0118c2507920f5415b89ff177a27da15bc521056d13061eb83d905a60e1c30587bb10422d543fc8b691d72130437386730da1148643a838705a60bd41e483d51126252c47a857b0a4217540a686410c06181c43085bd1da51486449894b11ea25045e2888d10ea39fc1698bb907920f5c1ec85210d87182c7388c2f0ba638ac3224521870e21d468081d113360b4c17a8e7f1772205c0408b55105e21244888b691d7203240cf85d30162191c427851f0a4219b43614893870e21d468081d105a60bd473f8bb907920f5c1ec8d251bca1eac2e98f270fe62da43ff8863108a20bc0cf80c9000202c440e884f0c163cf41b88893112a23d44ad8c309e7b1b341294edf8f3a2a0a34cc79d15bd0ade1e482b70af726fc71f89c6856f0adc43889471a4a174c1c387ab1bca255444883c907ae0f642bd8edf07c21ef479e86991c7e25da34ccd250ba60e1c3d58de507ae0f641698b69102609843798371025202dc0028007109a1a6433b4f3d879225fc5548f3d1dae2b5276fc3c907ae0f64305860716aa3d1c5b486e90f3a3b7c55a4f4792ee3b5c4c1486194ee3cbc56a42b7928e34942e985cb070e1eac6f2895511220f5c1ec82d31772340473f82f5056e3c9c0e887f30182) (ReplayFast.packedGroup 6 0x220474880e1062e29ea769c17900463ac63ed8aac9c130f243e0486f8a1615021f0c0230a9e05e41f0879310de3e0c55d8d718b7a34be1b0878890df28ac4f3854f05a61f0461e8c230c06183457b85a3172203847488a8906660c5c77e8f0116c6223c4508eb115761f941b0886e936b1b0456845218c06181c29045c785a60e0c76943e182f2008c1e483d50b8e2aec3f283e110df2ce43608c1f15a1171e1e487db0fae171c55b480f8b7a349a2e3c5e70d821af45538ab10af716e47a045219e5e2bda1f0c3490fb62a22011c1791ed61e943f683fd149a008c1978333150e0f845718b130b9e34944a588f512822f14446894710ea23441c382d30a421f043df836d06d6308c301860d051a3b9a290ca2713c6267458982d307860f641eb8f131e1e38d473882f90ac23c8c78f43e187c22c12219c6f90d190f865268f6b02f21e943f6802306662c4c44e854f065e0ff41c382d307c225544a9887518e630044478d251bca172c2e985211ece10cc1b645219ed629340118333065e0f844a98c011a4a172c589838712aa21d42a782d307863c842bd43e1949a3dac0bc87a50fda008c1998b13113a153c543832f144e278c3f5875307fa0e1c16987c10f7a0f0c1ec83d707c234944a38941129621d444688f50a423c842f285e90b8e26e457a825d0b362b3c69781d705f23d3440e89b5118601540a685290c8514863e083d707b2289c4f18a29133e0b4c71a8e710c820be440e81cf03ae210c58f819f02862e3a1f0ca4d1ed605e43d287ed00460ccc589889d0f820f0c543832f070e0b4c2e58d7115ea0f842ca859b159e38244a388751e410f860bc8f6b0f4a1fb4526802306662a1c19785cb1ae22bd458985d50ba622743e083d707b21ef42a78a2713c626741fe838705a614841f0887518e620ac5b481d505f2203c4374023962629341c382d31e52008c57185cf1a4a25044468bc506da0dac3df8f110f813ca65898a4d1e9e2c12788c28d1e51008e5828f1100453d3e2a780231d76153c0118f4e9f0f02cc1b64f859662199c58f4e298c8218fc0b9819f0a4638a27c1c3371cb93e062cd852519de05443224f7f8d822b3a7bec0c9000e02ac23f85849ef7039c2c24f79891e1a927bbc2150d4d3ad628f8eb49eeb067c40b88489ee71f041e483d707b20b4c1c28ddd1c6a0bd27b8c79314813dbe5558e911b5137761698ddc9edb29cc7488aaa9d670b4c17a836d06d6030c0be8eb29ed73b045824ddd870a37727b4c19f0a3e19127a9c4e316d13a3e3c98ae49cef21941294e758e3e1532633ca4b1006141227fc8030a990ade28f8e8e855f0f0c740417982f20abc53782b714b6298427f8e7512aa254c4408c01111e39dc7a98a5305b20f547b385bd18cd3d9e1c487ab04c20daa633c3d50baa174c4f9896b0fe620e43c682d9065e0d8418b8a570166319a7a9ce4514b53c7e1ec83d716a939de6008c091c7e295a73ac179055e29bc15b8a5b09fe298473b86071a3a297272cc2d91cb113fe0bc8a6a89c31f041eb83d90f5a1ea431f8e71071213745b542b794d60adc53085cf13e625ac51984ff14a60cd452b8e7512aa254c4ac88d118e6300447a87ad0f520e241c58ed714ba181c2cb85431b2a15fc32084e101ca38aa73ac2b71466298427f8a53066a295c1ea8a6b187a3b5c52e44ff94d6173c73a8f1f12a6300427f4f1f987a1f0452e86031e5d3b96272853c856f29845358e75056e25046008bc5187a1f0452e86031da33cbc2d88a5305b23bf215bca61056e29aa739c9f50026005c00a891c89ff302473942b78b9e302452b8361056e16543c342b78b9e1eb41c5838918121ea473a89f312d60adc52e86070a8630f44aa895911a231cc47a8d950afe190427087ff109205cc0cf42b798123b5c52b41838f3a299a0bcc179161205e4520818302f20abc19984ff056e2bea724cc011a490ade53d8b051dca392466c82b689ff05e457d8183066e0ccc1978179055e13fc7688ee59c8a29ea768c179160913fe1eb83d907860d943d28b0519b234944a0894b178a23d44e78a0f14f62ab47248f1f09fd39267688e1a99b3173c56b418382f229040bc8afb02f20abc7248b05030633644a08bc5187a21cc5744cd98b7a283c4e789871d763d4c66c87869c930f541e48b051c9229ea71ace3b1ce21904710c81d029a3882612c1650249060e16983870306261c4e78a0f15ae173c6928941111a2f141b587bf0f82308c146860d1e390ade69288050f81060e5828ad705a60e1c2e78d25128e21d45dc8d011d8a39fc17a81d10186173c692894b11ea25045e2894711a20f5c1ec89cf141e3094772417983060adc5288ae702f20ccc5458e45167d05e60c182b715ce28bc4d28b1705a60abc1c38e351d762cfc7b3887110f62d8c446894d06da0dac69287ab04c2174c3ff883f01660c5c7228a8a816705e405981289ecf2b9c59f8ebb05a60e1c17a8f67128e2504440888d06da02b457380c90b7a390c4148a8b10720c5c0bc81289ecf0e1c16982f5018234942e58f5c9c6b060c15b8e35167d3d963ce8b349c6b38d45734f638a3a11d42534e358b7a390c54583c51c6a2af27b0c0c11ebb16f42b84b7382f63c9a15bc183055e0adc5218ad916e61fdc19b8b131c7e2aba3fbca131316274c169838717ee251c4a08875111a)) (q (ReplayFast.packedGroup 6 0x3cf231dc63b0fef153c3fb491190ea0bd2415c9531802223c69287ab1ece0db4376875b829620221f0c1790046000415b87ef16220f5453e834907c10ac61ec83d7103a230c2eb85d91c961bbc15886c1008e1d7a1f0c00107c2008a398c1d71e663c2a361c3d50bae176472585c70ab6030c7198eca87c3290c6de83e08c872064434838705a62dca31cc38710e221ec5e2894d0f7a34943d587270bae17643778e4a87c31b0456242b79486284c4e982d306ca1f6c3eb8aaf16220f241bd83371b3a229445188a110ea223c5e28e7f1a020db41b587c100a7308c3df81d102fa0a345aa871f1ced000601182d302f20f841c3800113de26bc0298a3d0b9e34944a38941129621d4639888d178a23d415b836d06d61f0461e8c230f7e05f41468603147e2d5441d8f2b0a0a292c3f28a3906623cbc51a45058a0a290215bc3d5079228d451c87e514960adc30186071e5e28fa15bc7bd19f61c6c3928a3b148e30ec51f8f230d49014e00083e1070e008c1698179056e014c52587e51472190c3e08c3d0c0628fc5c880e1122228d419883171ab62d8c31c88a1080d190e3f28a390a9e397431dc32f1369014e52080530f7e141638f850480a729041c38052856f00040118179079228e43f283d5146a0d241f082b70c0e2fec51f42b7870e292c5208c6700a7254c60087ab0dc21412000c3e1070e008c16981790002014c31d87e50c86173c692894712822534440888d178a202c1b687c1187a308c3df817d0c061cc4361809d13fe254415b464395520cdc72e8ebb0f8230f47ab860310c118ee1c382d30c76180c306860b0c0e190c2e78d25128e25046008881178a1efc39886c314160adc2d883331df91cc601b803913960c7479789b68d870b4c4a0888d06d60a341b6894710ea3dc4040881716aa21a441f8f350a8e3bfc09481d11e59190e31d86070c0621841998ebb1ead18ee1c382d30f8225544a9895910ea300444788f51ee234946f287ab06da3d9c7a685d30b9e1b7440a8ae1105a1bac56d868f039e3d62260cc4b1a49091e40c8f2710d23ce2029c38705a60f641eb83c900a62aa46d4897713fe26fc2e78d25128e25044a588d110ea2f1447a8d291ce23c7c7928e350c06181c78c405387aa1f9402986030c0e190c43082b7048e26dc79789ca856f27dc7978a0a848f0f5430186070e620b4c1c38d25128e21d47b88941111a252448c892911a21eec30583d707b23c7c410883b0d86224c06180c502520dc415b86ef0562091c3af8eff0ff218ec42784310abd0ade1698d25128222341c383d9018a182c78f883b018604a41b883d7102e21244a388751ee2252c47a894912320f2426082b70386154c4274731950a3cbc57946c385a60e1c7b88b9905ea39fc76281d101861302321c5cf10c1051662582f480a70d847b48c19129623d47b68c19129623d47a68941178a1ef44a38c7310ea0f241eb83d507b2051402980570b8e1b0c71a882b0b2e167439888011eea231c321875b0a511cc63938731150a2b345798ef1164d20ae1e483d707aa0f641e18a7715c21c9c3928f1f10023dd441588b70c863a04064852515aa152c7be46c387ae0f541ec83c30b9e29dc57087270e4a3c7c400882b116e3a040648ad50a963df42cd8ee8828b30644a588f51e9a25045e287bd05a60e1c4a388751ee2223472781450d86031444946c385a60e1c43a8f7107920f5c1ec8c530d863dd432041458f7a0b4c7b883c907ae0f6457088030e4e3c7c40b886510923ad40a2875b0c85393e2ea8e4e9ed330644a588f51e9a25045e2894710ea39fc7b48f6d938e277c2e78cfb1b7a270a7a6ca070b9e3d327b4c38705a621d417a87bd1ee20f241eb83d90f1216547b98e4f1c693abe78f8eb91d9e1fd2727c5d30b9e392c3938ae098330f241eb83d9070e34946f287ab0ba6173c4bf8a07138e2b843778e4b0ffe1c9c42487bd12b223d46298f6896e72e645b98c1880030f841c3802305a6153c7278f8f0c0618343038f6f1eda3aec0008947128221d444682f51d5e0db27b6c33706663db27b7c3c91edd3e3e2a78f8f0f82254c60085bd18c200027c7c80f1b513e362a4857c9f171e7455a4f8998023bf27c1c79d15e13dc6012802705f13d3e2cd8ac29e9b027c04d8642916b1f041ec89d5116a38cc2c24f119a4a342c31f4f0181823ace2e585709c9f35c40114e1f813e147a0a2c05305a605340a282f918330dc40e88252936b16f43c443e187c214867b88a4e87c3008c169817907c23c444f38a2b15ca26d455d83c906f60cdc60c860d0c16181c57b8f010a4216c47628a891c3e2d8477e888f1d65306619b83c906f6268451589e705a630643e0895512a6256c43a8881111e202c73f8ec51a020bd41b6836b080a074405682ad043e393c70b88b115122bdc1a78c6c936b1f9459c89b51e530d846de4f2388e23c862cb8f138a8615f2788c2d30fb61f5c3c98b03155a0f241bd83370566101445288a3114221d44478bc505ea340473f836d0f821efc611814703a205f4394871f139e283c75c8b549e1f0cbc6de4d0781ea16c46834ed3869e36f2758c6c1154d2d6e2d68b5a87c30f84583802302f21f5c769895b10162c0c7588ee78792397e1bd8e5e9da705e401187d705a62c0c76983c906f60cdc15987c1080a180c70d88a51722) (q (ReplayFast.packedGroup 6 0x16fc3c1405380a62792388c3d70e521efa387c70f0e213c1e0d88f03868e108a778c7910f262c02314cef10146029c31486629df306c42d58cf49de7393c59b8e5d15713bc605180a70cc13b4601d80370b013aee3c98a0e9d6b19b44554eb380b2231a1c2c2d3070a3cb274bcb391d271e4c5814e5d8792279473387c09c9f0cdc55c4053914a228c4508875111e2f1473f8d0106da014c1b549e586f63a0a421c95f15f90f1e2ee8f4082f305e415b8a6f146629841e3884313ca1f9452b83c91c9e180c3038a5d1d2630246008f2f1cb93a4e2e585cf14b62e462d18d73172239de08187889cbb3b4419a8a529c9f1f9452b83c90702298451987c112a6300460487ab0b96173c36e8a5b1c9e29642de856f0ae2033c06c89f512da1afc531868f08c211a448e81e100d9393e3f28a5712a630046048a5f0b9e296c2e583810af6298c66881829a17312c63387f30ba61bb43d44c678baa0e2c3d649e582f20f1c3d287ef056e29a44218a330d822792625c389188b1bbc3d549e59e52296249fcd0b0f510f1e15b8a6f14c228cc0bc8a6d10861f6c3eb8a69078e180c3038a5d127e25ae3608a58927f16b42c5848b0a3f1adc53243c79466295c53083c70d82147a47cc0e70afd147e1978dbd14b10f1e51986c107921f044ad880b14660acc205819b080a0df41bf8957125225546398a59078e147c52d86b714ca36f44d182d919f207cc3548b9d08e23c8452e451f94b20acc4f989b312d61af45318c1f0e1a268c36e82d919f21d7c0fb851e90870adc53543e183f2385a1e3c71f0f22299a15bc17900020adc5288b3f078e0cdc55e87e516760cbc1f043c794a22cfc1e38b23135a266c59d887b0fca25344f2851d8f3a2c221e3cb3f070e0f1c43d894d1a4a1eac2e58b170b9e2b9c36e8a31134e16f4759856f019e03642308469125601b4201c1e10d1d0f1e5288b3f070e2c5c1698b9905ea030447c8ae70b9e34944a3894d1102202c1e385950b2e167457c8ad319fa0d841a78c4515790f1e2e78d25129623d44a3888105a629447628b99039e28bc4f589a5078e180c75a8ef9157a210c3f28b3a878f26945288b9903a2173c692894711a23b145178e7f13d60e1c16982f501863bcc4a6880b129623d4639888101823c4449f8c4b0336100c2028e77078e1714224851d15a5100e2018f14989728bc4d28abd0fca2cec6338e291d962be247cca51167e23e455e85bd17320e1c16982f50182312c5284d9d8d822cea625ceb31a4a1e244a3894d069e22044058c45951639dc1e28e96927f3d1c69248f9967e1f9459d8b99039e372c71a42b7800229440bc8b411b3a1f5c59d8ebb14a21f6c55e87d716760acc1bd8e93162e29443ed8abd0fae2cec159833706f60b4c17a80c1056e165473b88a5110223e457385970b3a2be45698cfd069e2a2c1e2893f1896385a47cce4f14a10ade52887db157a0cdc1bd8d01039e0b4c17a80c1162e0adc30187d7167628bc4f589a51cba2b9c77888a51142220477c88f911a20b4c17a80c31d8a34040e78e7f188a3a9277cc54315f216c4797858d151603846674ef194a20acc73b85c51c6939765288e5d0bce386c2d18e4f9c9e15ca15bca510fae2cec15b8ebb8d7a2c8a15bca510fb62af43eb8b3b05660dec15b8e93985a228c74983e19b7a38d215bc2b715ce29443ed8abd0fae2cec159833706f60b4c17a80c107c216542cb859d1cee2be456988a519fa22041a78a8b078a0c5449f8c4b83e62e7459643e194a21f6c55e833706f634040e782b715ce1f5c59d83e111f33be459a43e194a20cdc762837b05a60bd468088f903a2073c06180c11cfe0acc1f08c4b11de228467d8e770b8a2b4a625ca2f13d6269462588f31d6b2344752cea10abd0f86528833706f634040e882d305ea030c0608ec51cfe28bc4f589a50b9a31143f98f3f114219cc4a8840d1cee22ac0cd85c50b62236c56983e115f123e60608a5105660cdc1bd8a2f13d626942a185571d4a2be429185b10c7e23e473bca51146210347498199024a36f402542b794a21f6c55e87d716760acc1bd82b7185a228c74989b4856f29443ed8abd0fae2cec19b837b05a60bd406082b71cb923e640588f89cbb15d4727c4671c6b1b045694d9d80022cfa421c1d11d4a3a7c29188430c8e05dc0cf4c458aae311433a884c9a531e4c5844c6787fa28bc4f589a519f638a4320863f15a6066429185af0ffe21240cf8175062e2a2c1a380f5023e030417b8ea50ac1312e622863f0a461fcc74f87f10ce62132622c5cd0aae205442688318ce61fe23fbc4731f190f8641887f108e6311215bc5e71611008e2d2857080030b4c0bc80230002274c4c58a1314860adc58a838707c21f9455783c9066e1fdc56c8c4b0f82308c3df8f3b18ce251c4a0894d10ea22344058ec506da101c0be8f0298cf284c19b838713a61eac36e8f0712be2e647458b0a98970cdc1c382d312aa254c4ad88751802223c4058ec51a4a0db420385d702e23c9a3fbc33707921fda31dc95318022fda1f0c00102f2008c15b8b1514862c441f0863b18961efc38f8b0f0f3a2bea629c17d1e39312e56c83871426262c169895512a621d4600888f1a4a1eac1b6836b1ece175c2ec86dd0dd61ffc40c8b0b183320fc434868f039e0be406185570252213c03d8b738386) (ReplayFast.packedGroup 6 0x14861eb83d9185e3aba218c3c907aa0e1c3d586e108620f2455a879d155910c63f38431176e3b7a27fcc61048e0f241ea8435070e0b4c4d6852109fe251c43a82f501823cac218caad086229ea27fc3d5079214843aa89b912de0f5c301838705a618d469287ab1896172c37686e1101237740a58871111a0dc427f860f1e3e219412981b50ae215bc06788b51562118449a48b58fce38fa290caa9086229da27fc4ff1d222ff46d444ff9f062ba221ac247116a170c511899913be148427f838705a610d44a3894110ea22345e28b9905ea39fc1b5836d0f7e308c0e880c302fa0a3441080810ff221a47714435870e0b4c69287ab0bae17645dd881916d2247c21a86f5133621c44468bc506d60db43df8c2302fa0a345aa443585a610d443a8ecf05ea030c79f44359122255421a452195c2148419b8333156e2a143f38e448a432b841c382d30c6a23e44a388750a4123e6511899917ed22d62e188b4848f170c12348258fce2ef2321c6c1157d091e1c382d311f2397432187c112aa254c43a8c01111e3dc469287ab18960dac1b686ed0dd61b840a58b710ffe20643f98247107e21a419989b91c6639d41298e9f00f6213c09480070d6e209273ac87503a2070c17c8557109d38ce72e814b16e2314e31a880896e32ff44ff424790ea0b4c1c38b9903a2052c7b882468c8723e463083d707aa0f6472e838705a626e43aa8643128e250443a888d178a2e6417a8e7f0f7a200c0e8872716aa21941298371028e3ae23aac9ff086227da321c3870f561b843768d25189639741ea896f13720f5c3aa8e4b0e4e1ef44aa895310ea223c321496f92de10c44bb49b9937e10c44db47559bba21c45e287550f7923e61c382d30c6a277c4cc8a23116a1f044aa89531802223c69287ab1ece0db447c84ff866e0ccc27f48f98296138c40c891f102a21d41c382d313362e6417a86f503a202b43fc8ecf101122d61ea83c909ff2a1455b84318fce2eda1e3c05302f210c459b83c70b823dfa1e3c3c7166e2c1427f8941178a39d43df4639870e0b4c7988f271d5a1c422e3c38705a622345e2836d0e22308c62943c7966e171c27f894710ea2cdc27f8941111a2524494894707922ae40d883d5150e1eec51389e3133a180c1c382d3160a354457a860f0c720f1c2a1884d116a08ac37686ef070b392c1148384916b150c4f18a271e3e2c1446883d707b2267416986350a36196c2f185df1372097445a84d90d86159446ececf0cea2dc245ac3d707b220744618f1f05a6392c02380c50b323c92361c83b05a6015426c856501863ae409481c306e108ae115875e8c73289c4f1899d0c6a0ac41e3c9c515c60f1c7bf44ff870e13fa2e3cb37070e171c43d894d09fd171e1c38b9903a2171c4a0888d05a60bd40608e7f07922ae41ea8a8707ae0f6451389e3133a2c147958ae31d8a030c0d88e9915ea183c2a18f1f109a3ae433987f48b8f39fc1ea8a87144e278c4ce8603070e34943d58ddd0dda392c3078d5115e910d61b586cb0f7d10c6029838705a605e477984350b2a2cdc4ce8a2708621f044aa895318e630044478d250f56312c1b686ed02961fcc41c85ab0b6e2bd457180b31d9510c651389e3133a16542e085ab0b6e2b3c57a8ae30a8610c44aa895318e630042be84750b8d10c631c854307aa1ef440187250e4e10c42e380c3128e38cc46e443580a60e1c1698179166e10d436187c112aa254c43a8c01111e34943d58c4b06d60db437686e1116a0ccc57a8a8701ea30ac58248b582960b4c1c38f711732074451382468d870f0c1ea86c3065e2bd47408a868d870f5c1c382d31eb22ee473f86c312a630044478d250f56289c6ee88938dda3da2361c7bd0e4a1c6c1ea8af5150e2ca461d89c11df110d60bc8053166e0e1c0d884350f82254c60084ff8f561b847ab44359eb20f643618a2713c628a44ce8333065e0e1c16984ff15c610d44aa895318e630046928c4b0bb2175c3ff8837112619de2a180c30ab623e221ac54305a61ef440187250e4e10c406080c3024a38cc02584990b8e251c639884f0b0a10d445a45c79a4a312c7a344319e3e0e1c16985c705f207440eb8f471a4a251c468884f0aca10c433b4f478bb2175c72544ff870e0b4c5828f2b01820be40e781d7163e13fc4a98c011a3e1eaa361c38705a63d645dc82f51cfe3d1c36187c112aa254c6398c01111e34941b68a2715c617642eb85570ab61fcc2bf883901651b0e1eb8e7f05a62ee41c386c312a630044478d250f56289c57185d90bae3da637086428d87278c51387bd0e4e200c1eb83d91732074473f82d3070e0bd45dc8f1f1ed2236c5718ec50d863ae46928f6d912a25327b4c2d3070e0bd4600888f1a4a377475c4f5990e22f144018f5796623d363ce8b049e8f0e1c16982f501823cac5824e99868e3a62290c2f501823cac581405380a6148279ec5631e772f4c4354f3983621972113c5431479014e7b582d302f2089c7908f3513ce28ac59c8abb07920dec19b80529e6b170c79649e587922792799c6bd16413cae2ee85709d631e4c53d42279ed605e479582271672397455d4227844e397479685bf1d61397619b8e5c9e5b1f643c14227956e0f241bd83370f8225544ad88751016089a795cf6b1e4205e2791c6c114e93c863f38f1d8b861e0a78cc7e71e2b))))) (q (q (q (ReplayFast.packedGroup 6 0x34008800f00ae24e42d5878312591d666158e7480af3d1c2e1805717ca269a21ac391005e2294451887518020bcc5ae81d70dba1a3c4c840579e0e0044007800d1e8e15e42e18f2706c623ec21a89810a8625c416882b712f20cc41e78f6912623dc43df8c231b42015c4ca831480af258c4b08b5511920e44010887f1102300461688ab114a2d743d682f30d92015c7ac875904ce175c37a49958022003c00685791e4e0d8c47d897103f226540f982b712f20f3c7b88bdd0f7d3dc61c883cf05a20cc44aa895b1edf21d4440880b05e60c5410f8f589ed33cd47a34f078022003c0068f470af2170c793836311f625c416882b712f20cc41e582ad03ee0c5444088a51e0e10127acc39108093d1e008800f001a24b27a1c2d106620f3407283169d870e3c7614f3f8c1e11d42be4f3183320472408c331078a2042719c71f0f7d10d6008800f001a16dc71984349e4f00b4015800d024204940c380fe9e4b112c3fc47fd8ffa1f02783c011001e00341c8837b12621e5447b45218b523cb2018c3610b8a14840188ef98fca1e32779c1450f553b8e38f8b889dab1cb440e4d4f87ba0c5c0c087c0856f0adc644c011001e00343d088ea988b0e5c6224b719a9e26324bac7df19110ade007800d00220adc5b889308a430d8429042b792ea0ada75cc5d70f5125d6008800f001a3c844964521805a00ac29042b79d72269c4ba897107aa0044007800d131a3b5448e82b71a9e34944a08bc5187a24e44cf8edf86be31b276ac02d005e0d4c18244c3885e130a425c6091095225e072857e87371ffc44b839a9d730044007800d0f3223aa757c3d91bbd053e205814f0809136e26c84db1209055e0ab840702a20534665415782ae054c665407f8c1e01fa74cc20d05760a9a73fc20b07d60caa6a7c011001e00342e585cf1a9e24da73ac00d001e004447547fd98461ff2730c3cf062919f6600867d0f51397639b8c3a8cfb2f24455867d0abd38ce2ee88ea9abb03840cc811a9a9700b40158125024206640708d5c9a6f1a943548741042d3276030802d0056049409080f3036519ae334866b0fe1018e031802b005e306611e8241052e0b323c3c3630f0d303e016802b1e852fde35e88fa97af0acc4a84bbb8b861e22437c1250242061c0d940658a86330c6918cfa806300c40158065097221bc25e4b938d76007a08cc45308962d9a085c10b02322e4a5dbc84d12812e4e016802b0022003c006811d023617141b18c9d11f52dc6008800f001a2d963c988ea9473062c0d9459f8b3e15c2381c7030e0201b2508c0db0605279603480670e3126e623d847d16ad0ede1da83b700d926b6442877e931314ec25d496f8876125a4b3c6b314a124be38d876e91f31abc59d48ed8702115a0dec289037a0942474c3cf05a2352c5ae48938ef60bca22ac4d308a920ae50a8015002624ba412c66b05aa213a3ddc1d316c91d561cb86f30f551cc633582d511551b0e1a183248c770bd45e685608c730c5c14783188c271f945de45f18ae215cc0b58c0e89ff383c5c94431809212e2025c43100a605e427f804b06ca1e941dc87e907aa0f0c4cf8a29150e17040d883471382109c13982bf077e05ac0b3811b01e203b458285c70a66185c70245c7802a005c01f404b80a605e41b284310f4a13fc1dc87e90c520f541e1804b150d14860d881248a0b1cdc35344ff87922ae402981790fd20f541e18f07150d10d601680310aed10c602981791ed60f1e2e18b9e870b11a434643118bc228444c485f0809706c41a3842704e60efc0b581670cc6049429d804a845714e433141bb9d7628aa040c2c50ee5014e0bc80530006292c04081bb0456259c4f7838705a625544a988751802223c69287ab18960dac1b685d70bb21b7437587ff1032306452242478372097c12941bb92ce27bc31a81bb045714143df41bb870e0b4c415408187aa0f2451a8a39104a293203fc72708ea34da023c1bb03b5000e0298179078e091c21a80470b86000a03ecbd71281015e3988b54800731841c2822b06220e1c169807d010208ac1888003114221c44f28056800734942ec8c4b0bae206443483870f561b84169888d178a171c1b587110006094a02bc22b1a4a176462589ad0622175c3ff88e9070e1eac36e807d05a618d45cc82f5039e155c2ad80571e4e18e4309836d007600dc4488c730b01015e0be861103020db44488881062e015c3478ab080fb01f403c807f1e6108ae188838504550c46169831117720c2c616896f114627921c2c9ad070e285c3c187e713fe279445288a310ea30045cc87ab0563073c68f422b870e0b4c31a822b17ee02064a38941129a21d4440888d178a202c5cc8e7f06d60db438887bf13ca07440be871f04a621a40408037062e26e2115c63b1845011e2e18247086a13fc31a85210862251c4a48929128222345e283c907aa26e43aa80470dde1bb4169838710ea3dc4301822b0c1e0e12115c3d50792015c6d48d511555015e3f38e60808f1eec1158c2f07b20f5c40088ed10420b4c1c388751ee21eec1588f1f11a2184c2a1884f008e136402b85651d9e19d406187f8808f0f5c1ec881d11861b04023405780ae1b0a290c7bb07920f5c1ea838705a625bc4dc87550862251c4a4894110ea24a44468bc51d8a2e6417a8e7f03a2030c29088931da9) (ReplayFast.packedGroup 6 0x1ca63948df09f1b0d146d74c1d91b22f1460e4f7f8f3235da7bec1e3060d358e34881e91ac53dce4aa895311a230046ae855e9ed3110c6244f4793fa1e846bb4f3187021eaa793c7931aed3c1e13284049d673acc294494f8dc2253a776c6b514393af64b084069cfb173c69943e9884e0fa41df4de7814602840418d789b93124c3524d79824a048c05c80fe9abb110c62487a89ab7036c2b8496f897625bc25e4d49858e1dba4b8c32912e20c9a1d3c3050602059c6a443a5874a0e9c0364d4b860a0c04347869102ce13cc6a4c27b00d934d63d487ad0dda0e2c3f94c9d8b4615ba644c4f502d601b20adc15b02812fde2e487a1030a056c09f4899841a1a9a1efc387072e0f7c44c87f297d727e400a8013002e24ca5cac7df058e1dda5c9c7bf184605d41438b54971f14ec3f4866293b71a9c35284850426010a490c05912421bd24e6c67f1125272616883310629148e29185cd0f6526ae0ce85d10c81269e38e8a6687c32bbc1f08a9289ff10b47c6400d801a13fa1dbc00d076d171e00685c68e1f00343874703801a1c0a2f8c00d0be1267e0068eec9323003475e408b801a022a4c6c00d139102260068088807f003401f408d801a0232020c00d008126160068dc8808700340214981801a26aa2f9c00d0be51c56006871492fb00346f3470b801a1c2a1d8c00d076125e60068b8e80db003403649398b76047212bc26d04ad1eee00687ba923b0d446a447bb8e361c944d588fc8f67181c31f450387221eca015c45308961eea010c5810a0615fa008c34507c636ba007c0fd064d0036008800f001a24b401585950f120d3c01044c189822e62015c0210022003c006802b069e24b23b1c7630cbd187e3ec8f14871b0e340ec82fa8bfb18ac2c640318c1e315a015c5fd00560044007800d006224b22fec97d0056267c5d4800d001e00444ed8b931321018e39587be80c30aa4202402b801e0034008802b125900b6299876c805700ac4c6800f001a00444ed8991005a1f8c00f806317ed00b60158b95131900ae007800d0022273448e89db132217f44c08635005a269c5f5802b0b8a26144be8451075224c42e78d9511a2251c30f402d8f0a00340078011127224c431a89db13221f5c00f802b0b8a25e2015c061005a00ac43749798d7625f249cc00f001a00444e6891d0bfa26044bc85cf197a251c4a58c7311ea32245f58938991300b401586071e12357432045fd8bfa3d1a30fcd250c3d303e1e98b6a97d700842d88c0e96e3173c48241778a8616020bac17502ee1f0251cc34701ea31024b8c2a1043125b620289638f56258660088a2862734d42c042b7867e0c12141c28f050506fe0df81b705e50a0e141840483830b742a388aa80af191c27e8528805f02ac5b340218022003c006892d004225b4016802f00ad042e3eb878280af0d6c1824021856e25e44b8802d00560044007800d06620b440e089a7079e008402b831701c204740cc8b7112b6202c4088c8911ed015e189898500ae26340e089a7056e25e451c897080430c4c4c28057131a07044d38607056e25e44b883cf05a20cc44b18961005a00ac01085950216267c2de85c5130225f42a18c9d10fe220c4408bc9185a22b447a88a512aa055c7658f3f1d3a098c3e180e101ca2da408d8b5503322faa64ec00d0022003c4b882d1056e25e408581c1134e23ac1e78331005a00ac18b80e1023606645b8895b101620443d088f696e30adc02b8971062626144bc81c1134e32044c6410b8022003c006810b125928e6440899592aa320249bcbc5190117f62de8d7883830034008800f0382187a21ac38d1cf9098e1c682f304c610120e0c011001e00340e08937086a16f44964435801a004400785fd038325c415b8979078a0c4c02b898d05a20cc4016802b0022003c00681c11e4e267c1b188fb132a24c42e78d5b086a03847988810932b070465f899e8383015c4c68011001e00340e0887f18021d644ca41c18626261415b897900ae26344cf85c512fa25c41e282d106620044007800d1c2e0c5c07189950b2e150c1bd896312c200842e78d25128e25044a688d110ea213c446880b02ae241468081c106d61134222825f16cd1d662e78d2486270044007800d0eb20c4a4cac78f12610c4e15b8057062603cc030802b005a047451c858c919316942b94313801a003c008831316ca24c2189c2b712f225c418989a7079e015c03081b316e2356c016802b0022003c00680e1023a1d662d8892c8bfb35e449b4313856e015c03081b3131a25c41688979066200b40158011001e00343c787990bfa24c44c083910b9e1d6465e899f128e25342d888751102202c64e811d05e610141b180e111f6087c1894057932a269c02b8759856e25e44b88011001e00341e2861f8f3623da02bc97105a20adc4bc8331001a003c00888c912620e4402b89390b56352c4ca89a70c3e1d6407081071ab6172c32e87cd12591d662d587589ceb228c6008cbc932b0adc4bc800d001e004446489310722015c49c85ab12e20b44198896312c200b401583cf132a0c5c070811d0332101c45288a110ea2f1417a87bf1846353c0558e30932b0e444b18961004221fc4408c01185a22944aa8b5d197a0bcc7ac84070f821efc611826709c60544143817716d523260068011001e23243ec892c9193)) (q (ReplayFast.packedGroup 6 0x173c05180a1010a020c0438e7302160cbc51483e914020cdc198850313e227e44a38ee1100e23446398f9b0b8a150c2cb8ccb143a2814060847706250fa65c88a090c5228542e787a9129623d44a388d114520cbc0438085010639cc5c88a090c5228542e787a51d4a27e419989f11f3617142d883e90b2a28145068a311b2a181c24e8bca9d4b251c639832f0c5228541858cc514623a940bc89fd1dc231047c9c0e108d93a966628a310c2628941858941178a18a450a8807143a1c945e88ee099ff2e4450486291a862852085c10b1452021c04280831ce62e445048629142a173c05180a1070e0b4c3d8894711a221d444082f5018233fc7528543141a35dc2d881250f320d8c0008a3099ff18a450a80a3014216542ce8597023a04945028a0d1dc203841b18cff063227c40fc8a1c9d4b2e640e78629142a173c04b8ea514313c261c38ef297af0e045eb4d3b80b6037c05180a1010634ea1f4ccc70f9e0d7c1f44e7780b6331c06f80a30142020c1b18d3b9f3634ec08d4b9194522e945c84cc7812e286405280a1198d315e3058c569cbf07a472bc0db1c430d5c1824cc783d2331a6a9c3870f552e962de8632972328a45c8880f13f12e462de89f11aa6287404b8a19176a28143608a25174a28c45c88e2103e61a9c38d87bd12b6202c1118225010a020c04387830f121f941ad8a011ce60f3c7ac4e2193e2354c50e809714322ed450286c1144a2e94518830b1722029c0528085010e395c38d86a50d4e1dd410b87e5003a28042498c7f0b4625544408e20972315a43148a150c06181c5c88a0c9caf27c46a98a1d012e28645da8a050d8228945d28a310f7a255444085bd1c4327c46a98a1d012e28645da8a050d8228945d28a31010a020c04387830f121f941ad8a011ce6379e1e789c89aa7025c50c86b914522ed45024bdd83e62f726a6c3630f0934ee2d880fe9a63036c2ba43e9814a028c02e805b07d210a2684c01901bd338e1e28ce2979f0d5c2dd80db1bdd234e1688318812f025c4694ba58f962e924d4c3790605042e6a989fc812f28a404b8a05021628044d487e51a7526a604b8a05021628046038d30812f025c50485b90216280460f878306be1f946844097821628043148a151352025c6a68a1d1bce28b45e785cf0f52251c4a0894b120623445e288f51cae281467f8a0d0c0e165c61e8bd119961904738884b0526388272bc629142a0294050859d08a2157c3bc8689039e1afc4f8835f0481379e0858a010fb632d26a6c10b1402353451687db1cae1e126a6cd4d021628043148a150d5e173c51287e51bce395e1af86b313e1379e05280a3084e10a41e183791ab334643df4d4d8216280405380a50e361c9451287e50ee9350e2e787a89a631afc4f84d099ab228925e5c6070a86173c5e5857c99bb34245104c318c1630c2085ca290216337440389f10d7e340e7698a0499bb042c33c805d143a1acc35889f1140a0d3466e8d0303e217145e34bcf8dd6350c512446d8b2e3c2211dc1c703dd042e514846d047627c435f86bd140a28942e2810a88db08ec4f880a7014a28b46988bcf0dd61b94512846d14412f3e6988a2d047627c44fc83cf010a020c0438d770d7a28945e787bf12a630046a687aa979f029c0528bce88db11b43b84d318cf2017402f87191a43020c04280871a1111b639b86b3143908ee33c80a7014a0214041805d010e017c2368a2504761c6c51487750ee21f5c38c8d098f3a35da681c0a5014209040e3823e993b090411f81c703e108ee51489f9079e1efc2368a2513f20f3c05280a1010a25544a98c011a1232744fa8359048208fc0ee821b1a06283468d823b141134261e78629142a021404180870c0e28346bb8d09193a39ca684c629142a33945e387d70b461e845168a0913fa173c604423b98e618a450a80a30142150c2cb8c9d0afa15fc4fa847101c22f1c1ac8eab0476046a681c9f9193a27d42d88bc6993b220405280a1139207cc1b1823e88db28a433c846d193a0d8c2d88bc71f3526566398994993b0d8c6f385c51a6111b6681846d0b7a0d8c6f3446d8ad2017c64e85a31ae611b421d8e770b1d340e2dc863386c61e22314ca29199a28b47c98d5313fa0e047ca8d210c52282405380a30b6a1f3432d8a310c0618cc5068d731a0627e44ea895510ea3e944fc80850106021c06d83311ce5340e68486339aa627f47c98f950f9a28c41e480a31a42029c3148a090b6a196c30187e3144a1f044ad880b0c66395c4f88e5f1a05395e3148a090b6a3152319cd5313fa3e4c7ca87cd14620f240518d21014e18a450485b50cb6180c6668a2d0f82255443a8087010615e43198f2b01820e0404289f905b2346c72b8e729f4f078c3474fa5810e021404186291412346c7398d21141a3b846b982d11b993e8e1c88fa185a20bd27c9cf951f422802690c6291a422822314cf930c513e663e0817f0afd2f2e5e588da8c533e6450086291f431f9c5144f9f872a3e762ec87ac889b175c226855e9f3328a405185c3199a28b42a78f99146215a4053865b0c0631d40428083010e39cc7cd834f06c627e44f88f7118fd3e6e05180a100b6049409180b901bd3e667ca87cd14513e5e0f989c89f2b18a47c9c5c314512e9605380a5174934fe1e18d3e9f2303846054d4d870235327c7c6c11409) (q (ReplayFast.packedGroup 6 0xd4c1814fb18b9e35927d7c5c509693eb62d7858a8ec71d843b14f5f80b6005c7af4a1980b60ca43548a190d4d3eae15182169f53006c00c846f00d607c27d2c05b0bd617b40364f9b8b36330a7cac3cf0f853e4e3578a9891ef016c00a8013002e23da7c7c6bd14813dd602d84671e821a34348816909ea09e40364f638c0e34e277cc35f1df11336288843f09993d7607d832c9ea3077c7054cc5831a33127a3c65d0ed2196a793c6e114cd3bb60248d789dcb1fa46a4485790ae2142770c1b10cc103e607c80889d67173c303893b0b2e150c4aa895312b223446398c0111ea2414665857d0f521eb43d9845302a611f43798eb29d4b0d8c6f745098a123b9274ec95316c13a561ea82d9063939fe2a1859917d139e607580889cef1af45194e2982f22952713c7a9100a31fa6b1c26b0591355e69e88051e6134ee104823c9a4316a42c54bcb8b2e2f2a68ec6110f8205fc2c24d1b9e62343e4028e089a0b295416c8a52999f0cc46674d038a8633fe5db87a899cf2a7c54c86af1535337654c81d7146d33661988337146918060338600999b2a7c3758a98998b02f409f4cc18d621abc56645c780b6004c2e349a794d2269c5324c8d99b22bea61bc4ed0c012ed628484e50a812dce079858c946306646c94a2d8366058402481209263016c00a8017002624c2514c497144b12e425d84eb08dd288656486bb164d28660c88b82942b01241204a09809208fa502c2a300bd280607e858c80bf016c02f49fd99b21ea2457c779115d17ee2a18e2687bf0e441ef404b85c6012a001c21d0005014e3dc805280030b8c00045f78bee01a42fd49f99c7638a21efc39907bd012e10e804a80071ee4001402b804e00aa4dcc03b1371014e171805280031ee400048e9866223a24fac09b1ee926464c98e94886b0cdc21a43858e0e0e124c0c59d1d3924d62cd8f6291fb1d0444c4455868a39fa217c42f08a923861308b7291530a7473c42578392095a314c4b90a1612f21d4c05b002a004c00b88fc812f016c00a8013002e24d2043cc8d00b6004c00b801513010216526820f1651020e02d8c3680bf00544c8405d95ca2d042368af680b722a402e8087010a020c1d48e73012e28643148a1500b60e4436e88e10d1e28240e785cf00be27e462780a693e3251c3d6405f9452017c681405d945228041b089f5145228044f8805d17b628b202ec3a9012e286402f8a05176a017402d86dd0d1e07b400c8d3a93e3280451489f1010e021404183a91ce6184c5de8cc5144a1f6c5188003145a27f467f8d0e943b173c05149f580be28145148a0106be36f2470c05f140a025c3868a1887df0cf41f78324900f0f5470b43a9875228a22b4c5cf1b290ea602f8a0506270d6c6de40a58722029a02fca210626025c50c868f039e3334516805b00be28043148a1511c2255443a85690f4e173c50480a513f2029c1d489f4814f0cc468240a5999a28b43148a150ad2173c5048083010a021c6bb8a2914420c4c66087cb014a029c3b8879d0f421d444fe83a9100e05e22b4c8e10ad2254a470ca2914420c4c66087cb1462029405387710e36017c50080850106021c69e8f468ad318a450a805f140233345168c01197a27d41d48a090b3a28721d4ca29012e286451083130d1e078c2b483a908c2238406a8f5c943b28a46668a2d00be28046008cbd13ea1eb41bc8bc90752110c68d835b14120c0c085c0c10acd017e1d48499010a0174043805f1452287466e846b1a420c4c0858a250e2e1d3c3ed8d1d0926339a690ca29014e029451087e50eed28860428083010e28946908a2119fe3c9c5164cff8dc2016a66eccdd075210ec50e8085010e0c4c0858cff1449337651480850106021c6ab87e50fb62894516805b0dc233726abc01d012e2864514805d0f0a1a3c1aa8c0703d933fe3a78ce78d4a3bb2660c0a7014a1dda50eca290f9e029c052878f0f2e28b45108cc100b528365e48d94875328a404b8a190d1a0c4c5128eed0752283402e805f012e2864346831302161c5c3488085010e2874673878f0e9e1a9c1188c6c99cf017402f809714321a34189810b0e2e1a4404280871d12071c353878f0e9d287604b8a190d1a0c4c6b18a248753025c50c868d062628946b184990af2339c50e809714321a445148cff00ba017c346831302161c5c0438e89100e0ea4249801b174a39da1d4c085010e1aa4352823107521d3a67fc087003a071c24986a899cf025c50c868d0626355a085c09714321b7437f810a998f160c5c8cbaf18790fa607a834106510c4e04b8a190dba1c14085c05b1459028600d813e80b728a402d810b01422eac51240a39ee62f42050c10b198e27c47c7805b02160d546de405b945233fc4a38c7311a218a450a810b172228242e787a500ba016c05089f90686028c50685430b2e15840608303077a18a450a83750f36302c7c98a30814715e477040a1821628040508cff129a202c66389f1180202140418087014628341898a31079e35dc3d089fd05b23d42189c79b13fa2f5c51285b11a2d028e3148a15140233fc4a08bc5010a020c0438c811efe28c2050c629142a042c5c88a090b9e1e943d48a29128e31cc468832f140218a450a80a30142017402d8cc713e20cd477085971996030408d830301c20ef42368ce682172e445048629142a) (ReplayFast.packedGroup 6 0x3bdc57350d190062a7a85bd0d11a7a42dc54b510181b21d3276ecedd156d43fe04b88f71c1224aa87ec33f060109ce13983be84a70dc41b6828b04a543ee54990f11a4943e61c88a8c903f057c40f43e1952629e455583c507c143de16c8cf0a1eb2b7456a8ad91f362afa879ce3b142543c657585cf15a943be55b83c5150943ae8758a76a1db0b6454340b9817200fa875c3c5155143a62e78b0ca1ab435456d50e795322d8453f50e5a1c61c9454289d5153d438e54d89d51501438609c8088a1bf1bac6a950dd83ca0c0286dca7f0d5e2a1286cc6af156d435e6a98a60a1ab2b843578adca1a72a341e78a709d473a8c1b550d1957a2aac5e88aaea19f04fc1834d059aea3412866caf1161e430c61e50cb95460f5454450c98b92196c0c29068a18f2a641e48ab0a18b2a8c1e48abaa1872a741e48ab4a18317746524d65a1361eb46b28d8ca17f42fc392871f164942fe593872b165d42f61aa8302a17706442e350b995061b8454250b797a22a4a85acaa11a4a29aa859c5e300d942c65608aef215f1ad457950ad95ca150c57b50ab9a4a42a65348d3314cd429e1a08300a133024484c50a5843e4072851ca9115ce014c52d50a186820c1284fc191031e02fc044509d870e0e0452b509b953230245584299854a0a6284cc09307f5080e1d28306837f06fc101505995422cc459e8b3720b229aa83fd0490a8641fa84bc7ad0b9e2b7c6ec8ae0a12b294435b8b2c8a3f147c02990939536424651b908f8d6e2a7a28fca690a3e28ca803c2d3200d42365528b4114de41f46a95081a1022b9a786cf0d14dd422e273843d08d5422666285c8a10f2cfc0298a6a87c329e41f08a3ea10b2a8453582d306d9420e5518b4100a629b2840cad30b322be283fc6e115e141f659a86e1167541ee5478a9b20f31ae451b507785a60dec1b650758cda38b4031507382f22a92838cab500c62aca837c72b0f8941b66b5843d011941a683485c8a0d70cf44b25069827e15c2833c43b092541961ab8302a0c716745755061950e0cc455c505f96462b4c35d8b3a827f02ec09f502396862b8c59e8af50a86408a82ec9bd0f55416e5918ad30d622cb21dec06900d60ef22c3c587092541663708d52a0af26f45908b330dbe2ce282ac7c10f7e40dc3929038a0a706540c785c8a0a305e4673413f82ba04fa827c179154541365678af50b362c4a632c2d318c9412e090812302c2037a824cae10a862bca823cadf0cda2b72819d03315f1411610f833d0601410e54985431521409e8138adaa0830d4c5084f499e922cc27e6c3591f9940d65689035167140fe35a8ac6a07b1acc527503b96822bdc3038b14a05340a45765039961a181c577503796762bcc3038b10a06b1ad45955033962e2b4c5738b2d0b9e0192818cad316761ad45964d6d9ada2c6c3368b18a05f2c5c573859715f140b68168af8a047408c59b502d962e15a4573502396622b8c8118b12a0572bd43038b12a053181c58550278b9e2c2a812c3570601408e2e7894ea04313ac235501f80d201ac1df4ee18fd23b8280ec1e906a20c22495c015125508ae3f4822aa0370aec80cc3eb084d405e4828ae8a02b116425b84e508811a7e036821f0d3d34ee0ee8d3a992314ec648501388862d1a808c5a51ab5403e2d2900b01b615c427885f3076e40360f28308a017036c464500988a2250a803c3871aa640167b6836ca00703d4800c5ab0b193ffe0e784c087ef0d2c1fb4ffd857608da1fbc3f71ff703c41954ff9891e010a7fbc391080d3fd650286a88d5b1ab439f874100293fce37587a89fe3123c3564fef841e3e361a28a191f190a6614c87729257004c00b892a9fdb0fb4041833d07d6171c1944feb8e7e1d042e34fe98eea1db413a82c89fcf214c40a4fe5867e36ba7f1c48f0922004c0214fe1842a267c2c942cd847e08f413882cc9fbf01b4234856e9fbb1a9c10a80869fb7142c2494fd98592366a3a6c5b71f4a15c23a5c74b0e9a171a7ebc2bd0ee13d4e1ae81b1023d3b562a18cf085970a5c1654b938e5e3b5242bc34718811a7e06b830287ff0ffc61e421f875a0eac036420387220a0c20282f304c6087c101885703b500be1e7869f0cde00ba132c391114a251c4aa8f59080e2d7465e8265172605447a94fd59102213c3378b7e9fa7101461982f29fa31f945f6426f8b72345a017c39106620b443df895512a6256c43a88811802202c18a8317197a2d7413182f5037e0554271802e84b709bc12d4fcf842a0c927e6c1dd06013f2e3538e510d510d9e4aa8953122a213c1b386d284ab095400a439f87420e7c0364fc98cce33443728d2c9e0f0f8c1924c8984d23c1a0fac33505b607d4730405b80b632226a5c05b1a950ede02d83b68e1f016c387470380b61c0a2f8c05b0be1267e02d899e802b016c00a401380b6004a00bc05b002d17ce02d85f28e2b016c38a497d80b625f2654c05b19511c2e02d870a8763016c1d8452780b6149a4bcc05b12f12e0e02d8b8280db016c036439b84d20e6a7e3c73f09121aaa679c34b19e517de32485f69f8b058c5084fc38682003606d800c9f831e3c6944fbf84ee07c27dec34b1d013d5602d80171ea90e9e02d81e918221a4427983a69f772cec1e78ab6874b016c1d2400d80b62844182800d1f7309dc7dbc16b07793ed64b08f309f67)))) (q (q (ReplayFast.packedGroup 6 0x30f44a3873307a6234463988251e2e26e42be523794ba29b491b8a56a47b1e748e04cdd865e48ec5518a8d22320e444a388751e5e0d8c6828cdd05e548ee1b18178a47348e454851f995321acc51b47738ee61ac48fc523995ca2b9c56a8aa9246f181c687523595362cac59690391a1e2aca8f8d1f1153148ce27a84ed0eed48c607d8970a45f2b4c35f8a50a45b2a3c560919b236548ae0bc8a9a9c87171472152298d7a2942913c6bd14853cee79d855ea44b2c2c3598a4299f30b640fc833519f1488e5958add1fe6251c4a08c73178a48865868b2d15de41542368f9187863e4249ec93d1391487e3039152a43b1ac4547521b8d622b4a90cc9410f61259e90b8dd1242a259c5915217a2222cea90ac6af2259484e6609211a07e2c72907c2a10435483659c87251681482e58e87251645482652586b9159944968928a98a1cf439c5915207a17e1c7459a48ed948629f44768aae9f273e4c5485205900a350a901c35b177548062288ad2a39b1ad4569511f8d5e447a47cc8f91645447e5258a85239a2adc43f8d869f272b8451e8a7711da2aa26e8cf93153d24ee734893b158e2c7456d8b0b204e40a40328aec92771ee48d58db70d5e447c566903712752c6e58e8b1b1616409c5768dd119a947de3dc91ab1b6e1abc4cc8a23162240dc8fb8a84a3ff1afc51f51fd8b86390a8fdc1c7008147e655890291a1d1dce55387732336343a63ec47718f947c65498a91151e2a5c88591f0a3ef3acc4ea4227844e28fa8fad0cd0e5642da8f9cb1b218e018a8f8c607127547be5728aa915222b7c56d8ae723d21b946ab51ed95f21cac57851eb95961cac56951e995be1cac57351e795a2479635c8a4ea3c72afc35c8a3ca3c309c413b8424a3bf0ccc535402b818a00aa681c5cf1a05401616c83811e620f148024ec79d8e2bd28eecb25156a2a0c6c38a48856f07a415b51db82be01b25cdc405080e0a040b88b9aa3b321140d051d7835a196a8eac66d2345474e87d8a5c93d319b44f451d18312064409151cfa1361ea43d68ccd0dd60e0455b4ff3964e2c648918ff2a39b41248e38a84a3970b0420f51c9a3922ca28acca9122b2385c53b51c99b0e2a1a8e3c2d9115547168e28ac6a26344c459951c596322b6c8a18aeca3872a6c5498a8f2086330a8e0cd652216409c89886e51e622aa47d88aaea37f0d7421351bda13a1eaa8c7cad122d6463a8ddcaf722422aac6048a92a373463c56851b781de00fa8dacaaf18122a5a4fcc9f91d9500ae061802a82e705cc0d04ec38efa3b0a8d9c5431ca5072e14e81cb0435394e71b8e52a363181c7ca51af8b820d5c06b81ad1bdd3ff66a883e91d02189c3158082846f08147fe4095812a08da88dcb391576446c55151ad82c2058c18151ab8d5e2bca8d4c0b10191469e3ef87b7085206ac38551a58b76356a75fc1951d7d468e169884ca343150c53b482b802e20aa8cfc39f07ca10928ceca9705a629828cdcac10c0e2b128ccc09f0136191a8cbca551c12295a8cac2eb0ac51bc62e986f10f51233e2b3855f018a233a1c4c6f307121eaa8c9c35d036210a28c8ca9b18122aca8c7ca8f18122a9a8c6c94704ca303e1e88c0e87e70fd41f98f54a317026c04e840a9ebf004c7af469d8d3a15f2461c8c30a51462637983930f553e761cc8f9ca2c716cc8b14c0f9f3e303a8c3c7e9036232428c2c38f080d459e29d85a70cb10d9e4a9836722cd460e2418042a3033fb4193517f8a7201b28beca9f16c22a128bdc91912ad45e62ec85d70fe545de076803ea2eb035c1845173870e0b4c1b551718c221f128b7c387101945b685f87bea28b451459f516b95a21dce55f85cf15891d0e3a18772a2d30fd41f9801490f321e43df5167980237628b2c3530d3d3d560098f54a167177c85951638bba15ba300c06b0c01458655c839114d5457e3038ad4a2bb36a477a515b967e2a8488e8ab8a2b328f40fc8a76814b21d405251578dca2ac28aac043007e16428a9ca8f152e2a440328a9aa2a32a3c51d8ac914ea361c553514da29a2ce28a7ca7d0b9e29da8a6cad10d762c82898d131161d452e571854315e945265e288d921a22b4c57c8b2d1dee420466151478b9e343a868d0d10f79451654383cf1571450e2a18cc2931b173c68a450d8a1a14643b94985930a26328a0d0bf0f7944fe54183cf156944f652886b915a544ee5658b2f1ec62c3a696c6e11a5a376289cc7e91c0944de88f8ae0a26b0e446ec5133873a4102898c5cf15bd274604989d0a25f449c5a0512d80a6298a895c95511a2158a894ccf70639115e5328a3314ae115c5295127954a2cb459d8a51157a23b45455089a1121632892ca45156223b453f50638d6a2b12734ce691582418c56a5123a1d22b72890d0f115ed447e59c85cf162143a68748b2a9a1f343c604511d9812201469e511b8e4a34f26c3c1f91b0d44663d6909d14aa32f454650f9a13a43e452a511781e2171a6c6c7ad0f5236343708a9f18122ada88ace091dba1ef2889c5b71ab543463e090d121850cae02f85c706554346395910893db27b48688a9ca2232a7c0298a68a21f2a740298a669e4f3c9c534510da072438a77acef51549442e5518a970b9e2a42884ca9b07922aca881c1932205441e1e78a8ca05740ac59f5105954a2d0455e907d1e61440e0c685c89def) (q (ReplayFast.packedGroup 6 0x173c64c8c09128e324446886f916f62dc2863c799218e1fbc4b3910d1a9a05e2863c9670f3244348638114a21b39a454b910b15262a9488c8607128e31cc8e150c79cd205e41b187891d5a431c575919d0a861e74877cb1723ea2c3c75a8952a18f173c88c8941178a431c57c879d23e9431e2e7911912822f144a388d10a862dc4221868d0df247d459a91d514dd3ab684e8ad915aa2aa45738a5b24720f2430385d50ba63e1c61e8d1b04c2254c44791729c832b6456a8aa915ce48e430385cb1d5a346c09386dd0b92422c346418188ee150c43a8c73109e0be48a185810cde19c406181811c8141462e790b11b1a41444a381e911a21a442218b70a0a33634904894711021ad48a8503f8cda2eda6dbcac50d6a2c426bfc881109e19b48ee4ce783c62e3266eca930c0e165c8218f7313c1259e18989669983165c64cc5cf155629cc55e85431ee63052648c94112862f1416c91f51515259e3cc896714432a5c8858a93154a44643038941178a3b4c4f049678f321bbc0bc4943928e25045e291f51dee2cd4336884e8ff71adc51b47cd92864462377c3631b7904563778b2b16421fec6db8b21165649043f185bf022a1e32377c7fb0dde2ffc3cc8c9119ce1f3458c8ab11646482c6ab879d13791f3637787fb1922259c5938ab30dd632643e68b2d2182355a4b3c6ef0ff616a42c680e11922259c3e690510d5e2cec4cc89df14462adc54290ef144231d45344a2185b20cc48f949678dde32643fd46ef99221fec377896716322a649088b1d0fce16fc3cc878d16460d541af921492cf259c3fd8c910dde3c645104967992233043fd8f190ddf32443fd8d7f19ba2c6458e8aed0dde16fc81f46ef8a862c6454c8ab10702324458e8a17131e1fec4b387cd1646482c86387bf1aae44744aa89530dda1bbc2ec888f0ffe206441f88690166414453f40b391020b646d6884f06d602cc47081ff1d29259e6488b1d16321e34886879912cd44361b1912499bb32446738c9119ba288466e8c911981337664887fb0b7e33745938ab31a4e1bac798894d101616fc5408bd70c66291a66ec7fb0b7e349c3fd85bf192218cc66e50c18f3a42fa828c78912cf0d341a189669fe716fc3c44d7f992243526b7c4710a3612d2648cff306c21fec3f18c91193316a43c14c919fe6324418589690ff61f8c3c18ff319220d343fd85bf193132463fd8ff319222c642e18363022a3262648c7fb1fe632442e18363022a35fa648c7fb1fe641446488363022a47fc5604c918cca35bc2a1835b06c63414455887f022a1ac48a841158fc614ec6488659022a12f425d843b218141462e187fa9adf2e7c2df8d6e9fe71fec3f187849adf35bc56e475b9ece1d6c1b648ed91da2c4266ec665223d24ee6fb8ae08ff71e643fd893b1fe6414466e8e24a0a30d6c1b1896692771fec49d8b8196162e045864ff386aa0d7c828493b92761fec5958add1632448c59386eb1fe6251c4688c7312822f144a588f5221a299454d82d318da2cb44c98aef2072165c2a18d030afa39c42fd510d964e44343c485ad0d762b22886cb2d244244324dccb4115ee40ec8d9493b8ff626e449d90eb964236de3578b3893731fec3c485ad242524ee3fd88f91b7a24ea4d1cdb715b51fee92387fb137233744d18a9724760d649124cdd865e2cac5969123221246446008f2f0b620d6c6828efd1501268e3fd89a31642337481ec363209d33761ac903c934726e43fd924706b643ac4d1836320e5268e2e79119128e220419785b10b1a038466e8a551cb2268a4dcc7fb065e491c3a98e2513722c544c589d314262c2c56c8a97162e2abc57586650792150c1ad8a61233a329e4278264937326e45518ae516422d0457b903b157619942a18e0912aa254c4278e3705b229b41a18a8893730d6c87585cf06c605e44dc8e288ff71fec65391eea3e709948f8c881199d24464888264994f15e45868b0b0f121ac465351ef8ff62c5c58a8b0d248e1e748fa8805238147ae1988efc8ff731b492387fb1c4b448c91a47fb8ff6491c7128aa315ca2c845a08af720762aec536866522d7150c87ace0920b738dc4a94e258ff6491c82d8e250f1143ae3ce91eea0b72a945738abd16463bdc53782d30b9e32f43328bb69c4b38942e785c521d538965488adb15aa2aa491c83810c0e17542e98d1b0de63e1a3fdd2470ff62cac5969123221246444a08bc5187a31b457747fba48e1fec3c485ad0f3a416c7129241164138968e08941178a47cc8f7923f243a173c8f5911c8ff7491c87a8aa31342279c5158ae516422d0457b903b1576431433285970a8638244aa895312b22344639884f111e23d4712805d0afa0b6416f82e11356038423d847d1512302c5d187fb0ff20a8441f881507f202cc1be816f06de091441050f5a48e47c48859121204e173c2ea85d315ce2aa430383811a361bcc3c48f8792fe281c3f9883915ce2aa489086071c12254c447895518e60f242ca85c5224245ac87a84770efa3e1c2c151f1a48e1e242e2921b21d71dcc8f84ead8b9e453c5738aa921d60b6464083811d59491e1b08ba8a48b16c4319524394a2396451a521ba4362c8a920c6b115a147ae35891ea96fb1df45be8302a47f1ac45534d6f9ade2b6a4dcd23912e627ec5498aa51546410c54c8a8d0b2e181c75991190f7a) (ReplayFast.packedGroup 6 0x40f63cc87ee9ac340f408a80030b1a0384797836320e638a40bc910b151a35845385063a0c61ae435a8a4aa0c72b3435b8a3a9b6f41f40f48241047a0aec10d44d7951e2a6c7879078822b31b40014065849e135a001c06500060454406c7e717dd0456001806506aa2fcc406811516562b9458a8af716722d0481d85970a8634e46de8ad0822b0454032800306aa2fcc4068db715de44845798af91d8a29e476990b09d8b1c945498b6112a630043d486dd182243ba6dbc11500ca000c4068d0b06aa3b148318ed3218228746db8b0c943b1e242ca85431439418e762811500ca000c4068d0b06aa3d8c8318a972216165c30390979b7a454a831cec5022a0194001880d1a16418c8178b0ca0c70454032800306aa20346858ec51ec60ff4392911f12aa254c4ac88d118e6300447a89f91b7a418a685c35517e6342c57344138826411e0f490fc9a172b74570872515aa2b6430387bd12a6245460089c7140e25fc5488d0b0f3a2b7c82386e10da6093c1b38cd78a96335a83ec1e31a9527e662585cf0b2e181c6028c6713f13d8e8178b109d8b0194001835517e6203459d8dbd239a2cb2406c0651756000e032880d177a1f3c3f3800315462cac5728af714da2d0481d82d30a8642aa001c065101a2ef43e783490f1216543f3861306160ff47b18ad522422a4c5798a0b13962bac52e90fb15f2251c4a0894b000621d45e288f51d5e1c44738881d110e3b4c19c8ac11d8a14944fa86469ec701944068bbd0f9e0d243c485950fce184c769907d14ca296c5308a6f14d229642a18f62a0fb019408a880d177a1f9c3e786131da60d243c48595212e431c83e8a972216487c54f507da0fa448c5868b2720722b242928f10a0fb425c33c879d20f9415616985431a4a3dcc4a3905517a200c4468884f1316274c5098f1f1e2e19bc33887f483030e1c1698b111332277c89b8acd1a4a06044a3507d85a6150c85f913b20fa19b435a922ca18f2a941698f86a12f425c548507d962226644ef9137206e22c45e84f87965a3e1c83e5097870e2b7456c8ae715c2181c39287bd12a6300481ac79d212d20360328f21101923b61ea9074901b3414032880d16562b9457b854311da2ce481a8b41207642ae72a8ec8a06b1f3c6038eb58d6e293a406c1150cf223b43cc879d1d6902ce39283d50f7e254c4478c0112aa0e1c40685d90bae02ca817c5970a86173c3038f7321ca2f427c3c179162e2b9c8178a6f1676173c692894711a240b4665844301821a3438181ab239a3a962e28ea49d6b341475a903515353ad675a8f8715dd3ad675a899313b22b7489190c716193ad675a8ad915ce296c5708adf23d22f441c388051bb13ad62a1907d217e447c4a98c011d6a44c4855511f97a22d8453e507d962e41f459a866d1a0543be35b8a3e91db341408a86790f321e744768a9b1326276456e9123161a2bbc863ca65165a2a0430388b1182941462e28d5e91db34143cc88ed206b2a5c5499043154a2a743038e549f0f448453c8a5d15f247b48b748ed80ca1e641c9cdf302f1019608a806507262a8c5958abb11da1e645a09035241a34f44aa888120a22a241a18f870f1141466c38a4f207f170c5e3503596561cac5688f0f23c93e1e2df90349dbb170c3c3439380ca311403288ed0f3239bc76e8a9b15222a4c8218aa514e21e7454683cf153e1c943df895318023e7c48a8955121626ec4fd89731b1a2a742eb86e11bb23ad433686d307260b7416d88190fe621a43f881bd08f6309a76ec06511da1e647378f8715662aa45558a73157a3b742a182d916c2254c75a8f8a9f0f045403288ed0f3239bc3ce8c911c4a35fc8248ef720fe1c946ab4d7f9c4a3e1c85f8d3d1aae255436e90b905b230446bf4f8795162cd488282d9207d39be3f18e6e9e1f07a41ac8d4a925f0f241c088a5128e25542028f310f7e0aa436e892e9cdf170c63c48ed80ca23b4622c5c31a4d02ce6228d530fe620e443180b29c831a3c0e780a692cf259c5bf805292cf2dfc89348ed91da1e644b3806516ff170c31949a794d229bc4d38b7f14cd38965968b25164e42fc5bf4c9195ba2b9c5708adf23d22dfe3708d5692cf147c89748ed878e019241bd079151d1cae3f18f1480cb01945518b2b15ca2c5457b8abb0b2e150c3cc8b41207643147048c7d12aa2b444408c730afa11ec23e88370e562a2241bc065162a1e645958af716822b942cb8543218a31f47698ad08e5728ac4f389a105b23c3c5bf41818b2e23440c08e6f1b29019603280e78f323892032c9671cd21e64073872b15222a5c8858a93154a2a3c54f860700c91cae863879901ce1fbc609872b19ca23b2395c11512ce1e6486380e70fde304c7208e690f3a4142073c79912ce39a43ce80e7152e2a4c552860723ea2ebc8e140e7822a259c863879d0f3239a4648830b06861e2464c8f871316284c5758aaf162e2b14587854323ea11dc39590ef12aa355c88e82e118e61b9c37485d9228616043ff8611106e039a7c3c5cf1f0e2aac57c91ed22393e1e2a185cf1cd20e9c7b991f5227932667348ad915aa2aa45738abf07020f2430391f518fa45244a9877d128223bc447923918ce3a347b38f8699231e747348e4116e22bac53e854305b243ba5b8c5cf19322dc46048a79128e324444086f91b0e2dee6088a3e96e3))) (q (ReplayFast.packedGroup 6 0x254c7908444898b1e4c59544459c122aca21cc0310302186430b861b0c0622bc549904311ee3c845528a910f262a3413f89fb12e626ec5518983151e11dc2cc90711daa3c6c46d8c7305aa0b5c5e48955089a1f046dd83d310022d5446087f5098a111421c498385c6260c54f87250f7a25544278c451a09260e2df8a8d15460b8c3f187cd0dba1e345ae89471282213c5e28d0521a20d3437c91f8915f1e4c457497f99422bca3adc54310d622ac456895320e21d6a457c0310302186c30b86190c063c84169863507c222bc5058af91306272c5558af71a1e0f241bd85d70bb238244aa895310ea213c600888f0a8e15142ab8f6706d60be440a81b90ff122be2a182d305c642441c3886b109a22ac456894110e2254c83891bd21fe1b743ad87cd20b62cec55e86eb16463b4c7208a8a8f9b1f8c29d8c848eb72a9c7048ad287c30b4c5548a0712fe2b9c572837b1a1e0f2468d8e0909c6254c600888f0eb5060601883e10f26060227dca470d822b220c0c18115de2b74586859715361de430182e321d22cac27d85fb24563c446928d93128e2b244688c730ad2126c2be45fb8f9e32d227dcb2b21d22c342cb8a9b13261de45598cbd128e3c443e688d118e615f427d85fa830319b43c98a9d0f3222bc747860303022be45798af70e4a344c87d41818ef21e6445786651d1e0b8c0bc90af0ef6180c6c98e691baa39947c381811287250c5884e658ef22d047328b38830339a41718f870b9e40bc82a830b0e4a0602857c60315b22b9c57087250f7a254c60090ae9d1f0b8c74781789bab39a45909027238a0e1c6ea87ac9d1f1f941af8e8e915f19b44578a9d8f3a2a726c4c7932215250e69c8ac4915f1e64336877b0ef21e4c17188af0f3a250c5998759161d1dce5908b23204e1dca457ca9115522b5456c8ae702f20f246c98c7d157d1f363bc82e30b2e173c88c87cd1e22251c01488d118e622bc2be4d758eea2f4e6c4876e87c300c430183e113b22c3456e899315de2a6c2cb854305a61e645968e37109e21ac4788953128e2f4c863879321d2138459549a792a638221f0c0310c060b8c1f08d750f32269c57c8af30e4a1ef44a98c0123a61e4c57b49a79aea180c85b89a706c21e4c84bca9f152e165c8859096934f42dc3cc8d750c061e4c2a1910d134e2c447298b16a21b48344dc50b78f3235d43018a9115c22b6457387250f7a254c6008793215f2b941c390349aeb180c8578a9320862a4454b859720a2470c46d86131aea22aa857c2e320630d843f2879902f23a3e1638e010c62065485b49a78a8640f21f0c03107c244340188e8f134e180c171879902f2364c81890af158140c62a1905b2061364e2e280491c2a18c40c9818b1b25416e82d91149bef155c17a49238026005c00a8922934f180c1718aa915c237dc57383c9222a25544ad86b510162afc76989a69bef0f8457287c91c7237da747c03107c23a3c886c79315453a3e0188e8f07c2180c171879902f23244848cabb15ee45ac5a04e8f87c23a3a648c7d71a992dde2e28d1687c30f845bb8a9315221e948858a970b2e180c54f91531b7a0d8c8484b7787c21e9430182e30f321fbc756817919222ddc3c34c9195521e746484a2189de15021f0c7a505c60f843cc8a2122190f863ce83e09d5b1e948908af91a1e2aaa1f0c2d30f4a180c17183e1128646ec0bc83631d5a2ddc3c44ead8f4a0b8c756878887c3180c3e58d170f0a0cbc88f8b7721f6251c44088b306c60f825bbc59505a6150c81e8cf108ee2dda88fc7851c720d8c8f1403180062ca48648793000600c459e50fd8582079c50a40318f3a000c5718aa105a62bd42a1884f12aa21344a08b2913c6289c4ce8b310f322cfc1c387ab1f3a018c01886e90dce392a877c919108113f628384fd0ebd37e62e0853b1bf143963ce9058a19319b42a650c7818a17442b050b7834a109a729c7251ca542065898af50a8640f476048138e5e204a1b3c6e106cd40ce84090329a6b312c69a50b1803248c2807c357201d406e3a9901a89c338ec27050ab8f7242da017c039005d22be01d88ae927b0cc449e4c7d8b3631f2025c7b90095424e2da8f2c9e3711f478d507f8bba4322291c5970a4541e62a7907e9e130b4c7844ffd86823ff2838c5992285406e34b9206933f0d1480d4587842a267a269c36522b9130e28a8586830b134c261415b830a056a02dc27b00b540f616985cf176e349250ac35d14293cbe04d809d081936a6304819b0c8133de3038dba999f02b41294a31976e4462001c7930005269e4408d051552296c53b89a70d6a333c4088abf01c228c24d3caa914b633648ac451f8a3e41ca474d22f164521ce3bb8dff0a79045653f8a350d7e29d2001c003022a16a43cc8bff0f061e242c687e3065e0384439834306b21e7489790bf212636ac4aa88811cb2490c54286b7150121ce0018f2f000604542d4858d01c21e0c3f1878917fe1e643ce8d05065e0d8c8979083242e443c43986e1151a29544748a7090e742fc67b8dab134e355c4aa91f12171045608a887306aa0d7c3cc922b1b521e0c3f2921702f21fea6d4c11510e6000c3cc835f06aa16b441b4d618d722b4241bd22b02f220da67bcda914e641c467b8e5890e721cc1ad811490e7358481e88729ac3045443987810f963582439c8730005) (q (ReplayFast.packedGroup 6 0x39bc59d818306863fcc8e641839e1e44ba073c0e71566131458c80030c322cb43018d1b0dca0f82073c05d0f26000c3018e6f01ce43ac88a89531802060c86c8ab083070e043ce905c81cf000c30c88f880bb299407380030c3229bc52e8a650c06296c2a19197082625545298c7320e23b4c52c403180ba2b8c57a8b2916262d0c2a18799167e40ac0188665163e1e4c59e85cf046a3dcc46d869d0f7900c602e8799167e2bd45508b43006229ac0c1902b16261e4c571854316522cf420985cf150e0cf433b895319ee1532209c2d91c5d08d62e78bc9180235742b4418380ba2c4c0188aa116522bd45718ab90f3240ac0c184db1d81060e57a8ab920562b8c58984ff1d8102ce120823d052e086a02ec0310006180c059805d0ef21dec3c9818306aa08d45868add15de43a4595859717e62cb42098bc9180219f42b48d431ed22c62209c8db12a611b48718f910f8108d6059803100ba1e4c3368ec9006202cc0c18bf1087200c40598bab0307017453280e78cda060a02ec0030c0601745868add15de29942a1879316561e6459680e70c2619c491140e795362a0472390e280bb000c30180e706aa1e4c5d5805d1526425c548405d8f262fc45d580030c0608d421c8b1516822ce490687bd12aa31cc02e80e118161abc59086b71826104c527443980061e4c301843915f22bcc89087250f7a254c6008d331f0510e668580030c06150c3378439062639a44a1867186aa430450e4439862610e2337cd0b0f26000c3018b8111f21e748a09057240908d63c98bf11756000c11a8af715ca2c545a08b392196150c63e8ad11b263ad211acbf117561e4c11a8af915e6448453c91ab1d8a2bb211acbf100062eac30182351a16150c1898e6908723d8c3928d390f7a391c53a4439a0662cea11acb8111f247dc4d18a7f0a860b647168c1481cf0ff4001860314aa2974530903114d21e6453787250f7a25544a98959180223d43c98c7311a2296c4fc8a6c816702cc3c980e6816708d43368a9d046a00c4457879908721e4c00186650c061fbc05988f70eb6304c3378aaf157a40bc55d466f8fde19b443384d30ef61de42cb84db134228ac4f38b411512446c7328f1b12aa3f54197878a89b7165c338866f0cca1de41c085cf0f5a251c4a588d118e623d42b48c0d199641c47688ecb0c7e02ac26d800a915f199400186030f3227446cb84390f2602cc3ad88f7115e0d0c361907d074e086247bcead15ed22be332875b115e2abc6608aba915f19943ad866d0ef61de44578c1111ee2c5c53e8cf9148523de269859716e2268451589e716822a245278e091e360cd47ea8954915f1b7437c8b331a362cd23adcb2116462ac48a38b0a8873296c3c98438846b000c3018031046a2c3456e8aef15362acc53285430f3227445968d971c1225544a98c7308da038460591c7150108d60018031046a2954457834315262a4454b859720861e4c551910b0f3227445528d97181603843ad846c915f22bc54f8a930006180c6c48a971522165c1899152915f2a4c5488a9713f625cc00186030ea61e4c551910b0f322a944f08eb319ba2a6242dc7930fdd1f363c98b40888b2554639846c846b00c422282348ee71aec585475b91b619de5e48c01115633b45be44ff8b2e173c2a18c09128e252c4688c73109e23d4606856919963b4427f82e105be26ac3f88829018d111600187990f2627446cb86030872111460580e10cee2bdc58a8b41218a2e4402e46779816038436183431d5a150c6de8e690afe236c600918f0d621e243b9907d020a0adc10c44458c060c4c269844515ee2c545a08ad10a8631f2222cead0eb60b645398a8b229e343a21cca6f14c229b42e79236846b00c452d87990f2602ce001879d15ca02cc1a187891b7a3262059cae515522b9c3018e0912aa220453b835b1b0e28f46c98c990f1100c617180310c0606045718af5133a289c5948aa10a860b4c11a861b0c2e18647aa8b3f08721114332866d163e2cc47788b3d070e11f459b87250166014c3de8a87057611541a2895512a6082c070823910ea31cc600857f039e42d42ad82f888fb1fa415f86f90e761dba222c2d315ea2ca47638917128e1e4c30c8b3f0c36185c7aa85430c062cf42228e53166d11161c385431c6e236c8388acf05a621344388953121209fc4f18a27133a1fa415f853b1b6a1ddc38d873b0dba1f1459887b10da60f541ec85d70bb209241278819102a392c42d883508fa19dc35082f90442080221cc181006208d430c8aa115c62bd42a18b290c06432459f90f5157108d60c08b2921920604550908115c506060188181087208d454d866d153908d6790823487c31e7459242358f261dec30c86170c3618d430183e1046a264c50d83a9165a2acc595827f2212343c68d87c10bae17644a98c01111e3d9c8b9881910d2238211ac6030c6a18641f0866d046a3d943ce90c315e22b2c3e08baf20e108d630186190c2e186c2df8235088a014c6e0864f1da60d8c776444596823b4c4b342358b7e19b433282e30fc61e3422288af046a1b7437c8b331a362ad211ac5bf0fc61e3429d87cd0eee1a3c00a8271046a07b2457c32f0cca1dec5908ab1142e263c4978969110200bc730444592562c8c59a86f90f9910e601881810c32180c21c8add15de2a6c59685431c6e) (ReplayFast.packedGroup 6 0x3d96600888f23823d9269acc4b22f234d2864ca09142a071c10d4021902a1fcc3fc802101c618e2862c7f10ff21fcc41e8249070604a41b8492f802624ba809d013129d430e13682588a4f07a481243f79696083c61f83f70a4d3fce0788ff282ef00ec01b81771395008640e87f101c60082860cb37138b271452650b7802e3b427b1cb371ec62b3a857cacf08a22c7a5accad916b22c2a84bcabb14e60b646818aaaa1232a5c58a8a7d161e2abc58586e52009420652c86bb14c53ad675a8a8e9f5b120c7d6489792f2079c03646098c12225a1bec37d16d141c601b8d44a0c71084213839f043e09ec0b183bea0b7173c88c4f839f062a5a723cacd093a391a086c425021a108282ac2710ee110c62dd8430a09f1c543865033869601245c84e07809225ba489d06114d522fe1ae8e06885f244c5c34185885e22fc0c244df89be136431f50319666199c590502f890a11026bcca6714d237645364415882a106c6bc4ffd99ae22aa7f9c341064d3ce62db8f389fab0b0c0f282409f27270408d4f659eca29b2158c2b117313e46161824104f21dc27c3c357074d09ce2118273084d09f62898d6b0d1a13fc27442318582107c118827c9f0729f46c28aae9ed3435c54b4f65954641dc55d4d47834a351a7b1c6bb163d3cce5988b1f0dca2cf2792cf33149d3c4621f86a49de31f2c3c2451f8722147a0a2c3910a060b4419881448367335c3f94161836605840b285709287286c50289429ddb16f463a4edf8d722a3a3c3c5bd0f0d3b7618b887d1fed3b5635c83a89da3124c6764ec9971a3a240f6806b08d53b16107834d143236ba760ca8f153e3ad635d8a989d5b1c7c5788e7f15953a3e5478a9f0d8228da73dc6dd0d1a415a732caf12262184a729d1ad036538a624686a48daf220436b4cef99620052631cc6319dd346668c87bc932b38a44ca4e4795e641242be4e4185360a5c353429f853a0a7c3534e3b8a2a14643524d139a262b82690c4911a410bae481868905d6213a71bcacd0e3e2b2a717cedb164538b635187709c5338a457243c180d20f02714cb150b2e2bda712caaf14fa27245304df79ee21efa0c1ca6f166a2c8c3338182956729cc544914f15653756676808317061a9a36fc71f0dbe199c6e8c6d122f61efa6d4cad515b22aa46408a76932b40ec58a8af715762a244ca857c9b2712247d744c9891a13226b3cb0f15e22ccc8988d669b1301046bfc0430d513576159893c92d729a44b58a3281cf039c52d4d398d521a94151874e9a271c7c56f4d0b9cf62c5a63bc60718ed33f61a68dae98ef31dc8d84cf995b62bb459190291e2533b63548a050d49144e28985110d4933ae35385170d5133761b18a0899830e7c21140038062017430a87a10005329e3f18edc99431f0440287aa9933383489f83cf22ad321635f8a4e83030074744405d80621e840c0805c85730ae48cf4c798fce301a274ca810d1a13a40364c59a34229e261cc175080d2a0634882790d1920de86d8a808a3f0b4419888f880631e644fc8031106e3f443d0851e906f27e461c8df30f422eac41b4c39806227e476f84fa8a3f33f41aa835f0a3d2dae4cb89dd143e2daa609c98f13ae285c5b54c0d89ea1c5a5e6c043007e164a5d1c21b047d24ee07a834f12763a025c8c2bd148f082c11f49f9806231bc01887a10006180c5238793248a413c83981791c5227e451b8a711ee22782523c031248a3b4c01889c10b62291a5bec7770eda0a6c1644b7b8dca299a5b8c0fd0b8d2bbe3d687ab22621b948134ac985a20e441e783311dfa300461688ab1bee1eb2559ca89197a294a2a0c4bb097213ac2a04a9d862e39648834a6596162c4435d8ac4943b28745d14a479ffa03d41a790b1209528760418c0a9437017c16649f982f22a3227dd06309f62c9a4e8c7ef0f0526ae1e18062934729fc4c9ca8513071aec53a46d786621b5a4b4c645187236ea4b3c43b1d11250e14d823e9277020c194492f807e010419440318f4200c247cc1450f5923de86a8b810b2e2c645938b2b22461bac6658c471a8520c64188b2a915f173c30387c116de332a418ceb516711fee468884f0abe0b7416d8f248eb71f2c67246d585ba1fe234ecb2324522cea338c7ef19c919be9138b108c330fd407b8c0a8c27150c6754605819a03ac05f454d8e0e316227fc06900ce1c5a26dc06703d625e20e1c6050c12208440088c1030a1b5436881c31061135e30385cf0b2e150c65e89471282252c4688c73178a23d478b8ed108da31fc6d48e3b1a8913161c8868f0d1a110c0e78569179a029a21cc2d1079e0cc465343e195163b4c569418395ce2c5c77b8b4115162dd42e782d119fd039e56a8ad915522b9453b8ae71902201465e405d9e42017454d8a5501ce060c54f835b074e1fea0c1c0e707c2135a073ca9b153237441f0921c80bb000c30c805d01ce1e4c0c18ab3165639bc3ce8e24830731140c18e6f0006186433687790f3a2ad46bf8b328307060c00186031cde44544aa895318e6300421c83431fe624ec262907115562bdc57983811bb23e0a262cacd15a22a9c1c08dd90f3a2b2a21cce6f0006180c0c1911512aa220421c84c515562bdc53c8d1b1b0e1b745bd44c58f3a150c88a89531802104c5398a8921723cc221ccae5207e3e4a1f0c7e30b7e31e20c1c0030c32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43c060815b045e02f41ae8dc7081e320c02482b701661714208841b17c208dc151912682b702f41ae8dc70612105c50a410f816616bc2dd85c10b8a165405e835d0092056c23884af021e0adc5a282c703ba31343e98d7b046d077657a8ae3167a2c4c81585cf0c25043e059815b095617141ae8049019a043c0f28b470656077417f80430902005c20c822f0576086a195c5c5228628520adcf870166105408780cd081e0cac0ad80930b82171405e835d0092450c11f8237142a071c62682ff021a1fac66d4415881e0cac0ad80930166171405e835d00920adc6e39143046e2f842088302881f02f41ae80d70356371a195c35d074e02f4024835d034a046c04780b30b8a450c50a823705fe0aee1f68d46846f0d74864415b816617141ae804902b6033400982b719060aec11f8a05168a14dc3b884f3096d079605e804906ba046c15d900d05fe28520adc04906ba08dc05985c5017a04345a281e91b6e285422a90a7081e0caa086c35d00923f54036835d00920b1c29b8a09096e116402040b3817a0d7402481211926209c45f80cd034a18b420a8237083a02cc08680b3082a02f445f81a519d904364b784b90a8213ac7ea806c816702f445f804906ba04840668c93104e036c086862d082a069411b841d0086121421f863102b6005c22a82bb08e20664060896f016608fc6db851b03ca0bfc0418a05053a01b41bb84ef0a6e1b6c5a28d6d17e6386c4bf8b81106e43542a188f70b2e39944b490f7154918c65fb8c3712dd10762c8848322a9105631680bd18be10544138049091212ec2958a46882b024c05e88bf034a0d74024863118aa370420a841d1f9a2e8a318c0bd00920d7409080cd227a0d7402482c70a6208fc50a84bb038e1204020462d8092385405e88bf034a01241ae8121019a324c31682372306012405e88bf034a324c318423783ba08dc00a46318b1e18b631687990c610436024835d017a048406680eb16ca0ebc45f81a5144a120400b82bb021a28241508974821b02f4024835d024203340758b65117e06942408017057612140868083123a33745a2410d817a22fc024835d024203340758b65034a120400b82bb090a0ebc08687db1e0a01241ae80bd024203340758b65117e0694240801705762852512c04906ba02f409080cd104e03ac5b28a25148f01b4514c1e505822852512c4590971209e1ae80d7092f06ac6f743fb8202451c2b041018a862ba2075c1dd075e409205ec0eb017a0d740248101012203cc07881a51b6e2f3c1fd801d14510fee08080bd06ba06946f7804901d603c4059819105fe209c6db8bc71689040607580bd06ba01240808ea5056e2f1c1fd85c7090e120489d801901da086c20cd143047d0fee05e8ea501d60d7402482bb142a08fc0ee820b092e03bc24185891799040607580bd06ba012406d80cd01ae040420c80b907f612e424084830b8e03fc15d8a46883300740ee907d18f6005489d848714490fee05c8459043e01b4160901c81d702f41ae8049190e03ac2e384891d4a12ec066850f187e30ec07f40eb86ba012469d80bd01d606440d280891bde121406b84bb097213ac10f91cb00d902f61ae8049083234ec05e80911c22454c10f40bd80920d7420c8c8722a2041408485af0b7617042e285c7091202f410f8cb707f60c2265bc21f190e171c24490a5196e03fc00d8c8f08de10a425b85310fd502f620c8049017a0eea643c20d190d454e075901501113846082841906ba012469d8109061240342e380eb0322022420f848507f708bc35443bb891214ac25b40bd820a1064852915106ba012469d81090b7617042e2845909e613c401f912301da02f4647830307760e748a9823f041a0fec21387eb1fd638428a9c2bb160a171c71d85c8a14b42942328b46a2a317148a4c79916091066024835d020a0adc2e2841916890ade15b8db6883304241ae8049058e282450a81c7203a087c0ee81e9020a17148a4803f08b22d140248537083212da8a4c1e9020a17141ae804901da2d1429b841903ba07a425b84f3168a0b1c3b8823f0546086a8a3cc8d160d450e1638b44a03b403411f841f0646086a806c093011e0aec11f8083083d3a961ae80491bde12ec25c81ab09d6320e10f900d00d910661ae8049083203bc243848301e600fc64185c688330d740248419047e28540e38497171603b410585c7090244ea24bc21b0126023c24b4419858e450c20c841d203a3a945a2514399ca0b1c89ecf87168944ee01f80ff03ba081c11e51279bae2d1224bc497003603fa891c0eb034a371a80ac48520292d9e6d7820f1431054e057815316cd3f1606e835b0b7a3f14092429ba24a1a34049829b22461db2892c68d1bfe1ddc891c4b11d09447e569911b8d822942751c7a11611362e7518d8a900b27844029118a22b000c54a4e7587220acc73a84049edf0e441e78cbd04ca3dbc4a6510d8f322a52884c88104c93c265508f0914d543fe1a883a6a1f73bdc3048af8a1eb16ec7ba50eb95ce480459150e9a15e2b8a782c1e916893ae60f5868e82e305c478246ed8dda3ae2871c97b0629436e3338bb6a1b306948df40a5814a251a3d7cae5152229dc5708a3d07022f5c4b087ae863b07cc18e509795522abc55a8a8d1562199c84b4dfb95c237ec56d50d7915a1602868c7090ee1) (ReplayFast.packedGroup 6 0x2eac0f88ea30c3107c65d581391cde010477887890b2a26d40fb85790d2e1d6c4a38941129623446398bc511ea39c45e88c3d21e60a4c1e1810d1b52302c6d781f0821b212c32085791e2615a46658177093a053408683cf13e91d6e5d581391cde010477887890b2a26d4669831303ee1d6c6b28eab08e220448dc909b1a1e2aa47898451141a236a408c57915322a3c548904308a231c46ca475b808204e466987a90c0b1e843cf847e83ef2abc58b8d0f03ee2a5a217cfc70b8d089e1098a190649041678885131b9101061138343136a089c1a18cd31de239bc09c8bab1d8a451c3d0834318b610bc08283291816010410a818f07f110be1898c5b0b620d0c18282b712c9010662d85b122420c4c8a387a10b2a0d0c2e583291816085410983c31b2e0fe44b285c90c0a03043ce84bf008210fc352871b085e2c545728b41215a11648958c3c885f44c4813842f2381089e408924510220d646698bc70eb639bc09c8bab0b7a451c3d0910b11ee24445a090ad132a40ec2388226922320445e385bd027239bc813835919a6451c3d0910b11ee0b645d589110cd21e7489890db23812446408875b06b2334c5e385bd1cde451c3d08bab0272173c5738da912a6300491e48f7a29e2a2245bcbdd0f7d20464088c7483cb2bc437281e4906f41b44c280890f4241a2408c5bd1021209e00e843b1a6d204673781150f321e3c8a347eb8f322bea3b4c79d15dd089e75590310825045663781150f42089a3b2ca510626327a113c139062610720fbc7a115f504567378139175607dc189811483ef134c11381010f2607dc334caeb0a862b620fbd0ad208631642fc877d03ee2aa456a8da915b60e0419a854b0c0e25544a9895b1a36343c6c58881111e202c37286f30baa07d45cd836c83ef42b482185f90efa150c2a385cf1416272c55591bb223a343c19a89470c1618344408e30822b39bc09c8bab06b6334c08a8b1716822b9c2e78618822b18c473484d3022a274c5098aaf14862b1453e8b1515b22c2c5ac8a9707020cd416c81f7112222944aa836b06da101c8558c23051a05c20fbca7d152e0b6455783351426274c4c588d1110231cc42785631f0607d472c8f3f0cd202ac0fb87f901ca208208ac4d30c0e30f44aa895318e630042be84711d5604548e0903108262a8a318ce6915ee2bb48788ad5158240248dd462d8c0e30f45d78f128c3343ac55e8aa5205a311c60445f99dee1e64080456b8e361042269cef509a6434a277ce0d1511133e5ba8b4088ff2bf458386e51601116656884511641107657e8e9b1481068e29c8b7c827304e41ad907c827304e400d841d06863b1422c86a50d4e276c247843b091a08544e0868d216e068c38a4459880204e43b08458883b04e420e848f0272107421d847e883b1a9420e8d3688ff10043f1813900362eac5a3868d0e2a1d8406b86a7042e023c07f847e8203040456b413982721002261ce41194511fe1ad83131ca63e4a09ccd8908fe04e40968604827311fc04780910f961f5c6378d891e1e136c38a806d0d1a119427384931d561aa410b861902721e8a23fcc6f1e1e136c5d584b108fe1c54036868d08ca419c6cd84b781260b22258c6a50e7e33b223fcd8918de0d6c06880690f961f5c78784db17561e2418183a502be3edc18984930986024c28985c905921e8c37c8d9a863710444aa888106363a5488344598d1a1d0439f8c1109b610ec22e845f002e1aa44e0806d042e0d0c0d1c0f10346035c08d413981ee04e460580bf20a60344278806c883b33943b08c10882b0b4420a4419957a29bc5458fa3168110561bd8ecd102110466d590d30f7d103e3df83bb955a0f3c53d43afa1ba01b2195cb3f11a22b9c24c90eb075e0eec1958b17193e294420792451ded103e2af85cf19222d02195c32b0777126482f43af8932417c573859d162e0cae24c8ca711d10bfe0018b08857707ac03642b7803a09b60e38fca84633a8c552421b872224420f8c1050d860c844b241e594f22a4c8028aaa83bb38bc873415b895611ac249856b0b3d043e28984ce821b200445b85431d9615f46a2800708fd03ae61f8b4b07da2e0a05ec04906ba321c05982c717b2285402f81a5017a019c13c826d04ee079c118842923a206442dd811b01be3ea407586a3095e3e42075c4b70eca1a9205ec04901660b1c1ae8bd9142a082405e81a500da07c407591fb090a117425b810d21b210a40c88167023504363b4868c81d70d740659122817b01a4035853703e2119438a8e2d096d02ce1ae8049017a103c0758c871a7628a403680b3058e2f6450a810f00be069408d80cd021a12148fd410f8a6e0eec39f84f30ee102ce075804906ba321c0ad80cd2246021c02480eb081e28a4036835d190e056c066912300260eec22180b30b82171408785bb0b5e1d1c811415b81d60d740248d3b01661714496840f145201b4024901501d5043e2078a2900da03ac1ae80491a7602cc0ad81dd043603345b2848508b212da075c10f02b6103c05985c503ca0b04036821b019a03ac5b28459168e2d1210dc35d191d0796087815b016617147828a1483bb0ebc2e084b1095e2ed41818441019a2d920adc3af081e02cc2dd85c106ba0b1c3c9870b234e2e5427685f8821f0d7408780c100920adc05985c508320d7408780c10606)) (q (ReplayFast.packedGroup 6 0x2c44587836716c133f62df8632937340c45728aa3137229b2679cac115da1aec5794ce793460b647604ce5946e1b045474cdd8d7a2bf266dc6c11585335635b8a4099a72b0c651c6c1148124f659d8b4115a62c8c2ce8be884430f3c15983330722328c110893c996f0b4419b8f6e99470b441e78fd2993f0d846364c9191463b9a647d08114d1321e35a8ac29907000c56b4c7b95762aa482d8aae98e317bc1d847d78fae1e0c3c287950f261e3c2e1835b192205e454a4c5f8122023c3a84c378d662bfa5adcb0b187a2bb205fc0bf01110fc61f8842481ef1ac4561403f81ee00fa3e3c3d520dd0a6e892829b0d1d1d2e2d6848b16b614642c745918b5a2fb424587ef0f8e1644079874a984b06c43f4842898331e6452042cb94921b94522426b88c21a4a076c41f0596019c13583770f422e2c42b80ed02810b2e16583248fc30afc80c47b78fc21eda60bca5d14be181c3cc8a6e888b111466a4beb86b207a4608824104ea2faa5fbc0d718492fae0f48c1897c700746734bd988be01b23dac1e918221c3c3da917485370a6c3eec2710591189606b862486231f741888b7d0f6e14e41db462586820c0a068c0d1011112a625490208c47188c3124bd39d1238e44968ec9091a419a5e7c2bb060118963128012979b0d2c5b3486ba1ae21aa5e0cfc116812ed61a58ffa92c32584206473b8b723dd20c0cceb0d523f2c83381808e73007400c91fb0d1d062639c873b0025061e0c4818706592ebe16c89ad1c2d2eae0ca801287f3024404983f8974f0f0c67e4ba38d762bf2069c0d3011125c65968abd151629446c38aa492870d0c4b8808f0322086436147498f3a133436d42cd859a023c4a142a7a2b62cf212ac013042209543a482a69737084470586a6972b123c5c1c58b0c3a163e2c789850b152dd67d28fde96cb18842c68a47830e196a516c68f0d1a07ac234806c92ff25fc2c54a299c7633b250ed17d16751d1e3a386a494370f9c009474f8d4e33ac3a749898e3e2cda1d7c2c70471022e7f68fe481130224045408d86a2383c10f83ae81170234045801292671cdc03586fb0ee213943cf86db115322a428249318e821cfc009492f9e3e45c45aa492b95f21e64574492391a62c0a47dc7991605234e7c78afc91970d0474040ef98ba162c2c680ef01e633bc7fc489f8e36438a421cbe31cb1085e0e38216801b356c80584f1001920de0248d5101ea33cc0c58a2c905730fc488820f16962e0c0c883288f7703cc5d345c7806e00e446989b685271ef414987c08a830d7460b44df86b6307a1d4caad1086290204bc6bb1585017e1a1830280871ba41cb87aa807b1b9c3d4403389be157a00fcbe102f1005e4fa8640802b0b1c6da40139eaa171c0198e73143a00540098017106e007c021803d1ebe24b41d4403d806639cc47d8837002e0054009803d06b2286a019cf7f125623ec04b85411056005c00a8013119600f444f80330b8e24bc3ec893100be248c5f58b5901820d8c2e1812080bf3dfc4958541105624bc3ec893111f6025c00a8013002e20dc00f85c700be3d7c159833712660f3c7b887bb0f7d24ce499832d0f760f0c49cc7bf1cce3d62497c5411e3a20aa1d4c6b70751248e1a6892e91f723ec2a08bfd105523ee00b8015002636242a0882b0b6a291a2a0c013002a005c47d89231b1218d441b8015002e004c021803d0a8216e452348fb802a004c00b8837003e28a435a83a891d7180c4ea4837802a005c0098043007a23ec491898916ea2d942dc826f097223ac0b089390f3a20da49cc017002a004c01e85c70ada24e247dc017002a004c5b288fb0026005400b804309623b525c0c5b91abd2dd63f28e3f16c92dc63f18bc096cb291c00a80170026010c25849898b7e2622497c017002a24ba5acc3cf06620b4410d4aef879e0e446ae4aeb8aba0bda523c0031aed23ee5d288fa9453004c02f8015002e35fa512c35903e113ae27584f10cbd286657385cf168118166ba86051fd1283607980ef19de00fa4edc4c31c821d045e949858b12064c676497f9c7633b40c9858e92eb07c41a1811492d30d6c6838e810312394a4b2cfb51c2524b63528fab0d5124767778c3b01e63faa488cb4b091e083c6758c3f1eba36246d38f5116e120463f28e3e8eb7283c3cc8a2e8c63181c545879914f518662da8f2a8c0b14f403582c8899f2af43cc8aac893b133c3cc847e88b30d6c0f8437f86f234620f8cc6f03e10df61bf837c83e32eac09c8e6f00821e247788cd3136a07c422c849d0c0a457c57346059de211646698e6f03e240ec5d5813900821e244da849d0b2a0b8c18986192052183430586072336282c4e58aab23762a4c3188451128e25041e483810efa151c4688bc5111a34f41b6836b0ace051c1468e1c893b165458a8ad9236a251c4688c6f15d624141898b5888b307c47788e6f0f4231bc70d41f1936a07c422c8c6f15a9116677881f108b231bc57c4459975639bc0208cd3136a07c422c849d11a2251c3d4860518de46ea302c13919a6181224ecbab027201043c48cd303e211642ca8c6f15da12743d0901708a20c4c560449d9556343c549445998de2bda0f8c13919a626d477880411cde2eac18981f1162a2aec5728b4108b236544668bc51c1207de55187a1160d07c61898579027226d477880411cde) (q (ReplayFast.packedGroup 6 0x440c3528d391452143c5664bdfa10e331a5c3c59314522f7c58249e983662b8c5c38f4d166e2ca43928cc713d20e9c60883510dba2ae46ab8f6a93d32ca4598866d166e1c946638365133a278c5138a6b05a6325c59e90590dc20e1c4a38949128234b44278919178a093c77f89e9228245b42808f1e98972f3454341b3966e06cc5678f630d6a1b045948a4d170f2f346638365166e2a1c1ea8f4d16621c7c3df895318022c143c98f8720b106ce0d98f56896700fc096c12d017d06ce3dc8cc706ca2cdc363871f170e2bd40d98603205616cc5828f750f26458c2ee8b45138a2cf482b846308b6355c0878ab920fe41a4259910319252e1e59b85a11eea2d146568d551c7634e20d9cb371006254c60081b3150e43d43638cc706ca2cdc5a289c516ce0cfc64b905883672cdc4018953122a30044aa871f198e26744f18a2705b22c143c98b3d0dc243d458f8d1518961eac3338ee3170e0e2c427824f09aa06ca663caa10f422c12250c5b70ae23cdc067449b893612842af4cb5962a149459c4969927625a23c6c3310f1926563dc899487f7153c1fd431b86160c6a62cc2d11db927e63578eb28c5b165c3164153804a054a4bac607198d105619b8e7482830cc420a4115944a045209eca2512e903563cc89f881130354044413182620222096c12d011104de09b808881f703ec04440cb81960222067c0cf01110336066808881bf04f404440bb81760222054c0a90111006e00d80de81ff006c0a04019803203fa621c1990cb52d4606c85ed1885140e0248b50814b073c52f8b0714f62ab40528502839b078c0e647818cb61e0432f4c4f99a62c0a5e9c79d0df22c0c66a8afe96df286458b4b2f82f229c2318c7890c621e0a58ecc3f041e0124166cceb059904ce099808895e741f40688302959b06c42e0865a956713d4211842102ca09d40364a4b8c6a26e647d9036934709a4715417f82fe26e44d1496981ea0d3c4e090b112d2412a4f0c0d90bd215c24e4c0db2141266619a8b2e8f1b44244e4478b91f62cea0bfc9e115e61e2c0bf878d16721f64588859b0b2e2b344cc8ab290b703642bb478d8f1a216c4f08af302fe2b842cc8acd14962ace1898a688f1b1e2c47d87a510b61fbc3c6920314d1216e0bf878b13c22bcc1b087e71622166c2cb8acd183e2b820bfc78b11f6216c0bf8b1d14f335c43f7417f93c223ec42d9037162229e45e488f1119a2f14468878b16762bcc4ef8ae120922dbc534817f15662ce20bfc8d908da251c5e28da30b9e30f41498c1d197a05fa5b7c85b162223ec59d89e115e629e446688d915c211b48249037179223c45e288d10f16277c1898acd1e7e2c7459c87ef226e368c61e829307fa05fe320817f13e92c764f088fb10b640dc53c88cd178a1e2c59d8ab38fb61e5455b8e09153d216e3c587e72406216a4dcceed137129e65598a6924062acc3c588fb13c22bcc5888b6f15c22f4c58e8e9316721fbc53c856897a727845598b6f15c229a41898acd15e611444828b030f2644da5b7ceed14d12ace5258361136a1e2c52587db167227843f38b1115e62b842b48a79163a11447948acc94f31e2c3ed87e7226e2b844f088fb206e2c4459c8af31e5208d446d88f11c8d292e171885b96061e2c47d8b3b0f4244441b187890b86216a4dccba5156623ec90b499995c21e365d288fb16760b8c4dc43df8b32181c2e78569119a2f244688bc511e2251c3e082931d1a1eb442583de8f1722cc47d89e1196a2d6c58e878b065e0d8c1ad899913be288c59d8a851f762adc53482d11496075c5188a7916711e2e74b89e1150a32d45ad8b1d1e8a2b843c58acd08a22adc47d8b3b15e61e342e18b1119022dbc2b440178c0e23345e488d1178a30744788da31b420a4c00b4bbb91662d6e3c18d4d1c7216f42008bd31cd60602597c39105a234424f0c8fb18de278258dcc4f05e52ace3d08b0293c331b41b189e094f31e548884a3184ca0e446f549e1967626e658187a1222126c600e848f125916465f68c3b17ca1f242c8493b869e16c46a88b4f127626c44dc493b8b622d3c2488d51032a24ea4dccff90b12369a4d1c0031605226606d886e8cd316f477c463186be1fba209cba501cd079649886aa830729f43188a7881cf0d8c6de80031372226461f84130006004c71d800306c62c6c3cc87a10826004c5bf89a3144a1e4c26989b918ba33ac35285131cd2060c0f281f308e2039a0f2c18309a642447b2895303ca2d6a209c36317761e6400185fd13722c6c1b187a10f26268c51281830cd2180c4f08953180247045599031154642b4209466981221e640c18e6909a61a9c35281f308e2124c21f8b2f01cf049c2e485cb01ce19a44aa895311023004712862d237519a60c18d0509a643345ad89e10cce40ec8e08a310dca251c62c8669212e22044e48c16965f060c26990911eca236c4a98cf903cb278461e81e5207526e658d80030f321e843c9871b165e329c51289311d8a26e42fec5b101e617f24dcc1830822254c60091c113712cbe58d83630f261e645978785188a1fba597cb1b06c62eec4d1c7990f421e4c3f78dd313452c6e9228b1a8e971d2c61d4b1b9e5237cc79080030f321e4c3d08ec51347417c8a68b1b20ae268c3338b2f22622b7c7568d669347339c4d18dfb19e6340c2a18d0b152e) (ReplayFast.packedGroup 6 0x295629d87768dcb0ccc37247458e8a1dba3a1c5330e8526f63d0802a86671e947998a99137a1e947998333078e2952199c7a5137a3ccc563845906651eee3dd89308c3b18743108012964b1f8c7214a99953200aa3a1c7d30e852c66315862700252b2e3b78dff0ea12b1e3d2847f158e0b8c31a879902f11b9658c86e516492b1e3d28aa5882611fa277c34d136912761a181f087e31e94277849d06c60fc2277c7a5069e0fc224ec2cb0f4a3ccc58c84ef154a07e41b0835b0666127455887a509de285c4c789d719321e32552c7a51e660fc64da83f0953f05e40154a93858a3e92016c7e9126200b45494a998f4211fa54bc7e90c3a1884549c93100260afc3b74a8f86962a3a506c48f09222832548c9310ee12a3e07a8bf494ab29545854a8d8dd21b946094a71842638a48bb4a558dca2c3a51bc5c1171d26663088f9892e72b2c3728ac6926f0fac1f6801290df3fb4465442b81b616f47228fc50fc621ba1f8c00308fd0cce5bd8a6285d71fa410f8423084206bc162806c859b14c43b6426f83520fc20a2c2c71a921dc43f48508821b06c43f48540805704340158ed314e10436137802b14e23b140a24041841e0b3461f402b821a2a7c020802b14aa31bc200835b06262a4c3c48a8f0b2a170c54b852505d62a3419987c9154a1ecc49b88ee8667043488687ee85d7043454f85250f1216541998a9100822f6c3e78aa3154a39fc3d98a99036f08d44784145821a3a3a015c42b05a20b8c0868a9f06662a4402089fb137606dc54c8ccd12e62a3487c833116be051458d894700562664821867b05d526660868a9f04de1d2c75a4973836e2a640868a9f06c20ccc54880411e5231b45478e7f152506de0868a9f06662a4402081b71e423ca41b08a97151e2fcc636859d0a4a2a945498591846a23c43d941b785a20b8c1998a9100822a3487c83310f5a2c6c4a381cf11a21a4422181b70b2a16c44828a92836f0ccc020810d05c643e43d6894711a22a44546826f153e25cc4fd89bb0c6628dc65b81b7154a2a5c6ca8a930d821644547410d808209bc4b989fb13761f5c551810d17ce2a344cc813914aa345c5528c930c6632dc51b499984de266422c8a5493332f9c6498a99151a04343eb8aa3008226643198a36992704346938a7097cf357c086c5c50b2a1f5c551826f06662a44020869713f62a3c2e185b1152e2a4c8218c931532491c5468bbb17ce1f2c4a3894112963dcc55288d118e623d461e8c1d0c0e0f440864c93952e1f5c5518333152211442b488d1128e491c5f3c7d715460104137845922311b5e233857b15023e92199c80f174a28dc7768a55008229c468283330dae3ca45468c971546266487c8a99152b2c6c0e78dca8daf2e9436b8e3f0fca3a3a36bcba5146e3bb452a8a710b7a01044b989fb13762a3436b8aa3196e2a9468b8e8e8daf1f5c36b41b7808225cc4fd89bb196e2f945524041836e2a442de8c9314e22f9c54f87d715462a543cc8aa5036e2a44137804114aa172c4b989fb13761e0c2b887e501822d645464c93836e203c5484be797ce324c51b81b71522172c2bd86bd1531324e6728be7836e2e9454846d7974a3a3a0dbc54f036e18d464b910a836f06dc1898a97036e40fc36b4a9b8f3a104a36bca97036e39bc74741b794aa2a5c137897313f626ec54d81b7152616a45f38521172a2a945518a950c2a30ac69080e117fe2a346498a7109a60cc436b8264992709bc07d80fd19de3b1474741b78b8606da215cc97154506de54d8a8f0b32150c2bc8a5504de25cc4fd89bb1e5a2a8c2ec85d7152a1e645528bfd151a311453884d31a0a32b41988265146207cc0db8875110231cc3538fcb1e861c6c21580210f7e399c1314a9b95363c645464a9b8b7e3cb45518c451535306e3078c1a9693122c30a858a95372a543cc8aa507fa2954137897313f626ec53884d31a0a0cc43c68a3103e6073c353871b0f7e3dc451b8363169109be137911492d316c44b4426f992628dc54d8edf1da609ba663ca210e1909be54d8c93146e423c6498a371536331c1378ede998f331c52a84df192641ea663c7d715462a6c6498a3714e207e465687e50d722ec45474cad954a29c44b989fb13762a34269878c992f1e4c54a4c93952a312e1b189b500052f7e7768002973b06c41a38426970f2f146d04acd8a0e0a1c40e49e9842600fa0cfc3d31b3d05d60ba819e906f0d2c2d78836938b0b5c06182f69353354c7b69172827f04fc8a48b3e83671174817413f998e2cdc0d98ae3027e2c7c7b18b45138a26a457a8c4b0a860f54582879d0f262cc459e871f0cce0d9c3df49a9891630ec5a68b9d0e362a1c0f98b6112aa220474a80e1170d04fe64b813e8a1f122c2d38b82827f3d3409f421583d611948b2413f967a1ee44f48b37149a1adc59486c1159e06cc5ef8ae3198e0d944ce89e3144e2cc43d1827d0e3e1b8409f8a8705b20f545b0887912aa254c2e588811d9e30046ec8d3506f2085469c848b15ea150c1b386750fe2038c74a82251cb1085604880931b4a38ec10b90cf0b9104fe6638b3716621c7c3708d5715720d9419e850f06522f8410a83c31fda0fb404387bf10f214644a985cb0b92300409f89a91bb1143e19e8d4b03d62cc43dc8b3701c203d457a8445162642cc881850f0912004c7f68fce8a1f)))) (q (q (ReplayFast.packedGroup 6 0x2af41c885f114a20acc19b83e11da6103420c82d11e8605343c591d88be333f40e14285838613145378b41166a2cec37085b5050a2b4c5fe8abd072217c462a8a8b05a20cc477980c10f4517c636b869c850b070c2da8d9d0c662942140c1c304aa2cec377874b2129070e59a8b3b16821b842628a6f0462252c47a8949123224a44a388d1014a2c5c2f88ad30a4a1b043af8a510c6216542fb8ae716de3c5c67d85b1162e28bc4d289eb15f240b470d87a1038600ac1408285135117de2f88b3b15a61b045d28a508be33ca438e44c5898a29441898d9d15a513167878780846308c457384c5212608c457384c50b6a2cd459d8b410be229bc89a8bfd157917c659d823115ce13142da84df15a62f1c88d458ba2362cea262cb3b098a294471a82311a522b9c53c8bb0898b08c45d28ae68223119c5fd8111119108c65848231162e2cd459d8e7d0bf508c65e087a516121e84882880d2119029611080a517ca17c43d2858b0e3e02945f282210bee040c59a87230e4217c4262858b157a1ebc5378231207e2942118c94d101602945f282210bee17c4262858b157a2f5c11847af97ca2be43708a2f13d644d41c882d10662251c779888101823d0c5aa878b0f471864584478b934a27ac2fc8ae711ba213a2c5c103044202945f284c50616162c38d88b50fce203478a905f0d4a301c3538e8712e6024c83344c5814a08842c585f70e36131238fcea3220913165f28a8b098a12641f044c597ca2b4c61f911a814b040c110892b014a1bbc262470f86923ebc6c98485126e3f3c192832713d2004a262c0a5044213143cc87a1062641ca262c4c5014a08845848aad0f9e38e2262c2210e3e17c42fb80a505661c3c3c58313098a29845878a7d19b21b844b2879b0055131605283130e1e1e2c3cc85f10f4a17dc3d187af0dba1b8482b90b91e4e131456f47af8e1e1e2c3cc87a3014a0c4c2fb86bd0be21e2c3cc89fd128e234464687a50b161c6c57e86a71d0e110c6ca879b0f5d1e8e2fb80a50e7633723c5c5f107fa1e94052871d8fde38e2387ced3014917c611085f10bf71e643e645f18be22c1a052c1030e1e1e64574870f0f1e1e64583871d0e1e1e6456185f70bf61c3c3cc878b0f1e1fac2cd8b010f461b848a38cd315ae253c5f4844315fa1a445a380a48fd717dc081870f0f3208842fc87a395862e94651478b8e1e1e64561870f0e36162c61f879914821b042fb470f844234a42fd81030b16088482f87ef177517ee2fb82210e1e17ec88f470f84420d7c387878b0b160d7c5ed81031ae239a411085f907fa17dc38d8c3f17e62a2c59a89eb15a6342c5b78ae715f22d0478687230e4214946998235128e236c47888d121f6191c86389f48f170d7c5ed81031ae239a411085f90bee2fc459a905f16de2b9c8098b408f03104c584471f9832294238ec7eb1a151c3e5f9905e8207327c0818c6c8be31e3c1108d288207162c38d85f7044230ec1b185b1020632fc88f41038b620d6c1b1871b0b1630ec11085f10d3a040c4e8469395a2193e3608a4e8be317dc3cc83630e36162c61d8cd28b1717dc11085f10f322bfc2fb82210be21e642c54649a26a2c022fbc2210f1517d64a382d907aa220418a422182fe1ee42fb82211a2626d42de878306c21a4c3f742218e3e193c1108af10c921c3c17185f5221d1c3e3dc8c751e191a4e7908ed90e3e17dc5998a1f132e277485f87b90e36480c3538c451e1a07cc541913f0f19088638f864f149217dc59990bf0f7231bc2d8893b1e1a2a0c1108d2f1db1193e922871f15e218cc324c54f0e3e17dc59987b90b2a17142e18e371a1644c429286bb0f6606dc76d45f58f4217d22fbc7930beb2c0c38f8b008be716f40b080cf023917c680d8b2c8b171c74580458999b62c0a29fc71b187d0ab619b82ad07a21cbc49c4305860a07ac2f88302899f181c26740058192001466744b988ce16e425e84b90a16331a290c29f1ac61dc21dace890d221a340e387610d4d0c1e2f983b50be607ac18385f303d617d4387856d0d2513ee7918a34859f3bbc2d7848b187603cc2c585191fe9040e2d88b9f020509566378103248a326a083c2d1079e3e245ae41038b5218cc3c184fb17062e54248853f0206041c3248fa50b1a03cc12a91b6820f16a43c48b95170612446b9810701b2033c3108b7504ab004c0f08b9a820716a43c4863309f62e545c184910a7e040c3c1852117fe27045f28ec9171a25140f081c7059e1a9c2fb8b651baa09543d181070c9e162408e8d091b22059c1bb41078b52163408387808bef2e340f085f7195616345b9868d1932095460641038b521854615810702061e0479590b319562a0222bc02b225e420c029909d08ad326615290ba97cb170c5f2453f996614fa4b3c6b515fd08460c089730126023c1088ed112ce33b2552c21d083925ce736818090271ee40bc46e5a22200ac89680531ced15ce0298a5687e3251c4aa8de110250cce34482fb088603042b942cb8f4a3ccc372833307e22a944b986ef059522661ab889887a70f4c6ef4a018c422802552c7a5154a3cca61cc3d31871325e1a08a1099273af43d64be782f226f2552c7a5154a12641998d8096f71f8c8fe42cb8d660b2a241c0cf024110c6241845b08612b1e2d78049206633d40d28d511c2a004a54cc7e9058e) (q (ReplayFast.packedGroup 6 0x354c3cb82ca808f099c7f3804689bf137c1d48b08852f137c1d48b0909be30043d28be5052d137e15883a909bd0ac6272879907520ac472487a50b7a170c5b744e5980234941d482b116122f943d285bd228d0ac66168c010f120cbc1588d5289570dac1b8817b1d6d0ea61d484ab116a13941d484ab0b6a01746168c01156e354c37586dd156231842c544e589562dc41d444ab895601742728aaf10220ea2272cc011aa61b742728e8b18020e1c3d685cb075230b41698f6105f1139660083870f5a354c2718de509561d4c02e8141111e0b4c16586c709ca2ac44c787e512423d9c1ea8bbd14fd13966008d5305961b1c1c387ad09c6379425583a900ba05043aa84e5130e2ab440c87ff10d220bc28981d70cd22902289c54f111e30b41c382d3000a0be2272cc011aa61e7416544ab98020e1c02e84e5156e12ac55644e59ae20ea660083870752139428985f10eb2491c5888dd910cd17c628984e5075230041c387a515b217c433c87688be330041c38d530dba30b456d868f039e340419787850fca40d2289cf2109cb0ea402e8c010f4a0b8c1b28c7b18020e1c1e38ab7095737647c543a980ba30045568f210f4a0a5e8a38d2480bb223c6008b5d079232f436e9173048612ac02e8679059617c414b8c8318022d7402e867905961e741d4443f8f1215c41978dcc875301741fe843f0cf230b41d4443f895649145b887b91c362ba44078e0912aa220402e8c01197a223c1e48c6502962d74271917305a63d9c0a08c2d070e26d41978bb9173227342e387f303723ff214bc3fd0f4a1cdc2828eab0db61e7421f87490a2601ac49984e5052e1db416487e30466451c9228c1f092517c61fe8c010eb21e7461683a9194e2bea02ec4ab0ea6300465e888f079231940a58b5d09c61b741698f67028230b402e8bb9173220640e7891f0dea1b1c34782ca8ae7300465e888f079231940a58b5d09c6000431a85da80bb12ac6008b5d0dba32f419783370ae601744da8a3c80bb300465e8b5d0dba12ac2b98331065e1e94653805d136a29da02ecc6d0dde26d456d91470be201722b9c331065e30043d2854f0eb215cc6539147161623dc0018ed3105617c65a58c3f0d1a10ec7284573866e33645bd8a428957300465e888f079231940a58b5d09c645cc1698f67028230b41c384ab004a02b440c88150fe621a441688390192155c094807b11c222aa277c07b025112ae17a82f9066e009c0dc817f10322d7c25541418eb617c44ff8573140e289c04e809b185a30041c38b5d079232f436e84090b9622845e285f713de17e4060814109de27da2fccd73141630f45098619141d17de4af83370b16285a2f8c573140e289c4088c0114460e1c6ec8a0f0f3a287a2c5ce8b173115ce6008d250b9e284c3ad8a270b862e7c3198052808f19fc02345358f32273a28ec2bf0fd206c4612842700b60a6226fc7991536070a257c68d15021c5a183c3071a6112ae42a81da88af083c11c440d9f9e445c193412d84ee059c036407d825a01f4142840d06aa41f422b8bd30d1e1a340f5846508ba087c2fb806c88af0d5483e878908ae24b424284ab0bf61a3222bc3551a9607ac406878908ae1a3438784af0e8e288222bc35520fa119422e821f00da034402f440d850a17c40bc840d1e290f8629a846509790a1618983e11b7a0cbc769812d00fa05fc0e182850d4e07cc3cf802b2106014c2b9909d1466294c159895110fa3612142c12d00fa36f4197817f0e361e7c0e1802b210615cc84e828487c304b403e817f1da61e7c22b412d8f2a04b2140cd950b2e110c31f8d6f1e2504b6189802b0c3e05e207cc0f90259070e28e858b038629bc26f869d038629bc09c82fe8387162c0e190511579070e3eb8b410d3a162c24c81c307c20b4414085f916121b5e167800283871f5c5a086d715160b440e146d7869e307a34ec7650dad18c6164806b0e91162e2c586311dda1a720f0c1e100d918c65698a510c622af438e8d9c8e432c5c17f85f915ce2dbc3f78b5b12791c762c587d705fe04f45a08b6f0e3918c6318858b029b491c2fc8ae715f22b4c58b8b3b029a34a45a08b6f127a08d44788cfb0e3f1e7470d471d94de0e444f8863115a6162c468832b205a110c381ce8703011c0606d83048c6318c45738eed0daf162c34ecea320e518c67518c9f157a29442c5854f12d22a2c19a841911d22dbc5a0802b1812251c4408971136231bc5c68fff14dd17ee3808703043e17de06890bc8b17162c1e38b3a8b17162c88f45f18f3e00aa2c5c72b0a3b14740a644198fae1e440a6440d8fce05e2142c3c91a7a014c4ad8a3310163a0a140c5c5173e41442e28d17157a0a041898a6e8503345c58b87d70f060cc41c88281086631a423381cf14322c6a140c39106622c5c3eb8b35038628643d68b1b128e073c468884f0cda1a3c3488b2d0ec2110c61d902c8387070c2e5857a83870e441988a9480fb0a040a680a51da63ca403e90b914f629cc3d08d57005501f60a6817f014a3b4c377831303861b8403e87a10056355c2b9407d955a01f452f42818b8a2c1c3d08313046318cc84141c395062ad489f8a671bee292203ec3cf00fa44d20a6cd29038605345bf858a829b070c5698f1915a60a141408af9038618d42628a6f168208c44a6880b128e220443a8b351676) (ReplayFast.packedGroup 6 0xcc462c40b9944e16c4513809913de02e461489fe81731d6c75d8a2b013227bc513809b03da31545e389f713e60b441e7833101720e444528c9310ea172c2e7843f140d07b62d88a26813f026c04f81411bea30f20ddc5331c0219620c5c5eb04550586163835d1411057606c8b748283181c3ad40ff867e0e9a04cc099144d028e2de8e911a0e062c0b0409980de01c40278073009a01440518991013228ac3eb86b71445026604c8a2300de01c40278073009a014405186b7132102e61c88f2e813302644ff9051140601bc038804f00e6013402880a30d72264204cc0a3043a0ff40a089f301320cbc19a89f71b7a2704215809d8006283a04cc14113e6028c10e80991e5e462c1bc8381078627ec2628cdf00be1b0c60581c70432250c05c829d06ee1e840ae80fe813305044f9806f00e2013c039804d00a2028c4c8809d0132229445088a710be2f1447a86b90d66280c50b872b03da345c51781bb18b6073c4fb81f9045906ee0378071009e01cc0268051014626446348b6b03762e5c4fb41ed94261e9404d809f0b2a0ce42dc86470f32451a0ddc3431a9505060378071009e01cc0268051014626440a086b3182505061c883371e5e228c60087a500de01c40278073009a01440518991197a050435c8a028283172c395857b0006451a051ca2704e6013c028806f00e201cc02680a318262dac35e86bf1446280c39587d7142628ac54681410fae28ac3f2845913fe13944f9414197da2ec450584e7140d028e0518a030832289c1e38a27095605040e7832b027227cc05181bb03d912ae09c89f3065e0cdc3c287e513fd07b6509832b145e04e4501821d013a026411681f30d4e060435484710b621c6c09c89f30fae28ac04c809f0f06357c3b089ff0d1a0e442218f2f114a228c45088bd18022f142538ded197906ee51787d7145621741d482fe814706ec0f68a270e561f5c39d86a5142628ac50380a30e96282a0f6c21d03d906ee10e81bb03db289c195807c8377122c505848502820874513872b0fae04e45098a2b0e76281c05186a71d0e071c34584a920aa07b2051c5cf0b2e150c38d873d014628ba0a0ca27037609cc25589f3009e01cc0288071009a01bc5b584cd09ca27fc27781410fca3b5a0a0c273013a027c51180a50ebe050449344ef941627cc2b98a1304e6013c039805100e201340378b6b099a139427789fe8ae7013c039805100e20134037827316d613342728f2113fd13be2738d71140d139e2cb85cf127e46620a0c14105ff0bfc4fd44e587220cdc4b18f2e899b01cc038806f00a2013436e868f151913164fb83cf0f3628ba255ca2706b636f40f88a0308331b0451143398b2a284c51790f30c0e16c4505432b8f721d6a17fc7a1141d0a063cf89fa84cf1be4133843284e71e7450742678e6e1e7436d84e7099a3aaa129d177017d015e02b864083870d4c612414d829a2dfc0e142479c360a020a6c1c30c6616f42e2814c837304f4338414d837216c40a641b983722af4123894708322d045b78cbc848f2b4c0e1832b048e10645a041b984a606e40e1425394de16c45848003027a13143c88720848f17142ca87a515ce2dbc0dc8a8b05a2491457c814d157a0e4465e8331128e2c6c46881cf1d4224120dcc34d16ce0bfa0bdc5a71691052e38a8709220101ee2218576804f139400284df167d001660084df008e354c1c387ad09c6001413380270b16050444782d313c62ae41e4917318ca06e40a588190ffe1fcc48f88e502f622ac74f807b043a15ca0bdc2670cfe1b3437a404b8b6e16ac8a5404789be162c4f18005004e05044478c01070e354c3d6826709c605ec02591730372011c10e81d712421b3400280271802354c1c387ad09c6099c0a087f309ca0b4c17188ab02f23a7c62940479802354c1c387ad09c60014013814105a6011c03d88aa809700140138c011aa60e1c3d684e304ce05040bd87ff111620bc26f83fd185a0b4c1ea804b008e0ce417a88ab0aae46a20bdc4df0b162cdc4478c2d070e1e9416982e306ca050c2ea814b1bba2c4c1b6832f0fd206c41e1827280f700146008d5304ce0e1c3d684e30282009c40c8869102a214c3ff883f111e0b4c0ed8cd104a602dc094807b02f6091a22bc34508ad0dc608d811f0b8227020aac1b1184a00962998dff0eea380402d8762800b30b4169838705f200942c58141111e30046a987ad09c60554002867909de0dc43ff8921107e22ac36684aa86e330b4169838705f230043d681551aa6340427284df111e09847b3837102f602b4094883d11122cfc1ea83c90bed17e616387e9173917de02583388be300fc00944ef985a0b4c1c382f918021eb40aa8d530282223c2ab80b109de09847b3837102f6396a277c0b10aae055427180251c79001661682d3070e0be460087ad02aa009400285570162032460083870f5a354c27184e50282223c1698829105e20e43ff875504c23d9c591837107b204a2002c2d31802354c16586c7185a0e1c17c84df163e30041c387ad02aa354c27180250282223c16987550e621ffc40c883f105e21a400284ef04a5162e1b282e30f4a300426f875321ca2c12277cc011f3a0e1c3d68d53111e0b4c2ab80c3115604a40bd917318ca13bc4704247848e45ca289c9e3133a2d5a272c799160a137e26f82b11802))) (q (ReplayFast.packedGroup 6 0x1f02391c7a918ce1c8637486e706551c768a4902a8e2f29348ef8a868e1f06740cd8bb306551c2657f8cc315851bfe222832a8a271064195409d8d72290201ac0350139013602685128deb013471546d5806a01343fe43f1806a01341f846c3809a00d456646af806a013444d469d806a01343c64671809a00d4518466b806a013465b4017806a005a1efc04d07bd0df6026837c8cd3013401a892e82a700d40268152823300d402681188c3f00d40268b58843700d4026821a8c33013401a90c482e300d40268170804300d402680208bf7013469a45f7809a41c22f5c03519ad002e01a800a8b8f00d43fd4439809a00d421c45a9806a01348c6459f806a01346074591809a00d4467402f809a00ba132c04d006a09922c2c0350cd515ee01a804d172515de02689f8873701341cd4573806a3bfa29ac0351d3d14660268ea689df00d478544e7806a013478f44e5809a00d472544e3806a01346cc44e1806a27d2224c035009a112226cc0351c3d133e01a84e0899b00d40268e30898b00d43fa44ab806a1fe2222c0350fe110fe01a804d16a910ae01a804d1041106602680351039103e01a804d10010dfe01a804d102d0d4602687fe80b3013402c433f809a205219cc04d16d10cae02687f2863700d445842ff955e133c55542818e360dfa139c715145908b6691884a83db358459541779f4a167a0a8d0ed1541027e0d885af013e2e3a0a0c1a501e6047a081c0cd060503ae28c876c81731e84551409f8a763b8428e861c80f306c451b4035806a278a03bcebf0cc101d61078c3f01d62ed4498403b971600e64988fdc806f136c8b24035806e040c4e5807511b201dc4e9803505fe271a01ac141006a270c60f832f00ee274c03a88d916c6040c4e58039006e00ec30385850efa0c6440789b680ef2f944f58035138616fc03a8b630072273c1898f210f4226cc4df89bb1bce26dc62a8b2500a501d603b89bf1e4214d44e98077137e00d44e189eb00ea26cc1aa8bef183e01e44e340758206272c4e989eb0c0e01dc4df803b1ae2271c2cb8f1311c6221403a8bdb177e0cbc2e34075809a271c46681031396150c2cb90c713d6181c03b88ef128201d44ae803b13ce173c2b48bcb0f661eb432084d9134501e608189cb0c0e00ec2cb8f1318e6255403b89bf11de1f943ed89df13ce173c5e58bd10eae1eca03bc0351386040c4e58039006e01dc4db807913a60c4c4d982d106620c6444089550a6a32044f5407980ee26dc01a89c3020618d45f285bf1e5a27ac4f38079009a0f3c43888a1128200e401b895d1bce32f45ae82d106620e440f6888302a2322427182f5115a20242ad817680f30c4c4d94077806a3b4c4e1403580ee00d45d2822c80ef050408189cb006a277c5b889d30b3600dc01d86070b0631cc4aa80b8806b00d44eb807713a61afc35d89af194e277a03bc9c7006a275c2288103139600dc35d89df0fae279c2b4831b119900d608189cb138e166401a89bf06c22ea479089df13a61494140403584e626cc4e381031396027c4ec807900ee2eec01a89df0fae1f2c3f189e713d6135c4e9403584e626cc01c803513a62f942e18f35188a27ac31989e7136e2bbc4d740358ea6027c4ec810307fa2eec4e589c70b3200d401b803b0c6a149419584a708861a3429a89eb0fde111437f89dc865700dc45c831b91b20bfe236814084e7027c4ec813904e6277a140c9c70206272c5ed8bf313ce27ac2e7859084e73e1c116c6c1135d040e08189cf045a2a6c4d7422d8206275c04f89d90d7e1d2c4e141038206027c49d89d88207273c4db8c6d065e027c4ec8039006e1e644f5822d06aa040c3d0831a845b1e4c4f38c6d065e26cc2e3887f09be26f2081c1390f3a040a04fc09f13c508661a88bc303d20eb44bc409f813e050629a89ea813f08640a087b9135e027c4e586b713be2e840bc802b0f42273a10cc69717be273a0a0c09f248a272a04fc9cf13c61a5c001809f0b6a17740a089df0d5e1ad44eb8f41138505065b88002813f1e644f580390076027c46f890d184e1e744ee40b98b7a203c4db8d5f190226fa04fc79913d6274c3038697000600dc01d85850b061df42cd89c3101e26dc04f8361183d027e4f58039006e26fc63f83cf2251027616d86d48137305c53040998ea61e4c039cb030fae2c12038cb6103061ef2037c06f12a6300426f89bd155a2d7c57e406f881e1e84208405da15a2652028c69108762e32027c5d71c45013602e8a27013a289c2de809913de0d8c0378071009e01cc026805100ba264404d8ef914461ad460f8a0281370174513809913de283c5ef89f30eb616f44ff809b18aa27da04dcebb14560e4404d8331079e027c7808c92813f3aec515839106623cbc6198fa280bb1d6c3dc809913de289c05c8a0b00ba27cc5e38a250b2a288c10c8a130672050404f88ef07862f147f2880313ee287c1ea82808433289c04c89ef00ba40fc4f9405d813227bc513805d13ee31542e18a27013227bc02e89f718aa165405c8a0b0eb6284c5d3809e80bb01744ff80b914163aec515875b144e283c3d089fb09be254c60a8f21142501763ad8ebb1456289c04d83cf06623fdc451805d05fd02e63ad8a27013227bc05c8a130b5231544fb8bc713e63aec51587b90136283c61587a101c22ffc26989ff03db) (q (ReplayFast.packedGroup 6 0xd66303834f829a0cce3cc809c848f033c8db8120847b036411e423f9aaa122c3158a28847b0d7424b4207869645dc19441d580920d5c5fb889883a3122429884ba822b01241a581130026082c08a806d08c612f4276856e836f03c4281411380920d2c089806d0c52116c08a820722ee120a08ac23d04e208fa089c4630a5612f2058c73d09863fa204ec09d0162234c58180f714822bf435f8b77158503de058809d00e62bec46980f71605040637582b312d903de0588a41013a2bf435f879a80e718d40588073005603dc0bc407380e6025c56b81b716062e040804073836e01cc583809d15fa025c56b80b114822ab407b8a5f03ae0cdc1c8879f160211fc3338cd1128e1afc48188751ad20cca080c0b11482027455240f7836e2c0c22c81d0812f02c404e80f7013a02c4491809715d2165c31a854f02022c1c8a3814d022629ec04e8afd016229044c3811514be19ac556801720a235f42b441158a9e044c0588a41013a045457e4097829a2c1c2a78635228e044c53d809d15fa02c4520898703aa2ab43358a5f012e045608a8c36812f027457e8b030626025a0eac09d15fa091c58186bb03a9091e058809d1fa210720eacf29158507460588a41013a30dc57e41b7813a02c44694113813a2bf40588a411da63a6a07bc8d300e502c608980f7016201ca088cbc511b21f0c6e28f1281ef2e9407b8b7f228d03de07b8ba515ad03de6a68111160e2dfc57d81b716061f943e58aad01ee2bfc5128a5f197a251c4a588d118e623d40e88ac30b8a0b3c0ea41d182222c1c0db8b030fca2ab43e5814d01ee2bfc5128a5f197a251c4688b7f15f6027457e859d08a2405c2af85b112761de40e840f7813a2bf437780f683ab091c57441d1959229ea0dbc0b102271bbc561411196fe2bec04e8afd00e61bbc561859d08a235343e4924515d2405c70d8c6281632e8c04ec0b1155a3ca404e92450221027604e80b1155a1f9458187cf0f21044604e80b1155a1f3c3f38e1b15d21f6c088914715ae2bec3f28b03160e2b0c0db8cfa822302c46b88aac8163001c52f80b106262b0a058c09d050a05343e58b0307fa001c52f8ca3014f07a45e38beb02263882003c09d050a05343e58be5000e2ba42d886331482029c0888588814f029c04e8285029a1f2c581800715d216c43198a4105660d3c53d82d106621f24583839117ca2bec4c38ad7228e32f458d851f082a251c4a4894b039e07440ea80c501860f2c1e688d1125223d422484d90c7e347c27e40a7850a05345f28afb013a1f243e5800715d20d3c53d8b0716060cc42d8863314820acc0538415078a363a053c3910c7a25841ac4007869e29ec04e8285029a1f24583839117ca2bec058894710ea029c0e783bb228e001c6e58f4e87770274142814d0f922c1c1c8834f14f602c44a38875014e073c4688be515f60eec7758ad687770274142814d0f922c1c1c8834f14f602c44a38875014e073c3e58ba51b96313a003c0b1128e21d41a78a7b05a20274142814d0f922c1c5f28afb130e174c8a385cf0baa2e945208435000d02c604e8285029a1f2458383910f962c0c5f287ad16ba451c36e8ba50e1a334a003c351105e0b44198839110ea22046398fa3014e3d0c06481d1000e02c401043598f2e19221a7c285029a2f941fe834f15d2028e76985b118aa27040518968869f0d3c4078ad6869f15e404e8285029a1f2458382e30f962c0c5f28afb0b9e32f44a388d11b2a110c7698ac312ce3b4c1fb8702850b0ff404e8987050a2c1c1ac8a410e4a2c0c3f18afb07760d3c09c8a5f076a110c26b8a7b1da6203c49d8ac315ae0f7c57444d79ee222dc34e434f86b229041428b0715fe1e8c3848c6f18da297c1a784d68f470d645208285160e1da440784d714bd1c2604e83fd0f720a14583872516061f8c57d83bb15d230f44a98c0112aa31cc70d8ad7228e04042cb8cbd0e120c4c52f43bb87860eec1a7880f18da2b5c1938ae901c211b411a88da8e4b0a143dc83fd013a1d4c3f787a307fa027414287b90ea61fbc58389870e361c9457f92030d4e311452f81f314f60eec34e47a386b229041428b0707fa480c6228a5f14f60eec6fb47918f46290226bc3fd130e29ec1dd81f90d390d661ac8f0f14bd0d665d28ad7050a2c1c3dc8633248a16542e18ae902022bec8a38e1b197a25045e28c1d0526135a142c2850f6e0d643da809c850b01cc3dc83fd0f2249145208cdb248a1f5c14247918fae1ebc3c880a48f5f1ebc57f87b9013a1f6470d8ae914be2bec3db8633174a16540808ec507fa29ec1dd82d106623e5463b895508e2220461086a88f6f1ee43eb807307fa2904360828515851ebe0398cd50f5e29ec0398ed3190d1ebe03987250d2e1ee404e87d91c362ba47ca89550c661bbc5d28c730b2a0404384479b8e562b0a04ec09d0f362bfa04ece391586353404e47a380fa336a3cdc7830b622eea100c42b10b208023c6c1a71cf20472136c26d0d1d1e2e1d887b68f031eec61d47698b7a0d6c38047658126023c76844b98aea11a410f4111822212e225bcb7d10e612dc29e475f958a1d6e52186c11621019e03390d104e225e2182c0db0682169418242bb857641123accc5d12623ddc009416d81b205b23a4c0a50e911d5e16587a88e9326245984747967a334458f47318636) (ReplayFast.packedGroup 6 0x300485487a91b1a39ec1aa83030886042a083c5951cd218cc63781788177027405c814d0a9e000c3d0802b020e051c05d813d0f3a02948be8b61130502ee05d87a10056041c0a380b90342264c0a689d5193e00c20d0c7a10725051e00385cf028d041e00385cf020e051e4a98c010f3a1d5a083c14d14fe153c3d0802b13aa00c409c87a1000604f43ce81dc817702e4003814d0f4a153c2e78107012e000c3d080bb0056134c6008c3d0342051c53f8ab115da0b642d88efd066a0cc452281b914c506863d084d30056000c0a687a514ea2a9c56082d90b623bf419a8331147606e452c4147800e173c0a680970176252c47a8941111a251c46887a109a600ac08386bb0b3a114473884111d5e157c2b3877d0a8e06841c0836d06d6051c1468129107610fa0d0c007029a153c04b87a109a6041c3e080710056000c55b813d027349140bc41078b9e254c600809d0177153c3d680030f4243e409e91ce817305343778313082a104a053c179082a00aa051c67d12a5001e00380a3046602740518799029a153c0f680068147001c2a780a30dae0272051c0b9013a153c01880070f321e840a6813d0056298414b895320a238245574007800e01a63ce809c800f001c1b08ba900d2028c199814d00622c3c58886e1100602744a987a118023da4787875e81472994923800680d316c46978006805f07c403940078666153c0a680bb0b62001c53e8c5512d1001e0538a61155e262c1e782d106622b2434e8671020e00bc33f8b0d1616029c0038b1114c22abc4c58069029a02ec051924514fa290c1e784d68177029c5308aaf0a9e00c404e87a100560a5c4d340698f9601a45dd40a7958a02ec05c8139014e1d6a05dc54f00e60ccc2a78b0b0f4a04f40dc866e800f2b143b98a61155e1d4c3d280070f321e840a687ef00561e142c588a31dce0d8c52140b98a9e01ca050cf3500bb068402e872b03421bbc1998b4100ba02ec05c813d14da000405040f781ce03da02ec0bb013a0ccc5a081a100ba07b63d080e706261b920d0c05d16422b44642805d01762c1c073c79d01cd044608881a081730ccc05d80b882f730bc20c88c282230dfc42440bb974a02ea06ac195010502ee4da835b0b7a0ccc3c180bb16721f8c0bc81f681773c9402ecb070f4202ec02e83332406170c11840bb878e017619980bb00ba2a24459880f0fde01cc09e8ec502f2028655187a101ed01ce19980b880bb0ccc05d807320762c5455d8b4115ee0284568830b079e044453680d5149e2e948568c7f00ba31f44aa8471165622047cb86a882230ccc05d8b1500e62bdc0508ad1168210043b487ef215a04e463e8b2a81ab02ec10e830b00e6028419980d516562eec0c087ef076a209c3b28b0712e6085c2de89e112f1035610e80a123cd02ee19980f71ae23c8405080bb14da0d549238b3915a20e9c32740bb81422b440398003248e32d459c833320762c543d0802b215a2b941fe8b4100a63b1401582d301422b440398af70b320ccc5a0807f0cf2268454490cb182a18b4088895512ae0c6c23888ef18e617342e886a90d4a191430481f30e36138437a82ab048a0a52039c0bb01aa02849228ba1162a0ccc039893b136216c46af8c5d027227045d085fd0b1e33bc50685f31d9103569228a4f014207b205dd2451672028434940b9800603da050c0b90b5a3dd419980b917da16b405080bb0fde2aec5a0828502f6000a05dc333017216b40508ba10e762c1c3a580d4817308cc39580bb046604e439d8ed30cf21bbc828833320762c545448a6d05a22b945a08af713422aec640817901720c6a119c33303071bbc03e40b98172451a05dc5c50dde3ca4418872b160e03544f0904e8143357c614807c80d31f2c5f2873d1de2317435389db1aea08cc3024047887a1a32018c7a50c0601c41dd83f7083a0d3c1998e1b00621e8413e804701360d545f7907d1e1e01f4034868d0d2212bc27f84f50b92331405d8cc5099202848c0808f042e1d3a034c03106aa41f45f787a100d2180465584f10876087c0368625125901a683e85c91a9607ac8b2806908be331405dc0bb0206106c7c9404787ee0ccc70d87a1005600c41dd841d029a26e41ef8071008e254c75481831d8a0ccc0a68e1b0f4200ac20e8052869f10741e6834e883b0fdc038834f0f72386c01887a108b20e4e1c9802a87ef3bb41fb43cd87760f321fbc09d01360eec1ef80710f32053421a835f1be626e460f919b0f4200ac02389531d52060c76283f6879b0f348144413902600aa1e6c9b90f72386c20986bd08390d0e432843e80e302741e682ff0f4a1e643f7814d0f4200ac1a1818308b6116404d84df10fe254c6f38bdd00e1116e62587a100561e641e687a50fde05e422c8bde86870d0c3ce83de8687116c20e82ff0f3205343d0802b0792120c001903900c6254c013809b0686307c23f448388b61e640a687a100560f343d287ef093a000404d445b974a3b1401843cd813a353420e83cd0f32053422d809b0f06116481c80030b7211fe35c919a88b7353417184358f322f9a1e6c333079910765218359147d0f360a6841d0d8e029420a802b079a355c17f441d87be0d3c3dc871e882b1e8404e43f78d6a40e21efcb0f06b22bc21e6c3cd16221b841dd8b0e879b292c370835915e20eee3ce87971c35))))) (q (q (q (ReplayFast.packedGroup 6 0x1c602f807106262afa038cf2900a501861af800080bf35c4029c061014e014c0388aa880a701cc052807d0136018455584150056014c188814d182a256447a805f156e029c09e8a5712a61bbc553852505fe166c3228f81111e255463984d312ee34142a185230c1201fc37a84e1070609141b54061866601cc0528415005604e44ea806112a904e604d832280c301cc0528139066204f420a8d05110239840f9887500560dec1e280a713aa256c1a6880b00c10d3620a802b06c608e40e78d008273029c09e8ba50626296a04dc311027a014c20a8139005501ce189809b00e60d341ac8add1d8a1d2c3218a3c86b30c44029809b0b46017c18f89d0869b01cc02f813d082a2c9c762834d222205321a6c05f11f501ce053834d01361a5c5fd807281370d64039831100a6026c20a802b029a3b14000409b8622014c09e809b14ba0d6452d8a5700fa1054015814d1c1205e44aa8c7308da03845fc807280e3017c029878706220c7c3f7405f86221054015813d00a605e4029814d0fae01740018415005604f403e8ba514b62aa401383c912a6382461e860300e221842d8805e86b32e94053c0530622029c09ec13d1dda01ca191c07d00a601c41918e18869f179c04e413d863e04f402e800318de3bb456a413d813a3bb403e83590af21e6409e879302fe05340298415005601743f7800317762aa456d86eb1a350c8e3c9805c8627000c191407d863e014c557805d00062b642de831300fa228c776834f1a4e02921a7ca4300062b642de841500562f5c5888d1702f10c4e029805d00062e9456c407d80a6000c56c85bd082a00ac0138c7514c1014e5bf841500562f940a680a10006014c5548a3d00fa296c1d488a31dce0f1c570407d8142000c0298a3d00fa116457083130c8501f603980538b6a2e7c5d28be5029a1054015807d00a625ac3b48c9b00fb16d43c4835b00f904063ce809c80fb43d40508be5029a105401590f92222307c197807d1466295c53183c902010d264aa83f117a107260e490c286870d0c1284333862202ba192c5e901390c8e02e831f8f260272188c7990139037e06f809c860f1e8404e42eb81920be2158c02b154102be0a68b3e800f02bc00342ab86820edc3128bce853f121c009429d81b6419214bc2d70955027604e8b04852b1bd4322428f9f5a46da146c57b16c10a1624881e485030cf4192427f8df21cdc3538267053a1e7c12bc2570d1d09a61658f3084b303f42c940b18a761f4405841bf87221a7416881be84ab0d1c206423d8fd237a43c542338a761db2118c729087d08861f28a1a8423085c353420190de16bc2438b4e83ff06c42db818b043e41020eac711083217ea0dbc5bb03aa469208ac5bb047a06dc08a40ed8b7603b20dbc1a5036d07de147820083e30b1c61241ed89b62df20eec86d056906e61bb829f04b1068e39b87708343064c52340a5834216f40528788834329dc0018eb1151102961b18a3506c229cc1ad8a530b7a1e0c7588a8914f606843cc8a8b0fc62a1435e8a7f014a26f20d0c79906c60d6c3d08b2e830723cc4a389551b4618fc3d487ad099e13741cd418188d20c1a0a3c7150101048e3828e6303d60c42085c1ff07960c52084c3e30bf1041e13387370a4103de168863881db044c819801281cf0d7470140bb867a14e4299893705d502e616391928157107c3b58422807b174c01e40a58562324204bc3cf0d39001e05583168007000c901800680df01ac0d14069834e03c4091401b803646da001c0030a9e001c5f280f7000e01a48fe87e300062f940a684150dc901a60038f2100d2000c003806f078e025c647406f8006001c5f2814d014a05fc110806e814b0f1c0034003813a001c6228007012e153c00180a504222e8412a40a5800e0f1c2a787a1000e31e487c802b0f3a000c5f2814d014a02e44a98ec5082102e62a787a518020a5c6bc4097800e2f942df8097173e060a04bc0070e56153c0038be50b7e0c4c20a802b029a025c87c80b914c629a452b83c90f120cbc080809d01ce28ca05cc00717ca16fc20a863300f9025e78c800680fb00ac029814c80bf0b441e791ea800f0ccc02f80b9000e153c04b80030f4204f40158ec502f1017e2a7807300be02ec05c87a5020e03b4084807d03020c7c19187850fde310454f410981da053405c805f020e1e9437283e3021103b605c87a501da04263f788b281db02e4003814d0176017c2e78031020e0d2419282130f1205e40158857081a45dc084848d01da0a0435241078f4a0d3410787851f1a1fba02fc0bb0172001c3d2854f0b9e0c4c734810712aa254c4688c010f521eb41bc805f018215841fd879d20f1041e05d8031029a1ef403482208177153c039893b0173153c00380970f4200ac001814d0b9e02e409e81791be6201492280708173153c05d8007012e1e743d080030f4a09f40858603006202e43468a81181a13fc2d890888173042c0188007012e1e840158139000e053408580310c06153c05c80bb012e1e7405280030f4a09f43d0802b020e3c3c5f189b1125a11ac655849109a21724870801304fe051c50e8b6109f5051e306860b0832173c4aa895311a2300460287a90f5a319c391826916d5042e2a780b9000e025c3ce80a50f4200ac083814d0f4a173c4f68d1912aa254c1bc838711a2) (ReplayFast.packedGroup 6 0xa6c3804073806a03b403e83130a06028417f86dd053a054416882db05ba029c72f80db0f2a059426c86e90dce1c340a68311015e05fc0a9900b06be01ca0a9c469040604ae0f584b680e70cc4191813d07d632040398955067e31cc3fb84aa806b0c4405786dd0a06028401a85950a9e04e4198859d029a0b3c00180a500fa0bfc09581530c061ef44aa890b040236e48db840108e2121c613828f053a0b440fc80a71f0e0d32147c83707d20cb40bc83b50561080609c81f3184e11c4200845d008e11020a9c28f0b1904ae36e850301421ce428180a10dba00d42a78139066216740a6868f03be078c053817905a20ac414e80f5065a31ac8b4403581360c44057803500fa0c4c3be850306620bfc19186dd0f4a136437486e70b9e08041b2815305aa0b5c65e89471282252c4688bc511ea431c1e9812b1ce20f4422441538f4a05fc19885cf015e028417f80a70542029400182d9074a054c6ac834d06f2149a16cc34111960ba44d54153815e0a741d282db03f2054c03142a19822136c62e8b7d059e3a12100c17f015e0284153871b000630ec3b68c5d1d0900d601a809b863e059201ac3eb027a01f4189833105fe0c8c37086e90dce01cc390805906a20cfc463882f006a0e4403f8332806b173c0398323014e026c14e82dd006a031c6658613179211cc23c88f10a5218fa04dc5cf05fe0c441a080af05d22f44396809a80fb0bfc1a783070562054418f816505a6029c076833100fa167409c8201029901f618880af0662173c16980a7068e0b64170877d0ef619dc17488db11e23abc2368e7100fa232c150843507d22e2c1e18fe100c6029203ec77d027a0fac03e857e85d31df43bd895512a6234460086770ac21eb417480a6869f0d3c28180a1060e0ac40a882d3068e029c50880db09710d3e1a784c9060e0ac40a88fc305a6029a0a9c77d12aa254c468890b180215842af8c270f5a10b40a94525814e148e1698519860e0ac21c7c73f0ed906763ca82b082b3144c052412b85c60c4c19180630f7e0f4c61185230ade0294397819d065620ec28c8525018a0e3c0958159114515be3df872f07a6308c21f45258626029c19187bf1846148c38d872f033a0cac26e91848a470f4c1fcc57b0f7d092e35f834c83f70cc42ce891d02990716333824b03a607ec0e240fb9fca2f5410783f901fa32646778ff101f5147e3ef8d4883fb093c0fe881a8a271acc1a6446d81c203d4236813c8a0719e427ec31f076d13ee26f814c89eb1ac40a644f1814e0a741fd8fa089bf1ac4052419d833a066c28944dd814e0e541ad8c3f0699136617f86e10489135e1978b6707f510f621e904e866b0a7419a834c88530d742148167023d0a16107828485430fa415088ca89a712d480144cf835a12bc32d44cb8c3a400a039c5d500e50276870809c826704cc04e44c98bca0272097c12f013904d609a809c827704ec04e44c78c560272261c61b013912ee30b809c896b185404e44af8bc60272254c5e1013912762ef809c892f177404e44958c4e0272241c4c7013911fe265809c84db0b4c30c41078df2041a00ec01d04d9119e04989da847f08fc31741138b76044a0aac7e902a900362d2800c82b710ec0ad445b8b2e22ba08cc5c1096900a60148118801700a40054255926e0952137c7d504dd116619e9180859b1cfc166445180b62aca21ec5bb16a10ae603582b8882b10ec254404180921704034820f0092010206acfbd01aa1052217c5c9013901065fa8041172210ba21acb19013910764988c3e8417400c30e820b082900c681987d1006105a638684670b7605a438a441b8b26142c64a8494882b03d41a5832888271dc43b682bf02fd10068db8b6c800b275400289528007000c7a443fb8006244a1fbc0030e2d0fce00190c087d7000c38e43e580061d1a0a8c00302a10136001804c8097000c02543df80063e1209fc003027d0a9e00182a6879b000c7b143cb80063c221e3c00321d10eee00190ae876f000c79943b580060fca1d4c00323910e9e0018ec6874b000c8a2439b800645821cac00320c10e4e00190228707000c5a24363800642121b0c00321690d7e001904c810b000c042435b8006393a1acc00311390d560018cb8869b000c526433180062c4a191c00313390c4e0018ab885ff000c598429d80062a1a122c003166d05fe00187ec82cb000c59e414d80062b3a09ec00315e904e60018b4281db000c57140a7800629aa052c003165102860018b1e803f11541f5801e81370f4c149841880ff150c2e787ad1a1a251c4a0819b11a231cc5e28c1d0ac215fc7748c7f00fb0a4c2fb4073872a067468640718cf6224a017c02f2021018602485c112dd017e600875680bb000c59e8b311f922c7a029c40f124900c6024834b0f3214ec2e0862300d2198432c84bd02ca13c407685fe805f402c278829d1cae403c1d28fb880570b644d68ce28007017c029802b06aa00bc18f817f00ba00c40018adb0d7601c2018c17f063e0174001807100563c3c3608a3c8057105401580a100be000c5f2806100a61f9c60390a280570c7c188814d00c2017c20a802b00ba000c52d8ae1004e254c039803115ae200c34c4073a48a018402f805d00060c4420a90a280c302740298f210f32053402f87d700ba000c52d80531752014c20a80610055)) (q (ReplayFast.packedGroup 6 0xdf44228172804307a41a682b105fe008414e8313078a02941d4888112aa0c4403180ae80430c4c0f4833503c607ac14e82b100e603b401182ff006a00840a680b10a9a02bc03680d10a1e04f42a1802b01c204cc05f402185fe01cc07682b102a207a40118123006a0c4c0b283810dce1ba436e868d066a0d340f1829d0646126423580cd00de1f440578021027a46dc2d58089896a1632010c3c50a86166401580e101ca02fc0938dad1122223c468888118e63b3c45181f502ae008201ac6dd006900ae671802b11021b244aa8b6080e7008c36e84fd040201cc3478d2b09b6078c044874c80e713f4039831f02ca0c4c05383fb06660a7416883230dba0f3c745867080e7080436e84fd0d1a008c2db8072812f063c217407389fa11a401187e900e61b7404b8129015e04dc3a1826f0e8a004a09bc7e9058a0afc7d2806d0c4606bc32e4129825205343dc84690fd20a841638d49112e2b2c1528dce825311a4230868f005a04a42f68fa50ada225c20189c10f1904a601681a9011e1fa432e86631d7e2a5c3b382c71fb6085c3554097804613f436e8469092e15c4096868e80cf153426d869e80470ccc28180a10dba04dc0538fa7004500d6413868c8047140c09b80a70dba028475c82010a0600d417f802301da04a409b80a703fa1b7405081e5012e1ee43468443063e019c1f581b880cf1a3462e8d6b03be081c108848b082a32ac03384c7013a10ba108c92d19da03f422c420798ba1a340bf8b7d053610542c741b9827a150c48281b9119907f619885cf0135079607683310b3a04e4167814c826f04dc28c41df936232a4263875883732f1442686c90f7904de0008097827e140c0508129012e008c076803505fe04dc0dc813d07d604e42a180a10dba3044053833106461a34221831f02ca173c18d8f3b0d922f420dcc3c312220a741ea8518836b0d741d741378dba028409b8c11014e03b4198809b0b9e06d41988323027a0fac39841b58662173c16380a10dba30440538c5d002606d438d877118763a120dacd5906f20e1c158819d87ce351a04bc1290a06028436e8c11014e008c1918313033a06d461f829d0d4e07cc11780971cc605920dac2a90626028460880a701da1ee438d89310e7e06d41d283fb0f7e256c405840506f614620dac3130662083c5a58471036a0ac41da8bb4836b0f243168a8f0279067636e85030142008c09487b9006a06d438d81b90eee05fc7318d830d1a073c0ce820f169610ec103419d81421b741898c11014e1ee41d283fb0f7e255443a82f306f606720dcc0a10e3630443dc868d082a135c5a5829d074a37f20dac7710d1a066e20a86a4826f1d0410682bd0d561dc420a868c82530c1c28180a1004604dc00180ed06620ac4094829d03362d844a98c01063e059426c85cf04320d820cdc7b906620c7c0dc41298562140c0508035004604dc10e82ff014a19b400187b901da0cc419181b5062634f41e4895512a6256c767884f111e202c2a381b90f4a066c1b5836d02520984371870f0eba10220cdc37906f6411c05341298a8e0dac1b6824d04c2093c29a84ab10da246c41e82b50dee102402a819b025106e60b285cf054d06d615885030142008c09b82ff014a19b400180ed06620c7c0b284d90b9e08640538361207a0e1c4a485470a8a34646ac89190c1a182c032c3d7081e01344608064826f14641a682ff014a19b4001802301da00d41988323026e0a741ea81f9063e05942e790751ab22d845d6838b12b608a439081fd0a6904de18f8365069a000c3dc802301da140c05083310dba05940bc85cf054e0cf4346828f029a119422e80d3843e2bcc15d40238a06028417f86dd00460c7c0b284d90dd21b9c18382b1006e02940b283310e1a1a340a6846901a604c635c834c81a702941918219112e029c0a180270672254c0318c5709cd00de1588165066243d41c28d2b006e023416388971b06029c069802712a604c409e8d9b182a2d2c14e41319b06317447e8e8500261dc4259871b16c20a7201bc38505621ee401b817880cf24c42098fe2803b34ac1c2839f21ea0bfc191813d003a0a740338db11bc60b1c44b8d83014e366c09880d3069206e405f888107860f9c070831d03c9019e87a83851a560074346868f21ea019c83382b71259019e049873f042100761cf868f07c61d9400e81c906ee04dc09889311da201b4352850b00cd04ae14583428047026c281803506620bfc19186dd09b21ba437381df0b961e9c2ea833f105a214c189854f05fe028419883230256029c01180a50cda0b644aa895310ea213c01382b12352187c17c82f5053a073c1ad826b03b606d406780df04a5008e38687b90f4a05fc1c2868f0d1a21cc2308271096e01b411780d900463f2a0efc2ff0dce1ba426c83130a0602842a7803506461b7409580a7073632f44a3887505560d341c2868f112e1a340e781df0286118417c80a91eb60cfa16cc0631b760f3c1ac42ab86b63a2c58d412b8f721e940bf812a85430d34147c6b9014904ae87a8c110d1e0e14095420382f21462100c4d9013506062818d1f0141054e60880a680fb037c05f4035862200d2039c50318a2028201ac073006a03b428180a100fa1e5415882d3014e0604155407d80e600d40768503014201f436e816502fe13642928e5f0682) (q (ReplayFast.packedGroup 6 0x2dc19783f707f60b1c0ab815b8092327413c824082af12940a641358c06133a00dc5af0092056c0af81250026006c0b3900c816f04d433c829d07ee0fec19780a705a20c44057813f058e1c1438a87070df205940d5812305fe050c19186dd043a055c11082b1004e0e1c6a990071352254c650894702fa0924127824d0f7e308c43a8419087e1b3c4148851109e076c2b980b705d5055e0d582c70dba107c213810d06f20e843b087ab19420ac44a0860307d626a45e2815704861efc0098e990005058e013851882bf03cc0adc5af117d055e0d28d4701e609ec8ed819682a70b0413d9192826b04d409f414f809214bc2e08def1c2a376a073c3b301cd04d636e83f707f60cbc16387050e2a1c1c37c8311025205541984129815e0bfc1fb83fb058e0a7419780a702ca06ac091811d092a3174052800300c619b443c89531ba2172c01384bf085e04d4158412387860f5420f839f0561047631a83eb027a1f04650895306f20bbc1c38c0108b60ac43d480ed026a172c0b640bb8fd20ec41d983a30e1631c429c909905322eac11e401b9a12006a049c161058e0a8c11b873f0179021e16380930a622a4411b406f834a24c201fc10105fd008e35b834c80430084100400f9f9e003a010c0230042134c01f82ff004602b427e831f062601bc3e880af0006021c0b280af069a146409e80a50cda0c8c1c083c91a7a25544a9895b1216300440586b9029a10f407683a71f3e0b8416f8721088a11ec6138223044a1012043c0af0dba059418985191a7a254c013815280df00fc36e8023004202b427e831f02ca021c18382b10666029418980031a7a254c01380a7208e01ba043c519063e0d941dc80a5182201be1a68035182214ec0f6403f815a0c7c1db8181017609c403586dd00460084078808f039200fc037811d01221a340ad843b1402124c29d80870ee104760c086dd0046008405680f109861b740118021015a01bc18f83b7030203c405d84db03ce1a9439e831302ca02443468d6b015e0d34053835b039e0c1c15883c9173210bc4388127111a41da05dc6dd00460084056831f076e06040788091007e023c0e480bb0d1a35ac037808719c20276261842f025e2f6404e4087812235ac351811d07ea021c1bb411d898610bc0978cc5031e0cb205dc0f1011e024461f82c90ede1dc429d8657140202ea078c931187e3ddc00985330fba1dc2043c18d065900fe18f83b70dba1a3c18f83b7004201bc05680230dba1a3401f8c5d0eb203f43108a010b26048c0ad403f8d1a09dc04380911ad600fc22f806d02be130c217403f84ee1a34043809101e200fc29d854d025a01b40b184b319c2056c25681a1023900fe04882b708d600fc091c3bd07820ed417e8326810f24c461f86a51eee021c833848d1fb103c621e83851a561a3c13b812d00da05dc15b8fcb0eca12cc10782c9002624c4299877080df008c056831300de180c2e583110952055c057406f866603c4091814f0252059409e80ed0b9602b41898023026e01bc604851880df02b417f87b90a86250418382b1054e1b248d1806e82af05946878518829f053c01141238046048c0a7c4a9076d048e09181298952008a091c02101e202b401186dd026e172c09180fd1402164c32986510b4e04a42478777195609c434a41298622317c3b64123862202bc3ac8003060e0a9a078c497004502ee34690670d4902b605680230fd2008405d80f10246197c29989371e05048e0d8802281e302ec01187e900421b7409180f1005a24dc0d481490849048e05d802300421b740918129029905261628136825305240944137893a04da0a4c7e90a7214cc32a8937084a0b1409bc4af00d904a605287e90eee0b1c098412380461fa436e853b04661ddc15f812306221d42091c6dd095e04a2007c00f002502ee05680230dba02ec29981230dba008c05d816b02531fa46ff82c5093a01b2078c0230a661fa436e838e817702b401080230dba03c405380bb043e1274091c7e90cbe105c3bb40f18a320b8c0108937015a008c3f48365024606c41a38b9d0fc20b1400983bf01e2207c0cb41238fd20ec429c85ef1c0903ae26184bb002502b601086dd00461fa407580ad014a130c00982bf0eee14ec326814d133e04c2075c53301d502b6261802c80430c1c01040738a6612ec32f4021862202bc18f8165076e08040108151056201cc14e802305fe1b740918129005a04dc33986750d921b341ea8b6101da0c8c36e895512a62344447837306d605243d3868d0e42110c22280ad0ac904de0b783230efe213c44a8955026e0f541b9836b02920a343904137909e25543658b608253048c158829d015e0f5417f815120ea0292091c31f076e0084011820100e603b436e8543027a048c62484b5025212d434781b10fd213ac03682c523c21dbc1528aca82531fa4346850f005a06a42758897136211aa091c02300e603b42a1813d096a008410087e9035e12bc2d5865c816304bc217406f89b6029a01ac6b90299008601083fb014e0a741588313078a0bfc18f83b702ca19e401388a312a60c44015c16506260a7419180af04ca018c43a81be804313f436e868f053a0ac418983c502a2008c31a82ff064607a41a683350042136412281650dc60acc3c780af1c6625544ad888110162a744a8814f0816) (ReplayFast.packedGroup 6 0x7402480ab012608dc03587710fbe146c29b8165006e040400140378f7a054c4ac82b111ea0e7c32281992019007604c801b00960fac18880af027a04fc14e814d003a1c6c0228737006e0292022c01d0e36026400d804b07d60c4405783f707f604fc16380a700320a7417f80ad008a029449887bd12a6300448a86d1097e025c3ef816502a61eac15883790339025e0d282c70eee21cc04b8540808b0c44057801d0e36053404c801b00960fac09e8037053900760a680990036012c1f58311015e04f409f8019053a0fdc1fd810105fe00740528003006f11dc6d98c73121603bc2c1401d815a0cc409e82c7014e0b441fe851f0ee2059428d8d0301da0114050801d006d011609e833106460d241f5814d18e601142278167061a039461e8ca112b20e5c1cc88f50529026600d804b07d60c44057813f053a029c168801907ee0fec071835f0131038e3bc80ab014a395401f40998252012c188814d0ef2006c1f58331015e04f409f80a706460a7438d87bd12aa254c6398c011f3615fc3fb80a501c61cdc17f80990cea010c01e8de50dfd04a60a2804b06620c441fb83fb027e0b1c00c8d490ee21f7c080868f1d0a32cc05681e7025201b20a2c10107bd02ee00b856880970c4400d813d027e00641fb83fb065e06c454c81f1021a05341bc80bb02ca012c2e58137092e09dc0768599028a30d4482414588861a541e3404b87f604fc1fb80191dca0fec09f832f07ee07c40d88311021a02ec0b280a701be0e7c158802712a642641e187e900322a64057871b054a1f140098603031e197479c842f0b2a012c25f908b028a0d5434680a0828b1c6c1fd813f065e0fdc0f881b10622043405d8165014e037c1cf82b1004e242400c8a99029a006c09e829d05a2213c48b8145014a1cdc17f80ad0da1051623b886b01df0c3c35040df8fd21274077901e813302640b2401b8622040400d409f858e027c043ceab126639340d1401b860e006a037c4910d49006e19783fb07ee006409f8087013e02b4057801b053a0ac40a28d4900de037a0a2c3d5058e029c3ef816502a60e1c8038ca10e36049c3018771028a1a9421784ed1c99037e19783fb07ee006409f8087013e006c1638d490eee21cc2a089310a12025e2768195012d027e163810d1dca05544988c990c424002043c0af053a029c00183070562054c04d401b87ee0fec09f82c7014e006414e832f013e02ac04981611a9204741988237142a1dc40e58205241e1f4c3ef80870a6e02bc0b2801b1f7e0504056800302a60ac41bb80df08623eb407686031319054e0138e9c82831b6c3cf82b108fe009c8db895311d6106a00dd0fd02d201b40d5801a823b06940af40958396025208bc5b70ae2378c0ae40e78202008205bc7291bc21ef439384e0815702f4048808680d7024c6a440198622006419880ab07f60fdc09f80e702ca0cbc05b82c702b6053405380a10dba01ac076859d022d01ae080806a819f1e7c158406b87f60fdc09f80e7003202bc03583310156059419780b7058e056c0a680a70646028436e829d07fa0bfc1ef8045019e23fc4838b7912062f1447a894907e21ef43aa87a90de2379431b87bf07b60f7427140cf8d121ac40e780a5047225fc104820d091e3f8c0678140808b0cc40a682d106460cbc09e83eb06be0d2448188bd18e6213c34487f70a960112035c019066202ac1fd83f7027e039c0b2832f016e0b1c0ad814d053a029c168832301421b742ca806b0fa602bc08b80ed0b4a04f41f5811d05fe0f7c1a4884f120622f42a4854b0d1201160e782ed03a6090465084c5008a0f6c1ee8935087d047636e832f0df625f40d581230239045e2e78d43128e240c468855f0ace1de4178868880d704041fd83f7027e039c19780b7058e054c2a09063022e01ac64e4153816e0f7c17f859500320cc405583fb07ee04fc0738165014e0c8c05086dd053a0f0c0a980ed0b4a04f41f58311015e0d24650890305da1a220a9c5cf1f62251c48188d10d120bc42b3401987f60fdc09f80e7065e0b1c3f481b1021a30940a9805b00320efc077c0730441006619783fb07ee02dc050813f014e02ac163815b01ce30943f481530032165402d81b102ca05344f283a10db20ac401388bb01de197c28d8c9d0d6201140528dc3094d03be325877480330b1c612805b0fd2054c08681b104563d1c331806d032a14cc214808304723efc25a801881570cbc1fb80b7027e0fec163815b08860f1c05587e9036230942db81530316016c42d806c81570c4419783fb07ee02dc09f82c702b60f1c0a680a10156169435880a511fa10d407740ab815e0cbc1fd83f7016e04fc14e80a7058e056c0ab8331029a028422780e702ca0c8c09e83eb015623cc47888ef18e630045e28b870eaa379461e829306720c3421f84750b0502ae1f5832f07f60fdc05b813f058e056c0ab8331029a02ac0cc84a30c8902ae1fd80b7014204fc1fb80e7014e0cbc163815b029a05941988157053a0b4405783eb02d6127c09e8447089e0c8c36e83fd01560f0c6508c3d12ea0e5c1cc8955023a0394071833f065625f437a84ab05fe30c40e2841882d70fac09e80af065e0fec1fb80b7027e0a74163815b02ae053407381650dba0de43d58ca1128e0c346398167893e160a073c2c70e161f7c0734157827e)))) (q (q (ReplayFast.packedGroup 6 0x13c05540578142075c18f80af09320ff40b283310b9e02841918753020200841ef8757128e25044a5890311a221d45e288f50d12112c22985cf00ae0bdc2ac8cfe80af1df407190c7108e23140ba805680832b1c09c402982020b2a00dc01b0142029401484f480631fa40d887e1099500a618f8121003200a42ca80a10036029433280ed014e0594191853b00820424189839b06b60d340ae8031009237e41d38e07015e12f4448894709f23854240851107ca1d5465e8ca5085e0bfc2eb81270f3e167c1b140418a76048401485950142006c0528665014e0b9c172815906b60d3402484bd0886010418f816516a61a220acc0a705a60ac409080190052165400d805502b20282090c0a10036048427d412385a60b441588a390539048600d80290142029433280ed0a4a042418f80a702ca0c4c1cd812105ea23e44388551109904862ad8553176e32f2084c01b014a0284359834d009e2a6202ac7e907c62a6400a82c7068a32bc22881a103762812020c2d3021500a6050801b014a13d4188801b014a03b405380a10052006429180410a8604f42d384b51aa1010600c832f01da029c18f8665109a21c44a081650d660d340208f3d0d021a145ae82f906260de41c387e9058e10841f182b0808303042e080491bf205740908471027a03844354029863e006c05080a50cca03b4053816500520104379839703b20bcc43b887110ea2de442689470d1215543d840418052006c02080a0809f0b1c1ae815a80830c7c05286b3069a02bc33280ed014e05941918041009e0154189839b0212086c77983c90217033c0104109863e0c4c2bc80af02ca18d42ab8cbd02ba251c4a0829d074a22045e28d4f02161b5202ac4b5230d013e18f80a702ca21344a08871009e0e6c3d5868305e5013e3f48a990dba33fc25a85cb22cd010618f816502be02bc0528665064604f41d385431e362554455884d11b623344cc804f067216a421f83130526180c8c34029863e006c05280a10d660d3429d8665014e059401486f303b21d544a389030d12110c2e08dbe8053029c168829d0036029405086b3069a057418f832302ca028407680410efa02bc052813d1e3600a2020c2d50efa01547ce85d9018a01040914029863e0b5c16a877d069a02bc05080ed02ca0c8c0148109062605f42b188d1128e16a42eb8cbc82fb0c7c09e82d1053a1df4057853b01da059419180c10b8201246fc8e070696048425e847109020384237858109a231cc2d4410985a20a7416982b102120d320afc3990bb2031447c40418732176402085608247311c2c840df87321764062863a8083235c468887b128e0bec34387b080370c4404480af01da029c09e8543003616640a6804100320a7408080de817b213447f88710179037e18f82d101420594191802107be10e4426831311fe250443887e900f2172c3d8837901720d340eb80bd95d61a22020c0ed027a006c2cc814d0a86040418f80a7014206e41a681d701da059401083df0082072415881cb07361eac4a3890310ea1a242ae8ce880370404076813d0a8602bc05380a100420f7c00d8019008205341e3815f12a602f41254041863e0cbc0b28041069a0d6c03c81cb0b960ac41c3804da346486200dc31f07be0bfc01080ed027a150c05780a701420594191804d078e057c4a9801b069a02f414e82d108720c4c3f481b1058e0d7408680b901be048c1cf819d056102f6107841d187e34fc5da404d863e04f42a180af02ca0c8c2e0804d0372012414e81d1087202f4189404d863e14ec09e8543015e0594191834d03ae013414e82d1087221041898b79230e1a24301844302fa33c2026c31f02ca04f42a1834d03920ac429d80af038a236c4a981cb06260c7c0eb854302ca26641568b5d128e25044818875104a307434489c5089601320e5c7e900f20d1c12a83e308a20b320e4d1a310e2266a0e2c31f02ca30040af8b5d08860c4c08c848904a902262d5897f141a02220dcc34b00833fbc02041af8f3e00820d5c7e9058e0d140d0841c834b1acc35f80a50f0205320d0c1a907da109a0cec841175e2de40f98689039e06d20c7c67504d9003e49b800e831b24dc206411d81ea32ec08e8455053d062e87786d281ef1314419843f01d203da0c0c1d305e505f6238811880671734019417783f604e20b9ca8f02f105a605380ed0a8604f43be80af01420cc41898323074a00640b987c112aa25644ad890311a221d447a880b02d2098c48e814d07762604344832b03a614d20b9c29d074a03b42a1813d0a8e1df405080af06620c4c305860d123a0eec0b981d30d1223fc5e28b63099a059a0b9c5470a8615141918573009a20cc2b780e912aa220407b416d8d7e05320b5c91d151e092c0a641699d86431a05bc0b70c81059e1d287be82bf24045e488ab232a1a220aed0330995055e5e28b63113e10420aac0191f0e012a0a2c35b04160d32094c9c509dd025e1ca835b012e0d32077c543109e0b4404b829c80a7014c39a40e385aa0a5a04cc2bd1ae9025e1a58b1c80d71b040a6404b866a0c4a022c1b10b6e062a00ec07915262e7200dc14d0d7e028200cc3fb07ee0a7400c80a7027e006c18880af00960fac00e835f00d61f7c0b28037800a146200ec01b00960fac1988311015e0fdc1fd813f058e029c00c829d065e) (q (ReplayFast.packedGroup 6 0x2f14405805718721ef4031850102560b540c040cf814e02bc1a685b3002a033a02ac5b300a9005629d875301360c8c013838712a6032418987e9002a2a641a2871b0f7a1efc30183c308a21962071c53b0092381c0898e1523ad032616980270792228c4a987c11eb21efc3388c390d860a1c0eb81d903b901fe1f181b1008a0d1c6604007800a00040538fef053a146416882c70136009c1ea887f062a0c5c0f980e1036a16dc0229193025a3d4a002c3110142001418980a70136001c1228b5f12822f1435e834d070602bc00083cd047e0fac08a4007800a026c1cd80a7000e254c6008027023a0ac43cf82fe800f000405080af000a032404d839b06260cc4053832307a6001c1f5813d18fe382414987bd053a0ac438d81af16ba251c481887518e61e7c17f83df0e5a10ac41a8c3f069a075c34482f30efa0b5c071842d1ef5001e18980af06620f4c05d809b0736029c2bc809f056206bc5ae894710ea220408586030c1635540a686bf069a01fc14e83a509e2059c16880068217045409140c981360e6c19880a70646153c085895512a621d460087550de237943d583510d0620bc17982fb05ae0322085c31302160fac70487bd05621e7c001410b86260cc41e980a518ae1ac4332809b0736029c2a78579013e042c5ae89471206050417f800300c62e147e483d1030a10fc344886503b2074c1284141814e0cc41898579013e033a085c579013e042a08acc7f0f7a14fc14e409f87a6026c19182d3004e34f41e48e0910fe141c10d8359000f001c26640058002027c053811507d6001428c41158142029428c86b3069a1ac40a680af0136048408a829c825300a404d4005815e029c04d800502f23fbc14e409f8002027c0388382824706941a6409f8002028404f80a5015e048c0948518827715ec6f884188253029c050809b004e21fc6a9894710ea2e644cd81cf069a3fbc03bc29d00ee201a091c0a10136008472e81a500be0d3204fc6970d621acc0a6809f06990486013887f02a61a6c403405f858e017a015c31f0055017618f805c823b0c7c1f2400d863e0032084c31f054d03f618f827c81ef0c7c27f40ef863e0e4a05ec31f077902ee18f817e816f0c7c38c40ab863e1c4a04fc5a1058e04741ae81610862012411b8205048d02662e5807880231fa40c4876d0ede14cc0084097a30e01e400e8fa5126e1bf4162850c80ef07cc0da404f8b6614ec03c804f1f4a09ec13a8775126206a403b409396c62f141ea88430f8101fe107807f12620a1404c8012810f1cbc0b8407f827603f426383f5030e065a03dc3cf037d01c611f83cc80bf1b7404382ca80af09740ec838d1f4a224c060807b0d11013e3f480790a763d2c7d2401b8a761482008c2bf0025000600083830142000412286bb029a029c008809700323fbc1f9401186220c7c07681650142000412280110d76053400d831307360b3c020c13900ad006e18f80af0142059400082450dd6004407683310b9e1ea44a588f512822f1435d814d014e0ff41f98fef053a0b440af82cf063e059407683310b9e0fac09c80b68023004400c80a700020fcc1e68fef012d0046188831f000209141e683f3015e03b405380a102ca01044a98011128e21d400d839b0a1e04f403880ee8037028412283f3079a01044a98011128e21d443f83230a1e04f42a18c1b1fde0a741688d4f0e52213c21f867b0251004618f816506463e745af90df00360c4c158850f002204f414e8da1183608c2020c31f02ca0c8c6008c2d004e3e743aa8b5f0dda0ac4189832b0a1e004409e829d0a860b4445585850cf6271200dc7550dda0ce2000c07f0622028400080a509ea0004052801b015e0ff40278019061603b405380a10082024c08e805e81270c7c33281650662173c19183eb027a150c2bb8f1b207a1f0414986af045a2662000c31f009e006400d80af065e059407683310b9e029c7f7810100021d5c1588947188231cc236404f809e01fe188831f0626006c1988165014e03b42e78cbd12822f1408082ff014202bc03f80a500061ac43598cf702ce05341a68837027901fe18f831300360cc40b280a701da173c65e894711a204041ef82ff00420e6c050807f029a0f1c2ce855f00ae05ac0b4407f81da05dc189891d00af0c7c057833102ca0fac03f813c809f0c44027814d0142137c18f801b015e0cc4076804f029a16741e383fd02ca173c05380a100ae0a741688093015615e405d87790a8e15141ae80bd0a0a027c0f986dd0f3e1ea42fa82b0817b0c7c0508165064600843ab89471282252c4818881178a23d43448de11ce2074c07b40bb863e05942af8f3b11a20f7c4a3879f06c102ae18f81650662173c04ac13d0a8602ea049c14d0496028202bc14d00ea092a027c311063e029c00d80ed00ae04e409181650662173c05080af03f602943328041053a1acc1a682c70126013c024816106ba08dc50a8771012a08140e7814100421d5c05e89470aa621d417b40418272010402fca3900020ac202bc31f00ae02940b283310b9e029c05086b3069a0b1c0558093009e01240b0835d046e28543b88c9d040a483c0e78fbf0a36472c26081990562191c3cf805f11e102ae18f816501420cc402b80a50d660d3433285cf0a4a047409e85431a061a0479d40578622029c02b834d1fde) (ReplayFast.packedGroup 6 0x641978009000a001c00c8fef02f1002615882551e0e215c39f8a70800f0c4400f813d014a02bc053809b0056001400c830b00120d6c189834d003a001c0a68477004a03b42cc85431e36040417f80210cda2d744a3894118e6242c1d38bc51a3a309c16a81f700c5009624b8036803b029c002800906b60d3400f80a50056006400080a1008e13d2004c02b004a0024052803506990026015801d003e04f405280a7013610f403c80ed0b96150c01382b1070e002417f80210cda0132013c0430055007601587e9015e029c04d800500320004050807f0562009c4a984fb0fd200748c380310786180c00187c4808f16dc02b81130bda038a018c7e9012d00963f482c7000a006408680b90362009449b402b803e029c052809b02c604f419880af12a6015200fc0050032007c0538145000a00641978030803f029c0028019066202bc04d832f003e03b42e781010042000c1578878803f3a446458515086a007c1ad80d50699007e07a8a39003e0ac2002c311000900460d587e903620d1c3f0801101220952008c93100261a9c3528533042612343b691770e2a032c1b840078a76170402b8df900920d2c28b83e11f2201b40d6814e800b0c1c05780a70136001400880070c6a0ac41698027070e228c4a9802b02de014c0a680470b96125c0768089027a166446a85430186031402e831302120f2404c405d81360ac41c382d30646017405682ff0f62251c4a088d11d9e213c446844d031d011e00280070022029c0158053029a05bc04d82b1004e254c45182d3015e18d40448077027a03b42cc854301be011c18983c91eb238240438d3c808f001404481a700ee130c047809100ba019489c8539008e25ca029c09b0562009c45180af0a7601ec2e5813700c20c4c08483c91eb21c6c15490d08057026c05382b1004e254c451838705a602bc0028011000e18d401580530b96125c25780ed0e2a00b4189810902be0f2461c80999eb23824043cff70d863bea029c0111262026c053802710fe02bc0028007011201dc02980131eee0a744bd880680a703b409e85430136009c46d814d015e166479f8953114618d429984bb020244e417f802106260f2469e8ff7010e401a015c93101360ac40138953114621fc1c380af0d2e19e43a98c3b027a3f7414e83d51cb2201c0728061062610440158c230506014a03dc53b0136009c4a988a3015e01842e08313079238247fb8603188501de1c284970b6e052c2b8868f094203640f04065868e06c43f480730319018629d87e9230e01e426184af026e24c40a34047912e23f4009812f085e043c0828763008d017613386f908fa095a008c30700210106020803480af14ec03040438fd2461c0d880790976130c09b82b9002500460578011000e18d4002809b0646029c05280ed05620b4c01388db1212254c02b8043029a017409e85430b3211dc79f80df02020bfc05680030cda309c0c5884d051209244668669089a0ce202ec4b50af2029c158809b0c6a0174801829c80bb009c4a9887f05a60f540a98d4f05221b5202bc09b004e254c451838705a60c4c0af83c91a7a30e42038c230e660442021c09b070e0b4c052804100120bfc056866d074e251c04c87b080131fa429d86f9001229540d484c3058a04dc32f40418fd212d48b38041095e1c52020c7e9096a459c0a48a5480230044057830701360c4c00280a706460ac416983c9004e19c44a981cf1a7a31a400140378296045a008c007000a10f418382b10136029c05780a5029a009c4a981310fd2125c0088101053a0bfc3e386031e7100461638497068a06c43f48073126e109a004c6f90021001e19880af014e0c8c04d80070d2e001433c800901da173c01b8313073632f44a3894d10ea202c03d829d007a05cc28c403d808203b201bc009015e001c101809b066203b42e78101015a350c4a38881060e0b1c053809b056213040e7845700ed002619880af014e002405780070406029c04d807502020a74056803d07d600da01ec005070a225c192809b18ba23f421a8013025e10bc6b583070aea03041e5401597161d62003c007015e03b418383310136173c05280a7000a0ac41b082d3070e009c2608947129223e44a981cf1232030c7578c5718d20bfc001866d00c63b3c0324007800a029c1018331015e001c004c3130a32026c01383c912a630f404f4007843a029419880af0646026c33c8753002a0d94004813d0f3e0bfc056800319ee19b44aa89531216300448a8de5007a010c00386d30672218c48781bd184e11dc3624009802a0d9405283310646026c2a7857914720a743cf82d105fe02b4001866d001225544a98881109e300448a8de5007a010c00386d30da201644318437037a208c05a8318801319b41688c571bc2018c09d83db06fe001c4a3894910ea213c48c80090da604ac12f839705e5001e6f2803d000d005600a833080ab33dc01f40158562026c0138953014a040417f80031b76054c1ac400780860caa002c311002a1d4c05780a70142026c191800506260e6c0648518800b001405080010fd2001c3f4834d009e05b200ac09b014e02bc0528015053a048428c4015800a000405080a50d6205342d986b3069a02bc053809b002a0ac402a83130736033c01082ff000601745ae8b85128e25044a6890310ea))) (q (ReplayFast.packedGroup 6 0x26c19183df05fe03b42a180a10eae21e471389470e5e1cb430885c7085500c618980af019e059a017c09b07be0ac40a88bb704d100ae04d80030086170429d8313062202bc183801b056225f409a8d1a8053026c00185c1010a01f411380390562069c03b8d57090a3322012c019003f0224001401981360cc4000831100220c4c08080ed0b9e1d5c4a08bc5129623d400c801d813603b419885cf015e04f41f5803d02720ffa00cc09b00220004080831101da0cc42e7875712822f1405d80af0142000c48e816b029a059c35f871b069a35040398052802300440508003010201ec1a6816d002f020429d918700f21474075401181360cc400080ed002e05342ce83c70b9e0c44008829d07fa02bc04a8017029a0284125809b0af20cc400080ed002e05342ce85cf0622004414e83fd015e000c10e805f0202350c17f83df060e251c4a0894b056205444408bc511ea0f545b08cff1bc239c42bd8547110e0244266401780220284191809b0006000407683310b9e0c4414e83fd015e020405982cf027a0fac09c85430012005c6398ccb0afa030423880190116023c35481c71259006604d85430b9e0a74158815101463052008c011029a02840018fef0495004601d800280030c4404d801100320e9414e80af0626000c0008155003a008418382b102a2055c4a08f30803b000c13f80008033000c00090f5060e00da008c05d000100365e6800280030c44008830701360034000801900960a74057831305620f241c080291e6232844a083eb0b4a024a00cc09b0562000419880af06260c2c1ac80291a350036008809b010600040578003001a02d4056802f074a0de41f58ca10f3e13f2006c09b0002032c18982b1001a254c6008030801b02bc18982b1079202ec1988003187a04f4034856b00a50006188809b00020a7405c82b1015e0f540668129001a0fac650837900a9003605c800c8003033419880810132000c06180bf00ea00ec05b8b8b010e08ec01580b10d5a000419480af027a0d7c23883c301c225d2001c311060e0ac400180d30625000e00c813d000603b42a180a502020bfc05782b1003a0a740a888ec803b0344063834d014a007c01a4003815e040400180d1018e0d3415880a5003a0a740a883d503f22eb4197802480330c1c06a830700320344063834d015e0294158810105fe008400180d700820cc206bc323013619b407685cf1a8621e44a4894112322f143698c57049e0da4273857319fd006600c80d1860e034406ac3130562034e080809b015e00840018d5681a3029405085130142029405984f4819f067c2bd40c9804e1cdc083819b086502d60618375016902c605f80c901622a3c10981ee80030a0400040098012060a066c1ff0001032e0db800081930c1400040c784320002062c1030001030e64b8000817f272400040bd97c60002059c0b3000102e68998000816f41ac00040b59fca0002058c3e9000102b65088000814f41f4000409f867a000204ec3ad0001026606d8000812f0c04000409180120cea047c3090001023600480c681170e74000408787560002042c3410001020e1ab800081030d4c000407f8dba006c165407d800200e41fa8ff280e700047bc8073019a01f2015c02b00010116000810101fa06cc0378045126e11647e785f080df034c00040458a5a12242328118808700048d7804312fa0112029c0011ef235040668053017a4192029c06f0eea1db41618053016d01be037853c80f700043f482c7021a07c410f85391bae48cc4988195227101de00080cd1cf2047a039c0f3141a12c2027c0f51806013a034c0fb0001016e7c38000805f00bc00040258002036c0008303075a009201bc00100b6011c1c2806d01ba0c942ba8461006e084c7be8cb104b60732033c48b098e0962032c32b09ca0fe2031c00117c61a348458047026e1a3c346809d01e100de09980bf021e10bc71d898503263b42016c68d21161a3402387e9005a130c0d4803709d601b2030d0ff000101760008385043e011c03680dd1f65016e02388a904cd015e000833d06522f842c983ed0b0d004e00087e906a6070c0d882bf058a01cc21180130322130c08d913901ae45fa02ad0410001014e000897d0e6e23f462e8d411ef2004c06880f8809f000446583e90426020c066909e809b0fcc000808b011a120c231852b099213da024c0010d1a0854347404789b6000200dc53b0e6e068c755801b1c8218c2022c0010a7617047c3835700923f5425e84f3016d010e000853b0b820d5c0248df91a7607442428043019a1e32008c0110001010e4988fd7002500de09b84c3016100c60148f3080570fbc626800101b60c84835400d80020d4c006402781fe0002012c2730001007e000833d00cd0076000833d1c1e0aec23484c91a61006600083530b4a1c02008c497222500261718000800f43d40354001800204fa002c61107b21f02000c0050032001c34b80010136029c18984dd06b61c6c39b873d12620d340428021015e2ed41fa8d57056100060028019000e00240d587e9065e00440d880010fc2013c2db80451382049403480d91262004c0368533058a0204331805b184900260038697000a0064004809b06260e6c26e80a7066e1cdc39e8931069a021401080af176a2a3c1e183eb194100261888005000e) (q (ReplayFast.packedGroup 5 0x1414e80af0e923aa41ea895306ce21e436f8c01122a135482e838917120e2c02c832b049e239c2f585350bb604f4076863500e10016183810101ce026c00082b1015e1d24008803f00060ac4006800701da009c1a6800f000a19cc33a806b00120004080809f0cf2126405380fd0366011403780a901de1344005400f8012027c007849501ea015a003c003004e001c1a6400d82020ac41ef800d01da004c002c0010202000c04d8323007e039c0578749027a150c1b38c1b000a38cc0ea89471292213c48c83690da5004e00083cd001200045a683f2801b039c04d800102020ac40578749001a00466ab8312801b00041e6810100120004055804c80130004052838300b6008c001c24500030c44183809b0006008417f800900220e9400080ed002604f42a180af06260ac40a883811e62355c4a38941109e2234367836a8007000c13f800c8023026c1918013027a00040768015029a16640068003008e004409b8543001202bc18980c9060e018c17f802105621c541c083c91e62346c6ab8143128e250430186110c1e1c6c4688bc5111a04142268065085e0924093836e802b026c0068003008e153403680110a7602bc00483130b820c1c02d84cf0562180c68d86dd00360082009c01f00230c4404d800906260004080802101da0cc42e787a9129623d44a08bc5000602bc05d801d0022119c00a871b02ce10d400940158136000c0068009017600041898101004203b419885cf0f5225045e2894b11ea0074008846718ba3a1435386a50eea181411780508027026c001800100120c4c080802101da0cc42e787a912822f144a588f5003a317402740118136000c00080090626040401080ed0662173c3d48941178a252c47a801d18ba02bc2458c3b19da1c6c0338166801300040048003001a01840238137002227040168715013a004a008c01700130c44191809b000203b419885cf07fa00343a980af002204f41f581390a8608d40048f7311b623c4468829313323c4c3d98033093605ea008c3310136000c00680610af202bc00080ed0b9e077c1838101002a0ac417f8021053a0f546a18879128e250438d872d0e5e22045e28c3b0d4e378405e81f3085602a474a883501d100361888011000203b4012813d003205341e38599001a040404d83a5053a03b42a18313015e028417f802107be00d42eb85d9005246244a3894111a2213c5e2856305ba00c4414808c80530c8c14e80ed0a860cfc195882d006225544a988d1038202342b1400d80320534050800d0495006604d800101da009409e8543062200640088313015e000c021807f005200ac183802e806b) (ReplayFast.packedGroup 2 0x1888001013604040738003062602bc3a48d570a31000e1838003000e01841a6806b013600fc0018101000200240038005015e0a741588ea912a630046ec83790102012404b80a701ee1a2c06284e9205d001e28c810101360c8c0738003007e002400083df0142)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  intro h45 h52 h58 h59 h60 h64 h76 h122 h123 h125
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3328,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z919,Z3990,Z919,Z919⟩,Z1593,Z2381⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3575,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1113 7),Z4071,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1773,(R u52 Z2553 52)⟩,⟨⟨(R u76 Z554 76),Z3776,(R u76 Z554 76),(R u76 Z554 76)⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4135 u45 45),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1973 7),Z2785⟩,⟨⟨(R u7 Z704 7),Z3918,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1485,(R Z2194 u59 59),Z3097⟩⟩,⟨⟨⟨Z35,Z3385,Z35,Z35⟩,⟨(R u52 Z955 52),Z4006,(R u52 Z955 52),(R u52 Z955 52)⟩,Z1635,Z2415⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3614,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1153 71),(R Z4087 u60 60),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1804,(R Z2620 u59 59)⟩,⟨⟨(R u76 Z577 76),Z3817,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1356,Z4151,Z1356,Z1356⟩,Z2022,Z2809⟩,⟨⟨(R Z761 u12 12),Z3935,(R Z761 u12 12),(R Z761 u12 12)⟩,Z1510,Z2251,(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3452,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1003 u116 116),(R Z4039 u45 45),(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R (R Z1687 u105 105) u113 113),(R Z2458 u64 64)⟩,⟨⟨Z421,Z3670,Z421,Z421⟩,⟨Z1200,Z4103,Z1200,Z1200⟩,Z1858,(R u52 Z2666 52)⟩,⟨⟨(R Z628 u69 69),Z3873,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u76 Z1404 76),Z4167,(R u76 Z1404 76),(R u76 Z1404 76)⟩,Z2061,Z2839⟩,⟨⟨(R u1 Z808 1),Z3954,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1533,(R u76 Z2267 76),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3512,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1067 6),Z4055,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1727,Z2486⟩,⟨⟨Z474,Z3722,Z474,Z474⟩,⟨(R u57 Z1235 57),Z4119,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1924 6),Z2755⟩,⟨⟨(R u70 Z670 70),Z3897,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u76 Z1420 76),(R Z2140 u58 58),Z2887⟩,⟨⟨Z878,Z3972,Z878,Z878⟩,Z1559,Z2358,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3337,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z928,Z3994,Z928,Z928⟩,(R Z1611 u64 64),Z2389⟩,⟨⟨(R u71 Z308 71),Z3583,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1122 7),Z4075,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1778,(R Z2566 u58 58)⟩,⟨⟨(R u76 Z560 76),Z3786,(R u76 Z560 76),(R u76 Z560 76)⟩,⟨(R Z1321 u122 122),(R Z4139 u45 45),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1988 71),Z2792⟩,⟨⟨(R u71 Z720 71),(R Z3922 u45 45),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1490,Z2214,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3412,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u52 Z966 52),(R Z4010 u60 60),(R u52 Z966 52),(R u52 Z966 52)⟩,Z1639,Z2420⟩,⟨⟨Z368,Z3619,Z368,Z368⟩,⟨Z1163,Z4091,Z1163,Z1163⟩,Z1826,(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3829,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4155 u60 60),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z2034,Z2815⟩,⟨⟨Z775,Z3940,Z775,Z775⟩,Z1514,Z2255,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3472,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1013,Z4043,Z1013,Z1013⟩,Z1698,Z2464⟩,⟨⟨(R Z443 u12 12),Z3703,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨Z1210,Z4107,Z1210,Z1210⟩,Z1889,Z2701⟩,⟨⟨(R u6 Z641 6),Z3877,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1408,(R u57 Z2078 57),Z2845⟩,⟨⟨(R u65 Z824 65),Z3958,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1538,(R Z2324 u105 105),Z3291⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3524,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1077 6),Z4059,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1736,(R u57 Z2496 57)⟩,⟨⟨(R Z496 u12 12),Z3754,(R Z496 u12 12),(R Z496 u12 12)⟩,⟨Z1275,(R Z4123 u45 45),Z1275,Z1275⟩,(R u70 Z1941 70),Z2762⟩,⟨⟨(R u70 Z677 70),Z3906,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1439,Z2154,Z2899⟩,⟨⟨Z886,Z3976,Z886,Z886⟩,Z1564,Z2362,Z3310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3372,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z937,(R Z3998 u45 45),Z937,Z937⟩,Z1616,Z2401⟩,⟨⟨(R u71 Z312 71),Z3593,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1129 7),Z4079,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1789,(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨(R u76 Z567 76),Z3799,(R u76 Z567 76),(R u76 Z567 76)⟩,⟨Z1339,Z4143,Z1339,Z1339⟩,(R u71 Z1997 71),Z2797⟩,⟨⟨(R u71 Z729 71),Z3926,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1494,(R Z2221 u123 123),(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3422,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z979,Z4014,Z979,Z979⟩,(R u1 Z1650 1),Z2433⟩,⟨⟨(R u1 Z377 1),Z3641,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1176,Z4095,Z1176,Z1176⟩,Z1836,(R u52 Z2650 52)⟩,⟨⟨Z612,Z3837,Z612,Z612⟩,⟨Z1376,(R Z4159 u60 60),Z1376,Z1376⟩,Z2043,Z2823⟩,⟨⟨(R u76 Z784 76),Z3946,(R u76 Z784 76),(R u76 Z784 76)⟩,Z1522,(R u76 Z2259 76),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3488,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1025 u5 5),Z4047,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1707,Z2472⟩,⟨⟨Z453,Z3710,Z453,Z453⟩,⟨(R u57 Z1220 57),Z4111,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1905,(R Z2721 u61 61)⟩,⟨⟨(R u6 Z648 6),Z3881,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1412,Z2118,Z2858⟩,⟨⟨Z847,(R Z3962 u45 45),Z847,Z847⟩,Z1543,Z2342,Z3298⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3563,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1095 70),Z4063,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1746,(R u57 Z2503 57)⟩,⟨⟨(R u76 Z506 76),Z3759,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨Z1283,Z4127,Z1283,Z1283⟩,(R u70 Z1949 70),Z2770⟩,⟨⟨(R u7 Z688 7),Z3910,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1453 u61 61),(R (R Z2166 u105 105) u122 122),(R Z2908 u116 116)⟩,⟨⟨Z896,Z3982,Z896,Z896⟩,Z1570,Z2371,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3378,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z947,Z4002,Z947,Z947⟩,Z1628,Z2411⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3606,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1144 71),Z4083,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1799,(R u52 Z2595 52)⟩,⟨⟨(R u76 Z572 76),Z3806,(R u76 Z572 76),(R u76 Z572 76)⟩,⟨(R Z1346 u59 59),Z4147,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z2004 71),Z2804⟩,⟨⟨Z739,Z3931,Z739,Z739⟩,Z1500,Z2225,(R u125 (R u121 Z3143 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3441,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z999 u116 116),Z4035,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1661,Z2439⟩,⟨⟨(R u65 Z396 65),Z3652,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1191,(R Z4099 u60 60),Z1191,Z1191⟩,(R Z1849 u116 116),(R u52 Z2657 52)⟩,⟨⟨Z619,Z3854,Z619,Z619⟩,⟨(R (R Z1400 u12 12) u60 60),Z4163,(R (R Z1400 u12 12) u60 60),(R (R Z1400 u12 12) u60 60)⟩,Z2051,Z2835⟩,⟨⟨(R u1 Z798 1),Z3950,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1529,Z2263,Z3211⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3501,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1053 u69 69),Z4051,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1720,Z2482⟩,⟨⟨(R u76 Z460 76),Z3716,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨(R u57 Z1229 57),Z4115,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1918 6),(R u125 Z2728 125)⟩,⟨⟨Z656,Z3885,Z656,Z656⟩,Z1416,Z2126,Z2863⟩,⟨⟨Z863,Z3967,Z863,Z863⟩,Z1550,Z2348,Z3302⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3569,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u70 Z1102 70),Z4067,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1757,Z2541⟩,⟨⟨Z513,Z3764,Z513,Z513⟩,⟨(R Z1294 u58 58),Z4131,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1958,Z2780⟩,⟨⟨(R u7 Z697 7),Z3914,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1481,Z2170,(R u57 Z2926 57)⟩,⟨⟨Z907,Z3986,Z907,Z907⟩,Z1584,Z2377,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3331,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z921,Z3991,Z921,Z921⟩,Z1595,Z2382⟩,⟨⟨(R u71 Z301 71),Z3578,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1116 7),Z4072,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1774,(R u52 Z2554 52)⟩,⟨⟨(R u76 Z556 76),Z3778,(R u76 Z556 76),(R u76 Z556 76)⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4136 u45 45),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1976 7),Z2786⟩,⟨⟨(R u7 Z706 7),Z3919,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1486,(R Z2195 u59 59),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3386,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u52 Z958 52),Z4007,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1636,Z2416⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3615,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1155 71),Z4088,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u52 Z1811 52),Z2639⟩,⟨⟨(R u76 Z578 76),Z3823,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1365,Z4152,Z1365,Z1365⟩,Z2025,Z2810⟩,⟨⟨(R u76 Z766 76),Z3936,(R u76 Z766 76),(R u76 Z766 76)⟩,Z1511,Z2252,(R u125 Z3155 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3469,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1004,Z4040,Z1004,Z1004⟩,Z1693,(R Z2459 u64 64)⟩,⟨⟨Z431,Z3689,Z431,Z431⟩,⟨Z1202,(R Z4104 u45 45),Z1202,Z1202⟩,(R (R Z1874 u5 5) u45 45),(R (R u52 Z2668 52) u60 60)⟩,⟨⟨Z633,Z3874,Z633,Z633⟩,Z1405,(R u57 Z2067 57),Z2840⟩,⟨⟨(R u1 Z811 1),Z3955,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1534,(R u76 Z2268 76),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3517,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1069 6),Z4056,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1730,Z2487⟩,⟨⟨Z490,Z3724,Z490,Z490⟩,⟨Z1269,(R Z4120 u60 60),Z1269,Z1269⟩,(R u6 Z1925 6),Z2756⟩,⟨⟨(R u70 Z673 70),Z3901,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u76 Z1421 76),(R Z2141 u58 58),Z2888⟩,⟨⟨Z880,(R Z3973 u60 60),Z880,Z880⟩,Z1561,Z2359,Z3307⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3339,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z929,Z3995,Z929,Z929⟩,(R Z1612 u64 64),Z2390⟩,⟨⟨(R u71 Z309 71),Z3585,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1124 7),Z4076,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1780,Z2586⟩,⟨⟨(R u76 Z563 76),Z3787,(R u76 Z563 76),(R u76 Z563 76)⟩,⟨Z1322,Z4140,Z1322,Z1322⟩,(R u71 Z1991 71),Z2793⟩,⟨⟨(R u71 Z721 71),Z3923,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1491,(R (R Z2217 u105 105) u123 123),(R (R Z3103 u116 116) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3413,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u52 Z969 52),Z4011,(R u52 Z969 52),(R u52 Z969 52)⟩,Z1640,Z2421⟩,⟨⟨(R u1 Z370 1),Z3620,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1167,Z4092,Z1167,Z1167⟩,Z1827,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R (R Z606 u5 5) u45 45),Z3830,(R (R Z606 u5 5) u45 45),(R (R Z606 u5 5) u45 45)⟩,⟨(R Z1373 u123 123),Z4156,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2038,Z2817⟩,⟨⟨(R u76 Z777 76),Z3941,(R u76 Z777 76),(R u76 Z777 76)⟩,Z1518,(R u76 Z2256 76),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z190,Z3473,Z190,Z190⟩,⟨Z1017,Z4044,Z1017,Z1017⟩,Z1701,Z2466⟩,⟨⟨(R u76 Z448 76),Z3706,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨Z1212,Z4108,Z1212,Z1212⟩,Z1895,Z2704⟩,⟨⟨(R u6 Z642 6),Z3878,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u76 Z1409 76),(R u57 Z2080 57),Z2849⟩,⟨⟨(R u65 Z830 65),Z3959,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1539,Z2329,Z3295⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3540,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1086 70),(R Z4060 u60 60),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1741,(R u57 Z2497 57)⟩,⟨⟨(R u76 Z501 76),Z3756,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1277,Z4124,Z1277,Z1277⟩,(R u70 Z1944 70),Z2764⟩,⟨⟨(R u70 Z679 70),Z3907,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1450 u61 61),Z2158,Z2900⟩,⟨⟨Z889,Z3977,Z889,Z889⟩,Z1565,Z2366,Z3311⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3373,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z939,Z3999,Z939,Z939⟩,Z1617,(R Z2404 u45 45)⟩,⟨⟨(R u71 Z313 71),Z3595,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1130 7),Z4080,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1794,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u76 Z568 76),Z3801,(R u76 Z568 76),(R u76 Z568 76)⟩,⟨Z1343,(R Z4144 u60 60),Z1343,Z1343⟩,(R u71 Z2000 71),Z2800⟩,⟨⟨(R u71 Z730 71),Z3927,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1496,(R (R Z2222 u105 105) u123 123),(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨Z88,Z3424,Z88,Z88⟩,⟨Z982,Z4032,Z982,Z982⟩,(R u1 Z1655 1),Z2434⟩,⟨⟨(R u1 Z379 1),Z3642,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1181,Z4096,Z1181,Z1181⟩,Z1838,(R u52 Z2651 52)⟩,⟨⟨Z613,Z3839,Z613,Z613⟩,⟨Z1377,Z4160,Z1377,Z1377⟩,Z2045,Z2824⟩,⟨⟨Z789,Z3947,Z789,Z789⟩,Z1523,Z2260,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3491,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1027 u5 5),Z4048,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1710,Z2473⟩,⟨⟨Z454,Z3712,Z454,Z454⟩,⟨(R u57 Z1223 57),Z4112,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1912 6),(R Z2722 u61 61)⟩,⟨⟨(R u6 Z650 6),Z3882,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u76 Z1413 76),Z2121,Z2859⟩,⟨⟨Z854,Z3963,Z854,Z854⟩,Z1544,Z2343,Z3299⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3564,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1097 70),Z4064,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1748,(R u57 Z2505 57)⟩,⟨⟨(R u76 Z507 76),Z3760,(R u76 Z507 76),(R u76 Z507 76)⟩,⟨(R Z1291 u58 58),Z4128,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1950 70),Z2771⟩,⟨⟨(R u7 Z691 7),Z3911,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1454 u61 61),(R (R Z2167 u105 105) u122 122),Z2909⟩,⟨⟨Z898,Z3983,Z898,Z898⟩,Z1571,Z2372,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3380,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z950,Z4003,Z950,Z950⟩,Z1629,Z2412⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3610,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1146 71),Z4084,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1800,(R u52 Z2601 52)⟩,⟨⟨(R u76 Z574 76),Z3810,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1347 u59 59),Z4148,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2011,Z2806⟩,⟨⟨Z749,Z3932,Z749,Z749⟩,Z1502,Z2228,(R u125 (R u121 Z3144 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3443,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1000 u116 116),Z4036,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R u65 Z1670 65),Z2440⟩,⟨⟨(R u65 Z399 65),Z3653,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1194,Z4100,Z1194,Z1194⟩,(R Z1850 u116 116),(R u52 Z2659 52)⟩,⟨⟨Z622,Z3861,Z622,Z622⟩,⟨(R (R Z1401 u12 12) u60 60),Z4164,(R (R Z1401 u12 12) u60 60),(R (R Z1401 u12 12) u60 60)⟩,Z2054,Z2836⟩,⟨⟨(R u1 Z802 1),Z3951,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1530,(R u76 Z2264 76),Z3231⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3505,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1054 u69 69),Z4052,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1721,Z2483⟩,⟨⟨(R u76 Z463 76),Z3718,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨(R u57 Z1231 57),Z4116,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1920 6),(R Z2749 u113 113)⟩,⟨⟨(R u70 Z661 70),Z3886,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u76 Z1417 76),Z2130,(R u52 Z2865 52)⟩,⟨⟨Z868,Z3968,Z868,Z868⟩,Z1552,(R Z2351 u45 45),Z3303⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3570,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1103 70),(R Z4068 u45 45),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1760,(R u52 Z2545 52)⟩,⟨⟨Z516,Z3765,Z516,Z516⟩,⟨(R Z1295 u58 58),(R Z4132 u45 45),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1965 7),Z2782⟩,⟨⟨(R u7 Z700 7),Z3915,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1482,Z2188,(R u57 Z2927 57)⟩,⟨⟨Z909,Z3987,Z909,Z909⟩,Z1586,Z2378,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3333,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z925,Z3992,Z925,Z925⟩,(R Z1609 u64 64),Z2387⟩,⟨⟨(R u71 Z302 71),Z3579,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1118 7),Z4073,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1775,(R u52 Z2557 52)⟩,⟨⟨(R u76 Z557 76),Z3780,(R u76 Z557 76),(R u76 Z557 76)⟩,⟨(R (R Z1319 u89 89) u122 122),(R (R Z4137 u45 45) u60 60),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1977 7),Z2790⟩,⟨⟨(R u71 Z714 71),Z3920,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1487,(R Z2196 u59 59),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3388,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u52 Z960 52),Z4008,(R u52 Z960 52),(R u52 Z960 52)⟩,Z1637,Z2418⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3616,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1156 71),Z4089,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u52 Z1813 52),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨(R u76 Z579 76),Z3825,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4153,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z2028,Z2811⟩,⟨⟨(R u76 Z771 76),Z3937,(R u76 Z771 76),(R u76 Z771 76)⟩,Z1512,(R u76 Z2253 76),Z3158⟩⟩,⟨⟨⟨Z141,Z3470,Z141,Z141⟩,⟨Z1006,Z4041,Z1006,Z1006⟩,Z1695,(R Z2460 u64 64)⟩,⟨⟨Z440,Z3691,Z440,Z440⟩,⟨Z1204,Z4105,Z1204,Z1204⟩,(R (R Z1876 u5 5) u45 45),(R (R u52 Z2673 52) u60 60)⟩,⟨⟨(R u6 Z635 6),Z3875,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1406,(R u57 Z2072 57),Z2841⟩,⟨⟨Z814,Z3956,Z814,Z814⟩,Z1535,(R u76 Z2269 76),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3519,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1073 6),Z4057,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1731,(R u57 Z2490 57)⟩,⟨⟨Z493,Z3746,Z493,Z493⟩,⟨Z1270,Z4121,Z1270,Z1270⟩,(R u70 Z1935 70),Z2758⟩,⟨⟨(R u70 Z674 70),Z3902,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1428,(R Z2142 u58 58),Z2893⟩,⟨⟨Z882,(R Z3974 u60 60),Z882,Z882⟩,Z1562,Z2360,Z3308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3341,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z931,Z3996,Z931,Z931⟩,(R Z1613 u64 64),Z2392⟩,⟨⟨(R u71 Z310 71),Z3589,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1126 7),Z4077,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1784,(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨(R u76 Z565 76),Z3789,(R u76 Z565 76),(R u76 Z565 76)⟩,⟨Z1328,Z4141,Z1328,Z1328⟩,(R u71 Z1993 71),Z2794⟩,⟨⟨(R u71 Z723 71),Z3924,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1492,(R (R Z2219 u105 105) u123 123),(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3415,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z972,Z4012,Z972,Z972⟩,(R u1 Z1644 1),Z2430⟩,⟨⟨(R u1 Z373 1),Z3623,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1168,(R Z4093 u45 45),Z1168,Z1168⟩,Z1829,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z607,Z3833,Z607,Z607⟩,⟨(R (R Z1374 u89 89) u123 123),Z4157,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2039,Z2820⟩,⟨⟨(R u76 Z778 76),Z3942,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1519,Z2257,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3481,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1019,(R Z4045 u60 60),Z1019,Z1019⟩,Z1704,Z2470⟩,⟨⟨(R u76 Z450 76),Z3707,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨Z1213,Z4109,Z1213,Z1213⟩,(R Z1900 u69 69),Z2707⟩,⟨⟨(R u6 Z644 6),Z3879,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1410,(R Z2086 u45 45),Z2850⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3960,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1540,Z2340,Z3296⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3545,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1089 70),Z4061,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1742,(R u57 Z2499 57)⟩,⟨⟨(R u76 Z503 76),Z3757,(R u76 Z503 76),(R u76 Z503 76)⟩,⟨Z1280,Z4125,Z1280,Z1280⟩,(R u70 Z1946 70),Z2767⟩,⟨⟨Z682,Z3908,Z682,Z682⟩,(R Z1451 u61 61),Z2161,(R Z2906 u116 116)⟩,⟨⟨Z892,Z3978,Z892,Z892⟩,Z1566,Z2368,Z3313⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3375,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z942,Z4000,Z942,Z942⟩,Z1626,Z2409⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3596,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1132,(R Z4081 u45 45),Z1132,Z1132⟩,Z1795,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u76 Z570 76),Z3803,(R u76 Z570 76),(R u76 Z570 76)⟩,⟨(R Z1344 u59 59),Z4145,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z2002 71),Z2801⟩,⟨⟨(R u71 Z732 71),Z3928,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1497,Z2223,(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3425,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z988,Z4033,Z988,Z988⟩,(R u1 Z1656 1),Z2435⟩,⟨⟨(R u1 Z383 1),Z3645,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1186,Z4097,Z1186,Z1186⟩,(R Z1846 u116 116),(R u52 Z2653 52)⟩,⟨⟨Z616,Z3840,Z616,Z616⟩,⟨Z1380,Z4161,Z1380,Z1380⟩,Z2048,Z2829⟩,⟨⟨Z792,Z3948,Z792,Z792⟩,Z1525,Z2261,Z3199⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3495,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1043,Z4049,Z1043,Z1043⟩,Z1715,Z2476⟩,⟨⟨Z457,Z3713,Z457,Z457⟩,⟨(R u57 Z1225 57),Z4113,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1914 6),(R Z2724 u61 61)⟩,⟨⟨(R u6 Z651 6),Z3883,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1414,Z2122,(R u52 Z2860 52)⟩,⟨⟨Z856,Z3964,Z856,Z856⟩,Z1547,Z2345,Z3300⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3566,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u70 Z1099 70),Z4065,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1751,(R u57 Z2506 57)⟩,⟨⟨(R u76 Z510 76),Z3762,(R u76 Z510 76),(R u76 Z510 76)⟩,⟨(R Z1292 u58 58),(R Z4129 u60 60),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1951 70),Z2776⟩,⟨⟨(R u7 Z694 7),Z3912,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u125 Z1458 125),(R (R Z2168 u105 105) u122 122),(R Z2910 u116 116)⟩,⟨⟨Z900,Z3984,Z900,Z900⟩,Z1572,Z2374,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3382,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z951,Z4004,Z951,Z951⟩,Z1633,Z2413⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3611,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1148 71),Z4085,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1801,Z2606⟩,⟨⟨(R u76 Z575 76),Z3811,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1348 u59 59),Z4149,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2016,Z2807⟩,⟨⟨Z755,(R Z3933 u60 60),Z755,Z755⟩,Z1508,Z2234,(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3445,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1001 u116 116),Z4037,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R u65 Z1673 65),Z2448⟩,⟨⟨(R u65 Z405 65),Z3654,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1196,Z4101,Z1196,Z1196⟩,(R Z1851 u116 116),(R u52 Z2660 52)⟩,⟨⟨Z625,Z3866,Z625,Z625⟩,⟨Z1402,(R Z4165 u60 60),Z1402,Z1402⟩,Z2059,Z2837⟩,⟨⟨(R u1 Z804 1),Z3952,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1531,(R u76 Z2265 76),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3509,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1057,Z4053,Z1057,Z1057⟩,Z1722,Z2484⟩,⟨⟨Z466,Z3719,Z466,Z466⟩,⟨(R u57 Z1232 57),Z4117,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1921 6),Z2753⟩,⟨⟨(R u70 Z664 70),Z3895,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u76 Z1418 76),Z2132,(R u52 Z2872 52)⟩,⟨⟨Z873,Z3969,Z873,Z873⟩,Z1553,Z2356,Z3304⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3572,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1105,Z4069,Z1105,Z1105⟩,Z1763,Z2547⟩,⟨⟨Z519,Z3767,Z519,Z519⟩,⟨Z1306,(R Z4133 u45 45),Z1306,Z1306⟩,(R u7 Z1967 7),Z2783⟩,⟨⟨(R u7 Z701 7),Z3916,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1483,(R Z2191 u59 59),(R u57 Z2928 57)⟩,⟨⟨Z913,Z3988,Z913,Z913⟩,Z1587,Z2379,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3335,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z926,Z3993,Z926,Z926⟩,(R Z1610 u64 64),Z2388⟩,⟨⟨(R u71 Z303 71),Z3581,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1120 7),(R Z4074 u60 60),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1777,Z2560⟩,⟨⟨(R u76 Z559 76),Z3782,(R u76 Z559 76),(R u76 Z559 76)⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z4138 u45 45),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u7 Z1978 7),Z2791⟩,⟨⟨(R u71 Z717 71),(R Z3921 u45 45),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1488,Z2201,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3390,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u52 Z964 52),(R Z4009 u60 60),(R u52 Z964 52),(R u52 Z964 52)⟩,Z1638,Z2419⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3618,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1158,Z4090,Z1158,Z1158⟩,Z1821,(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨Z580,Z3827,Z580,Z580⟩,⟨(R (R Z1371 u89 89) u123 123),Z4154,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z2033,Z2814⟩,⟨⟨(R u76 Z772 76),Z3938,(R u76 Z772 76),(R u76 Z772 76)⟩,Z1513,Z2254,Z3178⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3471,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1009,Z4042,Z1009,Z1009⟩,Z1696,(R Z2461 u64 64)⟩,⟨⟨(R Z442 u12 12),Z3696,(R Z442 u12 12),(R Z442 u12 12)⟩,⟨Z1207,Z4106,Z1207,Z1207⟩,Z1880,Z2700⟩,⟨⟨(R u6 Z638 6),Z3876,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u76 Z1407 76),(R u57 Z2074 57),Z2844⟩,⟨⟨(R u65 Z821 65),Z3957,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1536,(R u125 Z2305 125),Z3245⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3522,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1076 6),Z4058,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1733,(R u57 Z2493 57)⟩,⟨⟨(R Z495 u12 12),Z3749,(R Z495 u12 12),(R Z495 u12 12)⟩,⟨Z1271,Z4122,Z1271,Z1271⟩,(R u70 Z1938 70),Z2761⟩,⟨⟨(R u70 Z676 70),Z3905,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1433,(R Z2143 u58 58),Z2895⟩,⟨⟨Z884,Z3975,Z884,Z884⟩,Z1563,Z2361,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3352,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z933,(R Z3997 u45 45),Z933,Z933⟩,Z1615,Z2399⟩,⟨⟨(R u71 Z311 71),Z3591,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1127 7),Z4078,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1786,(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨(R u76 Z566 76),Z3794,(R u76 Z566 76),(R u76 Z566 76)⟩,⟨Z1330,Z4142,Z1330,Z1330⟩,(R u71 Z1994 71),Z2796⟩,⟨⟨(R u71 Z726 71),Z3925,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1493,(R (R Z2220 u105 105) u123 123),(R u125 (R u121 Z3132 121) 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3417,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z978,Z4013,Z978,Z978⟩,(R u1 Z1647 1),Z2432⟩,⟨⟨(R u1 Z376 1),Z3632,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1174,Z4094,Z1174,Z1174⟩,Z1830,(R u52 Z2648 52)⟩,⟨⟨Z610,Z3835,Z610,Z610⟩,⟨Z1375,Z4158,Z1375,Z1375⟩,Z2042,Z2821⟩,⟨⟨Z781,Z3945,Z781,Z781⟩,Z1520,(R u76 Z2258 76),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3486,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1022,Z4046,Z1022,Z1022⟩,Z1705,Z2471⟩,⟨⟨(R u76 Z451 76),Z3708,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨Z1215,(R Z4110 u60 60),Z1215,Z1215⟩,(R Z1901 u69 69),Z2713⟩,⟨⟨(R u6 Z647 6),Z3880,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u76 Z1411 76),Z2117,Z2856⟩,⟨⟨Z845,(R Z3961 u45 45),Z845,Z845⟩,Z1541,Z2341,Z3297⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3546,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1091 70),Z4062,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1744,(R u57 Z2502 57)⟩,⟨⟨(R u76 Z504 76),Z3758,(R u76 Z504 76),(R u76 Z504 76)⟩,⟨Z1281,Z4126,Z1281,Z1281⟩,(R u70 Z1947 70),Z2768⟩,⟨⟨Z686,Z3909,Z686,Z686⟩,(R Z1452 u61 61),(R (R Z2164 u105 105) u122 122),(R Z2907 u116 116)⟩,⟨⟨Z894,Z3981,Z894,Z894⟩,Z1567,Z2369,Z3314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3376,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z945,Z4001,Z945,Z945⟩,Z1627,Z2410⟩,⟨⟨Z315,Z3602,Z315,Z315⟩,⟨(R u71 Z1142 71),Z4082,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1798,Z2594⟩,⟨⟨(R u76 Z571 76),Z3805,(R u76 Z571 76),(R u76 Z571 76)⟩,⟨(R Z1345 u59 59),Z4146,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z2003 71),Z2803⟩,⟨⟨Z735,Z3929,Z735,Z735⟩,Z1499,Z2224,(R u125 (R u121 Z3142 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3427,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z998,Z4034,Z998,Z998⟩,(R u1 Z1658 1),Z2436⟩,⟨⟨(R u1 Z386 1),Z3651,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1187,Z4098,Z1187,Z1187⟩,(R Z1848 u116 116),(R u52 Z2654 52)⟩,⟨⟨Z618,Z3841,Z618,Z618⟩,⟨Z1386,(R Z4162 u60 60),Z1386,Z1386⟩,Z2049,Z2833⟩,⟨⟨(R u1 Z795 1),Z3949,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1526,(R u76 Z2262 76),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3498,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1051 u69 69),Z4050,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1716,Z2478⟩,⟨⟨(R u76 Z459 76),Z3715,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨(R u57 Z1226 57),(R Z4114 u45 45),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1915 6),(R Z2726 u61 61)⟩,⟨⟨(R u6 Z653 6),Z3884,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u76 Z1415 76),Z2124,Z2862⟩,⟨⟨Z860,Z3965,Z860,Z860⟩,Z1549,Z2346,Z3301⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3568,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u70 Z1100 70),Z4066,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1754,Z2511⟩,⟨⟨Z512,Z3763,Z512,Z512⟩,⟨(R Z1293 u58 58),Z4130,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1952,Z2779⟩,⟨⟨(R u7 Z695 7),Z3913,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1475 u89 89),(R Z2169 u122 122),(R Z2911 u116 116)⟩,⟨⟨Z903,Z3985,Z903,Z903⟩,Z1579,Z2376,Z3320⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3384,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z952,Z4005,Z952,Z952⟩,Z1634,Z2414⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3613,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1152 71),Z4086,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u52 Z1802 52),Z2607⟩,⟨⟨(R u76 Z576 76),Z3816,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1353,(R Z4150 u60 60),Z1353,Z1353⟩,Z2019,Z2808⟩,⟨⟨(R Z760 u12 12),(R Z3934 u60 60),(R Z760 u12 12),(R Z760 u12 12)⟩,Z1509,Z2250,(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3446,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1002 u116 116),Z4038,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R u65 Z1679 65),(R Z2456 u64 64)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3661,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1198,Z4102,Z1198,Z1198⟩,Z1852,(R u52 Z2663 52)⟩,⟨⟨(R Z627 u69 69),Z3868,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1403,(R Z4166 u60 60),Z1403,Z1403⟩,Z2060,Z2838⟩,⟨⟨(R u1 Z806 1),Z3953,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1532,Z2266,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3510,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1063 6),(R Z4054 u45 45),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1725,Z2485⟩,⟨⟨Z472,Z3721,Z472,Z472⟩,⟨(R u57 Z1234 57),Z4118,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1923 6),Z2754⟩,⟨⟨(R u70 Z667 70),Z3896,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1419,(R Z2138 u58 58),(R Z2883 u64 64)⟩,⟨⟨Z875,Z3971,Z875,Z875⟩,Z1555,Z2357,Z3305⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3574,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1110,Z4070,Z1110,Z1110⟩,Z1769,Z2548⟩,⟨⟨Z526,Z3775,Z526,Z526⟩,⟨Z1312,(R Z4134 u45 45),Z1312,Z1312⟩,(R u7 Z1968 7),Z2784⟩,⟨⟨(R u7 Z703 7),Z3917,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1484,(R Z2193 u59 59),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z916,Z3989,Z916,Z916⟩,Z1590,Z2380,Z3327⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
