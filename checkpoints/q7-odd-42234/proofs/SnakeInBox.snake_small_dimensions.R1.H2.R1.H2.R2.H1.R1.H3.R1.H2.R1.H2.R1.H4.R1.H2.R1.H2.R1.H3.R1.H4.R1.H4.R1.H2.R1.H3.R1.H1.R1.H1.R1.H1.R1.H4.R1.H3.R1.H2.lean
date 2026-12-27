import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1941613) (lf 155655) (lf 155655)) (node (lf 11208532131) (lf 3539287) (lf 11208532131) (lf 11208532131)) (node (lf 95507501207548606221221916) (lf 125358687682646) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 12544200348022960848916)) (node (node (lf 1695889) (lf 679987) (lf 1695889) (lf 1695889)) (node (lf 828759099802157192) (lf 3506559) (lf 828759099802157192) (lf 828759099802157192)) (lf 106115691389105) (lf 136904298930377)) (node (node (lf 87421443301523) (lf 3219847) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452267) (lf 15435874311) (lf 16040452267) (lf 16040452267)) (lf 98530627489893313900199942) (lf 123710025195679)) (node (node (lf 14832345243) (lf 3457321) (lf 14832345243) (lf 14832345243)) (node (lf 4362543129) (lf 123156577386536) (lf 4362543129) (lf 4362543129)) (lf 13758980293) (lf 7315693637))) (node (node (node (lf 172037) (lf 130307900350637) (lf 172037) (lf 172037)) (node (lf 125906229436579) (lf 3260771) (lf 125906229436579) (lf 125906229436579)) (node (lf 139101174472861) (lf 136354475212896) (lf 139101174472861) (lf 139101174472861)) (lf 47834326425623)) (node (node (lf 1712273) (lf 2072701) (lf 1712273) (lf 1712273)) (node (lf 102816082649251) (lf 12885991488) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933595480224) (lf 999920078253801626)) (node (node (lf 101715094462613) (lf 3178765) (lf 101715094462613) (lf 101715094462613)) (node (lf 106114751783081) (lf 12482723857) (lf 106114751783081) (lf 106114751783081)) (lf 48933166964805) (lf 53332690051153)) (node (node (lf 4228112407) (lf 3359031) (lf 4228112407) (lf 4228112407)) (node (lf 106115288703129) (lf 128654940913716) (lf 106115288703129) (lf 106115288703129)) (lf 6375989323) (lf 56631493189671))) (node (node (node (lf 1122313) (lf 7449927759) (lf 1122313) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 3375473) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8523358271) (lf 139654620758136) (lf 8523358271) (lf 8523358271)) (lf 53332287348809)) (node (node (lf 46730922074131) (lf 2089087) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094009381) (lf 15704563818) (lf 4094009381) (lf 4094009381)) (lf 1613893) (lf 139103322218715)) (node (node (lf 1269787) (lf 3178773) (lf 1269787) (lf 1269787)) (node (lf 33538661834773) (lf 15435874321) (lf 33538661834773) (lf 33538661834773)) (lf 1663051) (lf 123710025179297)) (node (node (lf 35736342749209) (lf 3440961) (lf 35736342749209) (lf 35736342749209)) (node (lf 11584834534455804051498) (lf 109964048269376) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1712209) (lf 8121016361))) (node (node (node (lf 1679505) (lf 1144045712696983726) (lf 1679505) (lf 1679505)) (node (lf 3288670245) (lf 3506553) (lf 3288670245) (lf 3288670245)) (lf 140200551866543) (lf 123709622509781)) (node (node (lf 117110136316053) (lf 141304359002337) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719399) (lf 12482723847) (lf 3288719399) (lf 3288719399)) (lf 117111747322053) (lf 9298167940976811344028)) (node (node (lf 981886983952629915) (lf 3277083) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3825623063) (lf 117657945423896) (lf 3825623063) (lf 3825623063)) (lf 981897982156300482) (lf 6913040483)) (node (node (lf 123708011454617) (lf 3342667) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738222026805) (lf 126457259802696) (lf 35738222026805) (lf 35738222026805)) (lf 5839167571) (lf 59930565173291)))) (node (node (node (node (lf 548883) (lf 7315742765) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 3211615) (lf 1351717) (lf 1351717)) (node (lf 106115557187757) (lf 138552827412566) (lf 106115557187757) (lf 106115557187757)) (lf 121510330671253)) (node (node (lf 1433759) (lf 2040023) (lf 1433759) (lf 1433759)) (node (lf 32438747488291) (lf 1187845) (lf 32438747488291) (lf 32438747488291)) (lf 141300197744801) (lf 9150593986187843240136)) (node (node (lf 963853893275631750) (lf 3293443) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8781505959783715651750) (lf 16643981319) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127007083520195) (lf 122610245099727)) (node (node (lf 12684861589) (lf 3260715) (lf 12684861589) (lf 12684861589)) (node (lf 8120639513) (lf 136350717116456) (lf 8120639513) (lf 8120639513)) (lf 14832771277) (lf 15839568068))) (node (node (node (lf 1220741) (lf 139104127590573) (lf 1220741) (lf 1220741)) (node (lf 125906229502117) (lf 3457381) (lf 125906229502117) (lf 125906229502117)) (node (lf 9298023808194401697964) (lf 128658162139236) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 12617969311018801217558)) (node (node (lf 3422724115) (lf 208915598639164) (lf 3422724115) (lf 3422724115)) (node (lf 837765199746654370) (lf 14228168788) (lf 837765199746654370) (lf 837765199746654370)) (lf 4765294659) (lf 53332555767885)) (node (node (lf 88520954912905) (lf 3293453) (lf 88520954912905) (lf 88520954912905)) (node (lf 864788446912512144) (lf 13422362641) (lf 864788446912512144) (lf 864788446912512144)) (lf 99135164195684672269221896) (lf 53332555735073)) (node (node (lf 10805829787) (lf 3522871) (lf 10805829787) (lf 10805829787)) (node (lf 136901614280857) (lf 105565599039546) (lf 136901614280857) (lf 136901614280857)) (lf 100949364644900102929465414) (lf 16040911015))) (node (node (node (lf 110512261243017) (lf 69826438324327) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005338427555) (lf 3359091) (lf 127005338427555) (lf 127005338427555)) (lf 4228341791) (lf 48934106505241)) (node (node (lf 46732801155093) (lf 210015244501054) (lf 46732801155093) (lf 46732801155093)) (node (lf 11611234469) (lf 16912523388) (lf 11611234469) (lf 11611234469)) (lf 46734412161093) (lf 121510733455517)) (node (node (lf 87421711769747) (lf 3293461) (lf 87421711769747) (lf 87421711769747)) (node (lf 11363464596172608782372) (lf 16643981329) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 58829174300739) (lf 141302345474265)) (node (node (lf 53330676293661) (lf 3490115) (lf 53330676293661) (lf 53330676293661)) (node (lf 11584834533905444192282) (lf 123158187999296) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 53331750395977) (lf 827433))) (node (node (node (lf 918828892453732484) (lf 909421) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716168335525) (lf 3375485) (lf 101716168335525) (lf 101716168335525)) (lf 1581121) (lf 123709622509769)) (node (node (lf 7822230218758660702340) (lf 141304358772929) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228243499) (lf 13422362631) (lf 4228243499) (lf 4228243499)) (lf 7822338331541218279556) (lf 53332690001999)) (node (node (lf 1946378261) (lf 3244321) (lf 1946378261) (lf 1946378261)) (node (lf 4228177943) (lf 126454038577176) (lf 4228177943) (lf 4228177943)) (lf 1679437) (lf 7181492323)) (node (node (lf 8265006124671624741008) (lf 3211601) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 33539064504365) (lf 139651399532616) (lf 33539064504365) (lf 33539064504365)) (lf 5839151123) (lf 13355938164705535475754)))) (node (node (node (node (lf 1335431) (lf 8389501029) (lf 1335431) (lf 1335431)) (node (lf 55528894308389) (lf 3375457) (lf 55528894308389) (lf 55528894308389)) (node (lf 103916399665309) (lf 15436824678) (lf 103916399665309) (lf 103916399665309)) (lf 120960574849172)) (node (node (lf 1187857) (lf 139654621610198) (lf 1187857) (lf 1187857)) (node (lf 10994736874783114616866) (lf 10201636888) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115557105825) (lf 9150593986187843141784)) (node (node (lf 18143619768341) (lf 3449251) (lf 18143619768341) (lf 18143619768341)) (node (lf 3288719401) (lf 17046683655) (lf 3288719401) (lf 3288719401)) (lf 127007486173379) (lf 140202699612319)) (node (node (lf 1302559) (lf 3178801) (lf 1302559) (lf 1302559)) (node (lf 31339638497305) (lf 105565196386356) (lf 31339638497305) (lf 31339638497305)) (lf 15906611405) (lf 129757741613220))) (node (node (node (lf 73735) (lf 1135037413930401964) (lf 73735) (lf 73735)) (node (lf 8412526040113556504708) (lf 3457383) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9298023808193998979228) (lf 128658296356966) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 14967054551)) (node (node (lf 5570256915) (lf 141304224653501) (lf 5570256915) (lf 5570256915)) (node (lf 1417261) (lf 1785989) (lf 1417261) (lf 1417261)) (lf 5033746499) (lf 68725987057693)) (node (node (lf 119309428007061) (lf 3244303) (lf 119309428007061) (lf 119309428007061)) (node (lf 3557187619) (lf 14362001425) (lf 3557187619) (lf 3557187619)) (lf 119310502125705) (lf 12986944728738332016672)) (node (node (lf 10671579287) (lf 3522875) (lf 10671579287) (lf 10671579287)) (node (lf 136901614182553) (lf 14631256122) (lf 136901614182553) (lf 136901614182553)) (lf 16040730831) (lf 843877))) (node (node (node (lf 237585) (lf 69826438291503) (lf 237585) (lf 237585)) (node (lf 1035923583015338118) (lf 3506547) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 8523341871) (lf 53332287332377)) (node (node (lf 86321931657363) (lf 17249067247) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685025453) (lf 1105937) (lf 12685025453) (lf 12685025453)) (lf 97926681079912863791333380) (lf 139103322218709)) (node (node (lf 120407060603027) (lf 3375385) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464596172608667668) (lf 17046683665) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129206509478091) (lf 141302345441441)) (node (node (lf 87046201075363972919820304) (lf 3162439) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 105015911211163) (lf 136352327729216) (lf 105015911211163) (lf 105015911211163)) (lf 101553310987325458780586000) (lf 991305))) (node (node (node (lf 385031) (lf 7449747505) (lf 385031) (lf 385031)) (node (lf 101716705222821) (lf 3473789) (lf 101716705222821) (lf 101716705222821)) (lf 35738356228129) (lf 119311441666201)) (node (node (lf 1677910035) (lf 141303956119745) (lf 1677910035) (lf 1677910035)) (node (lf 7449600047) (lf 14362001415) (lf 7449600047) (lf 7449600047)) (lf 8412670172896167501956) (lf 69825498701855)) (node (node (lf 4093911069) (lf 3391779) (lf 4093911069) (lf 4093911069)) (node (lf 1396149973103722518) (lf 139648178307096) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 5436448837) (lf 7181459491)) (node (node (lf 3422855203) (lf 3424597) (lf 3422855203) (lf 3422855203)) (node (lf 68723570860061) (lf 125358553464916) (lf 68723570860061) (lf 68723570860061)) (lf 51132995625029) (lf 131407546245323)))) (node (node (node (node (lf 1597603) (lf 68726792429645) (lf 1597603) (lf 1597603)) (node (lf 99517145063587) (lf 3514795) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115557138605) (lf 17047437438) (lf 106115557138605) (lf 106115557138605)) (lf 48934106587159)) (node (node (lf 663569) (lf 17249018041) (lf 663569) (lf 663569)) (node (lf 129204361732267) (lf 12080685108) (lf 129204361732267) (lf 129204361732267)) (lf 141300197630113) (lf 122610245001371)) (node (node (lf 84628054252200188107210760) (lf 3383707) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4362477609) (lf 11274616849) (lf 4362477609) (lf 4362477609)) (lf 8486466157489772093574) (lf 9371954918370892693662)) (node (node (lf 6375612447) (lf 3424565) (lf 6375612447) (lf 6375612447)) (node (lf 66524816023593) (lf 14631206964) (lf 66524816023593) (lf 66524816023593)) (lf 5436465223) (lf 7449927719))) (node (node (node (lf 1122439) (lf 8523735147) (lf 1122439) (lf 1122439)) (node (lf 6912548903) (lf 3391851) (lf 6912548903) (lf 6912548903)) (node (lf 35738356244511) (lf 136355146301546) (lf 35738356244511) (lf 35738356244511)) (lf 53332287348821)) (node (node (lf 10403111059) (lf 140754468831420) (lf 10403111059) (lf 10403111059)) (node (lf 7315234859) (lf 15301910628) (lf 7315234859) (lf 7315234859)) (lf 13356277955) (lf 12839492374438441746460)) (node (node (lf 7969822190145161576596) (lf 3358995) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 417811) (lf 15033171985) (lf 417811) (lf 417811)) (lf 936859236700815496) (lf 141302345490653)) (node (node (lf 14966579351) (lf 3277119) (lf 14966579351) (lf 14966579351)) (node (lf 1116994424494424216) (lf 128655343566906) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 14966972615) (lf 991335))) (node (node (node (lf 630829) (lf 140203773485263) (lf 630829) (lf 630829)) (node (lf 2751782949) (lf 3408249) (lf 2751782949) (lf 2751782949)) (lf 106115691405471) (lf 66526963769417)) (node (node (lf 117108525670547) (lf 17114718399) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906349229) (lf 11274616839) (lf 15906349229) (lf 15906349229)) (lf 125907571876035) (lf 139103053717709)) (node (node (lf 120409073901723) (lf 3522841) (lf 120409073901723) (lf 120409073901723)) (node (lf 103366442524820) (lf 102264782405656) (lf 103366442524820) (lf 103366442524820)) (lf 120410416439491) (lf 9445746397716005191840)) (node (node (lf 123708011454623) (lf 3424585) (lf 123708011454623) (lf 123708011454623)) (node (lf 855787295844155546) (lf 117661166649416) (lf 855787295844155546) (lf 855787295844155546)) (lf 123709085556937) (lf 13282196221107966115880))) (node (node (node (lf 647215) (lf 663601) (lf 647215) (lf 647215)) (node (lf 828759099802173604) (lf 3383707) (lf 828759099802173604) (lf 828759099802173604)) (lf 11806208975238779568160) (lf 123709622493337)) (node (node (lf 5838675991) (lf 1157564758855778496) (lf 5838675991) (lf 5838675991)) (node (lf 12819243183) (lf 15033171975) (lf 12819243183) (lf 12819243183)) (lf 56630687899719) (lf 12913288357932668928030)) (node (node (lf 6241624093) (lf 3162407) (lf 6241624093) (lf 6241624093)) (node (lf 3825639465) (lf 109962437656616) (lf 3825639465) (lf 3825639465)) (lf 7315497029) (lf 6778806309)) (node (node (lf 6644097059) (lf 3359063) (lf 6644097059) (lf 6644097059)) (node (lf 68723839311917) (lf 138552693194836) (lf 68723839311917) (lf 68723839311917)) (lf 51132995510293) (lf 130857723322538))))) (node (node (node (node (node (lf 286727) (lf 7315742821) (lf 286727) (lf 286727)) (node (lf 11476967587) (lf 3178845) (lf 11476967587) (lf 11476967587)) (node (lf 95509714830349899919622172) (lf 126458199326806) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 12544200349672429617172)) (node (node (lf 1302663) (lf 203416228479026) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 3539327) (lf 1400875) (lf 1400875)) (lf 106115691389089) (lf 123709622395033)) (node (node (lf 118207768879251) (lf 3227907) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226791) (lf 15436144742) (lf 12819226791) (lf 12819226791)) (lf 98531217785703672605851654) (lf 123710025162911)) (node (node (lf 10805813397) (lf 3162411) (lf 10805813397) (lf 10805813397)) (node (lf 8120705081) (lf 125355600674856) (lf 8120705081) (lf 8120705081)) (lf 14832738507) (lf 7315693605))) (node (node (node (lf 303109) (lf 139104127639757) (lf 303109) (lf 303109)) (node (lf 99517413531813) (lf 3309923) (lf 99517413531813) (lf 99517413531813)) (node (lf 139100905971885) (lf 138553498501216) (lf 139100905971885) (lf 139100905971885)) (lf 52232641372183)) (node (node (lf 1204243) (lf 68726792364093) (lf 1204243) (lf 1204243)) (node (lf 129204361715875) (lf 13422362629) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933327044768) (lf 120960977551514)) (node (node (lf 119307280507029) (lf 3195149) (lf 119307280507029) (lf 119307280507029)) (node (lf 106114751766697) (lf 12483436602) (lf 106114751766697) (lf 106114751766697)) (lf 40136939708425) (lf 53332690051105)) (node (node (lf 6375596055) (lf 3408183) (lf 6375596055) (lf 6375596055)) (node (lf 136902151184565) (lf 136351522422836) (lf 136902151184565) (lf 136902151184565)) (lf 6375989319) (lf 61029808136231))) (node (node (node (lf 40134926082057) (lf 7449927727) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218610196643) (lf 3408241) (lf 96218610196643) (lf 96218610196643)) (node (lf 69823350956079) (lf 139654889193596) (lf 69823350956079) (lf 69823350956079)) (lf 66526963769431)) (node (node (lf 46732801122323) (lf 69826438225983) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315234853) (lf 16643981317) (lf 7315234853) (lf 7315234853)) (lf 46734143692867) (lf 123709890977949)) (node (node (lf 32437673631771) (lf 3195157) (lf 32437673631771) (lf 32437673631771)) (node (lf 33538930286629) (lf 15436226662) (lf 33538930286629) (lf 33538930286629)) (lf 43435877294147) (lf 141302345490641)) (node (node (lf 53328528793625) (lf 3522881) (lf 53328528793625) (lf 53328528793625)) (node (lf 11584834534455804051482) (lf 116561118134336) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 53331750412361) (lf 6912811049))) (node (node (node (lf 1417373) (lf 1076488969238724782) (lf 1417373) (lf 1417373)) (node (lf 3825541157) (lf 3539321) (lf 3825541157) (lf 3825541157)) (lf 140200551866527) (lf 119311441764553)) (node (node (lf 117110136348821) (lf 141304359002305) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228259887) (lf 12483354682) (lf 4228259887) (lf 4228259887)) (lf 125907840344261) (lf 9298154428528259072156)) (node (node (lf 981886983818403986) (lf 3522847) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4228325399) (lf 14630977560) (lf 4228325399) (lf 4228325399)) (lf 1053955576194228418) (lf 7181475939)) (node (node (lf 7084274890716363292816) (lf 3391821) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 35738222026797) (lf 128656283091016) (lf 35738222026797) (lf 35738222026797)) (lf 5704933443) (lf 59930564976683)))) (node (node (node (node (lf 548899) (lf 68726792478821) (lf 548899) (lf 548899)) (node (lf 29139809902627) (lf 3277151) (lf 29139809902627) (lf 29139809902627)) (node (lf 106115557187741) (lf 139652339056726) (lf 106115557187741) (lf 106115557187741)) (lf 120960776315076)) (node (node (lf 1695903) (lf 2089191) (lf 1695903) (lf 1695903)) (node (lf 58827831894059) (lf 1089553) (lf 58827831894059) (lf 58827831894059)) (lf 106115557171377) (lf 8265118743802991411352)) (node (node (lf 963857191877664902) (lf 3326211) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1450033) (lf 16644104312) (lf 1450033) (lf 1450033)) (lf 118211393167559) (lf 140202699612375)) (node (node (lf 14832345237) (lf 3309867) (lf 14832345237) (lf 14832345237)) (node (lf 35737953542185) (lf 138549740404776) (lf 35737953542185) (lf 35737953542185)) (lf 15906513101) (lf 15839568036))) (node (node (node (lf 1351813) (lf 1135037413930598604) (lf 1351813) (lf 1351813)) (node (lf 6641602578041397330052) (lf 3359079) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9298023808194401697948) (lf 136354743648356) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 12617996333166656798742)) (node (node (lf 1812127763) (lf 1711436585126035516) (lf 1812127763) (lf 1812127763)) (node (lf 1053937981860438178) (lf 14362001413) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5033730115) (lf 68725987057749)) (node (node (lf 101715631349909) (lf 3326221) (lf 101715631349909) (lf 101715631349909)) (node (lf 864788446778294416) (lf 13422960712) (lf 864788446778294416) (lf 864788446778294416)) (lf 114912455614661) (lf 12986944728738600517712)) (node (node (lf 10805829783) (lf 3359035) (lf 10805829783) (lf 10805829783)) (node (lf 106115288604825) (lf 109963645616186) (lf 106115288604825) (lf 106115288604825)) (lf 14027448523) (lf 131407143297191))) (node (node (node (lf 6198790635083801870468) (lf 69826438324303) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 783718705347707014) (lf 3391859) (lf 783718705347707014) (lf 783718705347707014)) (lf 8523341883) (lf 66526426882073)) (node (node (lf 46732801187861) (lf 1720444884026638398) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992683) (lf 17046683653) (lf 12684992683) (lf 12684992683)) (lf 55531042054213) (lf 139103053766861)) (node (node (lf 102815008792731) (lf 3162391) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464596172608782356) (lf 16644186232) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1486230763086635074) (lf 141302345474257)) (node (node (lf 53330676293657) (lf 3178821) (lf 53330676293657) (lf 53330676293657)) (node (lf 105016045559979) (lf 125357211287616) (lf 105016045559979) (lf 105016045559979)) (lf 5436448841) (lf 8121000009))) (node (node (node (lf 253969) (lf 7449976881) (lf 253969) (lf 253969)) (node (lf 92919941079177) (lf 3391869) (lf 92919941079177) (lf 92919941079177)) (lf 35738356260921) (lf 136904298930391)) (node (node (lf 7822230220957683957892) (lf 141304224751841) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449468971) (lf 13422878792) (lf 7449468971) (lf 7449468971)) (lf 8412634141899923931268) (lf 69825498701911)) (node (node (lf 4093878299) (lf 3277089) (lf 4093878299) (lf 4093878299)) (node (lf 1396149973103820838) (lf 128653061865496) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 5167996997) (lf 6913024067)) (node (node (lf 1335331) (lf 3227987) (lf 1335331) (lf 1335331)) (node (lf 33539064504349) (lf 117661971955796) (lf 33539064504349) (lf 33539064504349)) (lf 12470386349580669698066) (lf 13355938164705535279146)))) (node (node (node (node (lf 1597575) (lf 7315693645) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 3408225) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100906021045) (lf 15705260138) (lf 139100906021045) (lf 139100906021045)) (lf 990910679573102740)) (node (node (lf 139273) (lf 2039929) (lf 139273) (lf 139273)) (node (lf 10994736881380318609451) (lf 11274616837) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 141300197728433) (lf 122610379350219)) (node (node (lf 48930482233365) (lf 3482023) (lf 48930482233365) (lf 48930482233365)) (node (lf 4362477615) (lf 17046757502) (lf 4362477615) (lf 4362477615)) (lf 127008023044291) (lf 9371954918371161194702)) (node (node (lf 2214846491) (lf 3211569) (lf 2214846491) (lf 2214846491)) (node (lf 66524279119913) (lf 109963242962996) (lf 66524279119913) (lf 66524279119913)) (lf 8707854109071898132676) (lf 1892455))) (node (node (node (lf 188423) (lf 1135037413527748780) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 3178857) (lf 1368103) (lf 1368103)) (node (lf 1564735) (lf 136354877866086) (lf 1564735) (lf 1564735)) (lf 14430036119)) (node (node (lf 82814444134824463330082835) (lf 141304224522429) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288703019) (lf 15033171973) (lf 3288703019) (lf 3288703019)) (lf 5570617411) (lf 68725718556749)) (node (node (lf 119309428072601) (lf 3260687) (lf 119309428072601) (lf 119309428072601)) (node (lf 3557187603) (lf 14362484822) (lf 3557187603) (lf 3557187603)) (lf 114912455598217) (lf 12986944727638820388896)) (node (node (lf 12819095707) (lf 3178813) (lf 12819095707) (lf 12819095707)) (node (lf 864792845361676440) (lf 123157785346106) (lf 864792845361676440) (lf 864792845361676440)) (lf 13893198023) (lf 8121016421))) (node (node (node (lf 368657) (lf 140203773485287) (lf 368657) (lf 368657)) (node (lf 1384489) (lf 3539315) (lf 1384489) (lf 1384489)) (lf 8523341855) (lf 66526426865737)) (node (node (lf 99516071190675) (lf 17249067231) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906250925) (lf 1187975) (lf 15906250925) (lf 15906250925)) (lf 97926681115943859833552900) (lf 123709890928797)) (node (node (lf 120409073885339) (lf 3408153) (lf 120409073885339) (lf 120409073885339)) (node (lf 101716973625493) (lf 17046839422) (lf 101716973625493) (lf 101716973625493)) (lf 120410282221763) (lf 141302345375905)) (node (node (lf 123705863954589) (lf 3211591) (lf 123705863954589) (lf 123705863954589)) (node (lf 855787295844155546) (lf 138551351017536) (lf 855787295844155546) (lf 855787295844155546)) (lf 114912858317001) (lf 991273))) (node (node (node (lf 647175) (lf 893009) (lf 647175) (lf 647175)) (node (lf 97318121808009) (lf 3506557) (lf 97318121808009) (lf 97318121808009)) (lf 35738222010401) (lf 136903762043033)) (node (node (lf 47830433718291) (lf 1157564759124410592) (lf 47830433718291) (lf 47830433718291)) (node (lf 91277957943850287122169894) (lf 14362402902) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1630279) (lf 69825364418639)) (node (node (lf 6241394717) (lf 3178789) (lf 6241394717) (lf 6241394717)) (node (lf 1396149972701069334) (lf 98967321215016) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 6241787981) (lf 106993846205060452603936802)) (node (node (lf 6644080675) (lf 3473749) (lf 6644080675) (lf 6644080675)) (node (lf 35738221977645) (lf 126458065109076) (lf 35738221977645) (lf 35738221977645)) (lf 51132995624981) (lf 131407546245291)))) (node (node (node (node (lf 873787397950718084) (lf 68726792429613) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905424130211) (lf 3539297) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115557138589) (lf 125359358771296) (lf 106115557138589) (lf 106115557138589)) (lf 52232775720983)) (node (node (lf 1187977) (lf 16711884985) (lf 1187977) (lf 1187977)) (node (lf 102815948431523) (lf 12482723845) (lf 102815948431523) (lf 102815948431523)) (lf 7121298999747529801888) (lf 122060556427466)) (node (node (lf 84628054252200188107194376) (lf 3178761) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 91880723694654925561987088) (lf 11275477032) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8486466157489704943750) (lf 9371950412022486253726)) (node (node (lf 2080595991) (lf 3473717) (lf 2080595991) (lf 2080595991)) (node (lf 66524816023577) (lf 123157382692916) (lf 66524816023577) (lf 66524816023577)) (lf 6376005711) (lf 6912794663))) (node (node (node (lf 1237127) (lf 7449960527) (lf 1237127) (lf 1237127)) (node (lf 3154436131) (lf 3441003) (lf 3154436131) (lf 3154436131)) (node (lf 69823350956091) (lf 138554169589866) (lf 69823350956091) (lf 69823350956091)) (lf 48934106603593)) (node (node (lf 84672462880915) (lf 140754468700348) (lf 84672462880915) (lf 84672462880915)) (node (lf 3288703013) (lf 15435874309) (lf 3288703013) (lf 3288703013)) (lf 13624713411) (lf 12839492372788570325020)) (node (node (lf 7969822186296669536392) (lf 3391763) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3959840803) (lf 15033573472) (lf 3959840803) (lf 3959840803)) (lf 972888033719779464) (lf 123710025212065)) (node (node (lf 14966841503) (lf 3350935) (lf 14966841503) (lf 14966841503)) (node (lf 1116998273120665752) (lf 136351925076026) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 16040714439) (lf 843849))) (node (node (node (lf 9887797121271134814212) (lf 140203773485231) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663433) (lf 3424633) (lf 26940786663433) (lf 26940786663433)) (lf 140200686117051) (lf 53332287234073)) (node (node (lf 117110136283283) (lf 17114587327) (lf 117110136283283) (lf 117110136283283)) (node (lf 8707709976289488486564) (lf 11275395112) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 117111747289283) (lf 139103053717661)) (node (node (lf 120409073868947) (lf 3162395) (lf 120409073868947) (lf 120409073868947)) (node (lf 101167217803412) (lf 105563317338136) (lf 101167217803412) (lf 101167217803412)) (lf 129206509461699) (lf 9445746397716005126304)) (node (node (lf 106113677893785) (lf 3457353) (lf 106113677893785) (lf 106113677893785)) (node (lf 103366643761306) (lf 14631370824) (lf 103366643761306) (lf 103366643761306)) (lf 941365585509941392) (lf 1925227))) (node (node (node (lf 9961593105864873607174) (lf 1657385143260282928) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 792726454291169416) (lf 3408255) (lf 792726454291169416) (lf 792726454291169416)) (lf 11806208975238511067168) (lf 136903762026697)) (node (node (lf 5838659603) (lf 3162371) (lf 5838659603) (lf 5838659603)) (node (lf 16040468655) (lf 15033491552) (lf 16040468655) (lf 16040468655)) (lf 47834057990211) (lf 123710025195735)) (node (node (lf 10805813403) (lf 3211559) (lf 10805813403) (lf 10805813403)) (node (lf 3825639449) (lf 116559507521576) (lf 3825639449) (lf 3825639449)) (lf 7315628109) (lf 59930162520133)) (node (node (lf 3422904355) (lf 3408215) (lf 3422904355) (lf 3422904355)) (node (lf 68723839311901) (lf 139652204838996) (lf 68723839311901) (lf 68723839311901)) (lf 12544200349672429731908) (lf 1071986469458493610))))) (node (node (node (node (node (lf 548871) (lf 8389501035) (lf 548871) (lf 548871)) (node (lf 11476983971) (lf 3277149) (lf 11476983971) (lf 11476983971)) (node (lf 95509714816837451367415836) (lf 128657222615126) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 121510599237781)) (node (node (lf 1433735) (lf 2089209) (lf 1433735) (lf 1433735)) (node (lf 32438613270563) (lf 1105925) (lf 32438613270563) (lf 32438613270563)) (lf 141300197744825) (lf 136904298930329)) (node (node (lf 118208171548823) (lf 3260675) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040452263) (lf 15704342535) (lf 16040452263) (lf 16040452263)) (lf 113812943986883) (lf 140202833862863)) (node (node (lf 12684894365) (lf 3195179) (lf 12684894365) (lf 12684894365)) (node (lf 3825541145) (lf 126455112319016) (lf 3825541145) (lf 3825541145)) (lf 15906480331) (lf 13134568224772871192612))) (node (node (node (lf 565253) (lf 139104127639725) (lf 565253) (lf 565253)) (node (lf 125905692598437) (lf 3391845) (lf 125905692598437) (lf 125905692598437)) (node (lf 139100905971869) (lf 139653010145376) (lf 139100905971869) (lf 139100905971869)) (lf 12617996333166656897094)) (node (node (lf 1543675923) (lf 208915598770268) (lf 1543675923) (lf 1543675923)) (node (lf 129205167055019) (lf 13422862408) (lf 129205167055019) (lf 129205167055019)) (lf 9445602263833815416992) (lf 122060489179290)) (node (node (lf 119307817394327) (lf 3244301) (lf 119307817394327) (lf 119307817394327)) (node (lf 797232803100295312) (lf 12885426193) (lf 797232803100295312) (lf 797232803100295312)) (lf 5436416071) (lf 53332690018337)) (node (node (lf 6375858207) (lf 3424567) (lf 6375858207) (lf 6375858207)) (node (lf 101716973658265) (lf 138550545711156) (lf 101716973658265) (lf 101716973658265)) (lf 7449731143) (lf 13208364209366475784230))) (node (node (node (lf 79791760533807327459983364) (lf 8523735119) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127004935774371) (lf 3457393) (lf 127004935774371) (lf 127004935774371)) (lf 69823350956063) (lf 53332287348761)) (node (node (lf 29139004497941) (lf 210015244632158) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315365933) (lf 16644087928) (lf 7315365933) (lf 7315365933)) (lf 46734412128323) (lf 121510733455565)) (node (node (lf 1270031589472165906) (lf 3227925) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 33538930286613) (lf 15704342545) (lf 33538930286613) (lf 33538930286613)) (lf 58829174317131) (lf 123710025113761)) (node (node (lf 53330676293663) (lf 3547567) (lf 53330676293663) (lf 53330676293663)) (node (lf 11584834534455803985946) (lf 117660629778496) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 5436465225) (lf 991333))) (node (node (node (lf 1679517) (lf 1144045712696787118) (lf 1679517) (lf 1679517)) (node (lf 89462576903014139050622984) (lf 3187075) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1144019871287591070) (lf 136903762043093)) (node (node (lf 6641530511650192507012) (lf 141304358969569) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449485359) (lf 12885426183) (lf 7449485359) (lf 7449485359)) (lf 125908377215173) (lf 9298167940976408625308)) (node (node (lf 1286173) (lf 3178785) (lf 1286173) (lf 1286173)) (node (lf 4228276247) (lf 123155503644696) (lf 4228276247) (lf 4228276247)) (lf 1053962173398221003) (lf 6778806339)) (node (node (lf 8264866511433774596240) (lf 3490127) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 35738222026781) (lf 136352864600136) (lf 35738222026781) (lf 35738222026781)) (lf 5704933395) (lf 61030076801067)))) (node (node (node (node (lf 9518817198302440767492) (lf 68726792478797) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894275619) (lf 3318163) (lf 55528894275619) (lf 55528894275619)) (node (lf 139101174472891) (lf 15034171488) (lf 139101174472891) (lf 139101174472891)) (lf 120960776315028)) (node (node (lf 1695919) (lf 2089175) (lf 1695919) (lf 1695919)) (node (lf 58827831861283) (lf 1187973) (lf 58827831861283) (lf 58827831861283)) (lf 106115557171361) (lf 9150593986187843240088)) (node (node (lf 963857191810515078) (lf 3350935) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3288719405) (lf 16912449543) (lf 3288719405) (lf 3288719405)) (lf 127007486189767) (lf 122610245099679)) (node (node (lf 14832607389) (lf 3440943) (lf 14832607389) (lf 14832607389)) (node (lf 35737953542169) (lf 139649252048936) (lf 35737953542169) (lf 35737953542169)) (lf 14832738501) (lf 15369535652))) (node (node (node (lf 1613957) (lf 1135037413930598572) (lf 1613957) (lf 1613957)) (node (lf 8412490009117514285188) (lf 3408231) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9298023808194401632412) (lf 138553766936676) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 12617996332616565440534)) (node (node (lf 3422740499) (lf 1711436585126035516) (lf 3422740499) (lf 3422740499)) (node (lf 1053944579064430763) (lf 14362386518) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5570601027) (lf 53332555767837)) (node (node (lf 119307817394325) (lf 3162383) (lf 119307817394325) (lf 119307817394325)) (node (lf 434227) (lf 14227767313) (lf 434227) (lf 434227)) (lf 119310502125765) (lf 12986944728738600517664)) (node (node (lf 12819112095) (lf 3391803) (lf 12819112095) (lf 12819112095)) (node (lf 136902151184553) (lf 116560715481146) (lf 136902151184553) (lf 136902151184553)) (lf 14027448519) (lf 15503777959))) (node (node (node (lf 7379382255801213173892) (lf 69826438324271) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1035920284480454790) (lf 3424627) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 69823216705583) (lf 53332287332425)) (node (node (lf 83417800140907063963435012) (lf 1720444884026638398) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906218155) (lf 17046741118) (lf 15906218155) (lf 15906218155)) (lf 55531042086981) (lf 139103053766813)) (node (node (lf 120407194837147) (lf 3211543) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363446580124630417428) (lf 16912449553) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 113813212455107) (lf 141302345474209)) (node (node (lf 87045020344130017658339344) (lf 3227973) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 105016045559963) (lf 126456722931776) (lf 105016045559963) (lf 105016045559963)) (lf 6510223437) (lf 8120999977))) (node (node (node (lf 385041) (lf 909393) (lf 385041) (lf 385041)) (node (lf 101716705222823) (lf 3416479) (lf 101716705222823) (lf 101716705222823)) (lf 35738356260913) (lf 123709622509721)) (node (node (lf 7822230220957885309060) (lf 141304224751809) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4228243495) (lf 14227767303) (lf 4228243495) (lf 4228243495)) (lf 8412670170696942895236) (lf 53332690001951)) (node (node (lf 6241361947) (lf 3293473) (lf 6241361947) (lf 6241361947)) (node (lf 1396149973103820822) (lf 136349643374616) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 6241755211) (lf 6913024035)) (node (node (lf 2617548835) (lf 3375445) (lf 2617548835) (lf 2617548835)) (node (lf 68723570860085) (lf 14631469140) (lf 68723570860085) (lf 68723570860085)) (lf 1744981) (lf 13355929156955920744490)))) (node (node (node (node (lf 1335443) (lf 8389501005) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 3440993) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100906021037) (lf 16644784248) (lf 139100906021037) (lf 139100906021037)) (lf 1761367)) (node (node (lf 270353) (lf 206716306915384) (lf 270353) (lf 270353)) (node (lf 10994736881380184383522) (lf 11275378728) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 141300197728417) (lf 122610379350171)) (node (node (lf 84628054252200188107210772) (lf 3514795) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 35737416605737) (lf 10200743953) (lf 35737416605737) (lf 35737416605737)) (lf 7896134315035445444742) (lf 8265145767599913156766)) (node (node (lf 2214846487) (lf 3375413) (lf 2214846487) (lf 2214846487)) (node (lf 66524279119897) (lf 116560312827956) (lf 66524279119897) (lf 66524279119897)) (lf 1695823) (lf 7449927779))) (node (node (node (lf 319495) (lf 1957999) (lf 319495) (lf 319495)) (node (lf 2751782947) (lf 3211625) (lf 2751782947) (lf 2751782947)) (node (lf 4362592315) (lf 138553901154406) (lf 4362592315) (lf 4362592315)) (lf 999917878962077846)) (node (node (lf 10134659219) (lf 139104127525053) (lf 10134659219) (lf 10134659219)) (node (lf 3020251173) (lf 15033475168) (lf 3020251173) (lf 3020251173)) (lf 6644359235) (lf 68725718556701)) (node (node (lf 6789122479188201341064) (lf 3293455) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 483379) (lf 1785873) (lf 483379) (lf 483379)) (lf 972891882211819716) (lf 123710025212121)) (node (node (lf 14966579355) (lf 3277117) (lf 14966579355) (lf 14966579355)) (node (lf 1116998273120764072) (lf 125356808634426) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 14966972619) (lf 6913040457))) (node (node (node (lf 630801) (lf 131407411994831) (lf 630801) (lf 630801)) (node (lf 26940786663461) (lf 3252619) (lf 26940786663461) (lf 26940786663461)) (lf 96114251527134608856825886) (lf 48933972287513)) (node (node (lf 117108257235091) (lf 17249067199) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992677) (lf 10200743943) (lf 12684992677) (lf 12684992677)) (lf 112713432342723) (lf 139103322218701)) (node (node (lf 102815008776339) (lf 3424537) (lf 102815008776339) (lf 102815008776339)) (node (lf 103915996881045) (lf 92369177608216) (lf 103915996881045) (lf 103915996881045)) (lf 129206375243971) (lf 9445746397716005191888)) (node (node (lf 106113677910169) (lf 3227975) (lf 106113677910169) (lf 106113677910169)) (node (lf 104466222637226) (lf 139650862661696) (lf 104466222637226) (lf 104466222637226)) (lf 123709085573325) (lf 598057))) (node (node (node (lf 385055) (lf 892977) (lf 385055) (lf 385055)) (node (lf 101716168319113) (lf 3539325) (lf 101716168319113) (lf 101716168319113)) (lf 35738221944865) (lf 123709622493385)) (node (node (lf 2080579607) (lf 1157564759124410560) (lf 2080579607) (lf 2080579607)) (node (lf 11879702699) (lf 1785863) (lf 11879702699) (lf 11879702699)) (lf 47833655337027) (lf 69825364418591)) (node (node (lf 4093878293) (lf 3227941) (lf 4093878293) (lf 4093878293)) (node (lf 1515577) (lf 102265856147496) (lf 1515577) (lf 1515577)) (lf 7315529805) (lf 1876069)) (node (node (lf 2886000675) (lf 3490133) (lf 2886000675) (lf 2886000675)) (node (lf 35738221977629) (lf 128657088397396) (lf 35738221977629) (lf 35738221977629)) (lf 46734814781461) (lf 130307900137643)))) (node (node (node (node (lf 1089541) (lf 139104127639781) (lf 1089541) (lf 1089541)) (node (lf 99517413499043) (lf 3195235) (lf 99517413499043) (lf 99517413499043)) (node (lf 139101174472885) (lf 126458870415456) (lf 139101174472885) (lf 139101174472885)) (lf 52232641470535)) (node (node (lf 1319057) (lf 141303956054201) (lf 1319057) (lf 1319057)) (node (lf 129204227498147) (lf 12483338298) (lf 129204227498147) (lf 129204227498147)) (lf 9445602264933595545776) (lf 999920078253801626)) (node (node (lf 88520954929301) (lf 3211529) (lf 88520954929301) (lf 88520954929301)) (node (lf 97318524526761) (lf 12080021521) (lf 97318524526761) (lf 97318524526761)) (lf 1646665) (lf 1843297)) (node (node (lf 4228112411) (lf 3506485) (lf 4228112411) (lf 4228112411)) (node (lf 66524279021593) (lf 125356405981236) (lf 66524279021593) (lf 66524279021593)) (lf 7449747535) (lf 61029808365639))) (node (node (node (lf 1368199) (lf 7449960495) (lf 1368199) (lf 1368199)) (node (lf 6912532515) (lf 3457387) (lf 6912532515) (lf 6912532515)) (node (lf 4362592303) (lf 139653681234026) (lf 4362592303) (lf 4362592303)) (lf 66526426882133)) (node (node (lf 1220629) (lf 139104060407996) (lf 1220629) (lf 1220629)) (node (lf 4094042157) (lf 15436128358) (lf 4094042157) (lf 4094042157)) (lf 13624729795) (lf 123709890978005)) (node (node (lf 7969822190145161576584) (lf 3490067) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1482805) (lf 15301640209) (lf 1482805) (lf 1482805)) (lf 972891882211819656) (lf 123710025179345)) (node (node (lf 8191210140627843104918) (lf 3375425) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1531963) (lf 138550948364346) (lf 1531963) (lf 1531963)) (lf 16040845519) (lf 843817))) (node (node (node (lf 1286289) (lf 140203773452463) (lf 1286289) (lf 1286289)) (node (lf 3288670247) (lf 3449251) (lf 3288670247) (lf 3288670247)) (lf 140200686117039) (lf 66526963769369)) (node (node (lf 99516339658901) (lf 1153061708313116862) (lf 99516339658901) (lf 99516339658901)) (node (lf 1433647) (lf 12080021511) (lf 1433647) (lf 1433647)) (lf 125907840311491) (lf 9298167940976811344076)) (node (node (lf 837756402579759250) (lf 3195163) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103366241058964) (lf 109961363914776) (lf 103366241058964) (lf 103366241058964)) (lf 129207314800843) (lf 9445746397715736690848)) (node (node (lf 123705863938201) (lf 3162443) (lf 123705863938201) (lf 123705863938201)) (node (lf 104466155389082) (lf 123158724870216) (lf 104466155389082) (lf 104466155389082)) (lf 1008921229322190992) (lf 61030211084387))) (node (node (node (lf 1302673) (lf 811091) (lf 1302673) (lf 1302673)) (node (lf 828755251310133384) (lf 3441023) (lf 828755251310133384) (lf 828755251310133384)) (lf 11806208974138999439392) (lf 119311307448473)) (node (node (lf 5838725143) (lf 3187075) (lf 5838725143) (lf 5838725143)) (node (lf 11745452199) (lf 15301640199) (lf 11745452199) (lf 11745452199)) (lf 56630687883331) (lf 123710025195727)) (node (node (lf 10537361557) (lf 3227943) (lf 10537361557) (lf 10537361557)) (node (lf 8120639541) (lf 117659019165736) (lf 8120639541) (lf 8120639541)) (lf 100344827939109294114947140) (lf 59930162520101)) (node (node (lf 6644129827) (lf 3424599) (lf 6644129827) (lf 6644129827)) (node (lf 68723570810925) (lf 14631485526) (lf 68723570810925) (lf 68723570810925)) (lf 12544200349672429731860) (lf 129758144315562))))) (node (node (node (node (node (lf 286739) (lf 7315742797) (lf 286739) (lf 286739)) (node (lf 93469629776035) (lf 3342685) (lf 93469629776035) (lf 93469629776035)) (node (lf 106115557187765) (lf 136353804124246) (lf 106115557187765) (lf 106115557187765)) (lf 119311307415701)) (node (node (lf 1695879) (lf 2040039) (lf 1695879) (lf 1695879)) (node (lf 58827831877675) (lf 1089543) (lf 58827831877675) (lf 58827831877675)) (lf 141300197744817) (lf 136903761928345)) (node (node (lf 711652314142883974) (lf 3285391) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16040583343) (lf 15704580202) (lf 16040583343) (lf 16040583343)) (lf 118210990497987) (lf 140202833862815)) (node (node (lf 14832378013) (lf 3244331) (lf 14832378013) (lf 14832378013)) (node (lf 8120639529) (lf 128654135607336) (lf 8120639529) (lf 8120639529)) (lf 14027432133) (lf 130307497435301))) (node (node (node (lf 1122437) (lf 139104127590605) (lf 1122437) (lf 1122437)) (node (lf 125906229469349) (lf 3424613) (lf 125906229469349) (lf 125906229469349)) (node (lf 7084401006900703232156) (lf 126459138850916) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 12617996333166656897046)) (node (node (lf 1812111379) (lf 208915598770236) (lf 1812111379) (lf 1812111379)) (node (lf 129205167022243) (lf 14227767301) (lf 129205167022243) (lf 129205167022243)) (lf 1597507) (lf 1810525)) (node (node (lf 119309428007063) (lf 3260685) (lf 119309428007063) (lf 119309428007063)) (node (lf 864788446912544912) (lf 12886089792) (lf 864788446912544912) (lf 864788446912544912)) (lf 5973352521) (lf 53332555800609)) (node (node (lf 86441664369572614550798358) (lf 3506487) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 136901614280873) (lf 139650057355316) (lf 136901614280873) (lf 136901614280873)) (lf 7449862223) (lf 16040911047))) (node (node (node (lf 79791760605864921497911300) (lf 8523735087) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005338443943) (lf 3482023) (lf 127005338443943) (lf 127005338443943)) (lf 4228341807) (lf 66526426882121)) (node (node (lf 46731190542357) (lf 210015244632126) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686315) (lf 16912449541) (lf 11879686315) (lf 11879686315)) (lf 55531042021443) (lf 139103053766869)) (node (node (lf 1270046982769180699) (lf 3277077) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 33538661720085) (lf 15704662122) (lf 33538661720085) (lf 33538661720085)) (lf 58829040083011) (lf 141302345490593)) (node (node (lf 53328528777241) (lf 3457347) (lf 53328528777241) (lf 53328528777241)) (node (lf 11584825526706189451290) (lf 14631305280) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 6510223439) (lf 827465))) (node (node (node (lf 1679533) (lf 1144045712428351662) (lf 1679533) (lf 1679533)) (node (lf 97318121824421) (lf 3219847) (lf 97318121824421) (lf 97318121824421)) (lf 1144019321196232862) (lf 119311441764505)) (node (node (lf 7822122132367603810436) (lf 141304358969537) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3154468903) (lf 12886007872) (lf 3154468903) (lf 3154468903)) (lf 125908377247941) (lf 1826911)) (node (node (lf 2214830107) (lf 3211553) (lf 2214830107) (lf 2214830107)) (node (lf 3422871575) (lf 125354526933016) (lf 3422871575) (lf 3422871575)) (lf 1053962173398212802) (lf 6778806307)) (node (node (lf 8265006124671624773776) (lf 3178833) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 68723839311931) (lf 138551887888456) (lf 68723839311931) (lf 68723839311931)) (lf 5839151171) (lf 13355938164705535475786)))) (node (node (node (node (lf 1204359) (lf 68726792478765) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 3342687) (lf 29140078370853) (lf 29140078370853)) (node (lf 103916399665325) (lf 15302606948) (lf 103916399665325) (lf 103916399665325)) (lf 118761551593620)) (node (node (lf 927837191354318982) (lf 1892567) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994520702001000833058) (lf 10200743941) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197728441) (lf 9150562459341049888920)) (node (node (lf 1253401) (lf 3416479) (lf 1253401) (lf 1253401)) (node (lf 35737416622121) (lf 16912539772) (lf 35737416622121) (lf 35737416622121)) (lf 127008023060679) (lf 140202699612367)) (node (node (lf 8117414157133615939732) (lf 3522863) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524816023605) (lf 102266661453876) (lf 66524816023605) (lf 66524816023605)) (lf 15906480325) (lf 129757741613220))) (node (node (node (lf 1105927) (lf 1067481769849749676) (lf 1105927) (lf 1105927)) (node (lf 8412526037914533249156) (lf 3424615) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9298010295745849426076) (lf 139653278580836) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 122610110881991)) (node (node (lf 5570224147) (lf 141304224653533) (lf 5570224147) (lf 5570224147)) (node (lf 1053944578930204834) (lf 1785861) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 6644342851) (lf 68725987057741)) (node (node (lf 119307280490633) (lf 3211535) (lf 119307280490633) (lf 119307280490633)) (node (lf 3959857203) (lf 14228267092) (lf 3959857203) (lf 3959857203)) (lf 114912455614601) (lf 12986944728738600452128)) (node (node (lf 14966595743) (lf 3440955) (lf 14966595743) (lf 14966595743)) (node (lf 136902151184537) (lf 117660227125306) (lf 136902151184537) (lf 136902151184537)) (lf 14966989007) (lf 130857387475110))) (node (node (node (lf 7379454313395251101828) (lf 69826438291535) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1035923583082487942) (lf 3473779) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 69823216705567) (lf 66526963769429)) (node (node (lf 83418980732527781374738436) (lf 1720444884026638398) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686309) (lf 1187847) (lf 11879686309) (lf 11879686309)) (lf 97926090784102505085681668) (lf 123709890928845)) (node (node (lf 102814874558611) (lf 3227927) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464594523139899412) (lf 16912621692) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 120410416455883) (lf 141302345441489)) (node (node (lf 87046200935750735069642768) (lf 3342661) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 103916399583387) (lf 128655746220096) (lf 103916399583387) (lf 103916399583387)) (lf 6510223433) (lf 6778593321))) (node (node (node (lf 647185) (lf 909361) (lf 647185) (lf 647185)) (node (lf 101716168335497) (lf 3441021) (lf 101716168335497) (lf 101716168335497)) (lf 35738356260897) (lf 136903762043081)) (node (node (lf 1237015) (lf 141304224555201) (lf 1237015) (lf 1237015)) (node (lf 7449468967) (lf 14228185172) (lf 7449468967) (lf 7449468967)) (lf 8412670172895966150788) (lf 69825498701903)) (node (node (lf 2214830101) (lf 3326241) (lf 2214830101) (lf 2214830101)) (node (lf 1396146674166186006) (lf 138548666662936) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 7315497035) (lf 7181459523)) (node (node (lf 2885984291) (lf 3391829) (lf 2885984291) (lf 2885984291)) (node (lf 68723570860077) (lf 123159530176596) (lf 68723570860077) (lf 68723570860077)) (lf 48933972369429) (lf 13355938164155175485482)))) (node (node (node (node (lf 1597587) (lf 8389500973) (lf 1597587) (lf 1597587)) (node (lf 95119098552483) (lf 3490145) (lf 95119098552483) (lf 95119098552483)) (node (lf 139100906021021) (lf 16913219708) (lf 139100906021021) (lf 139100906021021)) (lf 52232775721043)) (node (node (lf 401425) (lf 17249018073) (lf 401425) (lf 401425)) (node (lf 102816082665643) (lf 12080021509) (lf 102816082665643) (lf 102816082665643)) (lf 141300197695665) (lf 121510733373595)) (node (node (lf 84628054252196339615170568) (lf 3547567) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4362477613) (lf 10201735192) (lf 4362477613) (lf 4362477613)) (lf 8486430125394151096454) (lf 9371954918371161194654)) (node (node (lf 4228128799) (lf 3391797) (lf 4228128799) (lf 4228128799)) (node (lf 35737953443865) (lf 117659824472116) (lf 35737953443865) (lf 35737953443865)) (lf 5436465227) (lf 6913024071))) (node (node (node (lf 581639) (lf 7449960551) (lf 581639) (lf 581639)) (node (lf 3154452519) (lf 3359083) (lf 3154452519) (lf 3154452519)) (node (lf 35738356244527) (lf 139653412798566) (lf 35738356244527) (lf 35738356244527)) (lf 1777753)) (node (node (lf 10403094675) (lf 140754468831452) (lf 10403094675) (lf 10403094675)) (node (lf 4094009387) (lf 15301640197) (lf 4094009387) (lf 4094009387)) (lf 97322144410151951708749891) (lf 12839366271999003951132)) (node (node (lf 7969714099905612644488) (lf 3326223) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 417827) (lf 1786001) (lf 417827) (lf 417827)) (lf 7969930299079227113608) (lf 123710025212113)) (node (node (lf 12819095703) (lf 3309885) (lf 12819095703) (lf 12819095703)) (node (lf 1116998273120764056) (lf 126456320278586) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 16040714443) (lf 6913040425))) (node (node (node (lf 368669) (lf 131407411994799) (lf 368669) (lf 368669)) (node (lf 22542605918217) (lf 3375481) (lf 22542605918217) (lf 22542605918217)) (lf 106115691405487) (lf 66526426865689)) (node (node (lf 99516339626131) (lf 141304358887647) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906218149) (lf 10201653272) (lf 15906218149) (lf 15906218149)) (lf 117111478853827) (lf 139103322218653)) (node (node (lf 120407194820755) (lf 3490073) (lf 120407194820755) (lf 120407194820755)) (node (lf 103366442524836) (lf 98966247473176) (lf 103366442524836) (lf 103366442524836)) (lf 129207314784459) (lf 8302034753247350751392)) (node (node (lf 123705863954585) (lf 3342663) (lf 123705863954585) (lf 123705863954585)) (node (lf 104466222637210) (lf 116561655005256) (lf 104466222637210) (lf 104466222637210)) (lf 123709085573321) (lf 8120770601))) (node (node (node (lf 647199) (lf 7315529777) (lf 647199) (lf 647199)) (node (lf 6789194545579406164104) (lf 3359103) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11806208975238779568176) (lf 136904298930389)) (node (node (lf 47830836387863) (lf 1157564759124213952) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702695) (lf 1785991) (lf 11879702695) (lf 11879702695)) (lf 47834058006599) (lf 12913153249393488019486)) (node (node (lf 6241361941) (lf 3309861) (lf 6241361941) (lf 6241361941)) (node (lf 4362543157) (lf 105564391079976) (lf 4362543157) (lf 4362543157)) (lf 6241755205) (lf 6778806341)) (node (node (lf 3422871587) (lf 3539285) (lf 3422871587) (lf 3422871587)) (node (lf 68723839311925) (lf 136353669906516) (lf 68723839311925) (lf 68723839311925)) (lf 51133264076821) (lf 130857723322570)))) (node (node (node (node (lf 73733) (lf 130307900350669) (lf 73733) (lf 73733)) (node (lf 125905692565667) (lf 3228003) (lf 125905692565667) (lf 125905692565667)) (node (lf 139101174472877) (lf 128657893703776) (lf 139101174472877) (lf 139101174472877)) (lf 52232641470487)) (node (node (lf 1450129) (lf 140754200232120) (lf 1450129) (lf 1450129)) (node (lf 129205167038635) (lf 12885426181) (lf 129205167038635) (lf 129205167038635)) (lf 9445602264933595545760) (lf 122060556427418)) (node (node (lf 84122774184073) (lf 3227913) (lf 84122774184073) (lf 84122774184073)) (node (lf 106114751783085) (lf 12080783412) (lf 106114751783085) (lf 106114751783085)) (lf 44535120453701) (lf 53332690051161)) (node (node (lf 6375596059) (lf 3522869) (lf 6375596059) (lf 6375596059)) (node (lf 106115288703145) (lf 126455917625396) (lf 106115288703145) (lf 106115288703145)) (lf 5302214727) (lf 61029808365607))) (node (node (node (lf 1630343) (lf 8523735143) (lf 1630343) (lf 1630343)) (node (lf 6912598055) (lf 3285391) (lf 6912598055) (lf 6912598055)) (node (lf 4362592287) (lf 138555109113976) (lf 4362592287) (lf 4362592287)) (lf 48934106603545)) (node (node (lf 29138736029715) (lf 1153060608667254972) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315267629) (lf 15704342533) (lf 7315267629) (lf 7315267629)) (lf 111063963566275) (lf 123709890977997)) (node (node (lf 7969822190145161560200) (lf 3522835) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 33538661834789) (lf 15302008932) (lf 33538661834789) (lf 33538661834789)) (lf 972891882211803272) (lf 141302345490649)) (node (node (lf 1318945) (lf 3408193) (lf 1318945) (lf 1318945)) (node (lf 33539064487979) (lf 139650460008506) (lf 33539064487979) (lf 33539064487979)) (lf 8781650092566125297862) (lf 8121016393))) (node (node (node (lf 1417361) (lf 1144045712696983758) (lf 1417361) (lf 1417361)) (node (lf 2751782921) (lf 3473785) (lf 2751782921) (lf 2751782921)) (lf 140200686117023) (lf 66526426767385)) (node (node (lf 117108525703317) (lf 141304359002361) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719403) (lf 12080701492) (lf 3288719403) (lf 3288719403)) (lf 125908377182403) (lf 8265136760400524181660)) (node (node (lf 981871590655615122) (lf 3244315) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846777897163456660) (lf 116558433779736) (lf 846777897163456660) (lf 846777897163456660)) (lf 129207314768067) (lf 9445746396616225063072)) (node (node (lf 123708011454621) (lf 3195211) (lf 123708011454621) (lf 123708011454621)) (node (lf 1548349) (lf 125357748158536) (lf 1548349) (lf 1548349)) (lf 1008921229322158224) (lf 61030211084331))) (node (node (node (lf 1433745) (lf 811059) (lf 1433745) (lf 1433745)) (node (lf 828759099802173576) (lf 3473791) (lf 828759099802173576) (lf 828759099802173576)) (lf 106115691421873) (lf 136903762026649)) (node (node (lf 84023517438318590189256710) (lf 3195139) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819226795) (lf 15301927012) (lf 12819226795) (lf 12819226795)) (lf 56630687948871) (lf 140202833862875)) (node (node (lf 12684861595) (lf 3309863) (lf 12684861595) (lf 12684861595)) (node (lf 4362543145) (lf 14631108648) (lf 4362543145) (lf 4362543145)) (lf 14027432139) (lf 55531981545509)) (node (node (lf 87650737709102135901454371) (lf 3490135) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 68723570810909) (lf 123159664394326) (lf 68723570810909) (lf 68723570810909)) (lf 12544182333624451366932) (lf 130857655943338))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x18926ecca5d13f9354e113827c9227354c68c8a8f0752376454f8de11bb6227c44388850cfe1a1c3428abb15962a9c5518ab309f2178448986eb1bcf32e43124de394f227e26f0cdd9153e354c68c8a8f11e223b44738ab3158e2b2c3758de11bc637961d4888719f22aec553883f1ada32bc4624de38cfe1a1c5538aa31ada1aac2e789f11b3a1caa6f0cd531bb22a7c4788ab31a322a3c1d486370c7233e45534dd99bb2354c6efcddd1a322a3c1d484411bbe221c67c8abb154e35b449b89ec9bbf19fc3428aa7156635b46578da69bb334645478ddb1bb237764428aca9bb718dc1d4889e9bb3354c30d8441119229dc48c89ed0c3218dc30a8d19151e0ea40778a85004a00844438abb19f22a9c31d86390c022a8c55986a70f7a2a4c0248dd7955e04f43a387530d3614f429f84bb0b66146a67cca89003a038467c83591bab0b541ad4dd3837e04f24dcc933147e26e26e8c6c71179373e01180211a730cb469c4dcd87ce0f0a2cec59b0b39372e287853c9ab300940108d589a8f101c1ab4937923229dc6a3490d80f6243449b4dc99266241c50586f69b8f21c43984dc587da0f0a6e1c5cf0e6128a64f78a6d1425244e54480250046008400e86030d4e1aac56388bb116e0f7c20e8421083e200454b806906a2209c2ff899b156e21f44898a290f09370644085fe9b7f26641e18911135d36f6196834c9b77104c45e4db982b60f726dbc41d117536d642788c49b6731c44544db18dde23326d7c4e50f1131c663889989b5b31c44f84dab862624026d4cd6d154d369e37588c89b4b23146d1cd23142136864cb89529b3f0c0c0474d9d92222852657ccaf14ed366e4cb89be9b331bbc398859d8b3a23124cbca6d132d28965368a249b2f046c6caca611b2728644ab4d079a0e231a6c8c3df07ad363e42487a49b1b1b3c6c5c4e10c1536264d08a791379361e4888a5a9b0b11a444988f492b729944ad4d8394b629744e04d81837611926bfc8c90b4e231a4aeca6712b935f66b989949af71bac44a8d799a4a23226bbc6250b4a23126bac845118935ce48c8a77119135c620983d69adf0d543c7486b804600841fb8351132a265c43589989adb00940108d6690d72464487891114ee26fc53788c708ee21ac4534d6b844e1e2a6b4c4e700d1359e2f085fe9acb0f9c4544981922626026b1c883132a29e45244d619aa62b0a6afc7090aba1a926aec4db0c15356e41480689ab31aac3014d57869a265448c8a771189355648b89f69aa722245554d5192ba299c4a64d4f8dce23126a6ca591a9729b45354d499a4626526a3c83f118d35160118021065a0d341b58d43991e265268cc0f91a3135062af86a49a7f1af434f4d3d922e267a68ccaab1a32223c3dc8aba9a77246453b88c69a730d3469bc997121e34d652c88949a67107c0344d31922a27d2697c34d1a5b27d4695ca19133934a653689ee9a4f231c692ca571a4729e453b4d21844e0d5a68fc4d90035347653b89191a37295c44a497d94aa25f268cc8891585345e1e089ab923226aa68ac8e3116d344e1978d11804600841a64d0f89ca14fa480c07b120224ba686c8fd12b60512685c81d11712406480895d028934264fe8d0794ba29f24eaca5513a9335e66b89969a0b10742524d0391c6340620e88b899ff25844c4ca3f131133f619783ed069133ee3b585e7110528ae53c8a2a99f318343078359031a16340344cf789ce181c1ae841b083201a266ec58319b933d61968a7714fa24644888995137a26941a5847902220db2679c4ab0ad6152c2688cf193ba29944e54cef8f1a1e2c2c784e899d316ec6744ced854e1ffa675c76310061fa251bca6914f228da674c307011d339e0a9815b02b2339c00d829b054201a42a7808e99cf054c0ac85530ab201a414b808e99cb1614166806899c720dc60e4ce18b0a1a8a66fc69b19bb161445b4cdb852e0f6266cc5fb09e6130425f4cd794da296266ac0fd01f63342669cb6501922e6a518ca471461334611e823f18ef31dc0064ccf87a21a92666c0bd0bf9332e0a583d6999313043c44cc7817a0d32662c3d7198706ec34f4cc182b61a7a65fc0f906d932f611c836a9977189c2fe8cb9995e27e265bc5910fed32d627c8bdc9967243c4cb834a9963240406188ff001932be48c89ec992b00341098c94995b1b2c0344cab88c20f72654c417190d329e3fc87ff05b216140344ca58606081a651c92f1943016c64fc9011245327647d800c9937157c3fe4c998196325e0068c9580b623ec53289209927299447d4c9194ae323e53c89a0991b0b341ea4c8b93ba29944f34c898f8a306a643c825104601a2642c55d19071c3c34d4c818896231a63fc81118fb0fdc4534c7b8a0a31e62ac84be98ef01ec47f8a67125d31d6497807a98e72294638c91114dd31be25d87f698db1ee460e4c6b89ca2f72634c0e10c1d319e623889498cb1ee45e64c6387062252630c4e518bf089c3c64c5d8f722e7a62acc5518a5316e3dc8bf298ab31541c38383044e2dda62cc637188e182c2728c5798ae2ffc32c8bd898af190c3238bdc98ab0dd41ab8c5386fa0e0c5c84c4d989a31466158c4f8f6230ca626c7c518971ee46134c499802190c60d4c47988e31245f5864317dd3126327863d17fd311e5fb8c070c723082622c029016e05f40ae807d00d1) (ReplayFast.packedGroup 6 0x1cb275fc5e109f2132c75ec625197217ea75dc6390bc2028404d8a5714b2246448789f913de189471b85fa9d732cbc59985e10dce1a9c04e809b0e6a32ec48a8e9d16962c9c31e8eb3112a295c52c8919121e27e44f78e8f017a04dc75bce9f162d3ace04e809b06ea0e6c09e8b169d3b2cbc5998915169632ec37386a71d3a2c5c7598b330c7a3ad61c488949d6718f42f08eb29d632cbc5998915169618f465d85e10dce1a9c59d8eb1164e3a7458b8389112a3ace7578a569d3b18f42f080a1013a026c09e8137075602f458d8e8f13da24644fc862509e61f5c74e4eb18c7a027404d8ea3162e04f409b8375017a22546ef8e8e9d470e6c0e588950e5a36766ce8a5a922b2cbc04d8cbb013a245409e8b17166618fc2f086e70d4e020403e88850e321c6c74f86c113f22d3c48c89ed14d23a3c7518d5587be22a248accbb16662cbc37386a70142027404d808115a601745468375122a2c7c7588b17026e0ec41d780bd01d62c6c5938017065a221c4428b430a362d4c11c853d08822cac1b5863b135235547474de79bce3a3a758c915163e178431f80c91d1e27b4757c91913f23a7a48ac3750bc20ea41d383a3162e2c6c59380f90c7e189c4ff8915134e221c4428b4316a608e422083709d5b03e40e5862713f22464508872c9d57072c3964ea7910a2d2a65dc0ef165e2ccc2f086e70d4e027404d8eab163e32ec5a5863d0c4e3a9c4fc80bd0192246458b8a571cee04fa65dcb2f0d4e1b9c7558b1f01de2ccc2f08ead162e18fc0648cba9d5b2c7c0778b2f16661784050809d013601f4569810d065a02d409f837507622c6c75689a7122a27fc313862d0c7613cc74e4ead86de08e47434eab813a026c03e8ad31d563ab45a5810b075204fa756c0ef16661784050809d013601f4569863d0c4e27e448c89ed0bf61304085813f074a2c6c3eb853f16553aae03e8ad31d5302d40864ea78bc232ea752cde314ad3a8e05e80c906b22c7a750c789167d3a7e07c86269d3b14f45954e979d2e0d2a74dc6ff0eb53a662f085fa9a87350c1b64e979bc6265274ac83911893a4e363869a9d230f7c45e4e8f8bc217f2746c6c111753a2e69b8350938711e448bc91713853a263d88e87910e2d0a742c6eb118922ae2f086ab0bfa36b44554e83866a09641b54e81813e027403f807d094622142334e7f81f239f619a836c9cf7027c04d82809cf310cc22584a1081a2c8a73bc375112939d61b5825508ed39ce2f38c9c920f016c4938907140a1aea738c0f91cdf10d41b64e6d900222f2735c5e30bca325a648cc9106d939a64d08a7912a1202e40588a69ccf2b3c54480910182031c64b4e6586d6341e68389a49cc722c41ea45238c52148c08b4e61801a25ec47fca6711fd328e651807a9cbf03e41b74e5d865a0db272dc7ef0fd215bc2a54e59838a10fc23d4e57874e0a0272ac6c7166d394e062834a9acf03246b34e5187c211e2727c6c1166d39361c7832f07c20d22725c6e70d3d3926490805a9c8f1b9c3ad4e458f962caa721c3f7071e390671588a898e731cc52d4e3f8c6e19bc3438b33162e38f62f08e3b819217f271cc395112938de27984c10a7138d637f8b36993b23f464e4e3388660f7c2504e3189f21892716ce2d14c138be5398e2d9a6217f2715ca6f1c532444713ca5b112938961fb88a89c4703241a54e218a722caa465c43b1195322e645854a93bb29944ee442b8976160427744298856018c2144e1f91523876534891914ee3202699c4211a65386e2c585870f11385670a8e198daa209c45b4e159ab6385270bc1df0dae1d6270ac8b711721b5c6994e1399ba1582708c58d09dd383e7078b790f922f7a707c7d50f8e2e0a706cc011c171ec46014e079c06209c4148e068f9f00ac0168aa50f9e38263c68ab89c0f32b40348e05884222ea701c8b71172107c6564e018722010c08d4dff981619945fd4dfd9bfa2f843e78b849bfb1ed43db8b78995b1b346564dfb8756078409e4df9883a0d626fbc38f112937d631e8d6c9be70c8413f4df1848609f24edca4713b537be2728ded90021e226f2c44b1b4d377e6948a589bbb0b540344d618882231a489c8bb11720d640c58c8690d72b0c43589131ac1375e69486029ac30dd468c8a8f1112221c442889f15562aec56586370cfe1a1c3428d61154e2a8c55989ed0bc213e43758da9923227e4312491390d60dd45618d19151e03bc54280230042244c4448887110a225c5558abb15960cb41b1837906ee2a4c54f88f111da2acc5638da714ee24644ca834f07be0fb454d87bb1546012409e848909320f54140827f04060bf41284d45914a33e66918a68922721ac1ba8ac31a322a3c54b8889110e221444b8cf915562b2c5538913153e23c455986eb0c723792489caab06ea346454780ef150a377c1bf863b0c722a4c5518ab3009204f43a68dd690d72b0c4358913152e34645478023004222245558d45065a0d344ce891513ea358444f4d45875e0ec454f8a93110e221455d8acb047211046a24d618c6e19fc6d44d57900221ea435cac312262a5c6b08d57156623c447588e5153e2b1c565844110d5355e4898a971bba2a7c4738acb0dd6008c010888715760cb441f8d569bbb244c54b802300420cb41a68995123229dc6ee8deb8dd637a622088c89bc31bac6d38ddb9a12)) (q (ReplayFast.packedGroup 6 0x18a24f8c88716863b2c4f88ec7166e3d643638b2f0bc21b0459d8639110e2d0c30a80a101362b4c04086a71eae2cac27c888516a63d243758d2a98df04f4754813e93e322143538ec7110e3d6459b86c116761b1c5978f610bc218e403f8a8d010201845a988670dd638fc4578eb914fa29dc7108a5d14f2130463784e913e227f450886030d0e189c3968111162d3ae64438b43107e2cdc7ac86c116763a147634e3f910e2d0c5a9883f166e3d643608b3b1d8e1bac35386c7165e3ae45938d05118a38fc58f4eb99d8e3d6459b86c7165e1a9c3608b3b1d722c7c7b28e3f94fa29dc52e8a7913e2284471f8f4916553d96763888716863d6459b86c116762d4c375883f1ec53ae6763888716863d6459b86c7165e2d4c3608b3b0dd620fc3538eb91ec711044664eb98bc218e404e809b14fa29dc52e8a7913e227f450885fd0c4e1cb475c80bd022203bc09a8b169ec3178431c8b43168e20dc4428b530dd6231453e8a7714ba29e44f889fd1422189c7a4872d16561a1c58b8f5b82223a3a50bca1714322a046f44f599eb23b1c44386151eb63d7e5a187bb1e4e2caa7aec88516a53d6e7ac8887168619ec7ad4f59910e2d0c0f580a1013a017403086e51eb21d743408f5b8f762caa7accec7110e2d0c30a80a101362b4c04087491eaa2cac7658f578a7e14f426c851a9eab221c3dd8b429c43028404d8a7d14ee297453c89fd1422189466c84f31c413d4e33d8d0e9ea320442658f4f914a3d366d685fa9e9729744f84f4996a61bac73b4a2794ba289a7a3c7d516353b1e5998ec71d61255652e89549e8b11047a04f43863211ea7a0c32d1c4a0ddc79d49d994ba276279fcb3b0d7a2cba48cc43312313cf67978b429e7729bc79cc91506d93b1e7638b32935327144d44f379dee2caa797c7b30f7e2cfc59586631e3d049e219809f013a112c2208b23164e103424d81271e5d3cd611382769e6703243014f318756126a790ca6d1e413cbe03e8ad31e5b041c795c0b907ad3b263e88ec916553ca6108834c9e4f028404d8ad3010214f429f84d70a353c9669288c49cf3027c04e8e7899b3190466c48db906a236a78fc7bf1e3d3c8e41a88c69e4329ac4524f1f9a1e2caa764c0a101361ee4764853c9e3b089c58f4d0f8142026c6874f1b948e291278cc13f162d3c5e6ef85fa9a573c0431249f593ea34ac1a54f158876231a789c83f09f23c466ed88c49e1f03e41c08e9f08823c36762836c9a0b027c04e83a31a093c2e1f0832f06953c263e88f078d062caa77ec36d19aa0daa498c93100f53bee6d1872c9def1efc5a14ef59432285a777c80511493ba644a8b4a9d4708243c64a37946e1fa262ac3750936315248cc0ef06d9244626f8788921f222c75d41eb9dee07ac75348d790021e2a0f5c1eb1dea2ccc77e8b4f1d462c9c4878eef1df62c5c7748a57123227e44d08a5b122229bc77b86e70d4e027c04e8e9f071203e444088a9114a0db459b83df10022014219869311ad3ba61c48ee89df7243c7518b2703d6027404d80e1074204fc33e8edc9ddf027404d86370c962c5c07083a1027d243e77d8ea3164e3bdc3538efd169e2c7c7778a59121e29ac7828b2308b63bd404f809d010201f438a8693114a22a4400880507be235e5a384a111ae1fda782c3ed11513bbe77a8b3303d60df4774c0a1013622543e286370c8e3bbc59f4ea39d4629ac4878a591dea2ccc77b8b370dfe2cec3218c629d473bdc3538efd169e359459181eb0dce027404d805f151a2cdc37f869516761f447518b2b162e19f477488ad07be0fdc58f80e1027e183c1ae83db074a1394101822c9dd319f4050809b10223ba2781c7bf16553c066f18a109dff08e41b74efd9dea07ac040807d0d8e1b4438a4efb83d63be635e8b369927003464989649def3bd40f5808100fa1c6435e871a9deb07ac4448b4b1dea198c76e4ef58f8a3bc459f4ef3907e2312778c0a101361f44777cd0f16553bb653a8d3d0691290653b8a7914813bae43387f69dd314fc2728b3e9dcf038409f4ee599f222a2771c8a51dc333e44624edf8fa62c6a76ec7d116553b6e39688a91db3352c5094ed7865a0d2276ac0db06b93b4e237872c9d4719747514ed1844e0a020f5ceb303d53b3e3e28b3e9d9b028404d853c9d971ec459f4ec98a1e2d0a763c88f1d771ee45a14eb39d66223c5a14eb987520e8c58b8b270ca23aaa759c7b91d6322245a54e9d81920d3273bc64d19b3173c3954cbb888237a4517c36b13df29f448aca5d134923f652e8a2e91b720e43fb8b468e6b195c1cd889483d72cbc37386a7010201f459981eb16a61c6438d87350d821a5465d89151d3a2d3c5a58b270c7a3acc44a8a5714b224644878a7714d62324454843308760f7c1eb8b2283d72cbc59985e10dce1a9c040807d15a62a3475c8b3b0e2a3ac431c86930d2a221446988db16961a243468ebb1cee295c52c8cd91232243c4fc89ef0c4e3a3c07780bd11fa02ec0f5801a9cef027c04e8e770946318c59348fd867a043c31c85e1159e2a2452b8a5914b62464487891113f227bc50a86270c4a17ec74780a50952003447d88fd128203340b7872c9d773aec5a54cd98bc2295c52c8919121e27e44f78cd90c493aee58f837d0c721b9c3538ebb11293b164ff8a19134d3b0e4fd8a6d14953b064f7890f1426) (ReplayFast.packedGroup 6 0x11545f7865d112a296c52e8a7d118a1bac4478bea8acf26845fb87c517e2126c8028aa915de2cbc1eb83d502f63ee447787470ea21d343a98fa30ace0b3441884e30a6a408c28482a11fea006a2b3c3d507ae406c03484e30b2614d42d98ce70a12159a80dc2250f153e8e1ea82a7054a0a7c7fe90211f4616fa7dcc3d5165e409c7dc90390092091c1228281044a0aaa802c9a11f87316c5fb4fb794da28e24d0c9a117ae1eec80249a18f462fc43d890048f47239c5fd88ed17f223c45f78455165e2aa44448beb1d0a29f453d8a5d14da266453587a307be102c20488a700d220047cf47a3875a22245778fc3112e1e8a22acaef165e2aa441a845513420c8c80d8bf718b61f443e2888b17ae2fc45fd883917ea09b42058fb684db3e74153832306423ff41eb902d0f5e207c1368069205705ec24f49a193423ed65eb87bb0fa240aa4d0c9a108162cbc554840900d221a42038b95081a2fe419683df20362fdc1be8c5b0f8a2fc4271888b17f620e44538bf514de207c52e879113323ed280dc88517f620fc802c88717e527e63e88bd69343115424e83ad17ee0eac80d8bfb18b60e7c5ca832d16be0dd48028beb0c96225407c8a5714f226844fc836f06da24be1198fd892474044425807b125e299c491900f101e203402d503984fe01247dc503797da054c1eb4455906a2bbc5978aa908aa0c841918493203e2fec41f883917e62fd44438bf70fa21f145eb8bf1206b40b440f806907ae0f540a782a70fea006c7fe84d9097d40ce40e902d87aa1e2c15382670f5e3ff628685091ff911564348b2f155211541ef8407081a102c24a8409172a2fe4034832d203e2fec41c8bf5114e29bc52e8999205a1f443e2882d06922f5c5f88209103e40c62718790a05b407c8168bfaa05f207c3fb85810f1140b641f902b97e640a64438bf69f8b3f1452c4455906a0ef480f8bfb107e20e45f98bf5204e40144788beb17ee40a41ba83ab073e2d7c5ca864b1c7203e41968454a05320d480f8bfb107e2fcc41c8bf5204e23c45fb87c517e21f445eb900517d60ef4577849b1f4a3f0c0f08b951f562d7c196837d1c7203e422aca5714f226844fc836f08aa0db2813d01f165e2aa44438bf711e61f145f8881d117a0f543fb8583053e01a4812c18107ad408e2869021811e06a41eb501f91ce40765fb901b9116316a80cc1b507ad405e64388b8a02b0a7c1ea4f579eae01ea809c2cd0555404635883ff1151403e45388a507fe0ff4357805a85e30bc4177836aa01b114c805c6f11191031606283ff069540260bb834a9ffb3ff40474dc99b9201ea803c69b17d9401641f9003911e2fca7fecffd07ad40062dd85b30fed24a602d8a0d12513ffe0c587569ffb055400d4ffb900a229a7fccfa517293fde6a589fa9feb056c5f64ff39d2a3fc667c8eee9fdf03bc1b74fed8d5e2292496c6eb0de601ec499892d147e29944b5891b008e045c08c80c503a13fae3b08bf091ff23fc0064fbf9f7e128222ac2330c2a11545fd8fd9112111562348b2d15da2304445845517e5327e18d805b193e264a4e6ca5513993fa617182e106d53f9e15283d49fcb0f7c1ea4fe3817a0d2a7f0c8811d3d3eb67df849e9f4f01247d38fac9fbf103445c4fdd8d0e227a7d3c68303c204fc7d3849e9fb320d44618fd89fb702dc0be80ea9fb318ac7ebc4f30f5d3f5610182309fa7012409a4fb780d2207c7cf47a39f4a2e5419688f1165e1e8c5af8fb906f626e23d1cfa515de2aa4024813b1f9a0a040c18495043603ac00b8fb688ab11543d181a50c553f4610283d49f9f0dec07c86eb065a20fc7428a7d14ba26644d289fd149a0d341b7836d0c5633ec05f845309fe33427dbcfb700353f36024868702793f2e11982789f93342474f4fc7907e2fca7e2ca6d14d6229a7d3c0b51f4d3f0e24d8f2b035604324dccb2f15520f7c206840b08120d245fc80690412138c45388010f21210e2ec875688ab2104421807b137211527e0c20905013efe7d783d69f7b21244624fbb854e0f527dcc3d71f5e126a7dbc0b707ad3ed610483489f6713643c44fb187be124c1a4820904f13cb60d584951e593ebe0d4817b03c93eb602481e10d0604f27d5cbf717d618dc623864b16be01246fd4d1f8436347a7d4c3df114d3e9e203840b01d53e962038d209f4715442ad80690036102c7d0c14f07ad3e7e27187889f3b0f741ea817f194d20b61ba837d172a101c24d482b9056019c41649d194ca27427cdc33508960f0a7ccc06500c620ba7cbc6c711763e5634f869b05b205fc66e80689f2729bc50a86b1115205c43964f9188a63e3e37a88c89f1b03e432486289f172e046128bb3063210ec23b4f8986020aaa7c3c6db0db201a27c2c6d50dae01a27c1c2750a7d3e0637487310b3218927bfc06500ce109a7bec6391d313dee1ad83570312039a7bccbb907ce2f3a677ccef1eef00b43c64f7586fe3dce19a8f71886a0daa525ca4b11051486290851f0e553dbe10d878a9bfb37f46138bdf0f862e0a6cfc03d1b3d3db657b808e9ed70b442134f698cca18327b3cb0b011d3d96442888d180d3d863b0876318613d660bf86a29eaf29944964f498976158a765cc150cf62f6a761c8831d86189275cc029005a1842754c88b16a538fe4f88ecf169534ae2798d2a9c430cbc1a44d2b81de))) (q (q (ReplayFast.packedGroup 6 0x3e8e22a8fa299f711547e149a58aba1ff222ac45517de23c44438bf304d2116c5fd883f11122fac1d68aef165e115c22c808f0b2a10cc5968aa715da231c53e8a5d134a29347d38b95065a33ec77e837b16be1a1444f4fa7910e2fcc1d68fa5134111567d3826908b62fec219888717e620fc4448beb0dd6233453e8a5d134a0eb43d88bf11f4a115444f4fa784d2116c5fd8433110e2fcc41f888917d61bac4668a7d14ba29344d283ad15de2cbc22b8459011e16545968aa715da225c24487b117e23e945ca832d19f63bf41bd8b5f18de012424b4fa397ee3e943d14fa18eb61d540f0868e9e5b10cc4634913881a3e9448988b91176351c7cc8591044601a2795cbed0aba1fdc3ff8c8707a21b343514eed9482231a673cbed148b15743fb4a3d83b612924dcc56717e126863d88bf0933f157442a87f692af012429e482d8aba16fa22acb9508aa125e3dd8bd688ab0cb4444868717d62d7c136c37b197d09a67da826908aa2cbc5548497105a101c2058409172a01a4136888b110e223c3d38bfb17ee0df43e28ce717e21764271853904e61e32496ca47147909b624b888717ee09b43d1c7c517e109b624b882d08122cbc554840b00d209a4271826d0f4e1e3470d82750a7109b63d18497110e24b45fd882d080e2e545fb837d08aa128c136882d125a2fec2038b9517ee0df42048b2f1552102c03487a3092e11547d381d90bb2255c28786690a6924b6445849692433f1444a482d892e221c416888b125920b659784970f46221c5fb845515de2aa424e849f06420c8c3e28bf10ace3e945ca888b17f620b47d381df03b201a404784e30bb2143429a866912ad20b624b888b17f6221c5fb87c517e2159c22a826c8f47125c1348921081a125424987a317ee20b4522892108162cbc554840900d21154134849707be123c249840d17f21e8c5fb8495105a26845f884e3080e2e5419688e90bb22fec77689c5133e3ec44dc87ab14de14d452e86371c4d3bb653a8a63150622a444a88c50d4e18dc3738756948b2fdc5fc83df11e6214c5fa8805114e29bc52e8a5b112a223462349a18f8a2fda4abcb5f15de3cb2490c4970f462fdc3e28bf104d22bbc5978aa91dda23a4477892d12ae0c8419189a112420f54522821b202524864d08a45124124b65fd8bf70f8a2fc42b3849708aa2bbc1d5839f16be2e54447892d1e560422796c10b1259291641087f3103e215452283d892af23a45fd87a317ee159c24b845515de3e9424d8b9503c22d7c796888f125b2fdc28e846904a62cb45538aed17d63eac07c889514b629847928a5d14321bd453e8957125a3e0e22888c69ddb1e8c5fb87c517e2159c24b845515de2cbc5548bef1dda2fec47989a1115e223c62c8a6b17d53bb6468826892432684490878c94ef054c34f47a3910e125a3a8c049027d125e5978aa917e61e8c3a88407081610245ca80691f860eb44448beb165a2a9c57687b117e2138c7ee889f110a1e345af86370d02125c5fd47518ea21e8e3d18fc293fb089414049a18f121e2c4d084e3044a01a23d1cbf304d211541d688e711e22fec5f787b117e222243d18fa517d60c842498b950dd63a14433886114fa16c42dd8a5d134a27f453b853d04e60f543f9878a94ef0cb431b868716be0dec07c862b0f360dba134c2691f6909b64478ce684d309b42068bf9080e2e541968409165e2aa4205806907be09a44438bf70f8a0df45f884e30f121e344008a769a3f207c3c84ce797de2fdc5f58c4714d73474742426988122cbc554840b00d2101c5ca8269165a2a9c5768bf318b61ec45fb8bf1075a221444484e31fba227c5fd8beb0f1a2d7c31b8681092f08247e78bee84db09a45778b2f1552125c19083230ea20f5c1ea888717ee1f145f8826d0556091410d87af0f1a14342718a45811e052c0344751965e316c5fb83ad1fba227c3408fac892f09a45978aa9093a12841d683ab17ee3efc0ef87c517e21d4403484e31c361e243c685850b223e0c3a0900684d3125c1348bd70fa240a2490c4e3106109a64908bf704d21f145f88567092e2aa45778493203e0c8c1908b2f07ae0f544478a4511de40d41558ce70436138c3c64a4597d62fdc5fd8aef165e2aa45f788f3188e1bac819889517ea28e652b8d231d292486443849784d2124c80f8bfb092e0c8c1858455165a2a9c5f98c5b0f622fdc5f888ed11e222247d28bf917de2fac5ca8e85065a29f453d8a7f14ba29b45238a4d14d628e45228cfb1a3e2fd440287691dde403c43d87e70d5e24842e389dd0a95347e5978aa9205e40dc03449f98fea1a8a4d0c7890f16136410d8fa1003509a64d08bf704d227e22b3c37506fa3fe2134c9a117ee11545978aa9203e09a4203840d081612542048b95105a159c0344a77914e0824776499986921d3652e89988acf2fdc5fd8bf9065a0f7c47987c50bb22fc4271902f17ea20144538a6f14d2297453c899914b629dc1a48895118a082431b86e70f2216443ab426993422fdc2b383ab16be0dd480287c517e22aa4577901f17f6115459783d707aa1d3447782690ea2223c5f58ce70c962254792806509c61b9c3c48bed0b22339434d4ce780d220c40a787891a3e1e2a3a8c3d5059a406a134c3d507ae0a9c152829f1ffa1ebc134902f0f1a01a426c814f00351d364d08bf717f6) (ReplayFast.packedGroup 6 0x20c38c4adb95b62c0c32c865f16c92c0e5ee865d16b92b6e6108b6d0cb62f92568cadb15a12bfe6718c1e95f71f243e98c2a809f026c0274af786fe0e045aa4af3900a20446144aef983619745b34aeb81f22d8a56dcadb17fe192c5b24ae395c62ec2573c60f0316182a571c8a707da2e6256fc32505a60b1c3fc4adb8c8619745b04ad78976136c5524a8d802a2a32569cf05114a20445ce4ad19842301c3228b6c959318841b74aa58fee29944194a5d8406297254ec21119f92a3606d8a8586b60d6416a822c94f30cbc1c58211069129b621a837f08ed299e2af84be94cb1fdc16687fe94bb0b241154a55866a10d41bf823906d6294e6c48476915718e44554a5191de3852527c63b1d7d006e556801a949b2aa45284a4b9542293a524cac91499291e55a8a4a947f2b145244a23959a291a510cac1147d287e5528a22943b2a645104a199522287a506cabd143927fe55c8a1893d72a5450649e5953a27fa4f1cab113d526ee54689e480732a2c4f14027804e00e2017ca87005d007600e89ba937300ac796408f85ea26e2027c027009d012e013804a809b009c026404581260112023c093008d01160188044808f00c402340138026023a008c011011d003e007808e80372bcc00d4a5195de006a527cae700352936587801a94972bec00d4a499616006a523cb13003528fe583801a94472bac00d4a2195be006a50fcad700352876581801a94332bfc00d4a0d95b6006a4ffcae3003527ae57b801a93cb2b4c00d49e395a2006a042c0850035020e041801a807f00fc00d403d807a006a01cc039003500be017801a93772a1400d4087810e006a01dc03b0035016e4dd805a801b26ec006496f937625ba03dca0d00f52426506890892db28344b64949941a25224b1ca3f12c5249e51f8926921728fc4854905947e241249fca55127d17ae52a85ea92072954481497594aa25d24a7ca55129d251652a8944923f295448f477394ce1dca4efca6713bd261653389849287299c4a1498394ca260a4bcca6512f1252e532894a931f29744c749c594da292a2beca6d0af907fe53681fe816729b405949ad94da26b24c6ca79131924ae53c892a85e7271417941a7938a069a49ac9c5126926c64e289b092b327144ac45a9943216a249dca19127524ce50c8932939328644ff44b7948e12da441ca531105271e5288882931f2934441498d9492220a4b8ca4f11051dce50e877292c728843b9493f943e1dca49eca230ee517ae4f585ea8b5327942d4457d93c615f225bc9c7096d24ee4e484b685e7263c1794939931a0bca0ffc97103fd069e4b181a6816724ec0594935927e02ca499c93d016524ae49c80b280f724d403d4927926601ea02dc92b00b52496492805a9217249c02d400d92160032484c90900192416482800c9207240c0064fa789ca1e3267bc02d19ed33d61bd8cf499ab00cc66a4cd1806a3342633cc67184131664498c5891f7008c47d4d8f8ed2363a7d2c3b11fb93d261d88fcc9c2f23bc70b4dcf86fa373a6fbc6431bed03fe01980fe839b02540e641d1812a07420e7c095039d033e01080ce8637025c18d421580460852120c0350481140601b85008a0700dc28144d1804a1342679c02519e5133e01284ce89a7009426945d181321742022c01f0089011e00f8046819b00840664f2d85923f52795c8ed1fbd389e1d18d469373027c4dc4e11873e3e92682c8ed1a09177e0168e108bbb02842ef451b807e146a28ac03f0a29146601f85188a2f00fc28b44ed805a13b2027c039009d176e05085dc81cb02842ed402980520392074c02901d1039e01480e681d700a40754325813e0c92194c09f06510cae04f832a83c702740f141e9813a07a2025c0390095013601c804c83cb02740f24ce9807e33a2083c03b020d042e01d810a821300ec084424f807a093a125c03d0495043601d810c89d300b427440ed805203b2193c09f064d079e04e81e6849b00f41264251807a0942277c02d09dd13ae01684ea89e300b42784231805608c2116c02b045908be015822e845700ac1154cfb813a3eba648c0291fb531be2c08f48885700b421548fb8ec21dac3b6800d042a23ec532897294b7192c74f49b9858e0c9a489c81f0f15159e0e5838d08f11156024813c84d311545fb82690866159c1ba83ab073e2d7c5ca832d18b6223c5f5864b01f2324444a45679e5a11545fb826908b62fec5778b2f08ae116404784331552159c5fc840d122622ec45c8b9506fa316c4478beb13722fbc6378f85112a209452d8bf514ba20e4673ca7d118d26e65978aa90c861bac795456788aa2fdc134845b17f62bbc597845708b2023c2198cfb111e2fac2b38bef19ce297452d8c6f0f8a26e444a4c6f97d6192c63781e116bd159e134845b17f611545fb84330c86369c3e28a7d17e229742b38e269e5b11545fb826908b62fec5778b2f08ae11640478433090a12247968bef11de2fe467d888f18de1f145f88567112a296c52e8ce794fa3e9c4638801100a20d46738bf498df2fac57786370c8e192c5eb8b5f009231ba7d3ca6f14fa229446488c70d4e1b9c41c8bed17ea3e8e2ae869a9e5b11545fb8269090a116c5fd8aef165e115c22c808f15521c744798cfb111e2fac62386eb1f462e541be8f2b912a296c52e8a7d1e5a3a5441a8f2b17e9)) (q (ReplayFast.packedGroup 6 0xef45548acd16a62e345fd8c410d8e22ec45b8f9505b21f346178e07103a43442134aa99f2e2fdc5bd8aa90dd6437e8018bea861f0cbc21d83e1061d3e5e3638eb921be3e5c1c9838b16962f447038afa9f2f437c36388bb116e0b6475c83bd21c2417c3738f970d3e1a6c0308081169631143e68611167e2074637505fa1be1b1c45b8eb9077a232421d90e320be1f348728e07103a3a545a350e58d8e3ae459f90571d2a30a282fce9520bd438e36388bb116e0b6475c8b27084e3e540bf81890d4618442da8c6f103a3fe67fc8bcaa1c31b1c45d83df1d720cbc53e90790e9a436c5e88e211696381c1088c2aa1bf1b1c45d83df116e3ae419783bd16362e247ca90df14fa436c80f8f2d884234cc66e858f0d463cb430850df8d8e3ae458d8f950dce232421d8b7720ae3a545c350db8e9a361c1a58895017a18dc3064ebf9d963afc62190db0dd643764448c08a1b7435c5c550d9910e30d283cca83122e29ec4d68a7d0e9a0cbc21d83e120f1435e44390871869434e33f907c9d7f0ef475f8b531eb22fea75fcebf21a62dea86ac2eb12010c3e1a583c308ee159c23c80a702ce0c3c06789451261434e554907b8dd622245f54f9591763e5445b4aa995522cbc19787c917e2381c5e1843b07c20e2c83d88c8a0ab412c36586cd20a93afe19783bd1eb2222475f4f598d8e22ec45b82d91d723e5c7ac881d104e01a4868c17f03121a8c30890cf8b6a31ba75fc6c7117622dc16c83df077a01745998ebf084e1a7c73c81411b4e433686083c29eb31b1c45d88b705b23ae47cb8f59031201a466e86a31e5b02dc7964f5985b21b1c75c860d0c2219ec2c784eb00d212ec7ac50cb847232ea716ce2d112943265c090c78f8243164478c1ca18720e464050c193622a0a85fc83f183942f6108903aa1771ab43548ca0a1730e4c84bc32f212d42de4478c10a0071f0480150b5907e3202735c20b041e39aa859cd2d0c0534be1c880c91a5e38ea858c4c10f1942be2f185e5193942b62e7865b0e5538ee3288e3aa0cf2d045808ca29d97419c7658b7f182a42ae44787c1182142a60e68732a14f0f841a550a58cce182a851c5c90e554286104878aa13f0e4c44a509d8f1a1e2416b822aa13741fc5c45099863211da84bc3e9212b083c1a4506791123b2a709c81d1c263e1c45b502d8b9e2f8a709c82911720b54165878f0ff21ff426f85b71c253b2e8168ecb20ce305a829c6390bc229f45408f4b1bb2414c4c7506798322e648039095188e2dfc8338c149b5336a452b509598322ff45cc908f200e0cbc5f68c130bc241d483b50938bfe0d34848c4c11d45423e40e88b711721e242c6908d831a1b7a834d06917de18ec5ee50698c7219045eb4ecba05a41a47658c16a117369c2b39089922e2a0a843cb1308960de411c9080a10b245480250839e262f9a765cc191d962e62840c9ef20093b2e7658c0ca0ff0c641c58476a0fb0ebc44f4ecba00e2ff419785ed16fe3b2c5e3843b07160f846d3907b94fa29ec541874d135a245c83cc34b0786159c23c8167014e064c0a280cf128a257a765cb371562415c6098b1314fa23f47659077910e3042838c44b06d93b2e5bf8ecb0472363a765cb37112613cc27c8bdb1d9641c283ac76910922714839ca7b118941c6272889f0a760ebc0255069973241a460c506f89ca2fa2834d069180e41b63e98b7ca0d3401c834506b89be12fa834cb7f181a305432190678726419644a906394ae40ce6918b12a05b303c1de902d20654186227844d1945417e5628b4b20ae30e2816d00717fa17b460c8aaf15ea2ac45bf8b371732305c8168211065e2f1c82b8c130ec62c4c53e874d122a263c2f385e908960de41b5836d1c420d3411a80f907d6033c4828946a0bb0cd4821505b886a2f5282cc099012a1cc282bd04b0db61b6482acc871a6622e27b6cb371ed9414e77a862520921caa52ac31914a94146268904f801a273a824c4b50b3217f42fd80c30a3e15c4824503d865e2712819d033110a40f45d8504d9206257a81ecb99207a2fb2825c8b711761084643503da07a303a824c4d11396274464e876d0a05411e4a78930a08b2c4c821c9c514f540fe3b387650ec200dc2fd8e8f0996030c81f5041839a242c4b5459f806e167c81fc503001a275a81ed007183230345bf8bfd06f217841088639166a2bd4557903b14f62c4a81dc32f1a52265c4e2834d1c421d943b380cb01860fa464e8e4920731aa481bc4cd0bf540d66028853180540ce8138c14a05b10ec6be8a78a053257463a5027a0422dfa811cc7512860332810c7cd181d36663968d990d52328a80fd01f07320e3c5b9501f96ee0e4c5c8500f870e0df45b94a7987c229e2803cc19181a1bac5fe5005866a0daa7fec5af0b7214f27fcc7c916ed3fd61538f9c9fbf2b0c6108b0916922db4396872b038e070c7edc5cd0b8e328a7eacc05180620dc3f44fcf81c6106c1ac4fcd81f218aa7e2c389070e2d527e1c60909761a8a7dfcb810cb22de27dcc301060a081a7dac08d0b6a1ffc53282a89f6316e42da84be9f5f06e40854fad8b5e17727d5c5b90a3538565898e149eef20dc3f34f2d836a057275fc08100fa1c6270acde91751338e0158f769627112c4644b0f976e0cd4585c44b07812c1e2de88670e2f022438c47138e2e022c3894b03810e) (q (ReplayFast.packedGroup 6 0x43b42f185fb225b12bc4e250ed920a240c4b08931028a44b281dcac51696381c6154ebf865e2c6458d8a93152a2b645c48e070c9e2e0c44a8a59144a265c75f834d207617d643e85f50f0a20047014ebf8c9e225452c89ad16362a547038b8315b22a4c58c8ebf041a43b4819512d85d60f22893c141078543fe7ab8c751c9242ec2668602a067193c44a8a59132e418c52b8d231a52231446386f10dde113473acf57126231d472490bb098a449448145438afa150c81990ff0dce1bc43778e7517a22c9c5928ae50c9e320446187cd2222225452c899720c626b419788b9116e0f7c35383c307824354892c5e5018638b2262c5e3098a17ea73ac32f08760f8487b857d0a8640cc46390ff0dd61bbc3788e751c4234f44cb8a63137e11e43928895224539d62be854321fe1bc437786eb087640cc463832f07c243dc73a8e7922470cbc5848b492246265464789ab06da411c05583c2a2470cbc831834b0186448a73aca5714c6323c48b8e74a2472c245a490472246268a823c36d05e2411c07f5123935a0f0c86a83c0a20313043c750ffa0660cbc464844f089a10ec5e88b27164a2b9454f864f112a296453089971dea418c84b8d99222e073406490ff0696440488dc3df1175445e4b289671eae42ec889c59d0e5543fe54f8ae5164a03241a6820b21fd40ce53e8d8704c22f4473cc64f1129098653e874d1506245c21d83e108ee09847104543865e2c6456c8b8916ee193c21d83e10a86225446388c914b21bc43778997135a418c1a583c30782030c86a457d8afa0de473c4e838c723a3a73cc57d1cf23a0c88d90330dd6444c88b511f91122cca889c7c9222540ce81991130f9215f2819c8b907be38848198994a23715f473c8e83065e0ef488d911f0dce230c8929123135e270489388bb07be44ae1e1912982821a7a893c6cd222a2a82892c3bd117222dc1ef86cd1c42109c4cb82cb137e20d484c88390ff22f3a88fc3bd223615f4741911f0afa448c53e911c95432a84643910ca2471d3471083df07c2440445d511f877a22e41ef8e21132a44166918e149d0708241088e8322264412741ce8304220ef488e86e722361bc4888911ea237017402f89f1084e22ea888d11b222220a46568f94a223446c7ca86cd2221447e1088209223e1e2c5e55121907e2f3288fc8b907be230c88f8997137e426288fc8b907be083c105832f20c60d2c06183191072211c23b89bf135a0f0c1e08cff828a33fc148511d877a385287fc8b9116e0f7c353865101920d2c4ce8d311dea38ec301872d0e5642bc0e385711c913a0e1088023065e3a0c88991170dd643fa889d11b22262cfc40e8839168d446e55c881d10722b02889d1191c0e4446643910f907230a287fca7d1bb222dc88b86a70c721784312803720a53a0e541891714fa084487f8bcb1d062074886c839179d3a0e10890a1179539e62be8e830dd639e46408a7d0e9a38841ef83e1117622e44f891010f92444273ccc810afa084474186eb0dde1bc4373832f14f626b4889910f221a27c445d83df0d3e050473c83c2a2331b34702510d9c0e443288bc8b9116e107c4f8910f1959444e53e874d20c629ec4d6820f0416008c1979113089a10ec5508b27164a2b944988c751f2a440445c83df0696030c87390fd1205444e889911715422c9c8808f94a22f2a0c48b911587c24262889ca7d0e9a418c53d89ad122a0cbc45c83df06960f0c06180c9028a257c4a780ff06d944468868e07221f2224556510d91123002882c8b713e24412885c19b06d93a0e2258e82a20b22e445b841f195a00b43c88ab89d0715f44628a7d0e9a44141ef8e831c4144264448bc4a20b15f44628a7d1506245c87f874d065e22ec45c89f122023a0c1a680c90f924414883c02b005a3822882ce071c1e2d9c1d78fdca207221c55e4e8394fa24547415101954232b441487c9179543fe3a6891508760f8423b8e2104aa401287ec5e30ede263a2bec57d21f71bac87cc88916f943de06485671b360d2a87acc8721e70a743fc457d8afa43b45bb843b11920ddc2a1ca83122e29ec4d68a7d0e9a0f8421d8ad915262c647108b0b1d7e150a876ca95163620e487648138876150c464457d952a2c6c40983770af943c62f086269027204c22788c51506245c54a8b1b0afa2c2e1f081c508f1204e4628a7b135a29f43a68a9516360cbc40982b107d232b445b8ebf1c420d3c1ba80c916aa2c2c1438b87103a227c3438e0e9d7f0fa454a8b1b065e084c15a8b830782381c21d8b769027231453e8dd9065e204c1ba889f110e222431b8b8516fa17844c787970c49204e56c8a9515262c6c58c85430afb2ddc7038b830f62221c5c2454394fa1d348318a7b135a0cbc21d83e11d7e0f0c1e08e210696029c0f7814512be25844ba89031216085426386a90a86204c2e6857ca1df17844c750eda0aa2e1a831c32f07d640a6065834a9d7f2a0c48b8a7b135a29f43a6832f08760f841e183c1069611dc053814505be40a2554cecb1d7e2aa48318c42a1d7004c007803ca0c730fc5c590630dd643468688c08a1d30d2c0b483c28adf1fa42b787eea0c72e2c61f839320c64382873c95d130a0a441e390e5814e0512871c8210f1d438644a87c10c8630d44478c08a1a31f047cbc88f18690c3e52c8a63132e26b448b830e9553) (ReplayFast.packedGroup 6 0x249c7ab896122b23c1445386b30d6a392468bd0970572345c4ca5159865e29bc534874d1356453c1e147df97020cbc1f68c210726431c52c8a571a9626b469188a70782231c40087df050620d43fc8c1ea18f30845c085ed218e319a796c32f07da1aac7828a691356348c1e183c1118e23246d382eb0de20c5479690f914de0fb41bc82eb0e9a0cbc71090970696453c10585ef12c2263c4c491578fca0a42796c6ab1e0a29a469188c90dde1bc446383ed065e26ac1e082eb078629cc77a8a6f0e9a3d2c6ac91111e5a2c6456c892718ea25840a280cb069e17f40f791449e5b0de4796515581960d3a8a9c88915e13cb67a5911111921bc446382eb1b4e1d347109063212e082c79643158dde1bc43558f0514de361c18a8b8922a3403c73c43158d563c14537874d07da0c543278b09169231d44ae8379229f0cbc831834b229b030c0a243158d563c14537874d1e960cbc1f68d59062a0e4c5848b4918ea2574888814501960d3c2fe911384164512888c5e5018617f218ac6ab1e0a29bc7a58d5914e63bd45348d231b0e1d3419783ed1cf23884831909706962c245a4820b01860c526bbc6f31aed16962d286249bb71bcc6ed8db49e5b22245788b3106293b2e1c9832f07da296452b8d4b132e26b478288a721723884831834b0af6082c06185f31c922494481898d12b6260c3b7814505220f1a18ac315098b1bbc88943159eae131463a425d877a3b2c18a8ba716e62c7c5d2825d172a3d643e98ba295ff1b1c45b88bb1e5a3e5212ecba516e62bfc5d1844b04ba44445ce514b907e2e7a8a1c839174144463db8a99910e2e7a12ecb9b15322c7c86483df1c0e2e4484c88c914fa2a0c48a891706fe11dc12e9004a19322ec45c882919594266375905f91122e5a57fcba517362dcc3278aff0f9a2c7c54c8b73173a381c5c8901f112a295c5318d23122e231c46486e7222222e41ef909895ff2e9458f8a9908762e4470387cd17392ad63278f5718ea42ec55a91451c592ad606380c1098b392426288fe95531d9c3b288fe8a871bac87843159d960ef41978543184a308c55a8b3b17020c545f786c71eb222ec7ca8c2107be1b9c1c9905f21b629f218acc2517022ce45598af9077a2aa45e4843b07c20e2c864831514f2388460d820915fe231c8a18a8295ff1e2c40e888715fd0c561c583e108760cbc4ca899d132e26ac6918d31137e0f0c1e088c7119211e423b819f05d6169c0b383151eae31d448689651c92257450781cf028a1bdc064863f0bd23a3c2bb85fea1932e045548bc907160f842f683bd2192319c5319143922e3e2a864d0c918412aa659d8ab51c0e1f2460d49819072307a2a1caa90a862e2c621898122862dba8a4d0bb1c7645162f185e511fd450e8a19145187d451e0cf81c70e4605142f28d2ea28b1944225888918121bac2f08fc91b4d420641f82392102231a8a1c0c9072219445a68b0d065e38e452c8997069a112c1a3513f840a0aa24c0cb8b06f2260286ecda721b926065c58981187e44de4448c090dd6435a87bc6391b4e42f453d4981969a2c34327889514b2265c4c08bd3087640ce1a38e4c93032b1c5a68469161a043c4c082658c9e225452c8997212e418c5308ef514ae348c10583472066113c22688c304c9150e55485431d9543b63db8c2e8beb20743c545438a862e342fa838b21da2f526ccc3e121ed17d689b8b8d1b3231045a88b1115960cbc8768bd507c2222460586390bc244fc83190971c420d2c104820b018617d48a18a79185d450e3c5881d187a1da48a0c887186d17d61f0832f131e26344d789c113da0f0c58585f4a27f18e41f0832f132a26744cb8c8f135634c44df836d06d60f0c585847908ee03ec11a8167062a17d62fa8144a27b1784605513b8c7244e64448c0aa26f43b482d511793ea3a3a876cb8d16a62b347038ebf8f9230ba6cccb5316a22c445658acd065e0e4c327889514b2298c6948997135a1f3448b9063212e30bc7038bd507c239341a5820b018617d46cc8b0b028a0f0a6cccb53159a1f346178e0720b517d64af89611206242c35484c48afb1f5c5f445438afa150c2fa8b1b152a2e2480f8e07150f1f145c145f586f2150e2be854308d23afc87685f50f9a2a2c543898188960112132c64f222e07346cc4045865e193c44a8a59132e0d3406480c3212e418c6888a611dea295c6918a5f130226b446388c90de21bbc0228f5718ea259472490bb039a1734399404585ca0bac1778265079205143eb895f123e01122fac44b0be944ce14283c68beb40ec87685ed065e17d46239133118e44d6447883f186544ce53e8a7b0e9a0d342f789c50ec244c22fad0ed0bea369c81d8c070f6e44c64478c32a25f0bac65145f5a0762d245848b4b158a2b0c1978a7d14f6289c3a690bd0bea0d32876c469065e008c108820b041e40ec327889514b2295c5308d29132e348c77a906315162a1c81983471186113c2268d99222e07340648e750b3a36d4425872b0d5239ac494893d938a17fc257893c9ceb193c44a8a591a5239d2543ca87159e381c57e43478c9e225452b8d2311921bbc37888c714b2265c83189ad1a52082c011832f21da26b4694820f04160844011832f0d5242ec735892918ea2714426885105d624f425783c1068e17fa545ca8b0122381c59e50eda24a))))) (q (q (q (ReplayFast.packedGroup 6 0x10d45ea83af110e04ec61b80ef1dfd134e5fd8b8d140e31041f68f052022229c35787e3133626544ce89db1bc6364c40b8bfb16a22c445658ca1124a27347e18b7113b218dc6ff867b17d2010c8a0844721aa31d427b85290c4a1e0425684d2a28306840cb81188a53170c27b8528a1ab06943748c7493b31a9c4ec906f97d21f0c8a04fc38cfe10d483e8bd493b345ac75f47e38d4e2d445888acb065e388484b834b041624a405e898b1ed218343088c0b0c6e19fc33d84c116e22fa405f804322d2179c27a87e312760f1c390c9af13b2376429487210c4924ee0ce91608fc70ba414887e10fc624ec4e34a0797f60cbc1f687cd185e281c537874d1b0e0d2c44a80bd1a2f18dc32c906f0c1d281e3e68c2f17f63c143538a071a7a298c44a8c6b8c6e19648b58be8940f0fb45fd87cd185e0cbc1a580bd0c2213942be40059e5a09740028b8108960de4480cb3915662be419783ed140629bc534874d1356348c1a583c3118e23246bf8169014e458c0cf890094070cbc1f68f05114e15ec68b86b702da05dc1e1834b0e9a26ba35bc6b7121628124b1cbef065e0fb43e68c1b12c629bc3a68d870696225405e86370fae31ac307496397de0fb43e68c1b16722acc1978f05114e1a9c86d89af12c605dc1a58d3d14c6225431b87d722d62f724b1c57b065e0fb435b8a03140e28144ad805b212e0ae44078995078e0514003800901621f044b1898c800b3cb4197825d07da112c0028b7b16322a4c86a9195119229f453d874d1a9626b47829011114e0f0c1e086a70d5e050414182b9124a25144ba919b17123f0c1bd8b549f8719fc306860b110e22247e180bd01aa1a7c35189eb23160d3a8cdc3952335467600889eaa3370ae48cd80cf069e07bc8cc519b800e029c1a791998f0608528cac6eb16fa403c8ca50d595262c6419783ed21d243544648a7d14f61d346a589ad1c420d2c78283c307820ad40f780a70d5e2494494890b12ea262c4b08215028a202c8cbc075052143568748ad916320cbc1f686f10dde465c5378a690e9a26ac691834b07860f0446380a721a9465e3758b7d0dde1bc48748ad915262c641f68f05114e1abc38f912f112a46564448b88a25f0cbc52c8a57132e26b46918e210782231c161912e800b0de4002518b8b6a082438c82070112093a8c4c6370cfe45dc82c8a8f124a242c4a2896123111f961a780a7019d17ae0088a3e800b462c19783ed21d245bc8c98a6f14d21d344d58d231a22388484b834b07860f046d388c71192082c05382eb0de205144af8961128a262406782910fca263c2f58005231e46128c9d0e9065e0fb478288a70d4e1abc68b8001119229f453d8a810e9a26b477a8d111c420d2c1e183c1041602f4306863720b246464949161131601d48c1c80505210006449832f0dd6350c8c780009a8721ac6a18d1080031bc41f688a71a2e3c1435790e9065e460c4858001006625841b68145134626b41e1518f91122cc2874c32f07da43a28b7c32f07da45bc5378a690e9a361c4d58d231a22388484b834b07860f046d388c71192082c05382eb0de205144af8961128a262406782910fca263c2f58005230a2d248c6c65d1c7145be19783ed1e0a1a9c357916f231a232453e8a7b0e9a24544d68d110786442e8859160a31b3c148c6871f1b9e2b0a8c6cf050e3e45fc8c188951611462e8c0907b86f241ea8c4d167019e05141a7819b041618ac31384b3120541ee19783ed20f643a68088a6f14d21d344d590e8a0f72cb4553832f07da41ec4648a7d14f61d3448a8d4b135a0db478283c303361abc8b05187a02231c406251858dde1bc419783ed230629bc534874d1356348c1a583c30782231c05f90d4a3071bbc378832f07da3c1445386af1a2e328463a8847118e29f453d874d135a45841e14d17865e345a8c0cb2d154e2fdc1c9917f112a400e8018c46a2ff0cbc1f68a5914ae352c4cb89ad1a463c1480883c311921abc3789160a1471abc851517da2da2e0a8bdc0bd069d1676650859d18e945e64248c3284c702f4131834ea2ef199433f8b608b3b1bbc262859d22eb1abc82087308fc31f841484d198042007c68c8116a2e713943c851718c1a2fda8b7c32f07da2d2459687cd167a45bc31b865922d62ca28b7c89514b2265c1a580bd0c2213943eb8b28a2db1fe452e878aa29f10ec226844f229d45ae272860aa2d3388484b820b192d459e2f480ab0c4d453e44a8a59132e425c6508c750dde453a8b2c4df0c15458619790970696242c053896102893f8e7f1860ca29f29f450a8967229e31d285ccd372171453e2ce81cd0e613cb612e8f2d184a2e341bc914ea2bf07347c0514f8d563c145378d870e9a3d2c1f68e791c422a746208209185e222460590b11ef93cb6197825d07da112c7968ab316721f7c8a7807511122ffc2f086f522c223228a7cb8122be0de459c8ab3065e0fb48b1914f118d458e19783ed05d60f044d789b10e9a29d47108a9d114e082446b8c1aa2bf457c5c0516194fa29ec4c78d4b135a3c1445383c10d661ad43f081fd057224a44c58290a2bf2be45598b3906f2456a8aec32f14de29a43a6898f13560f0c1e081fd0fca0a4402b820f028a030c1a7515b865e0fb48ac8d7f229f29f453d874d1a9626b483190971e0a0f0c359914f12b639228acc32f07da) (ReplayFast.packedGroup 6 0x2dec327900f112a112c640912514b2295c6948997191e411c80282f1019238ec63a834d03da45121a3c6ef0de20cbc8198391068e2cb45768bf70cba38e43c0844b1902296452b8997135a323c6cc836d200a0bc4078823518ea25744c28839028a0a441e4434787221bbc378832f0ca203248388071187e2b0c584844b1902211c1a38f2d18e901c637786f10062113403850338dd640cc86f8bf6a1530d344e2883904221dca819d033013202545a4864f04c940ce37590332133301c89a8c80a0670cbc3278fdfa13e295c647844b008a34be019803506e501161c9864f213e29644cb8d132066011202bc3911192113422788c5065e1944064907121322b0c584884520be25747ef83e9041e425c69789950bca45144d58285078e015c0a24fdf96122b0c1c88651019241c40878fdf142a3d2c3a6914904160d3284cc3910ca203248388e390062298477a84c49ca720743c74d99865e0fac7294ab5865e36621a3c6e707221944064907100e22b0c5628b4b161226bc37886ef18ea2ad441a832f107e20e461c834702ca0fac6438dcd07810d1e61c8b0907221944064907118ea257450a89af15860cbc7ed8733068e0d348a3899d079234c414190ff0ff220746154347930a2574197821104160a448a29149079227b40a2898d00121dca038c0c90ca20e4437786f1065e38e40188a5900e2265c1a3834ca0e3026404a80930e66046c4aa8a149e5b3d2c3a68e3b22260d3255ac32f05620fa41078cad1a5e1a7c8a28141226500c6064865107220cbc71c878114b2298469489971b26344c1a6820b156a00cc01881169b9b0a0c3fc4d9d919210ec22783930f021f8c84f8a5914c2265c77a8d130e5a1cac68bc1cd12ce173465042658e66367484f40458726099402247e38726225466b90628f030e4c85c45499fb642a212ec8c319010016002825d174e1e045ca8b1d15ba2a5c5cd8b730fc6345c53e8a7b122a352c4d68fb71e5a1abc3588335089641bc6508e4912b6260c6e6838506da401407a80f1033608d411b83c30792327463a88a305221dbc42585490fcd373619a844b20de2d5c33f8dcca0df0fbc45382b9078137365ab844b0d621abc58e8a971c92256c44f833506ea0ebc1b68b910336373282fc44f089a31d2796cd4b1aca3cb44448b971f87112c19a8385197d3cb65c890d316ad345e0028ba70fc62e6c84c8b1293370cd483847e3800a09745d38781172a2e6c5b98ba3133629f453d8d871a961f8c3538d1716ae0e7477fc65d1129345e5d18b730f9a1f5c68b47e38fc62e8a4cdc00513362e9a6ffc8c9089a113c45488a50e5613141f785751945266e5d18b9b13362c4a68bcb9d172631ae33e916a93372dcc3758b970f8224ea3f1cb73114a20043e687d7173a36bc5c9478196e61e041c2899b17461e045cd86ab163a2a5c5b9837f18d629f453d8a811e9637646a58ef5115222941f783f111122e5c37586390bc21f8a635cb9b1336112c6358ba29337403c3c0cb9b0f022e8c225899b14d2348c635cda720bd2a761f389d9839611e24cdcb9b16e61e045d1844b0d562c7456e8a97115222941f783f1133619444ec88c914fa2a047a589151dea1cb439585751c920cd41b69005022208d485785fc93b72c7c0078013002228724ecc781174642645cd499b933618e482f499b8d5622a41f883ef1aca22942258b1d152e22245cb86eb0bc2369c53e8a811e96376477a87e39efa189c3968579121625ac0ca81cc8f032e6c3558b1d15ba2a5c73c864f14b2295c5308d4b1a463bd445488a5098a0fbc1f887e31b4e231c4648b970de21e04428893b911e2e7a3f1cb1d15ba2a5c227844d0f0331d440a8ca080871f045cf4005800a30640028b7f06f2010a390c889200d17263558bec808700145bf8005181a001412e844b155e2cd48bf85c9182a010c8c98a691a46369c4448bfc8b93225432187c10a5342dc5fe44d3830e04fa021c32f07da112c5578af5166a2fb43558f0514d226ac69183c1118e23246bf82eb0de24562002c005171a0de47968005171a2d445658c25065e09741f684d321d2010c4ca8d3d191e26ac53a83c307823c1445382b90d5e242c4b0836d0337066c055814480872fec2948c4121d22d44565832f07da38841a58a9d185e010c5378a6914e624544d58ef507861c842e4910a8e43029c067894112b60db40cd814480870fb4197834b017a43a45a88b1115963c1445386a70d5e3da43068611181618dc33f867b09822dc45f480bf008645a42f384f50e42425c494898b1c42082c19783c30782458403a819f0fc23b0a294cbfb0f9a30bc2948d3d14ea298c78288950d4e31aa294cbfb07da1f34617832f069602f42948f0514de361c68b88948a530fb4197834b017a425c5fd87cd185e43a45a88acb0d4e1abc86d860d0c2224944d7863709ca25141e1889517d245840538a610336064c0678d9300860462269cf2d000a2fec5c68c25065e09741f68a071882134c5378a6914e61d3448a89ab1dea38841a58a9d017a30bc2948b710b92461c3c045c98d5e17223c0c32f0e9a0d2c5b880bf171a3884105909716a22c44565893b125245a41e3898b05d20a443b7898f0bce44e22e4c0bd17f61e0431b867b17d21724399811104b309641b747818c1e13948374529971a19fc30784e5009e)) (q (ReplayFast.packedGroup 6 0x2404227896284c30bac18a420f86fa00c41f6825d04c229f453d874d1b0e352c67e8895114e08243c18801041e2dec7df917317050986018820f15b22a4c58c844b1b4e231c4648d7f16fa1bc413088950e3e223c7828b8514de1e648424261a1d20fb452c8d4b1e0a229c357912e841f00c412e820f0896460212ec6ab1cf23534782420f8062015e22590e90bda112c8b7403180ae00c412e830f171209841ba838b0722436c85e8793111e311c6038bf714fa3d2c10786ad01963a3a107cb6d17ee2d245848ac317122a0477a8a7b135a29f46ec874d065e301c2f0862521e2271425a80ef1ba6274c4ae819b21fe0fa410783c7069e0a1465850ffa176345a6e9c51d0b9e013c3448dd30e610986018825d061e098486dc6eb180e223c85e426184c242f67cb8b889e531734395426197122fdc53e874d20c60cbc7948261213f223c623426197ee2e241308a7d0e9a418c84b8b4915862a0477a8915065e427c5f28e770b9e42ec3988967039a113c854c19506d9427e3c9826114fa1d34831909716922c245618a7b065e14744478c070bc242f4801ca7d1bb229ec2f0862520a6271485d84b513a7259c4e990db0a053ca65a48b09158629f43a68f4b019219441a68209042230ac8588dbf8c0617fc3548e6a861f29f46c3830f22a22dea187d09f0c9e400a12ec03114fa1d3419783bd1b7e1b9c3758f29171230fc60a8c07089609741c8830f0cc64022794c03114fa361c794803114fa361c8c68dbf0dd61b9c3a6832f077a1f4c8078b5516fe2df4333830e9b7f36fc8548c14a1c3260c14850df98721d8c61550db95023bd453e8dd900ee457a68bc72d0e56065468b50d1887642e61f085669e533ca45c550a99b7e3cb63e98b7e9b7f00c453e8d871b7e2e2c61f8f29872643826dfc03114fa1d3419786c71b7e2e247968b6d06f2402433e860d22d602f47948c2aa1330e2c83c50338c82173c66c81730e613cb60188dbf17123cb48439130a0131f545f24f978f7a30ca796c0311b7e2e241c88a7d122a0cbc603844b197d36fe3638a7d1b0e1f4c8c68b550fa21f145bc8c6b170500c601880569b3b1dcc3514d13836a1a8a018c0311625250e0e687e3924e25aa3c0c7310ae61cb23b9c17d016e00a2038c071112900c637580312131152619783e10ace0f0c1a3c9ad137d097660a86eb180e1b9c5b683790cce0c3c4ca8c8f06d6223c11c8c3280631bac2a4825d072a197444a8a59132e1bac3738031065e0ef43e98b7f16fa0c3c33187d116f10976375803104ba0d1c2a4d0d117150d1e31b86eb0dce0cbc1de87d316fe403c5be830f111e26545c28c8f089632043cc836a861f1b1c75c860b0c1a1a7c34d80bd02fa02dc0ae84bb0b020d2c045807d07be158c64388bc84bb00c400288f304ba1a9c37586ef0de20cbc187900715ea2cd45bf8b630cce0e4c84f860d14b2295c2258c81017a265c647904706da0dac1a682f1000e00240578239042231d44e288390ee50c3e35386eb0dce0cbc1de869f0d3605041a38393213e0c3c52c8b151662265c4d686670c1618347cd8581017a31141ef834d117a08444148b3c868f1b9c34f81410d363ae437583bd1636403c5be8b55112a199c52c860b0c1a26b47cd84bb0b02037c06a83df02ba22f40458c870ac50c3e1978393213e295c647830f0726427c52c899704ca26b43c086e70d4e1a7c0a086ef0de217b4197844b118e0f241758c751286261441c8291000e082c067834c84cb0cbc6df425d8dd61bbc378832f04ca097457a8b7f0726427c52c8a57089632044cb8c8f208e0db480282f1000e002405280af047242a463a425d8dd609745c58c090726427c52b8c8f0896401411c8f9684bb099437386c70d3e050412e4265813202541328b1884bb1bbc378832f04ba2a4c56c900f112a296452b8a61135a323c77a8c8105e23e6c49383e107d60fa41a3425d865e0e4c84f8a57191e0974187c033006a0dba12ec393213e29644cb8d1314c23bd44d687810dde1bc42f6832f061e112c46383c307920fac1758927068d00c6018805797021f4c61040458fa62e02018c25d008a2dfc2a48bed00ae305435686a9006115265f688c90a921ab43548aaf15ea2cd460a83930c9e427c6c3914e8a933054327909f1b3a01c65308ef520b1011637886ef155e2bd459a8b7f17da305432780710f02427c3f1804514c2113421d905f1dea249c85d834792d6152212ec34704ba2c4a49ec81d117900c6064865107222324226844f118a0cbc71c878114b2298469489971dea344c1a690590422082c018892900e636d44258e6b127936fe1f5900884bb1a9c19786e704ba2e245bd869f02822b645498b190e3e1bbc378844b118e36fc4d78d87201e22526dfc3c907860adc17590bb18e90976796825d0fa62fda6cac57b194109761c8871f0e46032412e80931692046c6ca909e84bb0e4437786f10dce1a9c197807115862c2434f814104ba231c4238c7521760fa46df90969e5b1c7c37786f10dce1a9c1978f2d165a2bb45fb83930f02427c52c8a570d3e26b464781410896320480282f1079220e411a8c751fbf26141484f2d9e5a1f4c5a44f2d8dd61bbc3788f2d15862c2422583791902448c1f490bb108e31d2796c71f065e3f7a1a3cb13065e1bc437786eb068e2c645498ad91712) (ReplayFast.packedGroup 6 0x2e3450d8ebea1b7247c4924a1b971a23b45ea831907c2448c86d8bfb2276286a898c88f186d286e5c688ed17aa0e2c1f08e210412436c5fd8a1b21ef17d461e4a1b971a0e2c83183e1065e0d2c7108a1b041608240619097063244cc8988b5116222b2c87b8a15226b3d2c858d0b10bf544ce5c6838b07c20cbc1a580c320c6425c5a88b11159643a4898c9bd225d286e5c6831907c22d445888acb0be639ac2e6872b143644be5368b8ca1b72e344768bd506320f8486d9123932e26fc53650db971a23b45ea838b07c20cbc1a580bd21b6444a50dc9171435444e308910b89ca44063ea8be8a1ff180c87dc209220143a62f990e90ee2263287bd0e90e56173472490af193a43d63b7898ca1d31aa42f98925131a43763b78902a1b71b1c60c50d989ca42f2863c0bd0c2142f6331860aa1330004842cc4120ff1f4c5c6507b814a03fa663c209198d41c6333860c92031b1c30647e58d8e45aa3f1c7e3039d00c653d8d4b14050006000800500621f9461183ed17022ce457c832f089624045f79071119235fc463907b14d226ac1e1819f1c9541ee41c8c1f106a0fb44538801102245b460d5079833e4562838cbef07da2ce4559832f14fa29ec3a68d4b135a3c1445383c3078241bc35986b51002204448589291836400e4b0898b0f1608241a780c30be605144c780750fc307f43f0490186f217b44804fdf8e9a0d2a7c5ca7b1a9626b478288a720de0f0c40a8f6982da1ada751c5d110f51f965c08b3915f20cbc1de88ed179210ec1f0838b1f1627044df89bd0e9a26b469190971c420f0c1e088c9061f35fc463820b033e0bac63a88391fbd000618780010fca2dec3558f0514d2348c2258da7118e2df441f8d2f911e2e123f2c001061e00c422587e51b4e43e23f2cb7f15262c641f6832f14fa29ec3a68d4b135a3c1480888a707860f0483786a70d5e2004402881102820a0c492890b12522e1c4ba896113161fe434f86a30b6e1f940a28007014e08541a747e5832201d438c82911ed207bc8bd4001861e00c4000844b07da0cbc75187e50de21bbc375907b0d563c145378a69122a348c4638d2f231e392e1978a6913560f0417583c314de1d3475c807b124e31d44c5896122ba17948a28145041645523f2c3ed065e232453e8a7b15021d346a589ad1dea3ae47829011114e0f0c8378e4b0d5e1aac4008925128a20445f8878b04121f92751c3ed065e400c4648ea30d563efc638cc711e093a8e1c88ea3065e461c5538aed2309400e1c88ea3065e461c1f68a7d14f61d346a589ad1d7233f484b8f05114e0f0c1e0820b0d5e46427edc92922c2262c8cb4fbf8722388a765cc7106953a8e59686ab019219448384e4b965a1aac7254d5189ca183a131c5e70c490006018830f04c61bac37883ed065e3a8c2258379000243a45378a690e9a24544d5834b06da0f0c05380ff1aa2066a75cc02100460d3a751c6f107da0cbc1c89187089600045378a690e9a26ac1a58cfd212e0f0c1e080bf041605144b089891a46231c42388390521392e04c80950e5d374e7828ed90e55258e1a58f05017a204e353860c84c700c418783ed12c62c4c53e8a7b15021d346ec8d4b135a3bd478288a70d4e20441318ad515fa19fc8b5881284c70fb445388171e0a1abc35390110bda0cbc225919307864624131860c9b7f02647ed496380620c3c1f6832f0722461c5898a7d14f62a043a68d4b135a3bd467e8d110696425c7829193114e082c05e86a70d5e113c226860d0c6e41648b08e49078e260c8c148138faa2ba2187c031000a0c3c5c5896316f643ec4094ab5871a2ad2409c8ed16ee2b645498b1906ee0cbc1f0843b119229ec4d683c11506245c53e874d1c422c2c15a881292c700c418790fb061e00140188b8b11da2ddc21d88c90bda0ddc83c430f806200141878963226d344e3d88c2c93a71784312496391da258c6898a83122e32c45e18dbf08960de44e98a7d0e9a418c84b8ae5164a2a7c197851d210e2f344478bc50c72178487b90029b3312d42814d13865e447437886eb221210ec1f0838b0632231c23b8847107227044df874d135a425c1a58e2107860f040538169041633fa4b1c32f0722258c53e8a830e9a245c6cc90d11a262f0a6dfc6eb2211344e06483910e9a34445728b251e9619441a68dbf098208447518bca93a71f545e049638896369c463883f110e2224601430f861e305c018800513a62a0c48b8963196310ec550c3e120fd274e01889d308761c8446449d3800a00c44b1c8ed178d1f7e21d88c88a93070c65143158b5a176a187c031065e112c18790dd14fa24541bc836b04724362187c44b006217b400288ed0d8e0c544639099061d0c563638005006223b42f6832f077a20d418a854914fa42643a68b2716b619fc1bc860d017a037c1a58aa11d2115263638eb91192369c37391770d361a7c306860b0b0212ec3b980df01aa31140ae805f0116020c87a8c6e862b1b1c002803111da0c3c36385ed2132152446481411c950c3e3ea87c917822f2c142c67b22d509863b9869e841f16cc2b140579a261a6a018c031041e2e241bc8c2107da0cbc02b844b17ee1aac7828a691356348c1e183c1118e098446440579842015c5c4420f8062083c57c8ab316722e041c9828517de431c3ef844f089a3b2a142c5ed0726))) (q (q (ReplayFast.packedGroup 6 0x26547df8ab916da1bd43368c0689970fb419784cb14de1d343508bf71f7e2db43419008899710ec227863716922c2456183ed065e1c7478288a7226e205483c84cb0d6a1bcc4858c0712d619a433681d117ca2db40648fbf1b42380283cc6a117ed3ce61bc844b0fa62d245848ac307da0cbc60a8f3914de29a43a68a9506962fdc05e8a909e731f4c5a48b0915860fb4197871d1e0a229c50188150d6a2a544ca8ab91c47067c0d183c31e7226ba55cc3ed065e456c8b090cd23012a561f6832f1356348c1e191811afe41e2350c675201119ae08983ed065e112c4648a7d14f61d346a589ad1e0a229c89b83c107862054402837902da0cbc1f68eb919fa1f4c1058b491fb5132e78291370d6a1acc830430f936229d20b4c7d31829044e1978005077a044c1878b8b16362a5447581690dce2ae431b86850cee19ac3408b5516f62df45bc80c90bc22dfc36086a11c0e412c5c18b8709961d8c2ff8e179a62271a55cc6e711d60ef470b8ab916fd385e37388eb152a2c6c1979177170e20e422588c714fa2454711836d06f6385a711c8eb21f21b9c07c8e1796fe2d54360896d83c21d620b4c32f12da2ddc21d83e1119229f43a681690d0a19dc5aa8b7b157b0e34711416992da2ddc1bb90f912da2ddc1f0843b065e232453d89ad07860f04541891714fa1d3456c871d0696388423c8477017a05a405381ef056a064c189909b16f61784064898f039e23ec4b28979048232ea4b6c32f077a43e44758a95163645dc5c38887170a460c83a87cf8bc22dea187c113065e00143e7896d157a2c345a68bd308760f841c5830e957b1b9c19783bd11d6385c34286770cd61a043508abd178a2fac5b083e1071642046cd8fbe8d431b0445b88bb1efe0b64213817f030a1a843ad85ab01c9385e47586e7077a2ae41bc8e16a10310ec88a4e17978e10ec88a8887137a24dc6084abd865e1bd43798bc715ea2cd421d83e1071644544e089bf137a1d344d68d231c420d2c84b83c32302231c105816918ea20e48734ab98d821d6445b88bb030a2a2e16c842692db25b45454aad9c2e31d2548c6bd0c192a2e4438c3508960de4840496d95721a047078ab90cd61a144788893065e2a441c8844b1a862ab4373916f12da2a2c53e4a91962e2a447038b6295732af43e488f103d61b9c55c917b181d385e554898c957b0de447888870dce385c0f590d714fa2454225900504722af45284a8b922a1dd437a86f315162b04225836d200a00cc30f80fb046e08d449890dd131d435e47881eb12db430c56047cf82261f3c4b6503b897a16cc28a4e058dae22ea4b6c96d0716457a4b6d087110e2f323e7c113000a435c4b68e0f11e20cbc5898a7d0e9a1f3c4f881eb0d0a19dc58b8b2f22363efa3e7c96d11e238143e78e069c0b221c8438c1092db221c4b687c9210e309a671c8c51d2a20fc618496d91e21a040f58ce314a21b5c7024113800a1c7481d8b8b171246245bb901f0876044c463883510722e1c3e290f71705044e1f0832f14fa29ec541874d1b0e26b448b8e4d06961f1444a83c1078611e40f782b502d2064c0898215039e25b44bb5189a0762e2c5c4800523122a1a8bbd04b0dae45da8c4c8ef152a2c6c7038b7ea30f13048c2c0bd0bfd460e4778a9516362bfc5bf430f861e44528c0c44d22ff211c4634d5b904e356a8b7c09d01422cdc360875a958345046098ac11c0d458e0ca81d0a283458c40e802b005a1e3a0f5d16f013a02840f5875ea1371b44306503ba076426c8a0517b8d823e528bbd04b202e107c7c2516f813a02843ae4aad955a2ccc7038bfca2db1b4445d5169806e00cc3144a8b95162cd28a3c769138940ee8a391410fa62bec3ba903aa2ab0cbc1f59154a2c7342c2108a50a07740ec60a515f887644548acd0891191451e002914711ea426e8ac915f132e26fc84d515fa2b2457c4638a83122e426e3e9909aa2bf20d441c87d317a230e453c90f718550c3e4e089bf137a1d344d68d23212e38841e1830f07814576368916aa2b310ec3e98bd0a2a303242ff514f8cea1af48b5509b97a20f8484d514791de45063e98c3ea27744dc8568e4922731abc40a88a4a15b1ac432dc3f1115115262e7865b215a428c39886b10a9144de1f79135902e229a7adcdd91e963d6c87851339a4a39e2891c2c3114d00160028a99224544be3de8b9e95332dcc3de8a98872f0e5c0e5847aa24700145d191138fa62dca885c239200943de40e916ca1d312ec2c084eaa1631f445c94ebf8ee6184250dc43b13b1199640e8dae800b00040028b8d06f21992503ced90e5d19965c68ebf171a19946208a071a7a29d450d8f04a133087c3c54a1b971a30943558bfb0d4e286a7d3c2910781286e50d867b2201286e8b59100940f2e343328c41184a281c5fd913b0d563c145378cfd041244bc89a425981de0962503cb8d19fa08247d391008ccb30941c9825d140d00160008b8d000a310c84c8ebf171a23b45ea831907c2448c6128b8d11da2f541c583e1065e0d2c05e86650c6e286c89d8bfa9437442c5c64665971a23b45ea838b07c23884104832f069602f46128a1b16a22c44565866517f6444c4e089bd225e43dc7a5832f0696030c8318e210412425c87490b0a25f178489c5113971a0c648974665971a444c36390070cca442e885860e9437) (ReplayFast.packedGroup 6 0x3e4260832d159a2fec2f0863f019227d42ff89ed13ee323c4ac836d08de0452566cb53159a445460c517d882a105c8be51899352220a8becf8700d2163c45b51159eb21b1c45d88b7082a105c2c78068a0b70984443889916a62b341d690ed185e381c60c4261808213041968887186e2224605889b06ea310c88a8c2f04c220043c5905b16e203e48c483ad22fa2e345f4823909ca0dbc5fd89a30bc218fc0648d290bfd46265b884c1065a0cf41ba8b53159a2f541d983f7043608944fa8bfb09ce137c0348a2301b218343648c18a0b74454617826110021e2c1048c43065a0cf44438c3706ea0ec41d78b8d14ba2f5411c83f706922654647836b086610d45df83dd07aa0b5482d4261910e30dc13090f787623f8e3de8b8c84c33f8c4d19115185e310c02084c1065a221c61b88891816226c1ba8b7101f20dbc11c8b8d075a2f541fb826113ea2fa42728bfa9fc744546178c430082130419688891816226c1ba8d2921ee2dc47f18bd522fa2fa42728bfb22a3178431f91509fc70fdc7f189f517f543de6a58c43075e31f45ea50d582a61a8a130c3f709f20cb419e8b5116222b2c5b880f90c9227d45fd8fe3134627ec1b78eb906da18a427a8fcd047a17a447f86e7183243546128a910d7a09827f1c3f71a96265c87b8fe2a2fb221c61b83ad0f862e328b7c98f22b729bc45349f58bc218fc06489f50bfd453625c851aa1ef1a9c45650ed986e1edc5c64041865a0cf44438c3706ea0104621915b07620ebc5c68bd5047243dc1fb8349132a323c1b58433086a2efc876878d213a087c52e83d507ba416e0bf84308083221c61b889906ea01045c690f7229a2efc8b7905b21da2d4c56690c91831416e11c832d16a62b341ef83490f6e26546178c8f1ab60dac210905aa2df2e348b78c36a29b01045c68887186e45348b7c78921d945360208b8d110e30dc5a98acd229a105c3db8d5b185d453602088871132453445d4041910e30dc4448c0b1132226c1ba83ad076201045ea514d867a30dc5a98acd171a43b43c68d5b14ba06041ed50f7841208448b74041865a0cf45a98acd16e203e487b917d177e46244a989a306da10cc8a68bfb0c7e010408a846f069546265b890f7067a2d4c5668d29132e0d2c1ef88b911761a9c8c48bfb231718fc71e51898c1e3e1c3b99183859a0f6a8bec32d086a0f848bdc36d196732cc4d1516f8f1a30ba8adc89b16e243dc4448c0b01f20cb419e8887186e0dd4621915b132a01046478bfb06de0db43078ae7047210cc3b98b8d075a457c8b0cbd5086a2efa8afc3d707ba0b2c218515b865a0dd41a6834b04120fdc3c68bd5185e0eb41088b8c808318fc2f08995133a378c6c98629022e13cc27c80410a762fa28a6c60f0c161dcc7c3911b87ae0b2c1ee5115910e43e63d88c36a1ef02f4064860f17f5439e1f38a54a1af0b9c0fa828ea12f0f5c1ed82ff20253cee220832d1e7631f2843c36d1d7210fc7ab508190fe0d2283cc1af03c540262b584cea007089c410881f06ae0d6c0c480689fb72cec008800f148d32561068c949f170ff440d88a69e7300dc6508f389f0b0e846a341078362041a79cc5a31e23069463a4eb986da0bb41b744f58bce13d43144e4b817e0ccc1a54d698c1a183c0c68d689c47012429d4e0189c242f26d0c011002600ea558c65f0c92301a549c4e70f11280e3608b3715623e12089c0050226000c2258ad916320fb41978a03152623248c088c71afe20d441c8b871c0229bc534874d13560f041e1819f1b4138061f688a7100220448be4a9395262c641f6832f14fa29ec3a68d4b135a3c14453913707820f0c35986b510022044485892920062e0a6d0cc7512ba2614505834f22aa45326a1c657019238e466b834a957318f48784a0b83de0ad41484a0396f62a4c58c83ed065e1c7450188c9118e1b9c5058a6913560f0c0a08d3f16fd2a5615a821494170fb443488a694070fb41978f8a927f211427b8f108cd7140c3144289869e45341e3407783e60852039c6b702ee00c6850834e801318f42f086271d4a2252001c113000a0024144844b06f224fc0188a0307da0cbc039866b0062280c001899500ed000e78286b5226e1acc494898b07da229c402832f1356348c54a83c12302000c148407780623c1435a913714061acc4858a0b07da01cc197871d069617cc2fb8e2322c22ae437b83c3006e00cc4d78dd90c5101ce03b807300f2456a018ca03127e00c2501c893065e350a49fc7bd110e2d02350c20911ad00c61f6832f0e3a00c4501866b94de29a43a689151356348c67e909707820f0c8c088c70416067c41c8291131601ec019836c806300c46bf439192b22802144c3ed065e112c4648a7d14f61d346a589ad1d723c14453913707820f0c40a880502da0e441bc828889971c7435b439180d601b40379087110e419a144c74d065e0fb467e820b02da3ae47ed400982260fb4002866b0fa62b0c5848b491e7218dc26586a107222db4341866d0cf22f946038bf70dea1bcc0048a691c9634ea004c5e107da0cbc78288a7226e1ad43598811100a242c4928ca112c231d48c08a7d14f637644c789ad07820f0c14481450336002431484f9127d1a863e984cb16922c2456186a114d22a5483c46a18fa6132c5a48b0915860fb4197871d1e0a280c35a86b3152a)) (q (ReplayFast.packedGroup 6 0xcd4536834707814a8615387fca5330d6c1ab818925314a7e1ab929d881e1044034529b86b60d5c3c5878d0312163c94cc2d900d1400e5a190030f1532963f882d7194a3e7294bc3db0d321ff28bfc2e322fd4a5645288a9102a0fc4724529387ae0f740c682cb00d14a461d383a900954a3e2058153031d1a2e345804b0a714a36183846701162192945c591031a01a2944c17b02bd4a1e20a88b8a50b321c21288baa50718443c3835c8e4b1c9445492818e461c7c6c1472594de29d46c38917112a1c9423c527f918e35fc91282e518e949f690f8337120549ee06d80e302bd467e8cf869e945318e4065927314523a3a93ccb170022004c0078a18a4ef0cb41bb836aa4eb1734354924aa4e70724356872ca4e306240145191906e2e82885cc0322162eba74dc8e11d35445618b8ca284c712a4131402b805644528bec02b22f911be015846e9b4300ac6d04d5b8056356a8a4c02b2321405e0159016a0af00ac82b50038056400a130c02b04c135a60158d689f2b00ac7ca50c98056432282ac02b20a9380e0158e02a1d700ac8754aff80562bfa825c02b2095384e0158e129feb00ac7fa408580560212581c02b1605020e0158082807700ac01d40878056021a01ec02b007900fe015803e9f0f00ac7c34f9d80563e727bdc02b1ef5381e0158e0694a300ac5284d33805634ca656c02b195933960158ce480d300ac0344ca78056329a643c02b190d32a60158ca8842703240e592450426046c8a4891d008d49be7b68e9b8142027474d526d8b1e13aa935c67d005149a633e8136a4cf16042b0526385a20c9a930c39b0396360a92ece291381496e3e987c513d6089c4ff524f8056496c47188ed147e10740418085249e119c93188bd24c24972932c2c90551497620e925d06ad498e92e841d06ae00ac92e925b11da28fc20e808513760b5c1ac87c513fe089c6ad83250306126a927c02b24ba496c4768a3f083a26ec6a3835924c222f48d7909702fa356c927526193c600ac4dd8cad0452493a92fd24f147d496e20e88bb0056107492e89bb24b6405c45c8d5b0b2220bc16b8356a4bb0e8c1cf8a3f0fa627aa92dd11913c549660c381e4a4af06040af4f35873e3cd2788c59b1e2146be8d78a3f103a493a929c35906ba0e9c11651af805600f44dd8c87084a209440e8085004e494c19391af06ae09fc11651af93fe0e9c8d752558bc23c3a929c425249e28fc1d188ed117649460c58358a49f1f144ff5177805645da926c1f50481492e375872aa493238445b48ad87ee22b264ac4cd098e3252923c6290b46189a723c6271c8e04528bbc8ef22ed491610683310699490e07c811498e331c467e51bb90ae46ea109c3f304260d4212dc11904b611ea920c6f31b6948fe4778e8ca47b2124463523b8a1614e291cc1cb022948de41a87f8a46b1a0444f5233910238ea918c853189948be2228ca2a45b1aac74c522b8bc218a2914c69b244f16f43fb5225832e0664464522385f20c9a910cd4b137d0bb60ec875685c30bb417041f783ee07b41a442e185c211da90fc3390bca271290ec0a5192d21de43b847ca437226c1ad4e47837e391a90cca7d01f224541b8521788260d7290ac63f1d3d42561f99094a42711841ea52119cc2090215dc3f306920aec23b4935818624d2907c64307ea07246c1520d8d563c12905c6670c1d48264ba8214a40f194c44a520583f225f41205203860e1192655c2a5195548063538758a3ff0fdc220832d06ee29f454191fd8e9a245448b834906d609548fdc3f708ed47e61968377087e47de07e836ca0530fd48144d83912a360c23c4e5186ee10d472851f59072231a35cc90b140a1ae28dcc1ab0219441e8dc88c8a20735346314ac587ee0324355834b0e9a29bc71245238bc218fc06489f5069626544ce8de31b26148a015d10700562b143d89102a3e73b2c453484b90963d5a8f8c45306da068c46451ef87fa44d207ac45301ea0db2752c8951d4a18a28f6c92f06dd47ae3638610a3d3100c8f3c90b1369479631e8894a3c71acc45251e183c20eac09f51df86fa0972704c4ab0a95100607e8626805b242c4da8400805700b401587c51c11477627c8f8ca3b7263452b51d9880e0f528ebc2fb06492c2e21c8b0aa3ab113c80551d3872a350a6d8c8451b61474642286f31199473e31e8e8e82e311ec0b884768ae715c42b98e98a39b472c23c817302de3a3a8e5c17902ea3a3a8e4c8450dde23128e3c835119924fe379893ea2c7045c8b1811aa38b3ce431451c386420c228e0c8ef117546fe1f68920a37b114417888c6a3770a943fc51b99afe37228dbc44106d51dee6a5877b114917e62fc834c8ef734a44e2877b0bf546d611b8c74a36706ec0da83d8a3631d943b38c9ca35f1f244f551ad863229b28d5c9c713923e3274bc5e10c7e032474b8e9ea35318fc78751a7827e04ec0d581e69e0317847188f011ced46966d18cd8862b14ec18a853ea34718e40e58ec11c7946864c68a68997318e42f08e9f197238ea8cfc5b50d45466e0d781e6a32f1bac70a5195873a22528c9c6610c194646410881f00d1463e07d8902a1ef0ea482dc0e106b137761ef835c959b13f427f8c7688df108c21280688083221c61b804121ee2dc2130c8b9116e1e2c0c68ddc808309840208889181622641ba905b17aa) (q (ReplayFast.packedGroup 6 0x96c0f585e1162e18fc050809d13e21a043ad8b2b0dce3c4c743425b9d8e178458b863f03322d3c2f6807f00fa017404088db0d6a1acc7b68295169623944788b53164e11946c18b1f04b60f7c1f38b2307ae056c073908791320d6212dc441070203e456780911512096c6a588a71002204440b8b3f194235ac58d831908ee27044de89151bb235dc1b880f72369096e220838101f2254c4d189bf13f629ec1b884771d3e18a492388c705c20c5c41f825a9b070e0406483f7065a32cc6bc4295962e0e244498199169e236c35986b50d4e3b1c2f08b170c7e18542f6871d159e028404e80911512225452c8a5714c2298c6918c8f1bc6364c48b80f91d3e18a492386e70eae1a3c28e82951b060fe402d8e49124a283c843887f24fa13f412d8075087a1be41b882ef118d096e0488acf151239248438337125225fc6508f3918ea0dc40e0825b0481360e07c92470e3a2b3c0488b2711d22d4c07b82f31262249c48f896b03a204643e9804685e7211c7c14295912a295c6f180f9248e18a474f8c8f14c606645a7871d01222a2449082f3164e0a5475c8cbf102e3ce2179c89514c6245c52b8d2301222a2495882bf00b6328450782f30df2070421f8d8285e72b3c048844124fe11e214ac33516460cb458f833701f2491c0cc8b4f159e024454488e916a62044402881701ee2cfc4948ca11c22262c63a8b1b052a0bca958cacf012211dc21e8441087e243450786f89e8f0fe440b89209d7b03241a840f781ee1bd431345a58b4e16926bbcde31a4635da71ecacf0122110c2228c749a9f08841ae48db962e4ac446d8b5311d2239459387351695236e95888db16563b1c2f08b170c7e028404d8eb5169627c434092b90a7e14f426084f31d79236e03e807f01023db476385e1162e18fc0cc8b4f0bda14743e88f5116962cfc4f88f0911b622945378f4b0bf638f42608b1f0f1a089c7a348db80c220044028b470f1213a42af869b11b6353a958cec70bc22c5c31f8199169e29646948d4b0bf62294260880110223a82784ca7d14f63d2c6a58ecfa56e17ea731c4c11bd9393e1f388a69b832c5c1ba8395073a2c7c6908b1a8def20e478a41998dee23ac5a588e100fe01f40408f6d03323b3a6bcc441197d31162af869a8def07ac7318b4b0dee0e247848b168def028404e8e4f0eb601fc03e80810dee35e46e046f79cc62d2c6228b530dee028404e8e4f0eb61b9c0f58637103a2d1c722cd1d1d2935e6050809d1c9e1d6c62288bb1cc62d2c5a986e703d618dc7228b1f083a104c5938b23112a10ec6bc4e459cc62d2c59f81eb25a64ac459786751c894b4e31b8d1aa563398c5a581eb0c6e22547318b4b0bc2028404e8e4f0eb61b9c0f586371bc6189c45d83df0f9629846c98a59132e34a42f08637159e02445448b2b0d062c5c07980c91c7a17fc1a89245098e325410888ff02e6247474dc0470235398e0f586811eaa2caa622ce4f00fe01f40408e9a8def393c45b43c580fe01f40408f6c8333027472780a125b61b9c3ab88ef164e2d4c0cc8b2f0cf21a7c58b814125a6296452b89ad1a461bdc40e893d07be311441a88c30ff20a0c1e783c5164531166b08b528def1a6c34f807f00be02040308b4718de158c41c86110032231c9588c45055610cc7314199a5b623bc5938b5303321bda764c5410d351bde5a38839070611046938ec88333027472780a10dce1d5c31b8b2716a61c74567809100fe01f4040881d127a0f7c1c184411d92296452b8a631a52265c691891708ee11e4189831903322c6c6b085a7121a283c37b8d6b25c24b7c4ed52e18de61bd456780911186211c23c91cd0fc54b6e4778b2716a6110496d52dd8142027496e8756a5bf195c0648d4321f60d42778c0c9162d3b2644a8ec90c6e2c5c7788735165d4b6e5a992db1d922c5a96ec6fb1e322cca764cec916663c2478c4ec98cda3b2296dcec711de2c9c78c8d7925a71cd459787d10cea2caa6e0d2d3166521de43b87309a870e546a180c91b814b6615f8476a5af238445d52d58142026c27285389e7f056c1ed4b37966e3b1c321863d1e7d4b4e37d8f6ca5a31f445a54f4f900a3d3a967c3df06a14b360e58efaa5971aac77752c982b61a8a963c25104f54b166a58eee9d373a6c7b6526f93e249ba961c9c5134632fa960c4a308b610ba95fcfd104954af604e809b00fa4ad2754cea91e333c6431e8647165e2cac6878ecea577114442388cc8623348c6ba42f388a2211c188823705e54ade2608ded11493c6676e8f191c7e4ae459f86150142026c030853d0a7e13cc25c84ef256e225452c8a57132e348c6f186250c56220407788c925763f3458b52bb813a026c03f807d010204dc09e80bd01c2276c1a6821108822c6c1d58b26a573028404e86e70dd61d5c59d52b7813a026c03e837507122c5c95ac13d027e02d40864f198142027404d8d0f0a7a14fc59784f30982178495a89fb139234a453085ff112a02f41ba83891e314ad62f080a1013a026c31286290dce1bac0778b3b0eae1a9c2fd8d2914b222541ba813d07122c5a959c6150f26028404d80810f7e4aac59552b180be018445e869f188a104c3b952af81c21832956c24504f54aae29e914d0a7d4aa640f84dd0fee16ec25f52a78842321a952c41307a94a8e40187e6959322045644347886a) (ReplayFast.packedGroup 6 0x4b5463e83df16462c9c66083d70dce10cc22d88c916a53c0e14a8b43018e39ec7448b3f010201fc03e8f0713b62c5c58f861109ca224c3068f2f0d2136d63778db49cf73c749728e89167e39ec10d89bb01aa3c0c7448b3f1e3a4b9473d821b13760a5406a8b43013a026c793813e9cf70a545a192e5013e026c73d82811d122cfc0988f1e9cf74b9473d8f0387562c9c040807f00fa3c1c4ed80c716763c0c5378d871bee3b1a781c29516863a2459f92e30c2213947814e7b9cf64b92783d2e51d122cfc1138f071e6f03841d2835a9e0f3a2459f829516863c7c0638b3b162e19747448b3f25ca089c79b860706b63c1c1ae4f379d122cfc62f92e49e3b0a545a18f2f1d122cfc26f92e518be3a2459f84df1e3a18443058017052a2d0c02e80291e4f19f47814f1d9d122cfc26f829525ca3cdc3c68f270cfa2c5c78e8b1f818e2cec9718b1f14dd4b8e35388a49e6f3cdc14ac88b05292c7e6c3918c852b2d4c9728e89167e027c04d92e316460a545a592e9162629ec6a592d5163e395e1138e56a5ab0fb44534295a5aa2cac9728e89167e031c59d809f013601fc03e80810cb24bcc1ba8294a5e74b947448b3f124246fc1ef83e7163e2c9c978c22725db0e7c1ab52e3818e2cec5a992d516564b947448b3f013e027404d807f00fa0204976888f166619044438b4b1e321a4408692e3050204d41048227017a276c1be8d38a5c701fc03e808106ea0eac1d292e312414bb644780c725aa2cac03f807d01021c649768f6ca5df19fc1d88ebaa5db33044f892d0a5ab4b947448b3f018e2cec03f807d01023d4c68784e525aa143c5a586370cfa317c2798b33162e276c8c68a571bc6222c5a992eb8dd63f32972cb1b25ca1f4c5a552e596364b9474352e9818e2cec375911ea5cf110493b52e59d122cfc3e087c316963d4c59552e3964e0fdc4ed52e1817a364c08d52df8ce6043296ec2030459479e8f38404a5b719f430652d381c21842960c2a70ff12cde0638b3b0c6e193c59b92af165d4af604f809d00be017496084a4a573005407552b3886a39f2958c3a50cfa03843a8527d91c636da937c32d06dd09b6196826ca40f005c0144e81894a103474051b59dca231a89ac6ab114938ce37585e10d5638cc3124f5f8af615d439945438c72150a79ec0c700093be604f809b0502080413f4ecd850209fc10082308a2f12f428b4e898f8a3a245a54e359bb229f46f5419984a209da063c0c7165e06645958e3516963d4c7448b3e9c6b031c5978199165619d477c809d01421d5c71a808100fa2d4c96e871b1d9a143c79e4ecd818e2cbc0cc8b2b0cea3b3271ac09d1df202840638b2f03322cac33a8e350ead07ae0b98478833307ac0cc8b5311ca4b420ccc0c7165e06645a58677226a221c7af513583323ac26e5c3f71b0b0cb41a5419983d623040cc8d851b952b5e26f8ad69b9707ac59388f125a10f1600a815c83d7028404e8ef90eb60f1437f8b53018e2cbc0f58677169619e458b86e70c6e3ad452b8d231b9637a45934dcb83322d3c050809d1df21d6c1e286ff16a6031c59781eb0cc22ccc33b8b4b0dce19e458b86371d6a295c69188c9086629846c98a591a961c7404f80911512372c25184a106ea0f7c4538815102e1adc0bb817324853be60638ef9165d445646481a18342189a790d1ef19453c1e1ef837512413bde04f809b00fe01f404088950f961f5c1ba8b3f16360a56140822704b70df44ed40c7818e0a5412d4e339e4227ea6e5c09f013a296452b8d4b1a4622a471988c884b7372c593825b16a607ac4788f069c7b27b47a58d2314de231443488a49b9706645a780c7222a18dc336868316662cac2f08dcb14b2352c76e8d29099238f276ec3fb1d5f1ad44544e3d9b96298c48b80c7222a19b459986370bc2096c5a98199169e3b745a58a571aee348c757810f0e3a2b3c0488a89236a44d44858ca11eae25ac71e81cf118e0b941c1847a9b97031c88a868316563b745a58dcb1ded44d61fc8a591a9644d28dac0c7222a19b459986371dba2d2c7578199169e043c38e80911512259472481cf07060fe48f2892114c60afc48b847c89931acc26485faa22b096c5a98edd1e0f2d2c78c8ec69dbb096c5a980c703322d3c2f680a1013a27c434287570dce3b741d48ebb91124af2757c0c71d5e2d2c342888903d6226495e4eaf84b62d4c2228eaf119229f46ec8d871b962d0c75d8ec69dbb01fc03e808113b63b3c1d88b1b23fe37a2767c09d0136017409f813d016a03aa75dc0c70bc218f49598e311e0d372e6e58b330c7a318a6e5c0c70142026c3368383240e372c5954eaf84b62d4c37a8ec69ccf0e0c1b84e3f959e024454488db8626445212dc8db1d8e23945a5825b1d523aea12dc0c711b6239412d48db818e07ac14ac68504b71a0c76e8b4a818f2c5c763863f018e096c75a8b4a84b70a545a9825b00fe01f4040926e818f096c050809d11b61b9c3ad89f103322d3c12d8a591a96236c37380a1013a1d6c3538ec70bc234a458b863f0bf6295c6f180f90c5212a42fe80c703d618542f6809115121a3c28e88a9114a15e4162805b1cce273c19b877b09a1236e52b8de31d8e178490a8b16852b2c5c763863f0bc206645a7829516963ad452b8a591a9634a412d80a1013a3abc373875b0d4e3b3c71f42959d8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8241ca8b4710623ad472a8a5914ae265c6918eb116a6184447180bd259e22ea093c08100fe01f447389db06fa031c59d8b271d122cfc3e98b1b1bbe2d3c327808100fe01f447389db013e027404d80911512246435386a90d5a3db4196889514b2295c69489971a46323c0938209050209ec3c5878d075608cc75084c118de2c5c1b58d4308660f7c16084a11252238c4db869b16a6100c3738b12824f020403f807d11ce276c1968e89167e3d5459585ed013a0d341a48e9d017a0f7c58b88bb127a0eac76788e3168e3f4c5a98839024e231a48cc0c716763a2459f864f010201fc03e88e713b6027c04d889514b2295c6948c8f12320824140878d075613047998b169233265c040807f00fa239c4ed832d1eaa2cac04f809d1a0a0d341a48b17017a0f7c1d58fd31232126a6efc0c71676193c7aa8b2b010201fc03e88e713b6027c04e809b04b21aac4008ddf14b2295c6948997191e38cc1968eb7162e0eac140827f041208cc1a680bd1fde3f4a75bc08100fe01f447389db1d122cfc06490ff1d3939ae04f809b00fe3be2719c08100fe01f4473825a9bbf031c59d864f010201fc03e88e713b60df444a4d05932e34a4040807f00fa239c4ed80c7167648cc74e4b439eaa2cac7448daf167d2cde27286109377265c694808100fe01f447389db018e2cec5678091151217fc30188810d521ab4735834c91cf2d0c5a588e71e3e239c1ba8e89167e027c04d8ed091cf26ec4438e89167e3d5459589bb11ce2c9c4448b331a0a2d3c66489ed1bc63d4c5978b371bbe096440087890bc2028404d8081229a14f43438eb69bbf26ec4448b33018e2cec3758f5c93772d2c4738b27166e3d545958e89167e031c7598b331c662d4c78c8edf09ca13645978ee90d1a17844dd83a1112a08846ef91869c672d2c75988e7164e3a2459f8f551656031c050809f013a026c02f80611c6614fc3c48ea1106249f420e8e5511c61a341d084a49c673acc59988e7164e2cdc7448b3f1eaa2cac2728b2f1e4e49f45a78cc91bbe38ca793ce89167e3d5459584e50982031c02e806125be1b92774cb4b165e2ccc4738b27166e031c59d809d01363c6444a868d14ae0e840698de31e4e04d2763c44b2009395e05e835891cf2cdc4738a7d1b0e3ba45a1c8871686395c3de8b1a91cf3b1c4738b4b166e449c97a8b4ea5ef1aac7be512791ce2d2c0638b3b166e3a2459f807f00fa020497b8b2f0bc2225452c8a631a5226b448b8edf09823df42ff86a7017a3db497c878b06ba3a841ef841318de2c8c3518435066a449a97cce89167e089c3c38b1b117a0f7c20991ad16453b7e7448edf167d4bde4738b4b1d122cfc7aa8b2b09ca3b7e3c682271dbd4bd644a8a591a52332612c88011eaa2cac7448b3f0f1233242728b2e966f3d545958e89167e031c59d8b3716964bce7a98b2f0c72447a59bc0c71676197459b8b16a30f3a2459f878d230e0d6a664ce89167e031c59d82590d5620046648f7c9ef700541108f7aa5df1aac2f08f08a5d30fdc76bc3771dad4b9605e86029d233a441a452d19a4635827aacf5525a14b7e0638b3b0d4e3b1c72a8895165e29646948f7ca57b02fc1a64ef794ba0f52758c6eb1d293a867448b3f100220747504029802a00a2750c259169d38a6338853e9a57031c59d8a591a5209645a78f7d1a56243e4878b529a57130453e8e89167e031c59d86eb1d2a2d1c40e8e891d410a563278e2884b309645998eb11696031c59d8295165e18e42f086ab0142027404d88a514de3d2c6ec8d871efa17f47198ef7098202f41ba8389165634ac58b4eb184b22ccc14a8b2f018e2cec31c85e10d563a2459f8887110a2d0c5a98dc1907e19ce7848e8484b33ac412c8295165e031c59d86ab1d122cfc050809b0c9e19cc5378f4b1b0e38cc95e80bd0c06130477b8b2b0a7e1e3433883551b814af61ba8e89167e0d6c1138f1f870e2c6a719c0c71cf22cea473c0c7167622144448b531bd62cca339c0c716760a5489a8b2e84b301fc03e808113b609643398377164d19ce14a8b2f018e2cec35588a514e63bd45378f4b1e3e0dd4040807f00fa276c14a8b2f018e2cec35588a106f60de458b8b1b1d9e1a1c33988e70c6e2cac5998b531efa1bac2908e329e4f03bc2a14f1f810201fc03e89db06fa2d2a695c1351a5614e212ccf1f1696020403f807d13b60a5459780c716761aac79386370ca218e458b8b331d9e09641d78a6f115a2c9a793c295165e031c59d86ab1e4e3cbe53788a49e4f3c7c5a5808100fe01f44ed8295165e031c59d86ab1d122b3c5448f2716661784443888516862d4c19686eb1c66263c829879d1d093c9e78f8eb084b324543a68f1f1696020403f807d13b60a5404e809b162e19cc1968ecf07620ebc58d8b2707ee0d241a580bd04b204da78fc295165e031c59d8f1d8c9e1aac783cc7311293c0e1f691f29d4f03241bd834a9cf70f9c8d64b1f80ba03ac04e809b00fa2c7a473ce5711ce0eb495e4b1f9d9e4b7c09a4295963e2d2c97292ef162e01fc14a809f01363a9c5a98e7b1df309fc77c82509d4f2c7c7534e7b810201fc03e8e5713b60eb459392e907ee110467a8de89caf3a2459f809f0136395a58fc0c7167601fc03e805d01023c1c4ed8e7b162e197471c8b1f14b2295c6a58d231eda3c0c0148773114e) (ReplayFast.packedGroup 6 0x405a8c8c05d250a22da8c3c05d11da415288fc3ad110a2e9c4438b9f107e22245cb87bb1726227c47888ed223e2e6c5d287b1173a449c5ca913f8c724bba893c05d09ca45ac3c4878d15ce164416b8068a23f23c47428b9aa1d71bac789455b8032156c15550e180ba155c03486c3029a1a7a863c21b1f7142ce3ac875b0cd2039272ac1b11ca942564028ba0a0cf06ec0d9869ea093054c1ed503f853e1fe2804c84917413fbe02492b49f6b1ec45ce4ecf83763b3a4bcc97912e53d761fc831708ed3d6e531891714ae323c52c89ad1a960f9c19a8d651c9e44dc80283c3078215ec0b688051c920b840fa90e08d1b01243464f5583761d6a7a9c1b701753d461d887509e7b29ec6404f0d88960cd47864f3b88960cd41b94f338bc218ec7a84f278202020a78fc7c916e53c6667c8de89e233c5467c8e4e9df3091413e4ef188963ba64e28a7b119d3b7e0518c9c9da301742af855702a6056c0348ca501093b3e37e89da9d832e3c75dce4f1d6f33e43ef4eb3866a2e3a754c5830ac53a861bb8e6e9d2f1784748d1a111493a265da87b1176d3a1e352869b03020572740c0630dc939ae4088bb49cab02e40ae4e4797222d5c5c78e3f870210d454e4e33973e377e3dd8b929b4301740078da09b3f46445cf4d798b9230326a1c10301d604fa695cd0f0d4a1a6c0c08d178b121b92687c5ab0afe176a682c42b0d4a1a6c0c0858d0dc933260df8f48996719440e58ec11c753256064838d247107a60f381e90306012409d4b538bc218e4761888309fe13f44d48efc969f0cb42f080f9019218fc1bd8cbf1346269c6948d93139217f43538e46969732cc65f4a4980ba0044009800f14912d1e28d8b438a7614f42c384ee967f1f1c5f04b3b85f209fa599c7b716f92cbe02482809657012413f4b27860a0182591c59f16c1018602e8060963f1f245c24b1b90fa412258bc5e1207d000e1298002959f11a48cb41139182044a000c33d0001243e1c08d7890c30cb4487485f80ba05f403446e190be023443046dd8dba01943704acda0b2345a001c8c100052b160118c94951300dc56649f18c7e3d6a089c33d02250006460800093771534954494386ee3cea487c37b1d2d239e04a89428fc32aec833466f8ec64a8a2cfc38d1589145e1c590948963192c8ca44ab8962167a1dac5bd1f69096604c8f10824f198484d410789564022020c8850081031e15c87e081430bf489f409f8b66145a04ec20324c9026e05c8106812314ec2d6853e81030174008800f0026283203fc05d0022003c0098a4a80fb01746cf4061802243aa02fcbf91886150c604405d80c22d3c02f808100fe01f447389db1eaa2cac7448b3f018e2cec1bb832d024e2d2c02e8637112a296452b8d29132e348c04f8b2f013a19c4599809109823df4353809b0f163a845a38eb1121d026e040807f00fa239c4ed8e89167e08243c38e908123020403f807d11ce276c02f8377024e2d2c0638b3b00ba18dc44a8a57191e3d54595809f165e02743388b3323f217841968a59132e40a453189171bc6361c7448b3f159e028404d809115121e343c485390412200427983491a5618941f986a921761ba43918e3f18ea10f423d409f80be020403f807d11ce276c1bb81271696017431b889514b2265c1968061169e3d545958e89167e139472a878d0412431c1a6409d80be11a44738127076e2c5c040807f00fa276c1bb8b4b00ba18dc44a8a59132e0cb47448b3f013e026c0648e9d04121e3414084c113762c6a02ec12716963d5459580a1013614f402e850f1d522cca02ec1271d122cfc7aa8b2b1a1e028404d853f0982096402f808100fe01f447389db06ee2d2c0638b3b165e193c44a8a59132e14f41968469013e027402e914d1cd60edc3198137017a03ac1a6801504124b1a12cc05f010201fc03e88e713b60ddc5a580c716762cbc327889514b211a458d83b513763b3c778412791ce3d545958e89167e3d4c0938259162d049e7448b3f13e208243c684c1024e020403f807d11ce276c7aa8b2b1ea62cbc02f8377018e2cec06481cb163e19bc59985e101f217fc08a895992b227da58fce89167e27c4104878d1eaa2cac04080a1013614f44448887229927c609380c71676017c7448b3f010201fc03e88e713b63d545958f53165e0cb41bb89f1162e03240e58e9d133a364c08a80f9223d27c67448b3f1eaa2cac7a988e704b31a1c76783b116361ef47434127818e2cec7448b3f1eaa4bcc595406180be020403f807d11ce276c7448b3f018e2cec12c83f710022d0c3c58b2f04121aac6d98ed680bf020403f807d11ce276c02f806106f62c5a030c05f06ea3d54595806116961a1c75d405f810201fc03e88e713b63a2459f8f55165601845a58f53165e2c9c0638b3b00be0ebc58b832d0ca203240938b4f04b21aac400878b0f12082426090b31d39049e0308b4b164e049c4f888ed12322c8c44288e71e79246620688ba80bf049c0308b4b164e027c04e805f169e23b4740405f810201fc03e88e713b60cb47448b3f1eaa2cac4448b331ea62cbc02f8259199220044fb878b1a7a08241158e9d002a2c7c58b412780c22d2c59383ad110e39aa030cb27010201fc03e88e713b63d545958e89167e031c59d805f00c2049c59784e51a1e3acc33e8b430f1a18dc5998b171d42)) (q (ReplayFast.packedGroup 6 0x6cc34e53ef800a3a229f6c17d02b94fae0028bbca7d3315c5f28c070c8230829f3c32f1b894f961278206a7c704ec09e818301d54f8660e8bb7179a2e7c85c8b68a7bf2fd43b48bf2a5ff4bfc5c053c3a786302a9eecd3311794f6e5d785e117594ec69d88bf0a7b30e8482d5179a2f230e29ebc3a726594f169e28be6a7ab309c9e9c7bb17bd4f461d38356a79f30b461a87b717154f366218c090dd6308a9d9d3b318014f2e60e86eb18054f2687c8c2ea78f30dc5e68c1d18062e146188b691d6242241cb53c58f7630d29e1cc2517d22fec61b86ab1e014f065f487bb186d3d867b08c290ed2309a9dfcc2517f618e460553bd9816309497b8bfaa75330e45fb93a918414eee60386eb18414ee619182daa76f22f445b840d11f14ed69d08c3ea7671bac60d53b18d56306a9d7c35706ba0e9407353ad8f8a30029d5d3ab275a2d7c3228beea75b18e431f8b64a7572ffc5f5865116c14ea63558f4ea74f42c45d153a58d562f229d1d39f17454e863e28c2ca73f1f145ce539d82a606241ed4e5f8472397a9cdccd106d50b161628ca2a7331ec44ff5397a53a41229cac30308c94e4e0d880b902194e46327863d184a1bec605538f888e112463a4e05844e0e7c1af4a5191de3814528535f80224d7a9c6d19f18de1a8a9c5c6110c1602f431b8d3706954e2636390c9116e20746ad817f0312467c3518c6f0c214e1e74c8bfca70b135429c857f097d4e0e034921d08e14e0610c8ef8a6ff19d4893537d843633ba9bdc667255d4de6333920b01c218342c68f8708de4dde111835ea417038490553758606092a9b9c42b0a714dc61f692d526df0c3c1e14d159a2a4db645d84211ab54dae39f87390c154da61908276a6cf2ad45b445138a2600fa9b2c6570ca62d729b1c9d512494d86072875ea5c34b84530535f801e004c511535d90ae21546d0535b92ea24929acc55f25094d5e007803ea6ab06140f153538026003c008801a9cdb1a9c73653518fa62e129a7cd6507864d363539128a697062c073534984fe09f41678326a68f01a4273860aa68b0b3c19253438cf24bbc306534184524a643c7533f8a1618d299ecb8d174e317c61750e18e0243824bcc1ed05ce0ad44bc4da59b4a1cba99dc5e11d854ce617b8324a04b164447690250942061c6468068a04b1644169902500d13b4e1d6849d093e0c8c0c3806890972134425447181ba0d62235c6430dd61aac23888a908d6479452b8a611a463bd4239ced31b4d11ae375846b08e63bec6d344718d561bac5378a6914e6361c6918ef523ca369c238872ca4ff195c71c521d883610640344d958d3e1a6c0a9855700d109561fb82e108ee0d2415d825512f309044bc82148f3f11043cf876b24390afe1fb89c114de29f48fd847918fa389415f927f02e63652900c3f7138229bc23c8e25037e480277ec915131e1dac77e4d9b88ee366c1a45015882a405296bc6d125ad4cde1c4838316b541e63af90790ea94cd645c88b70db211ba90ec3f706ee0cb44638a7d14f62a0c3a689151a96245c1b5836d1c4a31f415d834b03ee05dc2bd921ca66710741ab88b91b6e0b5c2c8882ea663086c3c6532f91da415a1cbc319072d4cb610c8356877f29f453d8fb7131e0efc3f4532b85460042994c6d124914c9e6ad88bca64b0f6c0d9815ea647102c2048068a64322f498fc417082a01a298ec8bb116e105c6ad52d9858a4b6298dc37f066e08d48db531994f64c5e4d68f9aa62b057c03481b3082a0a6c1ea531381aa4b6a953d2a717061f0461352a78f661f345c2405d80ba4a9a652c05d19494a2e02e928aa5230174948529380ba4a4a94cc05d25314a7e02e929e8d170174345529b80ba4a6a8bbc05d22ed00ae02e802aa2fb01748be446f80ba11ba6adc05d1ab52b0602e8ac0a29301748a4501780ba405a82bc05d20ad450602e914084c301741304d6980ba35a27cac05d1f29432602e90c89eb301747ac505580ba4152701c05d1c052bfe02e8afea09701748254e1380ba384a7fac05d1fe9004602e8010801f0174007401380ba004a7c3c05d1f0d3e7602e8f9c9c0f01747034a5180ba2942699c05d1a6532b602e8cac99ef017467b4ce580ba3392025c05d0095013602e804c99d30174674406980ba01a2653c05d194d321e02e8c86995301746545311858a00b292bc3db07aa06cc92b51db8bc2476c8f2530f8bc61794668530d80ba01840078013002200fc3d7530b80ba1b243628068a613061482d4143924a050c498530785aa08c2982c05d08de22e416b835c8bd7017400985ea9ecf017438787111ecd4c0e02e8f8710614c0602e82271ad61e342c79298a5ff08e460e529d80ba4a7297ec2d5031a10b297dc0dd07420d6297ccc63086a3d6a97ac05d190e1fe28cec05d00264672979c6370f72224c5e692f3180622541ba839b07320e3c5b48b8518ba1f44626822717c20d5c1ad90030cfa1a0c1ef80bd18622fcc60e880511554bce3dc8bcd0c6e1ee43e8889517c20e6c3388b689cab060472a501983764062277c017002a13bc033823089d71834308867509d54bbe02e86cf0da601a296fc6411c614b1e36286a2a553303c951c7c518294a163fe87f706020aa293ec7b1176949963e08b74a4730174008800f00262792919c7b91821465e17f82a8a32b017436586cd08de) (ReplayFast.packedGroup 6 0x30144308b6aab2b1a8c1e787fcab27090c18455918bc241d2ac7c32d23a5563634d869f0b02562e0a98068ab1311045e75587a80209240085585882a22f2ac1c29b040d4f1e61b957f278d560661b8b8d0f862fa2875cbe321d6307a51bc805146e3fea86ed0dd126155fe2208bccaafb2f34abdc3f71ff555e615383dc82630d740988356aaef1aac5fa4b339666300aabac1590e021a72ab9cbf3186253bc7a75401a8020042ab8cbe10c8e300aab7d2a1010e55b63fb94ed10cd1c5e0468716aad702140438083273155a6aaf8c42aacf044c5ce55659d663a24517c113173e2dcc5ab8239107e0e142258a2f1901558ea62938d18de558604593ec9dd753b49148eeaaabf2efc61b8b8d21ce2f5253ccc27170a2f3453c8b9eaabb2e0c8738bcaaab71eec5ee541b886a2f32834d06917b2506c5f55559a9de2fcaaabd4f9181153bea778c34aaab0d741ab83a901cd554e7ba8b7a9d6f3adc6b255519aca33e478a554f907e3c527bac2391ee955364549475171e38945d4554ba8ea541c5c75549915222944028f78aa8f1bec34d55458fbe4484462554381f2266aa5dd4bb1562192c5ec5541975610ec5e0553f8cf24abaa9ec17308f952ce46494b3109254ca245c35b09160d72a9dd21d25d954e65898e95177102e605c803aaa6f4f2ca735535977a2ecc3558bacaa672edc21d8bccaa5706e4a955531a7763102a97cbbf18862f54a1d8e4eaa5b2f444028e4eaa5706c434e513da27a2feaa94d4e91189549e06f860ca453157491455258532548e18f82daa44f1574913552197661bac5d7551f974e0e3c5ea551d84ca1adaa8dcb070d3554662ae86fd0d35545e1e0819d028954566018e9f16d1544e3de8b54aa232fbc5ff8b9b1ace2d92a87d479180e2fdc31f8b6ca8f351e45f5864b16bd54361e383c305d20a42a85cbaf29f23c12a84c00f02a2536c034550787ee2ea2815c17f2055541640291be9eb72cb45538bad178653cc7ad5503866a3b0aa80cbf317d62fbc96f8bd6a9ff416459c54fd97762e2461990e717a153ee5968aa717864be45d654f997fe1aac5f554f7847e53d607d8a88816b02d401d54f3886a2f0a43bc1cb10ed53c61dd8a84a9df1aac60e54d3a9a62fc2a76c7f706021ff2a75cc81176953a641f94e796262eda9ccc00f010200449cc54e58486081aa71c37d069553866048bf9174a359c5b754df9a463792934d26902760eac0f354dd8112219aa6dc85b05321fe20abc1570105536640892d4a9af088c1ab54d5864212729d1d4192745534e3d88bf2a9a31c0437e8010a99f11045d454cd977e310c5d394cb87da0f1aa64d32b0ff1531e5e28e851791531634d94bd0d45530e6048c351c622f9a759c32d1d6553066028c1f2966369aa5fd38d120252f60da93eca9772d843238b5ca97330845b6865117ed46e62258bbc951b04fc54691b9027552de5da843b179552d65de843b17a552ce5dc843b179d177e35e85dea96310d45e54e479c8e2e6aa57c83f107230c2a56c3a306b152ae37e85bea9530bfc17c82daa94f0df45ce54a5853e1ff2a51cbe929431f44620549f980a1bac60f546d88ca06eca36549d810a119204dc09b0c69526e6048ba504da2dbaa4cd3f5053e1fe43fe855d10cd525e0438866a92b333c3fe5493995a10548645449a892302aa48c6930fee16f4433548f97763c145d14e0791da381a7dfcb8d174e3efc5b8548d9b4639daa45c6c300d152265ec87bb180550f6a43943d1149521e78294859dde2e82a41c18b031a0d72a37c08b28dd52065d780f916b151fe90e8e04a8fb120c242875ca8f72eb45fd8113172951e632b863d16c151de4718e06934b0a744d28010a8eb0fb41f38b90a8e72ed46b28bcaa8e348741ac546f811a119aa36c08b036631bc352546b970a1f246135469866a476aa33d29d06b93e8e7d1800ea8cb0e245b35429998250a434d5463801e16d4964425583ee0952a02cbbb187230fca028ba2a8c3516ca2e54438bc2510aa2fc8a90d563fec5fa545d971a1ef461b545ba25e044c5db94598f7a2dd2897d12f16e54dc61979370a8af191c31e8bd6a8ab51145fd5143a2862e9aa29c581097613a2a28cbbb1882044c5d1510ba2162df2a27d21d06b951365dd8ba3065e0f0aa25cbbd1886044c5d25449975e044c5cb54478c763c4aa22cbe90c76302aa21c805180951065f287bb186550fe06b80ba9a333464547543d900a2ee2a1dc805187950e65eb87bb17e550de9ed8baf14b62d62a1acbc10f762f32a19c32f07c20f0aa18c769208648f2a17c76923b550b65d587bb176d50ae0028bbea85331bc25d8086a01340245cf542798762e946048c3516de212413689ef119d50961be8ba6a84720e47bc542189721452a0fcbb50f8a2eeaa0ec3a506b1506e3268bfea833314c1bb8bd0a67713e499d54178f8a3102a0ad3fb18814fb605b93eca82726c444153a9988e2fdc61f8c070bc24ea2a08c0b901364fb409f540f95e6229aa06cc2f17d21ed461b540b97c6194c5fa540997960fdc5ce50eda1da30ba317c62f0a29501e5f387bf1869501640292d4a7fb2bcc9fe8c2ca8070c0ca00c2a1040d4ffe230846300214ff64018c3aa7f71f1461753f997e22fcc3db8b7aa7ef2324463883f27954fd618382ff0ff14e469c88bfaa7e7393c5ea53f18376))) (q (q (ReplayFast.packedGroup 6 0x5806b0088a4ae4b1574552442d994e0b2c216571d835a06dc09e5473ae3a51cab91c0fd2d7551c61cf9470ae431064a6b571f984e5564b8ec811114932de2ab8cb6ae370c8c24d57198b221a6ab8bcbf91812462c5d257159eea30cab89c4630b06020ab88cbad2b9e4012b87c9db07da48e2b86c54f0d3537361f38d4b135a393c1e088011b995c2e5fc863d18115c26008801313fd5c1eb838bdeabd71a54af55577aaee30eab7fcbd318463024b7f8b6eae035c046025707984e2fc4ad08c00ae0b2edc5d78bab27b638c2b81cb831eea2f2ab80cbcf183e2dacb7fc1cb24855bf61d584a2adf711847fa8084adf351d445356f78d3e4fb430855998abe5662b01c0632c055bd622f871111b9040e081803a959b2b3487856f3853e5b6464d8a22958b030c56256f1832a073a57fc91915fd5bbe36388bb116e104c237858f0b0a5bb6a628610add7321c36696e9995222eab73c5e120e55b963b9938cadc7197432b8beeadc323e445b56df9a1e176c2d887f6adbb2e6c32e8b56adb72e3c1ca8b58adb30a7c79f56d7995a22bc191849c840b0bf41028250a0e740f483956d582b6021ab69c67d0c155b462218dbead9f1b2c45b56cd8dd63d8ab65c0df15215b2664388bcad8f2f341c78b9e863b2094047831d25ea1ff42db8866ad8b10ec1f0832f135d27e60a989f9272d5b0e34183a501ba07743a856c1817a4c12b5fc433254914de2ed8536a32b46548c856bd844601a29b4c24326d109de4dc8276ad770df472e56b9854e081aaa7cbd32a9e2ef2b5bc183030a0d62b5ad3af273a0d72b59c6bf0bb21d52b58c67d255d5abe5fd91d316e15ab611682032cf15aae003833b03de0f041e3843902895aa60a986a30b6a59bc1eb56a785fe0f5ab52c32f13195a8e14b83d49fb7004c7ed56a1a646115c250569f802a039a6ebcdd714b15a760a09432ad372ebc1978b96ad332f643758bdcad2f026404a8732ad2b2e3c3ef8b90ad274c8cb315691874a2db2b47c6af10322292b46c40f29ad206e40d83ef114d5a2e45292d52a695a260ee8068a6b300649ac568786fa2e6ab42c217053a0b6ab41c3ab03c21292b40c55f14c959fe5db8d65179959f6a458d94acf7155c9504f538b063d4c0075679a72e155c3fe5677a4a201a29cbd39700d159d623788baace74a847dd96718aae4c8a917c443245d59be22b84590bd559b69858d94acd7580c0345669a53a598ab33c095012e11ea8cec00f2339599623788bcacc70f5c1ea81532cb9598640d83f9114d597e37786f118ea328435883fb1151597614f806883d7298c48b8a591a960fec0f588a8acb732b46ca4eaf87fe3abaaf7c6752bdd4b7616492dca45f3b7491756598d6a472c454461d8b423822259c5a30c3a12cc2805657835259560bd81e2abf7184433e8772877f29ec1df95faaca7141c01f5365a6ca2d7c32f8bd6a683019c9a0565187320e6c5aa564f8aae4f72b26c0db0c21592eb258229195a24f2b25c2d5103a08842378557250959261149647995a22f2b22cbad1e2a2f0ab21d5471841590636088f8ac7f1c0434f563d925a29fab1dc6b50d663922b1cc6a503024522634c67d18d158de31b8c4718d22b42b1ac0dd06bd49969328bb6ac6720044d7563186fa2e4a525c37d1729286652593831431580e0719602935f26bc53e83c1118e48de1419236ac5f0fb419783c0ac5b1af4a9f562b870e2dd2b14c3ed1c3d589e46488c5107e55fab12d4af118d588e2048c8cac4329ec6a593c52c3f50d463e8e32ab4f569c620561da6161a7ab0bd61717cd586e11c8370ac33054c218561797ae1aac5ee55e7abce320ab0ac91524ed584e00882aaab930b54a4c95c91279524ea4988b6ac231054656549f9a4635cc9e5923d293d583e1ee830902b20042b06cdbb045232b2b05d29d07ad58262af84bf0fee16ecab65607a5420a9c103855d0ff20c1443356059a8a231ab01d30b0c215806afe87e6abff1a7c34d81530aa601a2afec6a71d91160e0ad8cc122360f5c352930b291606342c186e4a4d71844935860a98f731ec04355fb9a963feaafcc4091fa2560aafbc755092a1d5aafac3a1270517ae00785eaabe70044009800f26a6191c50f55f1a7ea3f9aa45c6bf291557be35e860aabdb182c30880e10d2157ae88d930aabd30b5498555e78ab2021aad7c55900253a060338e80ab4756bc32795a2abcb0f5c1ed82ff0555578e4818986abc30b5421855dfa76630baaeec01302b21a92aedcbd107ee2e8aaecc44b22c1575e2378130abab31045dd955117a1574e3de8b80aba34a74aaa55cf84722deaae6cba11c4a2f3aae5c2d1061156a6a3382c92b515726a5286972235571e01f803b0c69571699183d8ab872f8c60f8c311e022fd2701c8ed1c0557065d58b7917c23dd45e04cdb882a336aadfcbe10ca62fcaadec67f255d56eea2f8ffb183d56e62de8864ab6f1bf43808012aaef55dc60f55b5880e0e8cad9c3d505ea1272ad8cbf70bc2301aad7cbd70cb22fbaa58d4b1176956b63558eb6a96752cc462540ba8162f8aad5c0f924dd56a694e83d4aa471024a91559b9d2a566aa91c2972a45569e2208bd0ab4b37a45e555a38ca62f72a05cbf518623014a0595a18bc238c2acfc383070e2ddaacec6471789566e6f48bceab33015c91494ed0025564e1909592ab2f) (ReplayFast.packedGroup 6 0x391abe6c915131e1da4ba857b7844233babc5d4532c6753b47a0c09d0ff9391e1bb832f2a9a374c7a08a6f0dd25e2a2cfc8e5110a167c7239633176654d45df8baf0dd618e49ed8f091c2958ce442859f2c661a1c1d497b591ee227ab19c88511ca167c72390d1275638fc5ff8bc9184a17841f3844b066a39c4be389a3122a1da46a58c1f2c66393a71fc6ab2aa6359453a89171c7d554e3558bc517aa17847848de49c8f2eb45f78beb17862fec21d8da714fa245472383a9220b4c04aa94e47953a2eb22cfc885220a001447b8fa52112434475995370d5655342cf8a6f14ea21f47a589171c76391a882cbb32a6a2ebc5df954d0dd6441453457b38ed2263aab3cbef17d65ed435397b6aa6f51d45598af916722f245cd97df184943465b28b5b16c22dc435597b2a1132fbc5f58bc317f62e545af843b21a242246d34f4d9e9a55329e9ce7116c948067ae8cfe953b53cc5e18b5f07022fbc5f58bc316be2a746c48e7091cb5f6444488e4967f0cd41bb97cc91cb54dc4728b3f184e2ed49e988f10d02221444f8c2f07460eb4ab34b3f8f6254dc4729201167d41f6478868520f9559619a83ed06f627d2900c8f10d02221444f8c3707460eb41d7956491cb54dca6997e5184e3004472868127a523962f08c27176a2f2c1f38b3d156e54dc90088e5185e0a64a5b88c71e22554453e8a7b102a205c35a89ad2abb242c4948961131652c648a83351f36263c1e0819b018e08fc79d5201984e54dc44f837517962ed4aae833529620ec41d38b67173a32fc48a9200afcb3a24bf297e98f622cfabf2d5372fca1ec45e688111c9e29d448b86811cf62e141d88049113e5f9c2efc74b0bbd5f9e34d869f08564e4c34080491e921d4c29f57e58f622f346018b6910220f9c4538a6f122a39c2bf1c3e7065e5f2a738c335070239c2bf0c42b0a6a12f42d9851a8bbf14fc29e84b90bbd46ae89e8be918162dc427c91aaafbf10ecbe557dd86ee0dec5ad4f69a0de3da41e157db808e0f8c86d57d9985a5f5e3d88c34aa6f2214a9b57d18f625e82877d0ef14f95c7e60d87b1183954debe88c352e3e29a46919536962f30dc55d8c03279618e42f08e970c4a131458b5537911254dc61b57d5988630249e696e6afa71ec49e957d19112344c93e976daeda5dd2be7c98f057d5f3615f89151d415f2e1c680c92f933f7c15f57c7866a27144d1890eaf635564bd857c58bc25f0e3ef97c1a07a29ea895c9ad22555efe16a8068af7b41743ef57b78d3e05043558bfb178653cc19a8deb07ce4332666c0b702fa039a591c881199a0d623dac7b51781167e5918c4317aa2dc45d3832f0b3d2c8ebdd832f16465edabddcb97174a5ecc5c857b98bc24682bdbcc09279a2f4c8d18b6e96475534537898f0bc22c8c5e2525596de2f4c19a9254af6b2fe45fd8beb17865ece3758eb6af632edc61a8c3727963adc5e6525188364942a61d3cd29855ebe5fc8bad1c3e2feabd6cbaf17d62ffc5e28ab516c15eae5cf8b9d0f6a2e4a78fcf1f17395ea63658cad08de0b5c45c57a782fe1a7abd2d0c92d9e11ba66fce8d0d82337c69957a3894a51bc0d6807caf432f2c5da8b9d185e2fc460d8b6708762ad2bcfc005176d5e763e48b809c2f385c2fd571991d61b0474688b708de1614b8c579b91da5e661d19332af2f2fd46028543183d5e5660d87b717015e4e61793b3066a08e4bc8c37f19755e3e18c8d9a9e672fcc61a95591e65294e5299276af1b3acc5c78a2f174d5e2e30f8efca62f050498b55678f62559abc4c83f18850a6641f8c2e833326e414c808f0331537604594dcae2f5c5c5b757878b2220caaaed55d176914de01f80870a6d5e16a758c2eaf0752bc41b8c3caf031af433b860aa1cf2e048738bc8aee75dcc5d6577f8b5615fc072577d821602eabbdc7bb17d15de62ab97778d7e1a6ab84c00f2e115dd63d88c2eaee72dec8738bc2aedb5dcc3d8976caee711a43d88ab717e2306c9d893b3180220fc31c85e116263b8c70f8a7d1502205c1f88dd91dea3a7c5664a8d81c20ea433f8a8ca3570cd48d557719392271abb7c20100795db69d88bcb27663ada6f0c4f91bc14bae27c92ea8f9f1f3c5be576b88962eb2424cc0b10923012804d009174d5da65fa884917f55d9e35f970caecb0b3c16a84a0aec71b1c7ca56cf904e5b3ab9ed73d2de95d861bc8ba29cab1a6c72a86a4aebf0e141b7575d844a0b6a562c0cb158945ee07d80c322f55d6e19a898eaeb3117422f85ea9d2f1aac74b536f866a0f9c727843526dd5d5e8778c06aeab32b4457975384521e3a6b7c6112c06356c6b788bcaea330c45e78f75170d5d3e6ad88bd0f1e0b54213574d8f8a2f2aba5c7c517695d2604580170ab205743525747927a1a7c16a974582fe01a2ba1c6c111c23e52afdd5fb0c1533fe23b847905be064c67f574191c64152a1ecb9d0ec22e7a9a6c7d3170d37161978d4b135a50f49a68dc48b7716ec2db84bf010d5cfe5db8bb9100a3ddab9ec08b0112218ab9ad1490fe21b0cb9a573ba9161a7ab9cc815192d291642c8a44ae6f522c870869aae6b053434e57338ed25a92b98c76b09a15cbe6228e812c715cb6a858b96ac73157c622963926b15cae11290e2ac2f585c3dd9558aa135324a8480849eef1da47bb57298d924c2c8a490e305921fe2b93c55d14c9)) (q (ReplayFast.packedGroup 6 0x130431f80c906f603e43c491170a4645243538be903be1a043ac4d0797e62fec5ca976b16be20fc50ecd0704d90456442907d11e23acc3ba8dc5176e2eb49ed8bbf171e2ee45ac91470c7e03241bd80f9143a516ca188953022a0f7c1d68433037e127a6e2c88520fa3acc7d185e11c7e37145cf8ba1089650c26e2d4af089637146404e3fa0fa23c4a2e8e3f27d70eb491a4fa39f462fea5a5c0c906f62d2a7d1ceb317e62a9c5968aed172a5dac5fa976916be0fb4136837b134624544cb89ad228e29f47258cfd2c5e179c46781ef05161bcc37a8c7690933acc2cf88e50eea21245de8c35158e2c345a68bf9184630245d285e10c72221462193cd2f124facbea8de520ea46e478983ad0eda29f48298c3b17ce24546ec86a704da017c3128b6f01de03f407d8a890d0e01247a482dd27c607547d14e1f8f7a2e2a424c8e5110a21245d68bb3175e55945df4849910a21246019557172e302c41f962890932394442884917e63074ab28c36909323943ba88851092167ca4395530bc255945598b391736295641f844b118e29ec4d68d4b14fa0fb470f86b50d662952ab2c6390bc21aac3758f0929d23a12aa9cbef172a0fb46f2883f2f5e29ec35389ad22523e6aa43c005184a2fec9df8ba70d563c145378f4b277a462c74784c116e202f43c4914903b65dec7a8c6871ea1212675988492aa62eda424d4871092300aa43d48715762c045f995592aca3072a43d48717de2fec5ca8bf52ed23a141f68cf91ff5521e2f09733295e320453d8d4b228e55dca435733984a50ec61e87691d2d595660195678f7a2df2ab2cb9f186e1bac8298de4aabb2fec5d3956516e1554e5d98baf27b62efcaa8cbb922f71bac83a4849aaae2e5c60588492c51167e472859f177a30d46048bd322f6221462197891e2a29f448a94f39ce23dd45b78b8b24030ea4980517b8b3e30245e98bbd174a0f841978bf90bc230d45868885086a0ddc8bd8c432a9e000c53e8a830e9a263c48b8e21057623ea895c68521cd167e472859f22562edc7239458a25723942cf912b179a391c8d5c7bd16ed44ae472859f110a46ac7239569089644ac5c283351cf626fc4de8dcd1a463c8a895c335089620fc1f3912aa357559cb998edf227a510c816c83f1e213b7eb998edf295e3c547888a7d10020cd46b597cc9dbf30f4a9783352c2d38fe61b8c3d0ed246aa6cfc0c90c7e3d2c3a68d6721220d4250ec63f176e2ee47fd8a6f14e229a47a5892d1aee359c3dd8cf32e7d27d61978bfb13ea2dc22cfc8850b3e23947598d9f143a2a6c5908bb715c24f6c5d48bbf171e1104a794a1da8ea28745e68bc3153e2c945e28b9117aa44842f0844b1902387c53e8a7b0d6a1acc6a589ad14ab47bcaae92d4943b51d452a8a1d15562cc45788b97181620fc21a83771e220afc400874d167f1e2c1048ed694ab51d47598abb16022d045f98b9f186e40b4a99811306ee2da459f82bf0d0a0ec4077874d1dae0d2c10480bd0f1604e40ee9148943b51d4759871d1c7e17849008a9715ba2c745d3883f14aa3c54788955116e629f44008815102e1a9c35a898f0f163114724876b0eda086c76f8a1ca40351d47599201087620fc895cf152aa229ec353912aa4033acc38e8e3f0bc251d44fa97790fb60104aaf916116e20ddc8bd920110021e243c5821b044a522c03492850d3e0774a298c9127263f4a900c37728ea5be4781936f14de29a453a80cb131e26ac48b876d24020f02a8eca8f15aa2c54a79c377057e24544c7879f24ed38fea3a8aa7165a2bb45fd8b9529e620fc70f8377057e3c442bd874d102e54726cfceb3110a367c54d8b21176e2b849ed8ba9177e2e3c5dc844106ee38fa6cfceb3110a367c5e68bc3178a2f548908bcf0bc25fac6404d9f910a5ccc6cf8c0b1092554c6024d9f9b3e5cccab385e12ca9367e5d38d9f2aa62e82b99cc37186252bcaa95655af06595421d8dc51e295956a978c3d2e6629a26e2cdc514f5559e5f98bfb17ea5da4aa9c8051e2152d63ad96550d39442e7598beb175e2aac5988af1178a2e5c6059475086a5f2c1bb82bf16c22454342910b21cf0ec444f502d88765f8a780d7dd07022d5a71fd7b3057d167e2cf8bbd186a2fe46118c0917a618e42f0888518864f34a5a87df1bc229f45f38915066a46a47ba8b6f171623dc7d24daba22e11dc0618daa956b0f8419785e10c72072c064838d156a2af488b8439086e26544ce89971bc63bd44df8f8108fa31d418b90ba959f1eec5f3459f8b3e2214bd8459f8b3e41a44428acf175a2ecca9a8baf177e2eac3758f00959f2b3c4728e3f21ce391e1d393009c7f23942cf8885159e559c8348e3f21a20ea48164cef9ad62df2567c8850b3e5fb483488e51d66559c723972f19de08245678ab315f22ce45ff8bc9173630945ee85e108760ddc49f8efd057d2b3ea3a86ab2aa655345378a690e9a348c56797efa16a302a567cd23159e3b5c5d357eda0d22ecca9a8baf177e55343758a6f1bb25c12bf5d14714f55f96a29878893eb03241c689f51cc63c0abefc7bb17c540b6834902d178a0f9c52a930116f940b681686ab1aca29bc7a58915245a13043c682270f765702b0bc769234140b63dd8bc09c8f51d47599069291238ccadd85e114de3d2c6ec898f1ada45a4a1a96170ed2307c5a2902d086a) (q (ReplayFast.packedGroup 6 0x44a608a8cdf11d65c6459997d31ca31a1c34d8d0f2fc136ae9e4920128b9332608a8cdf11d623b44428eb31b5655444428cdf022a23b44758dab295e3accb8c94612bb232043ba8a7d14f62a0c3a68915135a245cbca91292bae41a4bd88bc5172e3dd47508e5119922df2bd8c6390bc25ecc60f5795979a2e7c1f0800324ee3b5c587c979161d44a666f8885022a23b44758dab295e320453d89ad2bb22cccbca8bc5172e44a4a19579599be045447688eb2e3222146d595d9295e320453e8a83122e3accaeb946116661784a578c8114f63edc4d68a7d122a1a7c34d8141272615041e183df117a20046ad8f7702f65d447a490eaabaf24547598bc3172a575c3dd8ea11ca22f5c664c0ef199136ae7598c0b17f630dc5df8acb16222d4461e8bd5184a4efc89e9161174e1da41bb83e116a65a9444186e90dda27b44de89b1239a39441e187231b555c66444811519be23ac44297192fc62efab8cc8852f2a045466f88eb11da5764b8c93f71506245cbf68bc517fe2d84b9f97b1072e0f7c5be822727a15fb6442811519be23ac47695d92e324fdc53e8dd9122a5ebc2f083352fd62a3c5b457eb9ce203e42a18bc8a06322c4818846eaf972e6c5ab80f90a855c666058c3716e230f45ea913d0ed25c62bcac889022a337c47593ab110a3d844769795295e5f8c6408a7d122a5ebcbe58bcb16ce39c460057cb990229f47058dd90bc25f2abf1d3ab17662ebc9ed8b5917721bac7e48eb0af971ec49e59514af632f145ff8b610702286abd7cbeb178639c45af579598162efc5b88bd5227a5c6619a9189a31239c2aa8cbb717662ebc9ed9550a59b16144174b33822a337c47588ed110a1a9c65688b3115e5c6496688892f523a249e494af1ec2320453e94d31666300c2f0975a96670ea4a6997af06ae088cbb48b330c725e52bd7c3a9279252bc6408a7d29a63d2c1ac8357017a088cbb48e8f16654b36b8c8cdf022a22bc65692cd2f5308a43c557a78b6614f2966ccdf022a221444492cca7a71ec45e552cd8d4e23ac47693c91d1252bc9d592cd1c1a320453e8dd9122a5e9c9e98bc8af4f17843758e9f2ebd4b369d58bef17d62f0c5af8bf50dd64b3475857a397f65e4c5df50ef88763c54877973eaf27302c5658b1116a22dc45d38bd5156a3092b8cc115195a337c45788eb110a5e8c80d945aabaf2f0c5ca83772e215186a578f611d66320453e898f2f26534a66fc11528c21b04b8c8e8d116e0b6466f97a7084d518608a94611f29516ea2d942aa8c3045436586cd28c2356c1305461822a1b2c44294612f460ea4bd495d7113d5e8e7598f611112534c9e494af1d12320453e898f2f27178470656c18f623002a30c115195a1b2c353888528c25ea423793d12f3622249d593c72d8249f2bb4cbcb2f262e0ab60d3f92f0659542f09775190229f47a596c10bf951863538885022a5da4a308cad1c060b4c16b86cb1a660eb4b6b97a304f15da67b0888511123acc9d5976921125764b9f85e1138a263453d89ed27ee17f45b880c9174d5eb6bca8c1caed32eb45d98baf27b62ea45df8b590dd646a2bafcb690f622d9ab9fd7ad172d42e685c8d8904d91ed63da8bca822b222408a572f93de266aab3c7bb0f7a2de2aaed553044e0a0413e832104a1556e7ba8b8a94333dd45c048e5851a396a2cfc7bb17550456472859f022a0e8c50c88f120fa227c340955b243a1afc34d94530b0a1e22aadc35706b208a4666973a9433239408a859f0746286461a93011c3d47767be85ff12821ab40664a1991ca04544428a191806555c6058acd907e2ebc6408a7b1a9622944008d6b2acd291eaad8c1c94334774472859f022a4d0450c9565176528668ee88e50b3e04549a08a192aca307250cc8e50b3e04541d1934123ba521c08785e12aa611a441f8c8114fa29ec5408f4b1bb2352c77a9137159a2acc57c8b39066a451c4c78c1f0ed61db4aad972f1432291c35a86b30146325a9a0c3a3268139ce2f48e72aaa7088494d4acda26e1aac31c86eb1ab242b456654878bc24eaca438bb717662d64375883f1f922312a43d3ab0bc2521c60e93cb2a2a34246f25487a75620fc640833514fa376448a85e1131e55945b2844b01f218a49c1c7a106e54d065f99301245b1ef45bd51dd91ca167c08a83a3110a11a461b8bbf184a44f45fd93bf0d560cd4b9991dd16e24f04b978a1914de3d2c91684c126821e2440f9382943322a445283df10020d641ab878901a608a411084e31431477619a8b5116222b2c07c91dd13464c045c682392ebd47763558d291a962714747913b0ed61db40608c9ca2f716343c45117865e17847828f0914de4fdc74292411e96263c5598af91672417c888876b0eda23fa7d1c48704fd38feaac8b691b8b3c146d6918a951f2d948bd8b6a909330dca439732822b167c4728eb310921c7483e8115177a2b1c5a68bf918122e945b7863f06f603e44428c432372266c5a589a307d20fac694918b0a4753842bb86b8822b41f4759811518062fac5d78b9716c20fb4064837b0696265469188852fdd04564788885022a148c5db87bb17561a0444f83ad28b1148e83e8d070bc2148c5cf8ba716ae5e348a5911f19021a0453e8b931bb24772291d07d1a0e3acc29183ed0bc2112c5a58b69162a2a3c52a452387da41f4478955d16e2) (ReplayFast.packedGroup 6 0x10dc837400d822a2fdc5dd8c33180e0cf4623973f0ec21da46158c39001a11a42e188a128ee20742fa94b1000a1e242718225195a4f72906cc9d12ca272c90685710b9e13422e1cc2116122d245618c3f0d560fb43b6876b0ec217844548a6f14d229cc7a58dd913563bd497b97512222327448188ff12ca272c4af920d0ae22c6c26886290b86066c9c793e6ae7f04545fb8bbb2e7e0032ba8c0cb0d5a17f2b9fcc21180e17846199719a8ea30fcb8c9735a8ee3132b8ccc412a625b5e41f9072801b04546198bbb067a0034b54c7bb17c952c661f8e5118554f0e22594b09247213449143bf900a0efa9ccd45527854a5689b9294a4d301249344163802a058a5a5c32d169535beb738d6ea6f31b1c9cc48b5916a3caa97dc41b25f538661d29378926b0ccc49a4e13a712384a528c8ef14a23864699539b86da03f407d939a9bff41646ff4213871a084aa88c40b2d5127e64fc80689ea7056c7a952698cfa49a23cfc0350f3d2c6e01b8b1a94a70ddc5294de18c82378229bc0270a6d4c569d5951082c74c540b152f987064be2188c6f30621400e11390029bb713fc6ed45df8e92177aafdc6c72bf556ce94596d6a97f115cad95411836250429ccd4bf0c3949860099398a353190c93050258bc246a245ac8b520493b463fa8ed0a60b019c9824ca5854e3292514c6ad145149d631c927480070cf400156fb8e025cd2b73d7552f4956d622b95b4ab53019cad455638c12558a9bec01926f932563288c949e070cbc7814ea1865a3a82907c38f241d24d62f28934a11f384c84756cb8cf25b2aad0c63b2b415a9642d96faabb31e4cbc154cb865e532aa31d46319814c0e2c89302958323bc56055bb877a5762780c4691e0153ee37f97428c3b1b1c305456b8ad61872a0cc33d283152ee44994ba8c5f16e4317455b811a156a704c56b1c1145064779140a51306a494452678976499a945c2d9251551d619786ab23423c12597c3ab165d48362f08e3b0e561ccc37681cc933b032c35691ce84bb025404b847c801b1474006811518422e8c5e8825d133a50645d14ec98dda0714396499d87c20cbc5fb8c07189a20743c58789041213042718349133a34c47be8d4d8d4e5d1a18ec7bd1711097608a8ba3283204545fb8c070bc22e8c1978c3918661da4b5289952eae28ec5e883e11c420824626878b1002356c7bb86cd1d91003608a800d176e1ee45dd400d822a0c743ed800d18da319408a8d4d18ba0e3c12e8f958f7230d26a6cc4717f22f0c5ca838f29f500366238ac3161230cc5fb8c21180e2e8c61f95db0bc20cbc90686ab14de29a45398f4d1e965d5c4d58ef5095e44442fe87610eda2424482800d0196262c4b089cf09a201642b8950d0e66064c0a2431d863a3534a3a8f9518d951d65e98bcd17222f3c5e294752b760cbc3b497b89f2b3e5462e4d4d97f22fbc5f58bc3172a0f9c6a6945e863b2fdc610831d17451e76462879d23b5585e3d98bcaa92f1e2c617545b988e2b0c5848c3317ee30846038ba317a23104a9885e1065e0f8421d87df14fa29ec5408dd9131e26b477a85430ed61db4a2692730336459c826542f814e54326a6cd4d1bed4d9e759898e9f2b0cbc18e838f04ba30d4604942f18750c761978c33180e30fc61c85e12c2e483208ac1151f2a222418e4f9591d62cce3608f94863b0454599831d1ca24d9c08a8b33063a3944be9536797c21f1c6134fc99c1a41a43d88bf127662f7c2f08f129ca320746b3c7892f161e2a18ecb33110a04546b391951b560c741d48e51195a22cc457835906ae034c164821d19361fe40429496863b04545998d671b560c74442918727564b3c5db8bb3175e4f6c5d48b59107e1bac7e48f62a59f4eacaec90c127ee2fcc60193cb14fa1784894cdd92a29430641f8c8114fa2454bd78e0d107e320453e8dd9122a4304bf58b5aa1832454738975e9acf0c74442811516664304659819928b532ce40e87890f1608242609187196644a48449121229620fc21d9367183932ce9d58bad17662ebc9ed8ba916b22e3c37580c9071a359c65989f70d4e34f4967893ca25320743c4878b041213048c3908927563204aec8a7d2e7e3d2c3a68dd92f96359c5ad90ef87c23b5a860c885022a2ccc860819927dd430644281151666461cbe88bb715762c045a08bf3183a2f346018b9f156a2da281cc32f21de2f245e286eb2dcd0c764428b33022a30dc18e97751b572074b25878a934f2f540e58b5115962efc8b08e71070203e44d189a7122a34a46c989c1207204648e68479072e5f6a18ec885022a2ccc8c3942b2f464f040ccc199103a1e243c584e3044a32b4ba3419987621a1c0248fa5230e394436586cd195a22cc457831d2d0a5b7c0cc853f08561ff2599c8891665337e3d88bde999310ec78a90c128652cce44297191666045466f88eb11da33246d594af22522edc55d8b0116822fcc60e8bcd180654cc9e58c31190218e42f0833514fa29ec5408dd9135a3bd42a1862524ea49cc07e80fb0d3e05041e183c907c60a2c14689250fc213ec48154619ec22712894c115110a337c4769719199236aca5783a9166644a4ba8930128b2320453e8a7b122a3edca305751a25233245999751044e559aba8c69b28a61e32a30c3a90d364c042a097511eee20047cf9664a20b24541d491051785))))) (q (q (q (ReplayFast.packedGroup 6 0x420c621504f867a55944244dc59b8a413c61294871845413e19e8dc5275642245638b0d18865e245b78f13118a29f48298f4b1bb21aa4a70854309a203cc8275089a7560cf442486ab107e445a839c6e717d62fec41f88c514fa37648e29500a07341a461693b12e0e0fb47fb88a89f9330ec1f695969b8b30b49d88dc516cd2a3e442887d0dce0cf48398a8f175e2ecc5d48bbf0c7240e2547c8850e2e1da43b086e7160e2a3c2238c01180a3024750c81d0bea2ad604e87f8951f221419e800510fa41cc3b4876110fe1b9c7508a8f20c241a455a8e5121d630f255acfc9185d2a3e19e93ab2f265e84aa28a7d15023d2c6ec8ef5196635b48b494ff179e307c55a8a8e9d430cf4002887d20e61d843738ea120c241a4add9089184a46667898bdca1131d8443e8d31188637845f34ea190fe0cf475090d11a6254da839cbad17862fac5f78bfb000a422421d90611bc22f5a7a6ce07230e3d82698c87d067a18e4355954d1e9a374c537802516373d2c6ec8b1b0c4932d65e98b6f07c2218218bc00d0dce0c5c5808c1d17e62aec6018bb70c7217841978cb5110a30dc81e898f138e284c53d8a6f1a625d4483994ef1bfe30d2839d1871d6230c265acc0317e617845db86e7179a2214be18c36862f0034373833d196a221418b8c0b107e231453d8d4b2e5a30247038e0c862f22149208317177e19cc8c3832d2aa119ce5d98bbf107e18e42f08bbd2a6a19cc93e4317a482178444286e7067a0cbc8398317230e263c4e28a7d13f65684373800519c641845f443178dce0cf4002906120d20c5a839c32f0bc24eac8cc9187138a27ecaec907321f546662f0933b23325b5c612533baf125f52920c885067a1eec5eb947b238b418419e8d06862f0cbc18b933b17cd46662f09474a1f73a7c5b84c99801e004c64c4cb5801a1b9c65a8baf27b62eb45d98ba90c7222145df9039907e2c8454d832d08820ddc7b18a7d122a37648fc836b06da189411f823d29e932d60068cb50dce0cf444280052072418487d87bb17b143ee2f0905f2781418634380491ffa1c640dc81af1e91417ebe09544a0730cf4bc9883f207140b600780130022287a750cc2317a62b1c5a68c09161a2ad45b74cb58dce0cf45e1888517f610ecaa2908914fa2a0c48b95d6993300445264c4f97a63024be28c429463162c2ed44479142555c6058eb717890c5e19785e128ea32d476142898bce13f4761400d822a30cc006831705122eec3b08c2b0ed22b0461f8c39180e2fdc2f08b491586111c52a8c40888f2eec474844703c228c43ac86832d5128c647486c32916452452297592eca1e2a223c3ed065e301c5fb85e116922b0c5b6950f01923a9c6e280f906f621845a589950d661ad48f984471bc6205c8e249378d4e522c2fe911105623262144c317001a045449b8c2b14a2045418b800d17760cbc6038bf70bc230cc61f83ed131a220c4c78a69132a26c45188c4f1882229c4008288989f2eec19785e1131a265453483ed067a3a9c6278b6c9c5f0c8c1128b2e989f078447488a7291e20043538a450eb21d6c341977901c928c619e9404935f03248a890fb069d0a2653e8bbb07da0cbc5848b4915860cf4453948f1d5e49044d786b320c2417c22782c305722574144497185aa1e4249bc115189d1e5e4968970862f003408a8c33067a0c5c36087970ec21da46158c390bea24f47bf97468f2f003418b86c1022a2f445dd832f180e2fdc2f08c330f2e30ac49b8c39103a4924620903d107e29ec78a4937977630cc41b9743131e310453e8f148f2f04543ba8c4c8df31a0c0eb8758862f04546198a310ed230e43b08c2b0eda1dac5dd8c3f17a200346038bf70bc21be431b863b2a1e2f9418b879702ca032c35a8edd229229bc7a5874d0c0243ec8aa43178ec230ac19782b1102e0c5c89b948b14de29c43a68f1b0a2e2e2402489370b821d5c29f81dd1413138c03449378f2a21ea3cbcc3f07c20cbc5848ac30f2e1acc7128a6f14d21d3448a89ab141224dc7504a0f8d864522504c9752332240a49bc95f130e066ca86479787c20cbc5848b4915864e3c4858e49132a25844c18c8f135654340cd8ea08df304546198bbb001a1c746038bf70bc22c245a48ac30872032c35a8e2f1db910e63b6876b0ed21d842f08439102e0c5c89b8a6f14e229a46ec8f1b13561e5c31486250b3640b437c459b8b4e166c43d46f983461be45048a0f12ba24340cd8437286510e61f0832f2d561acc9c78439132a10ec49b56ab87c20cbc2f08e2514de29a47a58dd913564444481895f130e54340cd8145033e189a21cc3e1065e17849c7890b1c9226543a68961130632744d58de314de54340cd9167248e10e29c7ce49124a32744ba919981860d2c1a7838b042928c608a8bbb187e2f441f0832f180e2fdc2f08b49158626344418a69132a26c44538d651dba28c42bd85f706960d3c1c582c3121624944b089752d564662518c11517ee2eec61f832f180e17844e289fb12e228c444189b1131a29a44c783e1001a1c746198b0916922b0c19e88a71aca3b74400857b2af647bca02890b1c9225844c196c52e7e10e427f85a7248e1e940cd94cb03ea543221cc3e1114e35942bd832f271e067c21c9432ae7f0cbc2f089c513f6220c4d890f1033610d4a19538f8df228245078ca1121a) (ReplayFast.packedGroup 6 0x3d2c3a68049135e2db22e1cc4117a210ec1f0832f16122d245618c3f1d763adc3ef857b0d6a29f453d874d1a9626b4837938e891b3104be18bd083fb01045dd8c33180e2fdc0068c4703fa1d843b48c2b1872123423489f50e2e170c40e92272ada5244b2749f5985630842f08bbb15861b9c19e9477187e1aaca478dd3163629ba246c041186607f43b48c390ec230ac5dd8bf7180e0034373833d28b63d9c2468c21177634c461f41fd808230845dd8bf7180e1784619971903f9123640e94db195a234c45b4439991e378c8fc92770c4a08f454441fd80822fdc6108c07177600346198bd1065e2c245a48ac30dce506421a8b528083003437381fd0dfe123443f8041175e2edc5d68bbf0ec21da43b5876d087223c441f88c514fa24546ec95a117561a04264907d113e2dd45ac83751cbd10e65da8bb90a3e2ef45df8bad16422a6c5708ba9107e231453e8a7b0e9a352c21c451f8d8223ac40e88b688730fdc63e8edd1c4a47bc2bd938e80831bfc37e87010dce01047a68439186a0fb46018bf30dce358a21ccf4d067a1da468384390a3e24dc4fa8c092f122f9cad08dd914fa3b0a4fac3ed20fa3f2441f88c514f6352c45388012fca55b249bc76110fa3004a238bde8a3f23c4340811309930eb444f4439867a3d34683876d0ed61da43b088f110fa302c5888acb16a2310c9af8c2f187a0fb421c8be928aa56844fd8d29099224dc28f881f229203940ef875f0d0a1e7e4308b708a3f23c421c97e529d910e63408e3e808321fc37f86fd0dce0cf402086c111d63a3445b83df05b23dfc213818508722fcc61b8bcd2a8a044c53e874d157a2da43428fa526c110e6475887f10fa1d843b483170872147c072875f0c6e1a146a4879f103a3c4c5f1479f8ec221f47898bde8a3f0c5c475851f103a044c7d295968a3f0a645e588cb14fa044c3a68fa50a3d10e69ef881d17e10c5e617881d1879010643f86ff0dfa1c0438e86e7062e010455d8b41010230dc5e68c3505ba54cc75b8ebb11921acc35a8a7b1a9626b4837962f085324a44c580c680831b9c38e86ff062e21fc43e86fd0ec21da402084392a8a10a453e8dd90f3e30244e3d5a117cd1e7eaa28a7b1a9629f43a6833d07da3c14b7c88010f121e2ca2982092ada0d3c6028be30bee3c4a21cc31718162c445658b5117aa310c5f494552b4210e44fd8d4b1db910a6a5b8c0117be232468495a080831d84373871d0dfe0c5c19e842910fe21f437e87010d020104aa2811314fa29ec3a68d4b135a1e7c3a387390e86271c4fa8bd307c22af45b783b11fdd27d619e83ed2df220043c4878b09c6453426c8209044a086c29e834f00d2009c05e8151031d271e3b6876b0ec221fc19e8c2d296e2f2c59e8afd156e2b4c1f68eaf20de1acc9c7479f8e9a1a0419e889f1f4a0dd4add879f138e442c60449c7996a0fb46cf951d16b51e7e61683ed0a3d01063408c0b17aa310c61783e113ea557c0208fa500921d1c95a44978f3e46da246c00d03fa1bfc373849717e6300c5db8c370bc240f453d89c711e2371461a86c11c0e380c91f8c271a661f1c2c5848d17c137165f98c03176e0fb46b1d07d10c22da24e3c7df1799125e00681fd0dfe1b9c24b93db138d337e53e8cb1865a263a4e3cbbf067a1d0641f88c526ce29f224bc00d03fa1bfc37e86e7065e1d0436088eb116e22ec24b8e071a66162c4d0848d1c1a17844e389c92b42337a246c6810ebe123444f449791d61b0445b88bb05b20f7c19e8f7f084e06140c48497196203943af86851ac635261978c0b178a2d8441f8abd1a92232a658c497065e32c489e85e1178a20fc465811314fa3d443a68abd16c132c624b832f131a220c4e28995135229ec6e28cb11f7d0ece1d9889e9f7f2f547ba8b8c9b8b0cbc7a88dc5196356ec627c83f119d125e5e18bfb087620fc4678a7d1506245448b8cb116f6125c7a897ae909317844e389c5139229ecad088488e830cbc00681fd0dfe1b9c19e8c4f1a0e1d046048c430bc2271453d97891d8746e44674741867a1c0437e86ff0dce313c3a08d069ac7178476196d728a91d0647886e720fa358c1d6889f0c6e1d04340804d1d864d4c19084a300fa09fa761c32f0bc23b0c27c96d717d1358e1f6832f067a044c89e8d631f7d3da602592aa9a0f2fac83e8d06989f0cbc38e8317189e2cc46058aab15e22f146048eb708760f8435986b50fbe29f453d874d131e352c4d685e50bc617cc83783c1069e24940f789029c7f010444f4dc597aa2af45b84c4f8bc20cbc19e8c4f07da263453489952df2200482f8bd510222cfc617484997821f7c5f4451f97962af45b34317865e2f0c5968aa717f62fe41f08eb708763aec3ef857b14f6352c4d68f6883fb0034373831710fa21fc4248b01183a2fcc55d8c03176e18e428f8f4d179a0f844428c372a661f7c5148a7d14f637644d685430c4a0f0c1e084b522ce066c0fe904c951f2e143ea8be08a3f21246018bf3183a18e45db887d0dce0cf4a778c35110a5e7c71f8dd31e0a41845378be11e96376497b851f0c49212643f86e70ec222145478f4d10922b845d78a9b175a2ecc5df953520a63bca424c8850dce21246058c09107e3b84a85484990fa22145478761067a0014839876d0ed621fc3738dc520c241a481c90831092413c8cc508390fa)) (q (ReplayFast.packedGroup 6 0x2fcc6018bcd186e178458d8c350d8223ac8c88f61088d2c6e61381150dfe30dc37388111d752b7e56981150dfe1b9c4d08adf0d8223ac8c88f612eea52bcb6085e12b7641744674adfad82045437f89a10dce178456f887f0ec22f2c6168c2f167a2adc1f38eb71d7610ec3ef86b30d6a29f453d8d4b135a41bc724895b13064f0a56fc9a10bc2045437f86e7088e2f546218c2f07ce204419a916e95a7045437f86fd0e021b9c54b8b1d173e2e545c889db174e0b7421d8ad310fe1da43b6943d1742147c5d2914b07ce3adc75d88cb102e1acc35a8a7b1c9226b44c18fa695a7045437f8ba7172e1b9c5ca8acd8bc2111e19a904483fb111c0fe800d1746313461989f506392a6e3558d291a964adc97b49f5873e4c024d7d3011711269e47c97a48e83089c25ad55305ed111e0fe800d174630cc60384470ec21da46158c391b5630cc3b08c2b17a230845dd8bf7187e1aac6b28a6f1e96245497b97150982317c5c4444783fa00345d18bf7088e12d45e84673995a1a7a25acbbb066a301c2f08f97171212d48c48b6c896b30cc11383a52aa60bdc02496a885ef0a0413e82f704a1111e0fe8c4c876b072c1c08e711cd2490a0fec00d022a1b9c0fe844710fa21fc7a683b5183a2fcc60194ef186a18e44428c37096a34a46a5877b25ee44d47318c26896b29eca7343b583fa003425a83a3088e3d3443e81150dce1d843b488850e2e19cc6048bf91846310c6168c3b0c722c1cbc49083118a29f4aa9902f1bb20ed490e8719037606bc24d8adf1d3e41845b74673801a07f422384b5110a1da43b08741175e2eb45d9867317691d064428115160e3d3438b87690dce5db43a08c0b2aae301441f8ee310021fe404e878a8e834d0408a8b07074619cc6128c1f290e40bc90e8357045257d2339c115160e1c5c1d195532aca30f49808adf076a40bc38c921d037606bc24d44b5888e3d3443e8b97172a2e6ca1e8ba50c721aac7848885174e452c7424447822a1b9c2238bf3180617844428c37176e4174a734447888e123444284b5175e19cc5d644b5891a221408a86e7096a30245fc8c2318865e248dc85e10c7223146f08a7d17ce376474f8b6f20c2387a25ac885091a12d460595570f622b3460044b5910a045437384b5268217843a0883f20ba23123a0c5e1184a4efc35583351d22398c70b44b5ae3e5dd44d085e1066a410c6f2448d9c0e461cbcd4447822a1b9c5cb8b950bc222143a08ba683fb0454373800d091a21f40fe8b01183a2fcc55d8b4118062edc5e68b9f0c72111c61b87df14fa29ec5408a83122a37644d68ef5122e150c312927524e612d407d89a7184e2c6c5c2931b235a240c1f18924934f1d9c8d889031c92257c1f1819b1f35111e5cf86e70e1e1c4404082dd15a6307431c8bcd16822c04a778c352cfe29bc5398f4b1bb23bd474790f124e63b24395872d014a171c0e5902283fb123443e81150dce00343b0876903fa2ebc5c78bad17662ed45dc8639110a2efc41f88c51b562ef4a9a8f0883fb12343b4876110fe21f408a86e7001a22144d781fd088e36ac61e94b314fa2c6cbe6444797e2300461794b7183637845ef89a72ed107f608a8b070ec21b9c0fe844713ea2a6c5e48bd52aca2f4a54dc8f70ed221fcadd8a9b184a307c61187df1b9a29ea54dd5bb10fe21f431c8a9b158e2d345868c432a9e420c6ed902514fa3bf45b783751fb926be08a8ba7172a26bc002943d174239448308cb295a7237c8ca97a51ec12a6e31c876d0ed61d8443e83e70d5622a45378a731e96376477a92f71ada3a3cad0916921e21cac052857320a1111e2238c0893eb30b46178bcb2b5a306a246c1150dce12345f98c03176e2f342f088852f7a30da246c48d175e2eb45d9863917524f6c08a86e7110a2efc41f8441119a29f46ec8e9f2e0a2d648309458909329f46ec8542891b003444281150dce12345cb8c0b178a589c53e89151eea2df458d8e0c891b221408a86e7109212346128bc917024bfc19a9790891b21240068115091a221454d85e113ea56ec373863915a65174b138de11bb629f454089151bb23bd4ae085430c4a53fc077886b09fa0cd48d58b5307521a1caa98d3101a6037465a8b029a630d6409c84252335341e06980dd13d632d66ad8fb296a72bdc9cd4ad3909222143d897689093003408a848d110a2a6c3738b1b15a63094967833520c2212258dc3a7022a1c5c113955304a209e4931835695a7045424688852fa6269e31c85e10a3a41848608b71134e30ba54dc5e10dce2e9c75990432d2927d644281150dce23dc4d789f515362b061d48fdc957b3a7c7628e70953b34a46a589c51aaa2c8a54dd5bb153630246118c4317ce17846f04a9b888e0cd442449f5a75627d46049255188527d69d590d1088e178419a97711d3d26be5d38b9b174a1aacbdd45c39c9e4e94452448d822a1b9c0068bc3172a22145fd87df14fa1ec45f88915220a5eba0fecbc317f6045437387df14fa2fe44d0910515390036006804117ee301c5618b4918662eec2f081fd0dfe310424685c30ec21da46158ac114aa30fa2e1cc0718661bfc62085e10dce5b5a246c041001a07f437f8c4117760cbc5fb8c070bc230cc3738bd107c212343b087690ed61db46158c390b862284360881d2962566445b8fab0e7e1d0c08996c50a7a) (ReplayFast.packedGroup 6 0x576418b86232fca1fda0cccb3f14fa06645e48e851cc5188e40e8e0b0bea1e2427195c90a8f4c7cb234199967e29f40cc8d61096f2214612443da2360aaa0ccc88503310da635588ad10020da20ccc199167e29f4b668fe2833322140cc4391887a0c4c23d419983322cfc53e96cd174d06663dd819886d30fdc3c587890982082497b8d2d1dad06664428b3f14fa0a240cc8ddb03960e3406486390bc203e4921839112a2323c6f186230c5106661448213167e29f4537832d06ee3b244fb8d3d03323b7c1fb86ab115a1a841a4419984262cfc53e837705120cb476489f71a7a40a468885e10c7227b46f19169191e47e451589f3142a270478986e90dd62fa45a88687033230f42d687690982188c3d28629047e0da466a8c75057612dc2a38ca08c471e6c311926e9e274164312862709e613fc27e80ef1cbe3c4c5f44ec9ad9a18e42f08ec89e673e945f44edf98864f347b14ddbad9a2dc259fc2890426224c0fe8f4b1bb22cfc8d58bc91bb656843758e63910a2f526edcbc90c722e442f08bc11bb622145ea86eb0a86189407784f31e25376e5e485e116b6462c3558bd31c162f543759214967f376414485e10426221459f8b9b174e18e4375854325be18940778b9309e61ef45b98f132f952cfe44282890bc21ef43dd8b3f1702376c3b58cb0967f1ef414488851bb224547a585e10c7235b459f8b8d16321bac7314b3f85121eec44282131dbe2cfa789c3b100921a1c7a48e230a7a07a4271808b0bb53b7e31c8f4b0bc20cb41bb8edf1d932fa434385ad09823df42ff86a7017a3b222d6c0491c4614fc2d68ee19c36176a59fc2890f761ef444285e11bb218e48b4832d06ee3b7c5a88b3f16e13b7e6ec89150dd646dc3cd86249bb7309459c8af9156624542f08bdd065a125c72f890f1846376c5b281992f613b261d8804920c21a1c34f93930275017e5b780f900bd2cfe0e586391bb224544aa85e11e0203e490a8629248e0464376879b008e0dc448d843d1ead2b7e07d926e90f3054c1ee4497865a0ddc24b8ade85132fcc1448a7d167e2f0c5f796cd10f10a265f98289167f20fc43cc88517f50a263a682131786221459f889303fa2fbc5f98bfb0f7a2decb668a83122e2a0477a8a7b0f762f5c3758915172a2bb45538ec910f20a245af880110e641840cc924b0d4e1e2c3c4821b28513b265fd8b95275606649ef832d08820ddc4e2861906d90a2644981fd17de2fcc5fd87bd16f65b34541891715023bd453d8fb70f762f5c37589150e9a2e545768aa7077a21e45af819927be2fd43f4832d08820ddc8db8289138a0b9c0fa82bb0bd2578c1474879871a072c398887908fa11ec1f983f5088a5b42762cb7b0716573c19691b6967f2fec5e18bef172a2fe41fb8e8514f6352c63e8801167d3b0e6a588ac9cd31734357872b1db222b2705c8df1a93432464ad6cf263d084e6e2888529a6084c6178c271796306c9d98299192a29f47b14c95980218e42f08b3d156e39a461342138426374a0e3c6ad038e1cb2109c2131c15006e2ab967b2592006a109d4d3110a35243d88b1f0f8e307461b86eb17c2084c53e8eb1186206645b480f90721084e5f082530dd618e45a08b01157617846ec82130a8618945b480ef09e601241d886871686005c9f143918c7232541c890f0833341840cc4e69922a3764731c62509fe13f472fc32d08820ddc9cd4e178f7a2e0a6e9c7b11799084e7a589550e9a084a6e6c8b72c2222e26a4cd491b8b2e746cfc7b1173d35264428d492fb135967128cf91d0935562318d64995735540ad8caa9acb0564abc80890e225c4c6b1c55f2bb9355642d82a52d4a157c3ff4d49ae3e23dc9e494d30d5635246138bcb27660a647708e249a931aac3d88c0327962f348d18f3316d22f847d28b1e9a6333cc7bb4cef9e32389265ac377122a37648fc927706da53dc3124cb3919223142198b1b906a3fd256fc32d08820ddcbe74ad3865a3a42566c55f054e020a4d0cbeb17de2f0c5fc8bfb1bd633e47124115822a1c0437e848d074623c437f86e724c226845f98c03186e309c61a85e11022539c53e8a7b1bb2352c90a88a716d20f7c0f084a505f2127a4d0c3a32eea5b044d085e1159a24dc2234acd91e248d23d0c42911e2045437f86e7173e2e5c5ca8ba72296231453e8dd92b422e4c34084c920fa5e32214c1150dfe10a45db8b8f27b62eb45df8e890dce2ebc41f88c514fa376490a8b5907524c04a2c4429822a1bfc3738ad315be1e842148bcd186e30d421d8ebb1192200454189170f16089c73d8b848f4323acbd24429959a04543738b1b0dfe551453d89ad1a9629f448a887f0dfa1c04add8cb30f422cc45558bc518124d4c6b28e4f07ce3b7483782dd0d6610a41e047a18dce1bfcaa28a7d122a1da443e86fd196a1e84a798bd28f4356ec373954514f626b46a58a7d1bb2245443f906f19de1db43b58a9f15ca2c943d080fb193a240c94a86b30d6a24923d0c87d0f4133be4d68d4b10fe21f43738d651c9e0f9c6e686a710020f0c43395992ada1e2c0a0855704520884034808501ae02ec07787a18c5a1e8479d4cb5979e3b7c61d4acd822a1b9c58d954514fa24546598acd178a302475d8f75100233ba659cbf92f5e4804bb94b53a5224aaa58dc1150dfe391cab44adf95a6045437f86e715be))) (q (q (ReplayFast.packedGroup 6 0x2e349af86ab065a0de411c859506d63bf44d18a6f1a5227144528eaf23de44443b5876d2e71330e44981fd0036115c22c84330dca178466193f717362acc57c8b3917023f6c53e832d06f2165477e4cc38036017c6618433112607f466ac6232d25330e35586390bc23c249fb491382a64522372c05f112607f400d8e071226188c991966308b2115c1288cd5174e3094661935f0dce1b9266ac89303fa006c489805f19aa006c703889303fa33bc37386232646598c22c84571fb61b962ae86e499df20fc00d83ad0bc2381c4628a7d1bb2568490a8bdd16ca1a1c02490610b5a0bdc69587870a7a40048a64cd58bc218e43558dc092270a9c10d96071226452499190488dcb1a6c35281530dc9330e1d686ab273232e45b88fdd00923e8a02fc01b1c0e308c31c97890bc21ef45c5801b1c0e4f34621889303fa017c8a4881f0816054cb3183db08661fd446686a314fa1a9c0c581871e963764b8b8f512985017e3c582250c464c8c03496632be2054c22c8a490aba489c352401b80be300cb60805f0036391cb2a4ac181025c243db919c93e751ac345c7b11c2d017e442805e87970ce44814369afd24f5202fc3cb06d2006c02f89f3112607f400d84130d1600543668cad043a5552345c36913e6006c44981fd08264f5c1e58b03003200546dd8f992aaa08741019397259a4a942c7858b27e21194046851b2fd214d4343868a93e70f2c1b4801b13e6017e9fe971f29a6017c9e786ab114a29a46918b3f28b9017ea69971f1ec22b0402f93c9167f1bacb13405f874e178431c88f714fa29ec6ec8a9d00be3e949e24ac1a9a65c7ca7786ab1a252a163758a2293f35e7460d49f3912607f400d8413079627cc0ad8f3f2bca425c16489f7117127ce44981fd0036104c1e5836913e64fe44fc81532aaa4b7411692a505ae10cc6dd88b90d4e5eb431c8899150a02f456086eb28b92c0e70b8c2695833a3c4f68d2321da288ea5788cc93f357941ed806700c64b74ae849f3912607f420993d1044632b42b795e51b76163c2c281590d36288c58149518bc2379a1e5c885079522ae20989512db24054042808308c90f2e1b4889303fa006c1e582a713e627e4b0382071156093c18183051f3922aea69880127a20e9c1ef835b017a5c7c45597d893f3224c0fe801b06d20f2c4f982a704320874b5693972f0e16146768b071b2927ce153801508264a949eb83db02a6321caaa94992d590f2e44981fd003627cc1e58ac106ae0d741d48ccd07b60f5c14f82a508ca27e4045808320ce219c06b8acd996e01a2560d29d081e155c4fc956b02b628ac35292272ad90f2e44981fd079608b496e82d705aa52641ea43cb912607f41d3822313f255ac0ad8a2b2cf20f2c91387192ada40642ab929c945720ccbc38ce08797056c6ca85830d4a0f2c2ab967693f3157c4fc88332f0e163c622805714473ec438c49f98abe3bacb0494ed292234124f9c413232a27cc4fbc89906ad27ce4f9822d05ae526480a49f3844625466568dbb104627e21b4c88506d122b69168bf28f37019403188308adf4a7403481532bc913ee9648a2286d31e6c44981fd00360da44568e47278e3f8c91688ad1c8e13ec5e4844115ee254227dc6eb2b3629f46ec94af115a1bac2f093ab09f63a7c2b78b5a915b23dc1d48fdd20d24f149e09439148e52bc74286eb0d5629ec96295c28f37006c44981fd1c8e0da4311966908661ca43cd837512a222b45e18bfb16f62d7c3759159072d254661292ff16ca48649fb48ad8bc218e427d88ad179a30dc5b486eb1d5922b631c85e1115a2f546e08bd2915b22b441f856e915b2dc45c680f904720e5c6c483708f374a74b34929f06b208a4666939700d20a940c580d708ca2b3435147298752151a311c81f0aae53b4ab68eeb292226ec352815b2add15be31c85e10dd65b347568a7b15362dba2a3d29d253e0d6411480dd00d113ee31c85e111ee53bc3558bd32f124f3476f8a7d1bb24854a618ac116dd11d640f939686d35e942098e0b03320a2445786cd195a5834aaa815b1e7e35c414b946d0f210a262098dbb1ab6209c4148153272e35c484b82a1198611920ccc81d2c1a1e2a00dc88503322e5c5e28c031816006c41f8c092aae3894109d2d114d1006e0cc8c0b04262fac5cb8bc518062bc45988aab112607f41de862308820cb41bb801b180a1da491e8a7d14f62a0c3a6891521fa3edc90f8917205249dc15d823f047a240c4c38925051e15ba00dc81d0036524c4598cad053e5294a4c823b8d2e0f6200dc81d127a566400d931e8333084c1448199173e221460e8bcd112607f461b823b06d222b461a4369906a52bc40e87f70ff2155c14f8546847730dc60e823b186a55646b2423b986e1bac514863916822c0455d85e12d9a1104196837714fa29fc5408a831e961d3448a8dd91e363bd448b91f924ee0db43129275057603ec492847504760c4c481836909523df223acb41157624943128b010fc236fc27d8f810e56240c1b4847503ed12de198905086d31a9c23b847b07be1ca46ab88bc833306641b4883f096d0da60cc8369110a44845ea4369910a0a24109879b12a22e9c1fb836914de3d2c3a692f721223b5a4a8c6ab0c7217843758f091bd122b637586ab19dd1e6e44981fd04260664bc486239c1620d43ba8837107e) (ReplayFast.packedGroup 6 0x1341404ea78d3e1a6c0a98b4fa8a613c67df878909d316140344483941a006c74684e909065f6435386bf29164c8c278845908ae498421994992e4a200441a9605281913c6a4596d91f7613c2241c01b1d1a13a4a698a0d11e23304622956b1d4e10cc22c845724c2157434e8ced079a16c43ad81e109063334baf83591c1a2d3cbd54ea799823114ab5801b29a65f64b4996731f76162c40083df080e57dc342975f22b61d347198ca5865a3a9a274c01b141a23c43118ca5188a13a4489855d01ca1d6c0ef904492273114660956f12261a72652c6230d86522c8a4829f2932529434b95c4941b006c7468fd5141a5f6465293fd1ec25034a5785bb2c4a3ecc53d88a51f6e1a9c34d85410fce30c43d88c28994b329435f948b053e3fc4901846529323f247688aa49fe3598c949928b0d2e1ff2652ccc10d3654646ca84f100223294af882d52c0d28367ea801b1d1a417c506801702b6160c66086a508ca1afc0468562941b006c7468fd520be419c34d8a0d20723fc49e0503980325eda7f8d4530a824f148248ff12072589440088a314fa1e3c800874d04123b5c7194ff1a95e55fcac48769100a1f9c4968a712c3d283600d8e8d1faa417c8338ff11419419e00d86a70d7e1b0ca45906120924f02830c2292ba141269e290492c4a56247d98eee9fe350a47f8505f8036417c23293f5104259f282fc6230036160cb31966920ba2834abc8153229257843c5505d8abe3114a45928b294916eeabf844127a513c6ab5855f188a1afc2788aa514ce16ec28c5059a7a62f32827d28b0f15412653d8d4b286a4f147128e32a08b3efc0345039a95e5884463502599861e2a811ce47151d40065e78fb31ff53fc67df95fe9fdf0f747f1c7f50f113f5600d8e8d02b21a7c35286a70d7e522c94994531f7e5f647e493fd281a3ecc4524fc9a9320a7c94583da9f7f1e3416b87889f6729a469194351f4f52bc6b04fa382b258fa7c0c1590d3d358e6b181590b0655e40414d638112022c6b14f75a236522cb1f4e8d91d61b047468dcd1232105c98f858b19ba1d6c3aa95750d0a078a7a6c06500c620ca790c3050ffd328e55b8afd167a328a789c5911061287e5d2832d1e25283650687bb143d3c4e5d28b6f1e130dec74e4efda05a3bee3dd80809dbf094413f48b591da22d448c4a19976628645e44ecb977a556c5e94ec982a63ab6b5383da9d5308c417b4e638192046a72ec53d0a76161c2ed4e1f86da266ca674e0ba9d2382a70bca1b16ad382e88e94cf1199381e1d387409c072f0c6d68b949bcf01849a44a8faace2a3a6edc6a51d521a7a6e0c37706fe2dca6d6c3771cb9368e23283d49b13209c45e4d658e62368c7de40ed831203b2511ca232afe288c7de95889aaf1b346568d5b2035006e444801a9a5b3b94b134d1385f609fa661c2d9086127fe3db89fe950b5bac6e6423b9dd6244c351405f8476529200dc88500be006c706448d89ba1e2200dc05f0036224c0fe848d1c225952246c05f0036381c5f59557112607f42468b96915b3b2c454448d97fe302c7038c0918062bc45988aab091a30143b488050f763bbc5378a7114d223f44968d231faa3a549fb82e90de21bbc49889d5065a263498784b31b1d12367038c090c462ffc60596930866116422b93f726a629ec2ae8d4b226a2004913949480bf2214456801b0746224c0fe840706b202f402f848d150a2c5ea69971f0c72309c61a955910223a3c6d69134950b017c00d88ad29a65c7c31c83a3112607f42038359017a2a143558e8f13da348c3d88c2f05323a12542c01b115a123402f8d12915b221402f8b17150a4ff4661971f29a622b435588a514d2348c6959774950b017c00d889303fa23b4701840d1232446465682d3150a306cbd687c7075a56cc5ee84a508b23e940f24a8580be534c00d889303fa23b448c8e03195a0b4c58b805f279218e42f088ed12321a9c3758d57075e22d42198a851a5a44a453e4d2d875e0eb43758639150a34b453e89f12a25355e31c88ed12321a9c206849d094a10cc0df8d2d8dd63bec5424b17910a017c00d91872e3e534c45693c90d56178431c8d2d173e309c19688110ef644d44fd8a1314f629bc7a58b169a5b1bac355883f0f623a1455b8afd173a33be1969052915b5f6402fc8850036017c44981fd1c2222b400d8e07112607f402f8e111c4e08a41d1840706b233bc68280bd1986574c31c86ab1d1e27b47a58d2314de2294a1d8d2b8dd6338a682ce1f186933be05e84070c46598cafa806910be10cc22c84572756062c1a08a4926be3f6c64c86e58d561bac4648caf1d1d0d062ae86a280bf221402f801b1c0e224c0fe8cc306821b92661cc1d186e30c461a95591fe23ac21a0c01b1c0e017c1a08b9b15662be459c8c25183e308c40287690bc20cb4a189075131e3a4422984510de629bc35986b51e410d061a08ba718860cb4b9943418c7217843ba94af0dd6231453e8a7b1e9637646a58d6d22d2330c355945f290a3a3c1a0905299871bac2f08ba518760cb483a405f910a224c0fe801b00be2fcc372c2692459017e00d889303fa188c9918e070eea017c55d8b01183a2e7c61b955927960cb482993f70866598a02fc01b112607f431193232cc61b9402f85e10036224c0fe843308b2115c6618ba7184a2b2c5888b51277e)) (q (ReplayFast.packedGroup 6 0x4ad2117c109011a08ec00d81150d0223ac36088bb116e2a147d28415263e1b84966832b0bb2163c8008309049a006428d85348213006c08a822f060a08ec34083b30dc2042493086fd0bae160c21c956b0bbe0f5c1ea96570536522c3ab45dfa7fa3d841ef93550eae1a9c2ef913d18862b4c5d345dfa95e074c2dd91b483a72f4c22081d28873175c28295af2955042618281088767006c08a822f060a08ec28f92610dfa15742c183b32ad63eecabc8d8325410ece00d86fd188a417435f9662845f08ec08a801b0766534c21c824f279e4f242dd8e0d0bc208bc194cf612c4a29f44c7832d1e3d08be194851f24c21bf42c1822f1f760a9c43c8206845f175c37e956b045e1414622882d20ba1a9ca458835053e0b6c46388011a8910e600d804922560ec42ef93492fce534412843b391d63a347d28ac0860b1a0447586c11176105c98f85d920f108ee00d81150d022834182823b00960ecc21c808d25561d2c3a18cc11fc510e611d83050036283408a8861049e3dd421c86fd0b063bda430c30500362834489423b860a006c506811519860224085823b0486056c05d80ed1d59090e044808d10c20214121821b2801218638e84d90f123efc400948b2bfe20c4373856910c22f546218ba707ee1e7a430d62710c229f453d8dd91a96229c452817920e62a9c5968bc307f21ada839d06718fa2e5c82f8b56a0cf2f145ad905f8bc24852507cb9f2afa30c211dc2a520be08ec6dc80848477157c26c9609141e08ea82fd0c71fe9330e08a801b060a28344898f7508721bf42c19023204a086c3cd8cc30f1a3f44271958300d140967b7902299871e6c661502398f613640434f75941a042638081590211244e28f84390dfa244a28fc7011ac50c1600d8a0d022a408c7ba851f011a0c147f1801702b63ab488d83dd08620194a45856320013f8e82482a107aa0f7443c815320490c1604682a51d4e0c147f18db920913f8e7f18fbaa093427426c80849fc721e4a00451f941a3dd412790490dfa160c28f8ef6941b1b04506451f8a3e188c82496630dfa1574a8c905d2516160cab749138aba244c361851929153bde8338fe31dee1364271878720be021a77bcef70f19419e833878d0f121e6caf0506789b2138c04388790f16417eac1883090f3297443c95e0a093276c9af8081233a01fc1bb8441208b0cb411c883f1cc93dd60ac8f74a047006c340804922560ec4475902301124ad43a38583021a4f8a811d34904a2086c7e89263050140061e786a29fdf4c8c1ea4fe39dee1e2a7eac3d707aa054c0ad92dd2aa93b165f98bc31d8a2e527d9c3df1dfb232467c88a69d4f0a947ce4d8382a6330a696c2d72ba12b0637e87011581344616b8230992b522caff49c7a5261a7a0e9cc0917f22e945a58b6e8213160c08481bd03a6457a3cfcbfb18161e7c5d3486197a61104a13473b99820a8414b95ff010910e603f8a4926a632649af92791b06276a08ac01b112610e402084290f421cec08a8e888e77006c449804108521e8483e804d1d4d120e90e84190aae207c94244398036120c37e8701087223c4430873b0d7e522c49b8fb324c124de18f96a090c3006c24186fd0e0210e447886e710c24984a6995b51c1a178483e975f242a27ec69489971c66454419680c906f627141a6877f27a9218600d843911e2246424186e710c2271cada845711e24f1449b8a8f075a53524e3c7010dfa3bf249bd3c107be2a3c134907d19c629ec6a58e33114e2014acb48618872120c31193230476514c34c8fe307b510e600d84830e021bf437384390d4e1a54360886124c25f649e08d2d07be3ab2430c01b08721b04a4584830d861afc34986950e021bf437387750a324f046889067253a3ab40074519853e45243fe44398036120c37e85190e021b9c21c89372782218493093fd278a288c64a89c714fa0f7c5138ead02a6056c34c955504123f54ab58219151d3f567b084bf09821e149ea486189061b9c21c801b11d622ec1ef841310c21a148738a8e90c34f54a1c8e330f8e2f644308b5c926f10e400d84830e021bf43738ea924c2534c15297d92782589c706893714fa17846ec92152ebe0ea47ea929d272e4a7c16b92969fab019c2ab96790ffe20049018fe5138d24dea6996271c1a29f453d85e11a9638cc196898f126e2f3463f8c269d5323ac542443989061b9c00d8775141a10e49e090231a234f14b139049192a29f4541857b212a228c3a68915122e0cb4800844123fe49dc1bb8ed703da11e4b338d1125b208540b9935a8873006c50684830e021bf4373862304760394a2986991fde10cc23282ff05ba4fd4756880122920f7c94e939d030a271c61b8bfb181644f45658b51288a2f545d3843916962dc221cc6850ebe226409c878d021a08240518439132a3b5a4e3d62714fa29ec6ec8d4b114e30245fc89c718693a9e7038a8e992b338c53d8d4b2c3d28364758c951175120e00d8e8d141a23c42418ea727fa5034bec8ea90d4e1afc99188a514d2348cb1284331da62a3a754c01b1d4e120c5068cc10d3e1a6c0ac81531faa3334547801b11e20eb4754840706b13aa602686e11d524c8c03494bf064656bc14082172ad53aa6033854f1d52498422b82a12b253f5647881e10d0a1d62753c01b141a3a9ca458fb3951e0eb4191822520fa) (q (ReplayFast.packedGroup 6 0x1e8644381088f3f2e74600826d16cd1d4e6058ba704da2dc23a2c83917c51ca68878c2e8dc30a6c1ed46819d5a3d4a311c30710c9177e41c88030ec6148e3f3963d118d147e5ec8bdd1d622f8a27ece3b172d1326476891888730cb45ce442993422e521d9c83917e90d9e4c08c2480bf1b2c98f8cad0d9a321c14f805e86572fc46008c2f2766274a184c50909b2299a17fc69f02a6356c3c488bd049b138c98f4109910a042211dc3b11655074e0e996928423374ca0441d380ce1afc6ca411580920ec49f1410991120102076d60f07aa0f7416896188083006c449811501da010421487a111e2074a076c01b01da23c408a810903a70e8c91a4109803603b408a810908ae116421988f10d02132491a837503a61bf4767935f233a411404041d388ae1164a3e85d7233a1ef40404109803603b447881150212074c37e870124c208444788681099241f47b442118bb21d1499189371d9201a20e9c0ed003623c408a8681116a04240e9882b0dc2160cb599323138e0f540ac8153137201a4afc95232ad610e493041d38036045407688f10d02132483e804b2d261afc2ec95192555042600d80ed11e2045434084c920fa012c66a81090dfa1c0495585d90e8a4c8c25083d505ea0b1cb0941098d0223c426496b32646271c1ea815314ba01a4b11878a81db04244f980ed03a6084408a801b141a0c243cd823b253a20c483082cd1e7d08ee00d811501da04240e9821106122004506945d1a0a10cc34085690d7e176427185851f4614d423284f3011a146c34d84a70dce589453e8a7b122a376447e8d4b1dfa22940bc83b30f7a2df43e78b870c5a363c1b391468423006c754823b0422093494e883300c65b64696424d8d7e155caba920308ca0bfc3ff423b8c460844410948b272e0a943fa957508c9074e08480ed003608ec7ea83df08264a7420793cf03a62c0ca078a691a4651747d38dd283a71afc9e785572592093440093c90b76074c45386e714d257fc691956b1636231a126c557259259ecacc956a84770424076801b022a1a04506823b0dc2341418483290bb2138c29f804b049a5172194d29d191a20c2184c78b0f12088411484e30add093600d86810e520ea403280670ad21afc2ec84e32aa60cac27887890a6a093434d880109e63eac37384a72b6e0c2414194af118a29ec6a588a7114a05e47db8a7d1bb2245419483b395762c045a08c0317e62f345c285e107f24c6c316918f12490ca618287bd170d0c163b487e88477188cb34410981da006c08a8681074e227c72388eb29a6042421984fd04765f649e48f611c1a5d7cb1285e10c7e29f453d8dd91a962a7490a940f0d4e1b9c1ef869f048733341ac423b842208ec18382f906060bfc13c87ff0446155c419423b88ca1c040ac8f811f925cda108d3f529321194a4587011b290426076801b022a391c084821127921a041d3889f11d6391c41593fd0b76589453d8d4b281e22941ef86a727a20f5c9eb822302b655ac2b784d50bb208be2a985928423006c3408e47074e227c47581092cd2147c03386bf0aae3654a8c956d0d461b9c1d98801199a0d641ef93c903a716ec77e41098d02391c1d3889f11d65f62076c1150036042421980ed03a613f4108823b11d61b0445d88b7263e0f3467042118036045408481d309fa03b42198ea929a634149e48e0d0bc220b41218305045e452c8908c7d065a0fdc537874d122a263c76b87530ec208445c2430590024fd2121c6e70bc24f2421984650116219c7c086a729160a7c121822f114a452c8908a6f14ea0cb47a28dc107ee3d2c3a68915122e47cc1a480330c363a643a996671589090e40087f883a703b40848433022a006c38e830503a6218419494091ba60fdc6cf40ed821210cc00d81150d0228340768d050a46090c3cf96250d4e29f453d8fa3122a352c2328ec5141e023417f85df114e0f7c79f90490032500c28d8ead043e054c03485d909c614d22efd095100a510c55f8b05168a125c5e74523986e2f545d38b8d07ee0c6411c8a52848710cc29193f5100220848a4948b02a63ab41ef8efd0dce3652076c01b141a045408484330e3a13f40e985df10c21e7c3538fa308ca042c17f824302b63cfc07680ba90c32fec6058bd5174e2dc41fb8b4a8f3f589453d8d4b1dde57322efc01b0e3a04242198a0d022a13f40e985df27ea200441091492916054c34f86e71d5a0f7c77e879e8bbf006c084852388ca1c0429188212e6d148ea4c948b1f45074e6048bf9158e310c5a68bd3174a2dbc0e9826d0c7e0fd41f989a31a52148cb8b44fd8d0201241d8971d08ca02341d9423ba7924ff4a5793cf045f231c53d8d4b114e50246e983f71e3d042611d801b022a08bc18294d302120b749e48e0d0bc2177c7b088612ebe16ec07c863f2c4a29f453d8f4b122a37644c78d4b243e35b413680f7248e18a48b48337141e2c7463a84fd11fd21865e98ba519be3e9a2efc23b279208bc08482a504763f94194ce0d29a65d7c2dd8b4b1b8908be0848089011a08ec08a801b045e534c1d993c90b7638342f0882d0dce177c194482da79e16ecb138a7d122a1d4c40887b11dfa2f341fb8b9e8ea72f2c6138ab715fa2cf424b8b9c8bbf0a941ea82a50bbe1afc7f845df8b06311404288791f723fd21d9c681009244ac1d892ab0ea6) (ReplayFast.packedGroup 6 0x2aec5808c31179a5b1c5db83e11bee0cbc52c8a63138a265c48b876f0ee242041a580c3193a25cc10a84350575283e385888b189a31743dc8c03183a2f346fb8a591a96283c61a8f4191a63522767c1290e163b3c4458f5303f93b3e230870b0dce04a444588d31e82336c7674f41988e4e9ca1c9441286a0cb4a038c632912296452b85e11a96378c507914728153b3e45d88b7082e3f9266dccad0d2a336a6cfcc1d17de2f74ad08bfe82571284095849c953b2eec8228bd08d27091c024827a8a6f407c44a4129911604a48248885229e31321dac3b9093504a644290491f5204a49858fbf1d9d09be6048b6f174a0e54ad5415d8116157474341298a6e04a48248885190a311434d869f0aae343c34996b12c06593430590bd0c2201a431b80bd02ba367cb7b80831116087414e851b21c64f94103953b0a7209bc94c9665153a0ed43d98fc89b3f22140ac85b30bd505760448cab02b91a4e6cf8537825243ac29b86931d9e4c2c36497292292438c42d8f409d9350646298ba28a6f43ac094888b0a6e580c30894c50aae01a48418ec88a6f43ac29b87110e1e4124442860b0cfa3eac7b38a492472276c93c970f065e44a27d5c70b111643ac30894c51f56343c09485570abe4124767915901b242e403451598c1619f404293312215453661a8b9f237e2eda890c37d07122d5a875c7110e1e04a44428cab21a33d9c2d9c88b220914de09488850d8e47ac29b94c50aae222c2d99603190e59922d9d061189a5d3c0c4893c876b30845dd8bd1180e0ed45b6453791a62a120f2d38921a104a682481e50d7a1bfc33a8d3f0d3614dc637808b0bae16cc3aa87570a7a23a40bd81e302522a4229bc1e52bde41220f2c88520923ea429b81e51d9e580c2788fbf26161a6a54eca9d17953ea627290ec8a6f412429b84e51d9d14de0f290491d9e14dc5294ee5844a09e26cfca53209111561d5845499cb01942a9808302b9294eb699078946f1184b5146058e76484a207c46302b2446a150c7c5185107968248ecf09ca0794150840f0a6f3efc985440fa0921394b01914d0c210a860f28ecf20920a848ac930a85434124272870f0c22531415080170ac616146d742a1a0923b9489041e5910a1c2c1508c0718423d9c61c90491d9e139438884610a6e58dc6349603081e2db40f2861121d6222c05e8c3f186620143b488370c0a254c5e8840719ca0f524a9c1cb0702490a302c9531a963edc3f482831f520f5229bc88505423d9c23095eb110a0a847b384611872412476784e522d61844529867d0ee60a0c4458ead18660f7c3b488371dca28dc61f440f8d2a1b14985904919aa367c2078ead0c0a14da58dcfaf017514de388870f1636004429b42a185423b3c985904922b313947df4ef78cfa449a150d0491d9e13943088ef72c060a848a6c4f129890a867678ef70e2241248b5867d09ca580c0f2870f11160a8422d84071c220f5467280810f824672672c2f511a61282150cecf1dee222c3858c5921d641248b5867d09ca5934b018611017a1c4438786e7220a1184150869907ae0f741aa8ce50f1d44163dc808085434cdc44a82a114c2364cb8042a1a66e3aa452c8a5714c2352c6f18d932dfe3fec1ef82a1010a41ac27987b918063f345b450eba09213946b74ef79d9e41242728611017a1c2c62c8ef7111644148755129872a4e2a875d0eb0f723e067c08bb6a2431394935879b1b5d4416767904909ca18448b5867d0ee61a8c882870b1dee222c05e8c591d5a0f7c875d0eb14b2446644a911786fa3172875cd4b132e43ac1be8d84a20b1c4438790491636003c88285629b730f5c0c4915e94a736e452941c3838636fa678cad11f9a2db2083c10719e23822529c60b0c2219f43b98a52a1a31b1cb7788b71176434416c882e9f5712f47d545718aee15c4395510f8a1212fa885c04b0a71441603284e124d543b64458c4ca1d72e847fd8ba4a1cf123c24a92b4a1a313842c295fb0d45430622e885b11b942e68a494daa12b35542f55089973e2edca6c8c26a10708a487150799d7e1a7a839c6c7104a5612833cf57227541864719056a0bb44dc9108f5c9f933f245db496d8cf225b2824c8852002222ca205045ae2a39c4b488b8893fb0c8c4fe46a18d4233f2800c88b1ea53fc66ad8069117a0b543c54fe59ab631321e7c3cf19ca22f27f1cfe3184e1efc5ef4fe38f661f2c5f042a180220a849ff83d49fab0e949804fc995762d045e692f918693e9e5cf8c3506fa54127c0cb9f07da30d27bac7b918613d4e3dc8f458fa22f8278fc61101be5d3a77bcecf1dcb234c9c44ecf91163b264428c4c951722dc45d96ef1f322a2a762d17d11753aa699b88949d1b1f445ef4dd38fa22f9a6cfc0db19a9360e204831f093535160ea8f309a5b1f1c6154d138fa22f8a682c5090a6933860e4847899ab519c20782c907b5330e8a68e5c991b5f7c6184b1b8e1e1c440094b059bce2c9c6894b0381aa183a569d4c50c192b165de8bd318462dbc5d290b918112b061d3968c953b306c5b38bb5076a300253cca79176d00ae015861c94a749c41ec4a0d8d8e5bbc45d802b24e218424d0cbaf175a4f6c90a8b589303419c5e1493790021e249fe491390ae1ffa45acc052aee254243cc5890bb5218648a8dac905b337496447cf9dca231221ec43d07b9))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ffc0ae8015055104464458f670252311c27f85b302220bfc8764711a26e58ec94a42ff911604a462d87b9183a30d45db91df173e2a6c52c889506ea0e1c8018b84822304a408885b3175e13fc62382ff28ee2f141c1889514b2265c6d585f5172e19ce10490ee85ff4eb4088c4ff022216cc0948c4705fe214c3399477103a36ac2fa8e510f12314c26084e3112a29646948c5b1a9a3a62339c4ff24620bfe27f85b305fe222c7508c4c8b6713fc17f8111025216cc339909510b2157464186a51d02054c56645b389fe044438888d90b66157466787fe8b671c4423185b28e2313fc3888859148a32149458cb72cc51c46388811109fe358c2d9c2ff0b651c4608884ff0ce72a14b2d88d5202907f644581fc89ff19cc3888129111630cc61f8c39180e2fdc61093a909fe4b2c03c8a71125a1ec4698467391161c44094867296572cac597820104a119ce62d8c471f2a31b462686731eea311c7a992cb14de361c44a87b906ea0e1c1c48b850e822da2339d11914b2352c3dc8672a3131f045bd4449900a0cd42f0889523b6248452c8a570ede1dc41f883ef1a96323c6f18eef0d6643ac22491f6a2b30df45cb512586fa45621f4c32f0bc222548ed8a590ede1dc46948997135a44944ce86a922d2030c2ff834b07d2016c4e787d109a143ae4928e49120643ac07d8eb8a2d332744818e4912be0a1c1f483c7828a0f1a892c89514b234a44ce8a611dea44949068e989a631eec4028d30a2bf089c3c8471191165cd438849c785920aaa388c88b0e2204a40fe8c330f762f943de8b8902220bfc4e3811122be31328b3c227074a0d5a4e3c9c70bd533ce6298eb323b51c464458f75111604a462387111ece316c2f087b915762c045db8bcd28360cd41c191db23ca1dbc3b88a5914ae298c6798d29135a323c48b807505163ae48e683c901f641340a2515f9aae330434f902522b7054c6ad5159865a476a4e3c15908c6271c365869ea25300dc019922b15e143ae7ab8c9d01f6491a868c7d316ed42e63e98b74a0930f847268aa1203b25e41e04d2d8fa21f4c5bc4a0f95f62a1c5c445ad8dd234b45f242ff8252283c17f85ad1ec93a365d6864f176538266a589ad0d1b0f9c9a745358856343c385868d0a691bb63c48c4c8dd31f1474645ad8f72222c17f888d18050bfe16e81290c2a0bfc44585ad186607f465584ff987e30e45fb8c2116922c2430a84ff27524b2c40286e90dda29c4486892d13c238247bb474180921d022d6c12905fe222c2d68c5b21da1ee480e5045870e0df41c4901f97162e947ea8b6ea03b18546238c1d176e30d48ef8a9b173e296444a87d306ea40069808b849f530cd43bd4e8f87062f2a42dcc6f09e116b624185e105fe32ac30a888b0252311c62687b9186a55cc3398f530fa613045378b851b0e22542d68bcd1c221c3e1be8b9e8b5b11a439a92f30b5a2da2339cc1d186a4b2c618448391163ea2200c6ed08010bfe094861511160bfc24181fd21da51dc63244838222222c17f8483179a1ee45e84483881a120a17fc11105fe43b43878089011a216c40e902f29b64d64a8486728e1f04a430a888b0e1e0bfc0fe87b90bc20b7455d8b0118622edc1c191e519e7295c6478a59070610d419a8f7106da271407d876f0ee223fc4bd8cdb8fa6090217fc88b02221c446198c4d0f761ef45f282ff17111c46445811121da1ee43e887d317c20bfc5c2470f82524072385cd0f26e5120e3028a3719590bfe6ab82fe8653599c46d8ca107c611da18fc3e31941044644281110e1e1c448684111910a0444655870b0252222c0fe8f6719b60444655870b0252222c0fe83292e821174623885b0dce33cc2f0846905ba3e543558e69112a31341ba837d07123174aa98a9b205e120c4fd8a1313a62ae48b4872b0e5a03f42cc81bf11ce126c0b2831f00d139a635585e114b2295c5308d871a52378c77a8f931d1e274c55c91690e561cb42cc8e689fcb1ee45db4cf3822232ac3858129111631b40fe4cdb822232ac38581291116316c0fe432982521c2c4458329022232ac0fe8c4711a71ee47e443298222222c42d8c4d205e20744698260822304a450783290e161b9c094888b022230cc0fe8cdb09ff30e461f8bf7180e308462393a9100a4b2c3dd8a6f14e2376449689d31eee1ec427f8cf282231c2c088888b1ecd3eae24e84a32646487416c8185085d0446385888b0252311c37390011f523eac7ba87b90fa6307461a94ef170a4b2c5378a731e9637646c38ef51d1e2ae48f2872d017a04440778375037e3f4c5b44fab8652222cb9a4cdb91c611742068cdb11753ea60948c5a9e9f09a47a0c7d316f53b3e6c38c629cd3065408888e6957b2af45aa432982520ca4507c88b021112d618c8b8a86531c2c0948a0f111612d461981fd08c231343dd87bd17ca2e2446982270f161e346a484e3065112d6385888b1ece43b4385888b141e04a462386e718b617843dc87d10fa62f345f08b85044e0e0c44a8a571bc654541d280490969283e094870b188e1b9c767851d1116283c5618b09187230845d18c0717a230cc5fb85e10ed21ec47a088050d5655ec74b8e691e9e29bc19983311bb2098c8284f41989a1c2c09481fd1e8230fa507c70b1116283c7b3c7b91805283e094888b141e316c62687750bc231b462e87b90fa6) (ReplayFast.packedGroup 6 0x44437f80ed03fa222c446812911a204c40068ba32ef25d6486083d10bd50a5e09681110dfe07f4445888d02522344098800d17462eec19a8c3f17ee301c2f08c3317a210d42a789a32e2a2a745c4930118561d84441898f136229bc34641fd825204b45fb811111d223845e88c3f02622eec1f3888b111a3d9461994fd001a17845d18435066a153c4d18a9d260230ac3b0881122dd078e1c08b6c8267089c6264131825a03b46559094825b03b408886ff03d603b40f1812911a2044437f888b111a04b43ed860502665de486081fd052e2364241910507a21ee481a863d173e0df4098831d14b10f4608886ff2e6e0764860888b02524874250849f06460b3c16382d309160e849f28c9b016a33340de431d932e352c8a68b9f0d42422214bc1110dfe04a4445812d11a2223409990c12dea44120fec88b1fca04b6468812c83c703b408886ff03c607ae046885902ba157442c81110dfe33b4b3e86a52d025b520f1c0ed111604a408888e911c204b444681338fb63e546328133066a3f92099cc5b070604c4531891714ae323c52c89ad1fca0f9c21a905d1ee239bc0f583c1078607d40558cfe825b32ac4458d55220903b64468129025a2fdc60385e1111630e451b8c3f100a30cc41b876901da2eec19a813281db04b44458c33063a04b40948bf71872078c51b8c3f1116301c61981fd065a2e8c4028837022203b4538892d189a3ddc18282270a820a0c14b929d0d7e320a076c12903c628dc0968c39187e222c076429782523cfcb5a40ed811603b47778ffb0d4e0f7ca3195e70432234c62641fd906e1da42f088050267263c51d8a6f0265078e446812d01da17ac0f1846117760cd4468812917ee301c2f08c39111630cc3b4898f14de30fcb9e952c83c722340968c390222238461f8805025223a45e88bf7180e17840f18bbb1c9e29bc4458c330ed25d6a0f1c0ed025a17ac231815902221bfc0fe412d911a078c4458f6708ba04b414b83d111161ee408886ff2ece22840948abb16822fcc5808bb70c7a3e9c22487c506ea0e1c1c48c27170a2da4aa9947f2aba034c06e9749004d0f46096888b08ba04a42c14297911a1174096840f01da0a5c6028a2117720f44b7a888b10c50f4619a812917ea18f45e7843518c6153c52c4297881e03b414b888b07a24d4cb9e8bc487a304b444580ed081e0a5c1e8457f96b232945c743d182520f44b9e8ba917862f3419a876923b633cc1ba959f2602585a14bc45d025a222c09488a108d20a5a2a7c1110dfe38221e8c1110dfe004c0088a44825b223409681e391163dd2096c0ed08ba103c096413382221bfcb00412d9116044437f8461100a44140968c6508b6237441a85b70d361a9c35f948b1dde4c8cb118a7107aa24b414182c9060a33ac3c58c26825b04a4230888b220a04b462d8383026347947b3412d88d2118408886ff14b2352c777957b1ff61a9c1ef94632bce04b446e869f0afe1a6c0a983d1173e16ac2a793970eb61d5410e813103c504b608886ff0b6e16c4a5a875b0eaa1a0c099812d06b238ca207c88d081d2886009800f002228821cecb77073a2d6a207c45d081e0444094888b11d2160a207c88b081e3dd2599c81523c5103e445840f1ece04a431e8c5a881f222c08888e918ca0e0c076840f01161174094889514b2352c77786a728c6579c402892107ee222c1ef88a1189a1ee43e98c5d170a0884469d3af0f3635aa3f1c1cf08f5103e08880ed0dfe222c207910488bb1174302c8d111a5118608886ff081d117608888e111a5103e0ac840f2e750c0618c82370fc611ea076c0ed111622340948b33060211845fb8c39180e30cc0068bbb0bc21da45d18335131a29a440287bd1ff6393c5c483df17a20c841cf845d0939160e450829688c3222c7ba888b166604a418087b908c115fe40281110dfe352c7db8eef2bfa3dda230c8a115762d045f98c0316022edc31e8fa708921f141ba83872002309a180c1291666044437f80ed1116118446e888d06020f541ef857f17ee30e46038c330bc220147fd876914e229a44c6892d065a3ddc5d185412eee4a722bfc0ed02221bfc23088dd06020f541ef888d166622842c18129196e4c8c20384090d7e325434d80850afe57dc7d086370d0618145fa8ba12b1e2daa302c8050f8a1814a5390c7201d32de599888d11161ee40948bf3180630c45e6863d100a0e0c3024b33911628dc7ca8c3e946f53ec08848d391163e52468c1110dfe2cca076c88d01d91cee0068ba281db222c094811111c223a439d8bf71872301c6198c3f17a217843b4880501da2eec19a91a11c9d1cee44581290222238447480ed052f3d9c62d863d11a503b6468888b189a118408886ff11c2160c07682fd07aa0a5c3c5928b05b220c42c2869a852f044437f976f146e3252076c46102221bfc470858311d2023414b8a37192a522c042873b044203b251bc2d5146d181644a8a591a96044437f8921114a1a9c1ef8604852f118408886ff01120234a008085192a28dc14b95ca990b1e8c31e93ac959b0754b7e41fd83fa10f2088c88502212a16a419554948b003c6ed8e87001e33942b14111911a044250cc86d0e652356260860290a75b8c5af864f16c916cea0d93e089ff286460e42ff8fa22eaa0fec0191bb5044609485b3022207f20aec55d2e4e)) (q (ReplayFast.packedGroup 6 0x103cadc862509e61ebc119836b08660fa45df840d20320f541eb92bf1fa21c640ad90132049103e89e84011815065e0cb90a8825b041c373800d081e310c61d8e9514fa361c3e987d117162f9c272812d18be1172207c10701da103c37384610f721f446188be11d2a1f9453e86370cfa361c75a8b6888c31b9c1e887d108c2117444a8a5914ae265c6918e9517422f8c196838088c31b1c4478c5888bb0df41c496311dee2d5a224c7b9186d103e006810701da0f44a128ba7065a1f445f49127070218dc69b43d18d8e10746b788bd219e4e346ad878706ba054ca62438189ca1e3466391ea852b201c4048906820f03b4373800d052a30e46208c3f18563a543b18a7d020e1bec36088ef063a301c6db8bf70bc232c45d1410798720034620883918561b9c74a8a7b1f6e19bc53e8763189a1e4c0838bf70f8e487c4478bf71bb22b0c6038c470bc2274c4c783370955041e6158c39001a31043738e9514f629f46ec8a270b5a283c3e3888f0f2630e40068c4110723edc33785410d8e015c2f68ceb10061d8c37387170e3256e42ca85b9020e1ebc3c28245041207bc1c0841d1daa31ec26b80868703301c2a086c70d462b0c5d195fb065a135c4e280870bd24c4c2558cf0852b4e841c0829518990e06076831d0d8223bc6db86fb0dce0e043e28c2917e23004a5381e51d290e060069414863b23bc3608afe852b03b414a86e7001a16b450787c50fa230bc6148c1b17e23a543278a7d1502361c77a8895294e0e2420e8b6700920c74384850f0ce2397218ec3751bb23d2c5f88c1b0c9e30bc6148ab715fa1b9c6008ab90bc249d407d8361131e43f43b89051230a0d6214ac6c70dce00342d687c5185e30a474a8a7d1b0e04c4447828998922252098c389294e5ac45b3411188a65c8a076c6e7001a03b408881311872310461f8c33144629f453d8a831bb226b448b87bd17121eec5f282890df61bf48a78c0717ee178490a8b6d0d06012495587431a925e9439d42898e9a00346208bd12b4e2c2456188f918424e246a490c92f4a2fdc5dd83df1d662e8c7cd83c12832418c1a583491616029c0a281ef21fa4132098c11101da3e54373800d0f721f4461b8bcd17c2288c1c18a7d1b0e04c437d914f180647945f94131801a23e463693891cf22fca088cc4d01db03b4373800d0222310c61f8bd32b360e0c53e8d8705121bec60491e502610a261c18c231cf204c65fc812d912a1f4431b912717cd044607687930dce0034088812d02622b0c5848bf718723104ad38bd1177654e419a8a7d14f62a0c3a689151bb226b448b828911f21c7437d86fd0e02301c2f585e1242a0b7414a836d01f603f419a88391cca43f42238771121224144bf896b04820a5e18c81710fc504c608887d30fa204c437d86fd0e021e4c37382972a7229f418e8d871bb22f145e1807f13022ddc5e091e5048e01241ba8d5318a50c76541891714f626b453e8d87122a1d343ba879308820e0c44a9479070218f49a98b7d17b22ebc1238049066a4014824831d172d0e061c18a83122e29ec4d68a7d122a1d343ba879319322eb45bd8bd7048e0cd4802804920922e5418ec227074a09f214bc00d17f62b2c5889161187a2f545df939118164d7c1c18335112a476c16e8a570ee21dbc647836b06da090407d8e608263003408887750f261b9c47c97a518a604c4a9c8a7d1b0e427c44a413198a63acc5fd916117aa30945df8ba71cf2296452b8a63132e26b4647891702610a565e8837528320dfc4d78ba285130cd45e8800d2b4e1dd486497a507be2e8c1e091ad28320d244bc927683fb2f1431e8bc2826341241b5412d81da0444373800d077a352447c87470e7e1d0c39c86fb0dfa1c04144812d15862c245a48bf718723104ad38bd1180e17ac5d18e951072178416e9419065a29f453d8a83131e399487e874d122a3edc48b8771057640a46d691f901f6242447f8903131631d449290d7100e15143f5412d8dce314c3e987d1025a04c453e959a8263314c0968d87112a51e448a81fd23ca2f145be8bd902622e5a0fecbc3172a2dec5eb8131888201246d6853f01de433c09b8c910d4504b6373800d272244f46058b8d17d2225452b8de30c4a43ec2798956822300349c486c711f21cfc9b5937909ce4e340a98ff081db4ed407686e7001a044437d86fd0e0207f42d68a0f026204b20fecc2b185e30a45e58bf118023a540f5c38303cb29f46c391e482631f145fb8c391882301c2f5876310063a5441c85e1048e29f453d89c51bb23edc19692150fd22e8c5b68283074a012459d92a482231b9c0068111025a30ac394978518362f2c5f88a7d07060a52096c7c517ee30e46208bbb0ec6111c2f0888f180d04a60e28dc71cb1044600688f90f261b9c6e6811111760f7c2098129054230e2094c129185630bc60d8bf1294e44cc74a412995f61f143b18ac316122fdc6208bd117464e8c74a832d14fa29ec5418cbb243e1d3487e891703ee0b8490841118d2a32b4945918281db03b49da800d26f2044439f88f882231b1c54540ed81da4ed435e81112dde3b1445d861d23d64c7c33c8cdd1b39044638086fd0d7a00349b5873f219e4e3454892c90b5a135c270931f10be22f416682d707aa561ca4e40eda76a003447c81e50b59003644281110dfe03b40f58297025a) (ReplayFast.packedGroup 6 0x14140098321165d18ce02483ab020204ec06980e10b7e041c92786330d4301a434ac22306462cba319c4d50a7518162c886de8b7f0eac06e825183b61d42091cd2917da047413385fc823b17845fe4107843210749d741018202048c1d58049023a022c08281d52aba4ac40838019168d041e09183ab023a07543a880dd017a4ac408281010092557404592ab036206dc05a810705ee14ec111835509e612f403485d90b12162ca9583d72c6622f47b08c4d110a401ca69971f1c1a18e42f089512a0654d208ec03b0202048c1d5804901c2034c06e811d04a202d4083853b0a0e0432128c0190432554c6f88011021a142c5a14107816a135490e806906460942080c123075601242de81011b42143408380d3111e0432080c3ab00924e040918101036e075404187510a12037429e853b0b0e4874b8d80688b7b091c6f945358a1a174c29c4491a8fe138c62f4123824600ea133cd79182d094676f8125811a0224190827f00fa126a083c3ab00921d4429e853b03b6161c90e937700d100ee02483ab020e09fc37f83ab06b20124083827f09221d443388683026a4ac42498fa506420d6c10c840707be51c46fc930111161a540928da10202181401d41258a1a174c38587af0a7220d442a85bd098239549d49007274235e43e7410787560d6c10c8359080e51c46fc93010092099c0838f510ea21a0c39c888b048e1eb49c286a10d1a119c47984a2820f0eac1ac9301092a3e946268049075651c41ad821903c207541ac8495024a04ec338841b24d237e49808fa50832101c05083df1116091c3d487ad0d2a018465385350ba64ff42df85390dce1c4c260810727523bf4225974a824b01240928251048e1eb403085d30a790946128808d1cba18cc28d801702191ce67a88c4c8dff0eac1ac930109263e9462646a18756012401d976f1fa6124413f4695910e0eac98094148d1b04040ea8fd28c0b14249c24583872a0ccc95e454f815205d464b454589ca2b9a241c4830a1f19ec893448b81c60ea433f9309027d120e443958088c723ac45c88b70daa11ba22ec7b918810fa61ac929f01c60b5c03443d1910e4f021e7c7a118310e060848bb0863b0fdc2208e25057e47f453a4295871a11044878289922a0afa098c1891ab504b69d082a1052a03b4bb186c70d3e1a6c096831d0f8a31342d6888f02624ecc74a8a7d1b0e0a2214ac00d27f504b600688f90b5a1b1c00686752bde240463785812ac605f4045808d263e0f3c6d140ed8dce00340768107025a30e46208c3f10723a545288a7d184223f414a8bf70702311c328864d0e1a1c245b68be50bd6223c61987690f7a2e24190845c87032fdc0068c410dce30e474a8a7d1bb229441f483d1001a31043738c391d2a2a0477a8a7f1e3629f447e89150e9a2944610883916922c245618469065a0e0461987690f7a5d5c5c4870d0e1217ac16e832108ba2db41bd8ca501ea3a741ef82c1038e36fc2318e6d0e55118e6df872b10f61aa464f445d8ce201241d58e5d04fe13cc11987a487d32fdc0068c410dce30e474a8a811dea29446108a7d08d22f943dd87d50b9e39dc6198b890e621ab444783e913ea2e8a1f4cc4118720cb487e8dd9122a2c2456186e70e2e301cadc85e121e2118c90a898f01f607343b88c9287a32e8c20e83d118661ef49788b8887a31b9c006888f0e2e301cadc85e113a648542798b6d0f5e0e847ea955304950e060068c410dce30e474a8a7d065a43f45408ef514f626b46ec89151e9629446108b4916122b0c3ba888f0e2e301cadc85e124ea414c8788463138a5d4435380fb0ee245a45dd95111ab64eda14ac00d18821b9c61c8e9514fa1d3461f8a5108d217b436383d117460cb41f482950cfa2db41bd8380852b18dc0068c410dce30e474a8a811dea29fc78d8a7b1f6e29f448a8c2110722d245618be50f76173c619872b0e6205cc14a887b111e1c5c60386912b72043c231845d039a0c3416f8967194215b43f544638322114c07e871906e616e4230c2330f5d11765f28b090dce00346038691021e239c2ca84f70e3216a42a0805687d31b1c006861d12024de49c693b702fa356a096c10701da1b9c006812d0df60fa45288c4318762fe4604970b1d2a17846918a7d14ae376444a92150fa60df480f43e9a29e0c746e9412d820e1b9c006812d07d2310c61d8c2317f23a543278a7d1b0e411444a43e9825a041c07687d10fa61ee41f4845d083a118c241888f188e1182241d2f11709118620e86e70906225452b8d23191e378ca9c8e9508c1120e20e83750712554c9808b551a0e0d62231c41d1a5a317c7088e05219e355ca62445d88ba311c4478c6d0c9e316a22ec7b90fa61f441f486e708ba30c451c911888bb1b9c2318775111e120c5fa8ba1180a0df419691e514ae348c6478de32a72103422e44839d2a29f45408f4b1bb2361c77a889514960df41c4915922522a5c5cd85e10a8649d407d8361131e43f43b88c9d20a24772231d5a32c6239145f143e9801a30dc5c689f5001a2fa44478c0b17f650945d391e514ae323c6f183e888c32fd4373845d111e5e5c1b288c888bb1b9c006888f0e2e3014adc85e10c4a13cc3d7823320320dac38c84331fa20f5c0ad902287d30cb4006939117f6309461e8b5116222b2c3ba84690dce223c38b913d1816))) (q (q (ReplayFast.packedGroup 6 0xeb41d1919d13b603e444380810f8608e4816926f0a76268c2608d2922a21ec45268c832e1128fe4438ce51fb619dc51f4ce599ca40b4443871d0022004c007803f004e397433d8a3e99cb221c77d4ccf996e4d7a663c0f91c6a150a504c6eb141127fe4ff87a11ed927fe8ce80110026003c44380810f8640b428789fe8d2b11041bb832d0d2932de0068f6c995724544e0847a947f04247b64115947e020408a89eb8f7217aa08aca3f010218dc0088013001e00fc0138da10f621eec3de9709205a27ac29d84e51c0e293408a92790c7e22249a94a3f8022004c0078cab110e28fa655c00f0022004c01f8637111e4d4c01395f30c7a14ec52687c509ca5c2212dc89506ea004c008800f004e01841c389eb04fa496c12d4c99906a1eba64bd07d11e21dcc1d1889e992b19d48ae4c83a29e278a510c063053e4bd2088c821207d02fe9a98a571a4602fc37988c4817f4d4c52b8c8f0222348c510832d14b2324c1be800f0022004c01c801d005e02fc1b7836b01f6114463a88ff0ee2271430f88c4817f4d4c52b8c8f0222348c510832d14b2324c531837d001e00440098039003a00bc641887d0ee2325463a88ff01f65aec4cd843313ca10f40a0892b126a02f405f8a4d24f2231437589e31fb62a4633c8a90992b348c7c14c83992627146418c7508a23ae430f88ce9927179c3b789c49907277c7db89c51cb617a40fa88fe98f74d4c74288351182003c0088013007e01844498c598f5e2242624c0ef0dce1f8a50bc71d18122dbc3228a1690871b3c4214c31870639e25a3cbfb0d56310a5a1c33517792cbe9a2849a9657012c29f4b2791020e541a54b1781c64a0a36fc58d06ba520c30486de957b0cd458b8abd164e18fc5bd90cb17e52c9e5b490cb16a92c5e5be90cb18052af619a8f0f157a432c5b44b0b817a03842fe8bfa960723c49f54aff873e5a3227dd59909f52a7659a800d16a12a2e33b8a90946f2f540068bc694131914504431f87ca0c7a50bca3716dd218e6058bc5142e218a522cbc916ca39c45d94a37946e2f4a51cc8c9183128265048dea946f310c9e68de9141329f448a8dd91fc2243a4d8c7a1181926be5ff85e117dd25e63758da712a334244e94907a27a0034446490587b60f540d9920291b310cc1ea88d091a720d43d448d1a2c256eca6748b595d62ff2446c11d17d9218e5b08bff1d562f122dfc5bf18112186add900482930524a1f485998865e2446247e59e06541c8f947e39bd211044308a7c8e334c7c1eb45b39c162a0c48b8e890b663ed4baf8e0b1506245c53e874d1d6616cc38c93d28f533204a6788c68ec72e6c5e484411b591d0e463873b88822f1a39cd4d700d11c661c690a68e2b19fc581470b8212306237fc8b9116e105450146a18ee2271234ac3f72f911a3682d92af0ba74a2c99a45bf975e4dbc5e244ef8e525e1222fc0a11e41041e0dc812a820338bc504403d80920eac2de81010c6e19f433886830079040629e971d0a124d5a01ec10700920eac2de803b007a040403081d508be0c8c59782d50949117e01d803d00920eac2de810100c2116415481b30376117c11981071f4a10cc3d687a90e161ffc35290071d665054a9c8a7d122a30541b5847f86fa4e7a118cbfb227a17fa091c7c52765040613f827d064608c201ec88b1c5e01241d585bd007a4c3422c8122807b38bc0248499020e0eac2de862309de14e426084e300d200f413f847f0246342c22c826914923f6c9a9935f0d564bdc3758e3c807b0184080803c89df0eac02487ab19d209fc22c83230247041c7d2804909320eac2de803b08ce07540db81bb036604d405e808301a201a411d84e30f1213c48a485910d3a401c0918a5914f654e46208489a84a2252083c049075616f401d8487091209fc59780612e3a06dc22f86870d0619f409a88f3020e08c411d81012ede126628484d90a7108ee0348d5b1f3d041e031822501d613bc3d6853882030eac068868c80770404069803a8203040434a806904760eac0249381020e1a1c2df8c5f0932142492f45bf89c6135492f449984760eac0249381020e1a1c62f925f020e012411d867d0d06317c385910e820304041d580dd03b63f4a1e9c3ab165508ee02483ab020e1a1caae8c4c820f04040248dfb09323974080845500920eac09d80d31bf616fc0708107047612640ea86ff0ba600fc28484bd0d424a24009832109e606fc05e92ab05ee09fcaae85c104460d5403e8b2705fa01a41e9858b0ff631347b08885200e3834b8f94d30bc22c5c31c88b51aca540c5df46a18d36345c95545d38c6a141cae344998476040499f84990b7e0124286853d0ba61a8224cc08d020211540ea83ab00921c547d290e709324f5c76f47159faa313211dc0491ffa08ea389cc110c671ec4607423b820211540ea8049075604ec0698dfb02561bfcb2980490756040422a81d51bf604ac2df823b0c651bfe10c9369002118ce02483ab020204ec070888f2aba2d0a11dc12b0032223c17b93852d7904ce283850502571c540068718820f18cc0808049075604ec06980e10b7e041c927845503aa141400983210a1204ac03e8f3504763132095c10108aa01241d5813b01a603842df8107249e075428280130642142420e812b11da04cc02483ab020204ec06980e10b7e041c927845503aa) (ReplayFast.packedGroup 6 0x2149a58db6829322bc47788e3110e1074042839f111e0d644fa8357199a0b5c10c8ce90d461a7c2c292cd0e2e16d47d780690abe003c0a491ae99d33054446900719d2295c6f187c518022fc490a8b6699d31f145778ce899e31f14674d4651129144e5b88c0b17f60e2407c8008810b0e7c043858f0b0a162c2c8964d010a10741ab905b0432020c88784bf009a144428985bd001e339444395ec99cb23bc0ec8f55093d14c63e28c0e810b021c2c785912c9a317c1cf8085048a0864103882b0fe6221c30585ad04fa14c43d74739910e16b2042c7390107020c0424739910e1ce2667ca7d1bc91ce6043858f18be161488785ac810f0e7c7e7921d0e7102160438085001d331e52c8d4b114a305a65bc58f0c2132660a686a29907223c60542a981120aa463dd32308b212825a9c1e10d061152595c8ef1a66127a542cbb7179a39c45b44a4d987e1f3c6204a3f801a30524ffc2c7064927e600c80670b1e4a124fbc335175d27ae071806893cb19d48b549db979a1f045bb48ab9a46323c589861f1335092e100824a913b038444cc67921351fee98596b08d1723fc8a284a90bfd184e98596ec8bb700cc01a926e8a0b190c39643e98dfe356c36b841711750aae1d1826191e2227a12dc64b1129058640e88b70f12163413040e78f62304205fc8bb0dae405a00ec01d0f2602fc071816100ce43dc2ed80e729ae3da2073c793017e038c0b080670bb62d4a00ec793017e036c073801d27ae1a2a0b0cf8700d222f408ac58f0c15039e87b84d70a0a182c7c380e729ae012c29d40e789ae4a4429d40bfa1ee00fc1ac835d1202183430792911f0e1b6c26b821d003a330c04581612ef901860468464807f22241cb8bfd022a0e5c476803f00c202fc5e3406180c2045420980db1daa0d64114889d1f0e183205fc0bf022a23ac46f8397055500fe08a88eb11be0e5c03088ed017e104c01f825b0866039c60c439780c2005c00a811511be23b43d085eb19824b24b2688ab219d096e0308015082635c405b95a924a5039e073825b1819039e00b801501b63b541ac9253074e019c16b82c919aa24140aa8465011a15843fd89f918263ac4541891716fe1f241cb8b6680c3045446f88eb017e0184073803f0f4222245fe82ab981a306412dcbed198e2d8a073c25b01ce36ec414881d0826018408a80bf199a579444c8f7a84b7104c843811480c3039c6dd8115082601846ad882701c60fa490b889d0f0e184a030c25b01ce36ec20989db055627940308069105e038c153925280c302fc2c7858b0c3a018459549e59b762794417858f0c3a018470749e5990e278e071860c85fb038c64342ab822a23b404780bf0826227433d835707d2013410192dd10460aac17e827e93b704540738dbb08264a941ed81b311320d641f4927b0b1e26c644b861c8d0b182c306858f10bd096e0738dbb022a104c033889907d1039e08a80bf082622bc2f5925701ce3e1c16489f681cf2a1410182c901ce062c84340e781ce01a48bd9252822b104c45d825b022a17ae36387a084b7104c45c88bb0b22009c00a825b202e01a484b80b72609096e031818b24a5045620988b9117616440139257059a3e1c0348a850316080c92940bf88260ea482d835706b21e8406e80d300fe0b2403480bf1172164445d40bf88260ea41ac80d306ae416c3d080dd00fe080c00e82c900d223ac47688df022a2224803825b01120aac64385550fee20d405f873b119902fe20983a920b623ac4d88a7d1e96104c1d4835901ba416c3d080d300fe0d5c10182c911da237c12d80890556321c6dd86a7111202f405f425b82be3ab423283d6803b021c0428083003901fe209807e822b237c1d4841320b60f3a05fcbed1d062ff2040cef3180500fe476803f178d01fe99292a480c3104c1d393d729ae0d641f480db01c6208c84b815f011206cc15592a4807f104c476803f0d8e36ec03083a707d2163c443860b0cf650d2030c8ed1ff100fe3d08bc6804f104c45c88bb1a16356c414818129060884af24013986e0034608400f999e00742f5811504b6295c691800f00c2004400980270102293400e85eb022a096c01f807f13d6009c040801d0bd6223c05f42958d66203445241d39666328203fc01d0bd6045412d8a571a4627ac46286e713fe10cc14a807f004e02040098011001e223c9a98e851fb6074c4f1403f803a17ac08a825b14ae348c01380810022004c007803f00c228fc03f829513b6101c009801d0bd6045412d8a571a46230401380810022003c2198685106a2314373888f18f60f547ed89e310ca0a7cb3e42958026004400789e508960a52526c03f19323582193c2d3064d0a560088013001e00fc03089ff106a0a52524c38f057d28fe79187ae943b3b3c53e49ff803a17ac08a8d2704b50a5641f829493d720d4342c01d0bd64c3488242958f5e020202fc05f2d9100e6262802f91ce1cb2013c9eb003b27fc00e89db147e004c008800f004e0e9c6f3401d91124d4c65b935f147e01fc6728fdb002600440078039004e00740178da1143a23ac52489ff065a1a5414a80bd24f20ec4342813a943b27fc65b935f19ca3f6c4438081107e28748959278943b32dc9af8a3f00fe11044448a1d26a528fe51f8ce51fb623c444493530022003c009803f004e41f444f927906ea)) (q (ReplayFast.packedGroup 6 0x285e45d86db202d283633f811f0d8e240406f96c8805f1bac4f68d291e96348c6bb8a131f263e4495d802e936336cc1a4482d857e0fdc4cc4747a616182c306938d09c2217a2b7c0e1234d0d561d3867f01c24abca0e95e906b508be3d0822f07620e9c1aa8a8b2f021af4b724355823e221c006822f074e37141d8975f075a4ff444483971c1a03e41aa9058845f1e84443856f023e08bc264800d11123834b8f93fd06d219ec44f88f70e8e1a9c4528a691a4634ac9e444c9823e13223a3c60b0c1a13849c684d710be02dc3b98083064601242ddc21705010d564a18a0c845f047c44387a10ade0d549eb85bb113e19fc33d822e8b770d54006811f0f4215bc2dd88f6845f013441582f704464c2c3a3964d0c22580c04180690aa608bc7d685dd2bfe558434e47478c0e0d622ddd3d7112e0d6404380db0d8a3574041456f86aa1e8433b8a8b2f021af444f9563271a02dc2dd94d727ae15bc26d80828b771e8444497810d7a4e349c9811f110e00344788a8b0cee4ff46e287732fb210c434d86e70e8e3d24a0682118b76084477e4431a1d231bc2d580492f4d0d5608f88872fb21e84416978115161af4ab1938d02b202dc218962d074e0d54b46929d2b1a138426d86fd009a020c6f8800e88631e844168677023e5e0454586bd110e4ff41ef80bd271a325c0c48dc50ee65784218832d07620b448f9828106ee0124a1a482d87be0034443811f27fa5c7c41688a714d2348c44489b0941b00349e449b1a7fa38344d88d2b185d26c64538a691a4634ac87c482d823e221c264cc2d023e5f5a1cbca171845079e5c88441174d06b6252849d035a496208fc11f0f4104860c482d506aa109a08fc11f1eb20484ab188971201048608f89b11eb1047e4168897105a23ac36384c9072e182c480938d02a605643b981e7141a221c08f89f31e920da208fc901072e1b1c305938d0ee6047c090882d11d60564264815303ce222495a4a0d89ce356c990482d8bd61e8401588bb0cfe4c7c4168a0c9dbf4c747c38829250d0c0e3de8b7e849f0c0c127431d87160c7276ac32d0882366a769d54f18693b3ea898b689d8b3c04bee8b909d7b00145ba4eab8daa34ca3e1cbdb16fe1f0c6084ea1aed62fea743cbc708762ec270bcb9b171e385c5c84e838176020a2bfc57f17593a065be8c010f6e300a737c4f308c139b65df832f174d01fe209921707b602dc0be807e9cc337944478b7c9cbb00345bf4dc78b224a2c6e34e5985ea0f5272ac7b9170939160f086830ebd38f65f1954123e938d61d29634934f00344d341c38e5a070c39546059176181445c44639c6a30ba05fd191017e4a2c2314e35801a303a707cb9717321bac0068ba69c1703e41c28f0d1d3d21264248eb089a7037426944718e0a08ec21284709c13089c6b58d5b116258d2703c1bb02552af657b8abc9c0b23ac2318c71084a356a6f9c8b7211a22e26f3cde7084610946ad8dda9bcf23846384ddb9406492236fc6df117931c645c88bb1052280a520c0d701051c1641497a889071c14241470794823a52238c3a908e11a1e24f84a505f20c92241c707001d0c5e2418bbf0bda0c5c3c4878b09ce137c1048225043601a404180d90c1a1a9c36d8c4318e21a1c6ed4317977e0cbc3ba87db10020c5c8a48c4307da4b54537874d18321b2430680bd01be0d2c6edc37b16e1313e870805695cf1d843b3824083a727045378f5d1dba074a030c08b00c1293e69d8a6894531fe42db87fc91bf1fe43ff85850ac11c861fb8ebc827719fc1d480e102751a1e5fd867f15ce13941e8451b8bda0f3a0f4c68700924f8c7a4801703d2022c28d8e5c8dbb22243d086dd007e1c845cc446587b60f540d9846490f321e495547218f422fb43d086a71bce1c8436e88df111a3034803832d155e2cd45e38bfd18320ddc51486390882313c69489971efa293c53e8a81150624546ec8ef5122e18941318cd924ea1cac15d85991cbe4d8c2814a4f8882293a627ca7b149f313c83b47218f4230346f987211112293c3d08bfd0f421b7401f8b990f421a9c6ed4a4f9be61e8435386dd007e1c84444888d1f4a221c4428c1917322f6c5fe8c11065a293c83a8c0f02c2304a6fdcbdb0f7630426f9c7a117d91c8644287a10e41379e3d086dd007e1a9c134840d1e5623b42c88ed3110e116c6088b99181a1c843dd8bdb11123e945fe8ddb99722d8a6e6c6c90211371e1eb9623030201a26d5c6771aa618348b28da381b2020a6d0c1091821367620683d49af30cb47844d6f8de2419a660cc451982020a108c3f70421216642c8c349acb0a9c1ed4b05a69202245824d6389ca4cc2381d5d5187d0bb638182ec9ac352ec6038b6d0c922f926a6cd4d16da18dc68b912717ca223c5584d55a2921e2a6a9d2ef268d353668b8637224e223ca5d4d378f161e241148d3189ce01a2693c0e30da6183268bc88f2a1d214e42994b88cab4d945b68bf70caa2f92674c8a5188519363268bf72b46515caa38bea8c9b1934ad194570ca6551c5ec464d97ca18ec3269643180d1ce601d814919d2452439c4d0b83724ad2684c45907a9341e42a8857001d33ce22c800e99d30194031841b01ba38144194149873e10741ac81490076221c06e8d5b0b59052620e839f029233a46fc835701ae089c643933299d310741cf83590292) (q (ReplayFast.packedGroup 6 0x20840949149103e02ec25c815d0aba1fd43f882a3111e00441248019002a0034a458801040e0434110821b28a251ec3d79449201e178431e84f30a2a1a0475286e70d3e217c0bd80f90a261a0c3ab852f026d144ea408b5702262dc2151c15d104243820aec0bb1042522c09482a30a2616fc37e815c8b7f015c008451381762154b7d801085470a8c48944b981762084a4591492a3212e464c818d831a004225cc821291654648a496cb229e02ec00c90e10fea1fc400882490972182cb0190790c5e1eba25cc787040d02ee410948b0252452405d96cb08be020c0a880d91a7e464c58d445f8abe137c30940bb81d22084a458129229202ec0418c450abe56dc18486e70df61a8c22f88570c9a05040bf817b0f5e04a4410855f1226465c006881d103e13cc25c851318822eec5fb8c0712a22c4a289c2f51002315444a8a571bc6144cafa85bf062e3d6c5fc45138a264194a1b44b9897204a4410855f1226465c006881d100212d475982f50506427462a889514b2295c4d68d231bc653348328e151e62268225ac4b5187d02ee410948b2a3245240a880e90d461fc440e8129103e200405d43419d762f4205dc15129161a7c380800f001a1bec37387e501ae02ec08581dd2bea3f540c788d107be1fccacf83408fe730fc77e8c4086831c0437d86e7001a0d0477e939112411f9600b86810f5e091c84e945128f6512480784c10bc218f48f2800914b203bc694918501751a0627985150d022e9461f8c0917f20df418b46818d0211d425a863d062e274c1ba942518a6403c6ec85bd14fa012458996da896b2e8c62084b5177511d65d68b9517f63a8423a4681972e302c5d784b5889611d61f68efc862f178431e8da923c903a6410948b01d200546d587a081d3452418b80e9110e04240718a8a862f208440f885f15161e820c6d32b122503a6410948b22921a7c37386fb110e0424b658a8b2292060c05e882129165464094800d103e207440080e9050a19dc072875f110e23c40c6824b174a3b045c8424baa520cb44688ec514fa1f9448a949a831b0c5c5d34129904245240a9824b02521e8498584752d962a2c6d580d924e23592094c18d0dce092c8a48153001a208409486fb29161c0437e800f054a1a8c2af87f11f3a4e7403e84b51882302ca128681010602ec077810b00122a445fd4681a802086c83f44b5831a04a438086fd2292054c410948b001e1a8c2af82a50fe23e7403e881f1d5a4c8c1ef939d0df6092c40e86e70d022e9461f8bd328320d0405d80832802082410d84b51da90d0660480ef021600245488bf882530634373881f100204a423a834118422fdc89a8a691a46003462088c908665a4cad3434188ea04a4006881d11e6092c0c686e71042452440f88010fe626ec1a08efd114e4e445378d8709110d0600686e710020d04a1288c914f6352c89a96868683054c1ef88011b2206ec54683411d5a003a546c1bb07be1a9c756800f1abe2a324ddd14902a610cc6c889ba951b311c78349bb903e4524410824b031a1b9c40e800d11e604a423a87f31002229c5378a6914e6361c6918ef513762e9c5cd86ab0c9e2a3446249bb903e4524410824b031a1b9c40e800d11e604a423a87f3100226ec1be8f1d18d926ee3738b5f114e29a45398d231dea26ea5afc00d272212224ddc8c513761aac3278a8d90da1caa4ddc88f06fa319a3f9c153001a20045ca8bfb0d021fcc21989bb114e29bc5348d871a46231441a87ff054a2fbc219800d17f646345af8a8d08822f0a546d32304d2076c19284a09377054c6c847f3801a2fec5ca8efd07ee3d3c5e1468190021fd41ee83db08663eca23ac18d2292054c41084748253092c40e818d2292054c4108c23187e04a45fc8475a6161a8c8cf87f507ba0f6c9ce81bb1ad218c40954129969a2c340068c43174a2b1c37381650c9e11d41be889514b2295c5308a63132e348c6478ef5122e4aec34086a70d521fcc22083f31ec636c485d812918e91fce5a68ac7077a05945e987f3058247a23f9cba506fa0cb450f834d017a2a32340c32d0e5a1cac0cb85c71b7e0fcc1608d7911cd11d6373864f169a2c340068c43158e0594196837d08ea474c44a8bd316de296452b8a61132e348c6478ef506964aec05e8a8d0d4e1cb439581970b8e239a23ac38f1cf2298c48b8a57191e348c52c899708820cb476b92bb24ee36c423c82bb03da071473a418da292054c23a8d65031a1a7a23ad14902a63504410881d198226ec041928b03161a02125d14902a6208423a87f50d4a208423a87f32292054c40f929d1d5a003480c800f1abe3c3c1a085b91c224944a41824b0746316223ac4752cf13c3e0069227103e0184b3449bb99821574352818102b601a44dd80829e1b178431e8d769e1300347568d6528d93c0631e85e11e2e4792682c4d91a093bee0f086830ead3b9e440864f0bf939a62c8849f093a061c1698068919b10740a488b88b33114417888cc8a0b190c4e98f7d0a0a1cac13181cd0b3225944e8850285f30be49a24df18c86295c7348d23257536ce0a48d6a951b076c9474715810a35aa245c0df0d92183209dc0e10752013c245813b11122a34273905b2f7e0d6a09dc13b075219fc77381ab0e2a482c0864d2ba1d22b5c93687f685130a2493b4ca9942e10546548f87116d) (ReplayFast.packedGroup 6 0x1c864748e448d0308a427195f48ca3426c36880df22ca356c6a9909901a915c633c860d22ca0352180c37f06010a261bb82888a9f1e7418b42a391420a8a297c63912f11486010854e89f7003427d44fd801a5bca23ac00d2c1110a60068eea86070e3439042138cb2370a0e3c64512a5056e32881c68083003402040dba30e047a041c0db0105053e0a7808282ab055404140d181a2020a06ac0d50105034e069808281d7056c04140b7816e020a051c0a30105005e00b80ea82bf005c0af4015802a057a0cacb850fae2f8206cc7b926a102063dc8b68803700448a48165103a200406c801b0b7e22240408885182e37ec5818b991832304441f8bc7042631f2040c081110a099c3ba900711ee1a0421488a514de29a45398dd91a463bd41818c0d2c4e39dc799408184ce1dd42348885200e1a044528a691a4602040ca826908e902060408c0a832b401c6068a731dea29bc6ec8f4b04ce223431c8e990c4a189c27e852f04c615c4290819509a207344b789ce8d03401c1338ac7161a2e945fc8c23181233bc42c44fda00e099c446810f0d0222945348d23181a13f45fd8ef317e51a06b8b8caf10b113f68038a6f0a5e3d2c4f884fc8b87287c5fc45bf8a1e00446fd459f910a3062297ca731dea1cb460644b58da636aa1a0caf716b60e145bb43098442081a181c267111a401c9d5962721f6218a17cc4a505f2127a06cce470037004400d40d7986a3b2c4f78ed280370c0c6084011a292004406c80d70612006c6e6960301c61e1c90d860c8613221c06b42a3aa6a393c2e18bc281af0364006881d002204a44109149103e200415180d706120d0431b84b5114a29bc53489151a4614bc4298fd52bea55a427f87a90c9e3f1a297d30b13c512d631b86a713c612d21a0c801229204a4008881d01b20a8c06b83090682167c52c8d4b0a5e1394b01459f912a0dd43e993011ca914be45284b58f7255621a0c0d9001a2074008812910424524400834114b2352c45388a507be1a9c58b9039096a1b9cb1c817b0d3d0c260068c3318822eec610883f190229ec6a5913506122fda25aca5914ae352c69188a52a52117e5a38c24868322541ba87b920062a3a184d60309ca5aa206bc2a3001a036400881292292207c400888f0612035c6208bbb18424eec5898a7b1a9644d45fb960301c61e1ca2783408613311c9f484e52c6d035e06c800d0252200406b8bbf153a2b2c97c8bd502a222945378d87112a1f4c1ba930117190546008800d184a03648a4881d0d4e2d1cb0180e30f0e33dc30640d781b2004409488212292200406b8bb302a2248478e83df175a4c2c58b4151ac560e241c18b590e722ea206bc4b506ea0e241c3838301b200443e8955301ae29a469193011cc22e0206bc0d9002204a441091491002229c45283df0d4e14bc89a80d701060c2422f8bd681af054406b96b7031d14be5e48b650e722e0225ac8010022225452c8d4b114a1a9c52b8c8f1a4624841ef80d922920cd42259065190247c44cd8d7f05e200cc58b84b515662ce45f784b99eae1c4225acf1d154e2cb46b742a3801a036440e80110252310c6118c3f177a0a8c5fc864f0f7230d42978389070e0e0c5b78b8b0e722f4a151c81d187e03648a4960309ca374a06cc00d103a00440949149054612e42df84b5187e512c5d2859f0d02036225ac4b9025200340089149100212d45d98b9b184200141be80d9237e1a0631b848a896b207425c882102524c2c00680112292200434080df09164b6c31b86670fca12d43f989138fa258c225acc41277612d23f9c895237e295c5d394df172d1f9617f8bba8d030034094801101b25144326c0052171036641084b926160a8c008812901b2086c122888f0f1a081c27287f50d222b4a06cc821025212e422f930b054600448a4808301b2184430684e5111e1a42317c6ab1c7516fe44382a2897312e4151881d0b7e18bc4438c3e8c5f003431787a1188118be400881d02520044b458a691a46221c5dd8b13001a223ca9845bf910e2e8a25cc00d103a0044094914902ca200425c8ba7174a2e6c5c78add172a2a5c58e91350d56193c78e8a6914e6348c77a918123aa47241c492f91902239c50c44b9801a004440e82a3025212e46118bf90c9e167e5de8c4306fa14be832888f279912e60088129100212e45d68bb306fa3c7225cc2a31126004484f880106fa46fa151c81d002204a4410914910020a8c25c87b9176e2fcc61a8c1d23be2e7a25cd30b1f2a3f9462e92d514de361c25c85158f72144e60e918d16d112e606f92db1ea50a8e151800d103a0044094810917ee30fc6208bbb186630845d1883f0d5658a2151c00d103a0044094882110024c2c1518c3f18822eec6198ba3107e387496a42a3911200341518bb7186a30dc7c093cb08963bf2151c285001a5dec1428acf0546167a1dac44b26e10a8e41f8285190229ec6a592d51bbd02eea458c4e802302ec410948b2292551c37d80110d3e157c0bdc151010502ee074800d01762242008c0e901762084a458129001a452440f881d2a8e1beca8c90e10fea1a7c008885f02fe05ec85988f50972144c1da822105450ed6103944f049e4ce41da45138436539225cd0b311ea57d4336875701ca0a8c1d58750854751440aec449021b42e4089804380862dca05dc81d01d2))))) (q (q (q (ReplayFast.packedGroup 6 0xb840a884b117f6310c6208c731cf21f4c5c68c5f284912c660c8c2f02a20b846218c41184a31a430994a30d8a229430590bd14de19f46058d8716e212c48c6933c98d336bca51461385c200446344151985e0b840e38c1908be52845f48daf02a233a4033845f185e0b843538c190c1652845f4867d217a18440e385850b164b1c309869b00ae1dcc2dc8e112215015e02b812b0d3533a63c48c699f7e20c2170cc4105c231a422f42e19886310479784c105c231a627289a78fa22fa2170cf4b277a1ee489841c798822f5417094a117d2269c6b69417185e071c272845f220633a20e3cc43188230946b78a5914c2352c6c98c7d174e2294353845f217a18446348c0b017a071c5b84d6f912a0e3c1cc933c9adb310461286370c9e2fec89393fa934f52845f482e1188631046128801102230bc4d3864f1b5e2fea4d3cc43102230bc4008be91882269c22f8bd50fa62e346b58e43174d269e62188111bde30ba49ccb1f25a521860718d5a85c30b8460c433b8ece0cec4c642e185c231044d393fa85c335b461288f9174e50ac620951f1cda0b845fd93fb2712306221bc97704290b865df8bd5188239e452c89971c9a505c6178449177e2f541f08a59132e0d2c0618a57191e058461e82e1086e07b44304437991e2b2c5888d751add0b8653189171b0e0c4c1708437107a0a2c49c4d7591fe451487a4d6f8f26094c4bd824110c135b647c8c410f8a30bc6a48c189ad35ba445b4d5f8aae208c36595949aab1af47d14d4180322a4267bc2d5031201a2677c21b044a01a40bd961c8e27221c3894cd181f2212239bc7a116fe1ef439b435386a629046aa4cc58bb2138c29f44b795023bd453e8dd91e963df431c8d6d24ea098c88884b720a502762fa881d2c661e2493384e309b2023404e8a90995f0ea408487fb01c2375482d4c9981aa1832548c7f90ffa16dc2b048d99f72219a015c02b0211035e400882b1066383403182d7059a0b641ae88d901ae0f54482846507b6500c5328089016e3b440af40d781e655a406b90591522393a62cc0f3022644ba38dc08d01121c6a62acc370982223c9de4a4f8882293cabd43d187a2146e5c691010a362fec2878c4f910e4f221e8c51b17f60f442878c4e98a706fc3af4c4f845e30625b9ce5d17192b264438c4f16e600346088c4f16e600345644c4f910e52ba622c83918252dceaec8c36959320dc6094ac187da329251bcc2506ce3202461ca411d051ed63378ead0d3e1a8c2da800e8cdf05646624649907219ba322c3fd224642021aac41d05f20d5a1a0d01307b10b463758a36850b033c003942e82770a1453e813b22110a160068c44827700345ea8109179a24546ec82852f022f24375813b189e31a49858b5b01f219147e68e9f06820e9c1118ac106ae2ea41688fcb1e750d065bb834104722b22142cdd9001a2f5408482850d7a2f24375813b09ca416209dc109179a2f0462a8b5b06aa04ea142c8fd1bb224545e6800d17aa042454f8b252b7a2d6c3da80f90de61bd41428bc109f2192427a8f8d10fa22042f48cd106e6230c3d24285850a41623dacdd918a624540068bd516b603e462a8bc109c219ec26b80690c1a020c3da821d17522dccaa18f3b06ae0d0411982d104f1315627c86491f99314e0068bd501c61b243068a8b0c6e19fc33d8bc916b64bac5e047b5801a1ed494e8c5302a63c241eb4c53a53a01a487b93d705362d6c5bb834111b203e4b0d47b589c2139c3da4c4f8c22182c07086370cf62d6c7e684f917813116b138bd496e70dd41d4954316b52d7e5af8b1f9f0e108c58f4b5f96be356c071842525052d7e3c484e72cc92c7e7c3822906ba3e1c11486db1ab618243c746df9dbe2a647c386c7115e08a436f878e953336ec58b8d5a83cf2a645d18b57172237045b98b99001a2e9c58f8a091736079c4d48a630f9a1cd43eb8b9d172a453c5c941e796ae03e45d1864b001a2e9c62288351722079c4878371110208cc5af8a571bc63f5c3144c459182079c4638a7d1b0e2d7e5ab8b910e6a2e543e68b9d1d521f5cb6e937f17252c7e4478b969637089413d4b0d8f622c7a57bc3df07da0f540794acf9022393a548c3e714de29d448a891708ee0c6473f8b54951b2d8c0648bec924729bc53e900d1245270e3b9860e8adf0e942b74445888a402a4b6d2ef12d905ce1fd88c7236a2a0c0b989c294d711640ac83d68e1b190c53547098e1a1c240074a4993de379250fc00501e51a8619b86a094331bd488a40b994de361c44a8c14802b02e40d88014817302e40d8815e8e6f221c6d0452b8e6e182c2959420942f48940e84a0d86fa0cb48f849f1888229222fcc77f0bf10e063c58d370452088425a4201840208aa079c8870701030607980c112b317fc4ac811693c71bcc6ba438187023a24287942c8ba7285c2e991908c3b19fc24583b1023e2834363861d12022b4c090842705a217d4140804921d10d561aa81089393272487849bb8c7a2eba4bcc6c727ba5b824b7cd231f21254e2d382e51ead25461128a0290c721ec3e885d090b3479452c8d4b0d663c042bc88a4852b3b7414a8e49245e212c463483b888a3e3a221c8470886231a3f9c6f1244a1cb2199c33301860d323f6c97f04811f968a48d36861f4b54187962e8f3b198c89347398fd61fb441e883b21b9) (ReplayFast.packedGroup 6 0x117460c42658762122c02480d50b7601a20b6c8870e1619ec9e040c79882302c3238a59067a1222058c6790cda56c2027c13502721a0c0274031816217b46a583ed11e222a496a857b23de26244cb833d00620f1c01180c704a60e4c00282650995031e01883c71a964b5440883ed115247bc7fd89ad02d900c61de833d1142352c03988f125aa200440883ed11521a9c05885ed0af647bc7fd8989135a265c1978ac3182a501461594512b3236bc3c58789006208242739171069e0b840bb890b12521adc4a3898b0e3a0a1408786310d2102c66a5898900e6113456188f117ee1c444c1895b1d5e31041f688a925aa26b44cb832f000602c41a785f3018610dc4e280c7078511366a588f125aa20448f783ed1ff622a44d683c713fa2fec001816d816205b4a65896303de48244c340b18046352c96a881107da22a42bd91ef1ff626244d6832f121624a403b896112ee262c4e2821512c602c422649fd878e008c6a592d510220fb4454857b23de3fec4c489ad132e0cbc75787111252256c4c1897712c610dc1a58393042a001c226c1ef2a2d10de6a58eaf07da22a496a89ad065e17cc06189c5028a067421b43c79a960fb447888a925aa15ec8f78ffb131226b44cb832f067a38841a78395004205dc485892912c2251c4c582850be6030c4e28437284a031e226844f018e0f1a21bd62f27ce10dc063496387da0cbc1e194cb05d2282a478c00d00e6235e60a800d111648ca39ec761180114ae39e852a8b3f2c245618c7688bf1f445ed42c38412235c607407785864d6c03b407388be0e2c039800d185e352ca6c438b80e6265c1c5845f001a221c1e8800d021219fc5b883ed00361e2c104837b1c41117e039859e871701cc4cb8d4b07da228419788851c7e4b5445488010d4e1e2c104834f25d202f45ea860d11e2117a039c9971a960fb41978ac100e619dc4b18073071623c4560867706ea227a1c5cac100e619dc1c589971a960fb419e92d51152204440086a7179645944fe81130f163b1410d8c98956b0decb978b1280e7352ca6c8d4b07da22a496a857b10022b042f68989132e0cbc55a8ab3183647bc0394ab5910e352c1f688c111521a9c96a88011582265c19783bd189e143c00088891bf600c430884e709be31cc170878b160e1c5c55a4c739582352c1f688a90d4e143c6fd832f132e4b5440080310c2226b47cd81412719313e6a583ed118222a43588989135a309c55b82991ff647bc89d895b13060fb41de94eb1f36112c53e819b2c5e245479d823d047e0a42560c7a10716265c6a58bed178e313c83e8ac116c5313e45082671e090e2e6a58e25135a10ec9f3816d18fa15ecb17832f20de26244cb83ed071600840538929124a39244c5894512b6313c710838d019e17cc0a28075018e2712627ce2502da55ec505843780ea05121c5c34b069e0e2c01181ef125231fc21b498998e602f44c48b2d189e2d244cb8d4b07da4b54454880110221a9c59e89fd06f62c5433f860c98e7313c5a4806f00da01ac02a805100a6265c6a583ed065e0d3c10488870fc21ec459e88d725a9313e02a805100da01bc029806b189e328c4cb8d4b25aa0df43c18cfc989f265c6a592d510020df44fe4031817a00c24fed0a119f926266a58f050bda2cd44c487a1169126264cb83ed065e26242f994e29313262419783ed132e1df406194e28efb0cbc4e28d4b25aa01b40358051135a1df44af8987028a031ca65477d865e2714029899707da25d403b837d1c4101de3be80769313352c54e92d500da01ac02889ad132e0fb4197839308960d2cb1793e7018617cc0a289c512c226240634879801a2bd2256c4ad22591b8e47790568b23019c03186e28afb1174617857d282d0f4e02483d3011a21e22bec00d189e1176006857d186e164422e810907a24c2c008901a88bb003422e4591801a355a2bec00d0afa221c0e3800d0d7a2fec4438c4129161644353800d1f7e13047808c828afb00344fe857d1ade31ca2bec57d2dcd31ce00686130b221a9c006948b0d821af41148c4317f61e2c400801107a231044528a6f1b0e479464149fd801a31cc5b88ba71aea3644363930b0c26143c28d83ad009a27f26c8c00d174e31cc5b88d751b2232b42be8fbe9b2300343d086129aeb1644353800d0d7a35d44438c409aeb00345fd80c90cae38b444789069adb46ec0074c73801a31cc6abc51b210933be07583da98e7003463986c70d7a221c3094c73801a1e846208bfb0b22355c6218c731c5e522c6128e7914b2223c54d8c0a98e71e840068be9001a52822c8c00d18e600442c883d1188116460068591284931ce0068591174e33bc3c5822526161e846398c4099df146c5c68393188116461ba85911aea08a46568cef1ada4a2c8bd4d75a09e0d7a6b7ce470a3516460c58d6f045201a42c8917a9adf0dd482783569adb33bc94e928b243a4bf43c54cef86ea0d62639c00d067a50922beccad001a1b046ab87050a36355ca158cad082a20a43c582c907b600346208d57171a32b4414909901d613642be4c69a852433c35144758abe443c23a4c55846a0dba309cc410f8a05466178151294637bc6178c4302a220046208c2517f6184c52c8d290f7231543c446139cf21f4c1ba8b8d26025092258c45729da155cb4942e199de1e2a0a8cc2f184a)) (q (ReplayFast.packedGroup 6 0x1bc036806b00aa01440298a2b11e212d458c80971ad62c744c38093012a36bc5968071162a195c71c80c91b2d01c625a8b19012e35ac58e832d013208cc4c3888f166201c437f8b3914ae298c647891706de03bc5a98b250af63dcc12e8b51164219bc5a64097813208cc4c384b51632025c58e832d0f722d043e88b290636225452b8a61191e364c1b780ef111e2cc403885bb16722c545a98b250af6222c5a8431b8fa22ca43dc8b410c6e223c598863d09d1025e44984b5163201bc036806b00aa01440298097164a0e7c248831b165200ec6a68a2a863712d458c822706360d6a248c4b51632251c4c384b51632024c04a889514c21f446c98b29023602f42484097813208cc4c38097012a258c590843519563dca4b1c4b51632089c4c38893012602544b18b2d0f722d0462f8fd50b1e2c546a6946725c21cd24b1c4b51632089c3c684e511e115ee04c82330af61104b0a89c08a8b198c2a2457b930e15ea328c6790ca11df658f861109ce11bc1ae40718c8601c237fc987112a479431b84e9a24e2cb204cc06b00da014c037805100aa0264515445b80920eac0f08b53256a06e40db896d06462b3204cc88f16620264590845b1652191c2748a5718e513a64458b51111e2cc43238c7714fa379459c844b012a025c4c389c108f62c9425a8b19191e22ac4cd80fb18e629643e58b3d13ea294458e877d1699116e04c8b2111162d44225888f1662261c22d8b252cce1bfc4e089bd122a348c4cd861b0fbd116e04c8b21111e2cc462784b51632222c5a8844b111e2cc44c38c7714fa379459c91f5168a45dc5a688950f8a296459e898913ea2c7204cc099086613a437f8b2508ae116422d800f16a21f4459487b9168214343d78c77106a339a274c06f00da01ac02a805100a62a74274888f1662191c6278b2889d301bc036806b00aa014402987e10c6e2b04037806d00d601540288053224e258a04cc09900d601b4029806f00a201545154099813223c44c38097012a222c4478b511662313c63b89c114fa11ec8fa8b25166a2d14b49855709d23c8c3fb4c779b0e31ca627c06f00da01ac02a805100a618dc31e8b2d224e27f23c1c40d1232371c45c46ff930e4974b33409980de01b4035805500a2014c04c8c4f0dfe2ca43238782989f0264037806d00d601540288053153b2cb431e87839662223c51546ff80a60154035806d00de014404c8637224e328c37f8b390c861e0a37fc05300aa01ac036806f00a2026431b912719462a742208b25086e4c8c1eb86ff0f072cc444787b10fc11bfe25a8b190c2a192c9c98b531629026604c8d930dfd026604c86ff94c231ca0a7c14f00d1026604c8a9c8cdf238437f45bb930e024c04a85ba89d30194037806d00d601540288053229227f204ccef500de01b40358055012a014404c805308822c943378b390e625a5c3738c4f0d4e2cc459a888f0d3e054c34d87e10f06588c27447838d361a7c0a984b516321ecc59e878b09e20894ac6466f88822c944c3806f00da01ac02a805100a631dc5a6889514b2352c4cb866f07be101c4538b1d10020cb41a482090f161e0c651466f88822c9463b8b4d07aa320c25a8b190f8a2cf470883d719320eac0f0849b2e360c846ab8c91166a4a3c3378069001e1bf4b864d578cf24d0c67ec0df1aa5326658e89870126025458a87730232046c07c80c91662464c5964c838d4e261c44a8a591a963bbc5a2829f29162cd263bc8ef081a1bfc6e388ba80e3313c4c3807098e7261c44a4c4f8dd62a72560c7bf165128ae3dc87e0930f28ac4c34947928e2c52515c4b516321f1459e822706ea4a6a4fec7c51945261e1be8b1c92c71ecc6514947807623c63e88b288e17038479b8223268512d6035806d00a601bc0288055096a1ef43f0425d87ee097232fc109166918c626b860a8637194c32f831a8b7703e408c457b8882599a27ec50f0e6d12d63e98199910e2d2204ec5f503321c1440e87892c6602742c094531f0e59920ccc1992c950c6e59680e116290a1646388c5034a055c57a8b3518e9055e3798bfc818f45fc18d40bb9aae13f40b68c4101763dbc9fd40bb817613f40b68c410f8a525a05dc57d09fa48a41428bbf01762e9c0188a5907da39b46ab9599114205b462096330aae184c0ab935f27ea0c842dd806902f612d42bd869f0df6302c2df8b710756128c063873f0ea22fa22dfc39504b516ee0b68c41044a4fea2bdc16d1882368c06896ae896b05b462081df03b630948c68b708177355c27e857d2b320a140b688a1017612d411196330aae48740348a4102f6063c0ef8612896b15f427e80bb2452355c1cf9599114205b4309815726be53b42ab921d06be549452080688177355c27e857d114208640b68613017654642bd40bb896a106405d457ba9923ee49af415782ae58fa28dcc250c9e2fea142c28509fb004427dcc2f02da505a25ac21925d90a161429673254212c422c855d26bd0a16450816d0c2612d4245948b01d60a14b3887b489970044515829f07b512d620484fc8917157cacc94a5291512261cf8d4688bb00446d7444d864601a221bc6751b190f4603492ef1b150f3e0a987b4878f1e243c584e70436089425a8068850b4a8427d416d910e0f3c1e8816d0a3643e461785bf0f161e2410d822509be139c0348da30c1a) (ReplayFast.packedGroup 6 0xe2131c037017601fc192803b0a3a10742bd8a5914ae34a44d68d2306aa41541c386a7115e32b41e5826317d62fbc6f28bac84c701440198c8f1a4610744498c4707422c8c8f891bd04c6112c640899b1afe20d449387f912c20a0c0cd426380a200cc6f18d231126311c9ed8baf176635dc2fd86eb121a098c312854f13ae140a1e5cf85053e087464d8cee870f107497d96c886ab00ec01b807f017615ec52b8d23083a0c941d08355180a307c6f28bb91f0a37e406e838705410d5601d8037017615ec52b8d23064a0114758906c864b224c623803b120e0c942bd8a591a52107444983550d4e505c45e8c2f0e0a209cafa435587422c2c6fc43259126184a01cc03325763e4c01c42c78cfa03849ec8355243901fe05d803700760c9420c93d908320e84449888d188e12e424582c7059e0d7c03f80bd04ce13a2192c0bb006e00ec1e584b90916101c19284571cb1122e80383a1112622342bd8c4714ae348c245841d09723e146fc80bd01ba306429986a709d114ce45e8d5b11924b74b5f44e99c5a2fb225cd0071832224c62390651761122e44988f30c2641944648433093a101c5d843cb8cfa0384afa835589c2183a05dc0370076078405d812f0916019c2ec84b91df61b9c38d832506aa0e842bd8a570796348c203849b086628e225cc12f091615a405d803700760cf423486a70d9e15ec52c83cb1a52352c1de8c17115222948368f41096b014431e8df50969122e90e93d9017600dc01d83a10af60f2c2a385308797295c52c8d4b1a522ff460c8bed191e348c6fa8f0d176200cc0288f91066a46f425c8c1681771a0c0f084e90796487491f962d0e3a00dc01d857b14ae348c64785330aaa003c2eb8757091602ec2be8f9113ee47c2245c1e109d21a0c299803b006e1c74b1683cb243a48fc2aa800f0bae1d5c353857b14b2352c69483a10a8e16ec05e848b1812473c5fc45bb86be04e496e939307b5122ea4586a7001e22944008af30aba269424580eb0d49155690e819114d602ee2bd8a5714b242e402880331bc6323c69189ad07420cd405d899b237a112c76385bb190102ee0288033066a352c5658c4317f602ec6058907287630f431e8b3323b644dc45288a719261dc40bc90ea8a671a0c0f084e90796487491f80370742022495a81e10d060f2cb16871d007615545c68c43017615f477d87cd0a6633a4617455580a200cc1d0921d0aaa0b742bd8a57191e348c52c89ad21720cd44cd8ec7089632048f885bb81de35fc8838139124e01ec45580dd12c2262c4c6806903f20ac48ab819b87820f240b5819a89d358b401b88930dce1bf4380800f09d203b48bb8c432e1641945de840708ae3f9a274c3a10dfa1c0400781e10dce58b401b803b09d215ec52c8a571a96348c58988c5106a16ec1ef921d080e229c735902f2a7116ee2aa90b88af741b48f28f408aab115c1ea82f5093513a6449803b210912d68e59310870f356cb244037870e00da1e5c5d90d7e1d5a1aac0e127b210649a1431b894a0b4c343412f83c200ec1d088ef06a900de01d8a87007600dc1d0835706b2088411480d32bea1ee45c28e1b093204bc6824037806e042690e84e30eea00ec20e8b8b080e2dd420d83df067a04245348d231f3e45245c390c31cba4cf2084c4e31bda229a01bc03b150d00d644792a680670f2c584803315ca00d401b8109070e0e2456c803b15a9042601b83cb0cbe2c2201bc109160216ec25a8af90636295c6f183cb1612190c01b44b5806a155433a83cb161212d43e28afc896b00d48938554863700d41e58b0902122c043e2889506362bf201acae907961f44584403387962c2427480350066399c22084b489d30f2c58484e902122c044d48a6318c61f3457e87d706362ba2274cad909d22b541e58b0907060424580803500662bd40068b110882399c4d48a6304b616ea274c4b509d22be41e58b09006a00cc2208e67122a29f40848b011bd616ea274c55509d21c2c56e44e987962c241c185db1352298c2aa87c5112a2bf431b87d109d115562aa857b15d915563298ad915da0f2c58481091602223c578855523ca1f145008afd13521bfc3378ae48dff0dd41e58b09071e4c0456e466f8ca62b6443c8b1107962c2401a80331e760df45708e1115b9197e1be8adc8ca70f2c3e98b088b77223c578457b82122c0452b8de3111e15561e58b0915e218f48944037806600dc31586eb09690f2e08488871601042608483ca89d3449c57444b590f22c42084d15302122bd2248d173044a3e1a084c10907971ee458441098f2604241e586770d7a1242015c1090cee23ac01544918f621eec57e916b15d10f2e0068b1115f21bac1e58dd914fa3bca1e5c00d16222be43758793021200cc01b862b0c822ba428787b115f90c6e4478af10c7a190c576937f15f10a9e19b83ca84bb01446f18ab901f6348c78688c925760d94556419982f63a0a0a5d45717b2194c5f540999c1e2e6a04bc2a7053e05540a5855500d10256044846481270754793845480e3124c13f8281048a4c1a037c7a10e8501b63d58b0480d726e468887f880ab204460d40538d6640da00fc051003e436c0234051812601c45a4865f00e22d24035806d00a601bc028805501261f843d887bb167a143c5944093833201c6029805500d601b4037805113fa))) (q (q (ReplayFast.packedGroup 6 0x5d7c504905907464874771835906ae1a9c10e860b09ae020a008c889110e01041928011023e06640dd880105b20b3416b82d3278a0ab41ab835d07463efc26f82c6855b2b24442816d110e38cc15683db01e632041c58a7a855b22144438e3302da050415683b501e50ab64448885110e38cc564816d07aa10cca4f960514d21a9c63e9435055a1dcc67d860d112e226c25242ad80a222140b688871112527c53488a707fe589453e88fd122a31f456496050d4e284419682b11126043c33f860d22ca02dcac1823306e621ac64682ad17c2300c9e58c1d0b9e190407e9174855b50c46c787bb0c422f620ddc3250f120664192878b044a0b541648229110e22140b681bb07b603cc0898e32837722244438041064a137c0cc878b044a087c114888501d6287a0ccc011064a22244438041110a05b4985819903761e2c3c4938d09ce137c034885f02f6054c306821b01e63acc33f8a2e83770c9400881991112221c020930b023e20040dd938d09ce137c3c3868500d2225c44d867f02f6054c1568c6f00ad0ab6442816d01e6112c75981411112221c046946f055a40ac10383971d8a08cc9b890091cc906ee400832500220664444888700824c2c08f888502da184430580bd112e226c33f878d20f21dcc37387170d46467c00785850ac606ec0d78cf7003210f424f80f311a22b14a598ec52a962a0c78189171c2d0666444888700824c2c0cc82e10d464e342c2966a85c32224443804126161a1444d955305c2580c30884f1016e015c7d8869a85c3139c3c392988333222444380410f1608843c4938d09be05ec69b4011864a2224443804100221e2c1aa930b2b3248a402b855700d20b840718221033205ec083961c85c322244438041064a00441aa930b2452015c2ab95990f160b8403488850456287cb3681531c0e55e21aac32500221e2c442822504520b2410f82d5193633bc50f432b978228245ae4325910e0da218ec889110e0104442831d00ce155c9638d950852015c58385b90b1e33b43088c79016d0c764428889110e5a4c22b8459001e5c942ae951a863710cc464401d803a19ec211846f1f0e362a00ec67b00390be620b85eb079d0bd6839806885c30b84112821b020e1a640348da31d050b1e0419563110a1194a0183d4858b1af402042a380a200cc5ce8439156e2f2c5c1831d1859098e15188a484bb4bbc4f584ea825f4bbc8c94109866a2eea05dcc41177630cc6158761088d00de3e284ee806b00dc01d80bb006a1f4c08440bb87420d5c05d8067006e00ec1d08893025e08b444784e30252141c25f85850dd904be1108037007600d205dc03700760e8444783572bea08a4953407f80a200cc4d6833519022c4c225899b237a47c42d3904700f602bc055898b138a3e6c1e482b722ad00e6046946f165d00de01d83a1007200341638037083a04bc47186051172076c18d4037806e00e4163851d00fe02ea094c0d306b102ee4498c47112a003405d812882670bd44ff41299126311c0068c1717fa225452c8d4b1a520034133833d08d22fb445488a5166612d205dc05114b2352c69482671126311c44683350176305c452913707e220540998bed1bea04a2099c05115562fac094c05b139e0d5205dca591a96099c05d407f801a0b1c01d83a103c21a0c474857b00fe29641ef921d1a96176439086a7017722a460b407f801a1a1c17c831b093e1644a5484830eb100e603f80390ff610649ec403980fe02ec01b803b0742043c28e8893188e0c94131889514b2295c6948d23025200e4aab95770266324c12e8eb117dd097602880331a46323c8de8f911bc6476c78685e11bea1dc43b4890d1262275c1e58902826755dcaab8de31a46224c62388811aee09745f781331845097644086eb1b4e0d94313413380a200cc19c833711023e444498c47021e0cf46fa86b523ea11441b28f5718ea18a44a080cd0d1500e64498c47112a298477a8a5714b2352c6c384690072097419a82c507be101c4548bbc8253224c623889514c23bd452c8d4b1b0e295c234851d02520f7c90e84070aae04cc01c88a916860972099c89514b226b43539535066a112c83283c30dce050434e41299126311c44a8a611dea295c6918d8708d214741c3812917d62fbc01c86eb1bca2324a9a843314d632ccb3183d7198203ac09984d514cd04a628e8893188e11a41c382c51cae224caab8c47112a295c7868d231f2229646948df50bc2378c28e85ff098215dc24583352a6a29ac256832b02521e22256c2dd08a24aec00788c70dce157441a8ced19810cae028803306720cdc4988c75054e1a2c263832a89170144019889514ae3c346918f9114b234a46fa85e11bc6323c8de91db095a3d5c4868c751396275c2688aa90ec20f2e07d866a870f224c623889514c23bd46c38a570d4e00e4162c89514b234a4591825d8066014444a8a57191e348c52c8d4b1a5247c48de825d17fe308c5598f0d10b222a44529659058909760288033112a295c6918c8f237a47c45308ef514b213147ab893118ea272c4a7825d15562df46048f1d06aa17948a280ff18a90d5669485fb0ef612b42bc84d084bb0144019889514ae348c64791bd23e2298477a84c51eae272c52c8d2923b6492c2f08df51d321bac257857304ba134201ccd2317d62fbc5fc896f0dd6) (ReplayFast.packedGroup 6 0x391c60743cb86ee0afc48a83ca8aab093c039454f80222f6c3dd82a6878f084403942618022221c3e141318262152208ad2ef022a01a2098c67704c2426c47586d118e204c445b42618a1e0984008888502da221c2a78e47078e200400d8ac92c421d0a130c261075a15242a7c8870a1e2a3a2a4c0110e250a9e44380111821098633b8260806700cc153405180a2167a03bc05100ed14ce02890408a4300cc02889f0896f00cc25b45078066014488344e98066014449144cb80a200cc39c44c980a200cc4a942898066014414444b980a200cc416402f806600ba14ac03300a20a5218fc051063d070e01981c283a701440e944b58066014429044b18066014434a44af80a200cc8b444ad80660144875432980660ca2180c05100660c0224bc0510e21122e0198e7288eb014465a442d806601449c744298066414220cc051193d0f4e0288e5e879f014452a43cb8066014424b43b58066014446d43a780a21ae2016c05100590e5e02880331b910e2e0198051245d0e1e02880332cbd0afe0288033057d0e0601991b086f300cc028884a82870144019814286d30144988436580a24c3a1aac05123cd09660198258864b0144544431d80a23ce2183c03300a2152217ec033215d0be602890ba85eb00cc55442e180a21ada16dc03300a21672168c03311cd0b1e0198dbe858b00cc6ff42ad8066014482342ab80662422151c03311fd09960198902849f00cc64e424b8066014463a422f80660144498421180a200cc7ab41bb80660144486413b80660144493407b8066014403d411f80a2242a074c0511251016e028805a81b7014449240d780a23282039c0511c9101060199052805700cc47d40119112221c020888500220b1454597810cee00ac9c6956302b201cc34282d905ae0b341ea80d722ca325c05b9395040d035ebc0822f049e560c07584d71bf901ce444888700820044bc082c500564e3433b8a8b00e605f48b28d53213202da039c02b110e08bc4f9402b9112221c0208011151602f4bc082c5110a05b403980d701d23714196802b0852036c87480f3160641641bb96c507c23f7a015c0730022221c44482c52a32010433b9781005622142c7883305b2047c43387f1060e598c569411f8022221c015807311120104bc0858f10660b4c16c8801110a035c0748dc5151602f433b82c502da34ac56b8b0304ca1dcc69f87b50dce092a074c889110e010433b97811a4e0e9c074858f2d7a4a62074c3a71112221c02086771a4e0b14a8c8a8b00562214acc84290556020c2ab821927ae4a7c46c842c81af01cc008888711120b14a8c80410cee5e04545802b110a03a4693962d01ae566421480830aae01a410e88d921e5035e4428889110e163c03482d905ae0d5c1ba83a301ad03a60398011110e2224162951900825e04545802b110a05b46e2811301e6355400782a5273a036c2c7806905b2132cb318ed1060e2a9206dc88711120b14a8c80411aaa003c1528a8b00562214acc842927ea57c425887f90aae36e467b88d9016d01ce008888711120b14a8c80412f022a2c442816d01d2139c1e3878b0702297467b87f910ce57c462c4011910e222400880410a1e047c74088871112004403980db027601042878caf023e06ec5b38b690f6e2d5209dc199027506ee4438889110a05b402080110a1e047c50497ac823f22244438041002219ec08f821101b606ec0398885074e5ed20ddc6c72cca0bf448040db80e622244438041002219ec108811f0a1e22140b680db05461b1c48081bb017a18743b9869f0dce16ca151c0db00e6222444380410022143c442816d2e3e23dc82c8e0d1f4a2824baf40db80e6222444380410022143c442816d01b61a9c3638b0d0545036e0398889110e0104008867b0422047c287888502da224c30680bd01b606ec46893f701e622144438a7d0e9a245453c97030f6e3af20ddc889110e010417c82f481b701440198e0d2e3e37149e790590dd61f8c435869480e7222444380410022047c287888501b606ec039800501e60c7408f8889110e0104008867b042206ec06d850f110a01cc00280f3264629acb318457001e1574219816d0d4e4c2cb9394a5106a2004b0293ce80e706ec44488870082004433d8211023e143c442816d223e3834b8f86eb00e64c2c19183d32ebe03e455a80f3264629acb31843308ae09b400789152e4e29f48e34073910a05b406d888711120104008850f023e3834b8f86eb0cf606ec88f860b0c1a0c74a6280f32a5215742258a7d14f6330c48a80730092526a0ddc889110e0104008867b0422021c0dd42118d8a362a0ddc88711120104008850f1c1a5c7c657975f023e0844079888502da221c0dd8a7d122a550c1c28b850f622e0a108c889110e010406d850f080e389c18e94ad25ba4c2c30483db05ae087423a80ea837722140b686eb1112221c9fb95291d0a10cc713883525ba3e720cccbc905a22f1208fc889110e0104008850f099222140b688871112047c02080110a1e5c7c70686eb19c629ec6a58a7d0e9a289c41593fd045e2b2433d874700ce3d840cc8dc527de084477188a7065a4c8c353860b0c1a1ed426084d7017a1dcc05b83af0536227c57b848705b608241a6878506f22e0a0ccc88502da221c444811f0082143c70686eb27fa19ec3a38067195e)) (q (ReplayFast.packedGroup 6 0x6be13e82cf04fd041e7fe8107025606bc09e45eb8f66303a2edc845049516ee0ab82108b731ee460a45b3811a022409545a983ae3c9c09b45a7805218422cfc3852a8627bc861459d9a664ee22c8c6e70d3a401a2bec9d5045d159602d89ce8a9f277403944918db612422a2d0d90a8a12466ad84908a930e949bb450f8106183227fc8af2a4e321a27ec41d238113e63738e93182913764ef824a88eb03841d2822706b511c61698b1a87eb040c09b43d381c65d4c03443b182421e3a1d7c0df031d0d5623d82bd06a907160e283b4875b1e1c308426195920982057c37d065a213c4288a6f14d224546c38d23112a463450687990f2a190c117926f131e253c05780fe842f085c19182788753086424443a396d2192c601432b96ce192c60042f782f20b82158cc3906fa2e82130c8391871087e61f880b1855017e1de805f1a9222c4459931f1abe1e2463484dd01d5017e5dd84131746087c10d805f171108ae07586a2843f3524458878a83d3010446440ed920a1fe202fc32d04a62eec6a4833d001a03b4104822b043e07a402f9641117908ae52e8d49104e20a445882f7045503b66a488a10f1617d46ad88af01da29da10fc33d04a62eec006820914ba07a4130821f05ee32b46c44261801a2eec6a4820903d2094c19e8c4104560ac44148dd1117a2fdc3608c2111f211a413042f7843e562c1ed405f84a6297401f805f08660f52130c32d067a094c01f88a1158628444ca8349069a05d420189b701d249d4603888f1f2d017e45e86cd001a31046918c8f23ea32f461c8c33133e59bc02f41e9865a0cf4129803f07be10345e895a72f1d04c6407880d00e5039e51f953080df25f4117403fa01e5d845c4401d84423e1200dc1c9038a34340394011802222245fe801d110a004400d888900de401c0b68887181a304401f826717da37ec28e883f0f6212dc462403f8022221c6fd8011110e30442878632803b00445cc8011110e30446fd87b1181e391c27e401b8022006c196833501e600fc5cc401b910a2224008806f200e05b444388930036589c53e89151bb20074446898f01ce2ff40f4886b026203e49d58bc718222d5c220876d08e904c60b690072c4e29f448a8dd9111a2ff40f480ef026241a46088e3117b504c6098873683d3189c3b18639178611047014131876207a2073c88900222ff40088887182200fc073888502da01bc00888d11112223480388872c4e29f448a8761181e391c23884ff1bc25702073c0f311120044446888500de401c0b688872c4e29f448a8bc704c22af43b0857c803b006c4428889002201bc803816d110e589c53e891501ce00fc0988261003a0a9e5228bfe84c32a14601401d911204c4442816d003a1eec1958bd8826319fc1d495bd21ee22cc346401d80de2224287801c81cf006c444801117fa2214444801100de401c0b688872c4e29f4073898f1bb204c4220957f17921d8496f8bcb0a1e2f02098c88511120044037900702da221cb138a7d01ce263c2f68a83122e24543a68131156630745cd8bc90ec60a9c13683770f7a03ec4a082bb00563b5c1a683f5019d04c64c78dd9110a01bc4448011200e05b44498261026221ac3f18a9e8263263c48a874d110a01bc4448011200e221c0988c11054f376448a876d0ed6093c07d93830c5909864428889002201bc8038887287a2e7c28792df172504c60988377178d04c613685ed06da03ec5e38941057602fc067834d182232f401540e7ac4e2a0c48b8a811dea29f448a874d17322ff42f485e7181a2abc6088bc70e764b9c6d6837707a620fc11e86210c320aec05f85c7049e01cc925856d0b5102fe1fa8ce080372214444801100de401c0b6888711da04c400d888d265e02fc1538ac9119e29f448a888d01ce0982153c8ed017e4cbcbcc4261a1a61e7a00dc131110a05b4443801b15924cbc41f8da0826323b4442816d0866112c3c180f280372214444801100de401c0b68ee9119e29f46ec81310036417c5fe4131910e04c47b0932f1fd62fca098c8ed002201bc44380bf211e4f7a05fc1310db23e1c69988291171006e5408ef511da2214444801100de401c05f81310d4e006c5ff8b611cee0ebc7ee8bd882634db445b401b82621dd42f68a7d1bb223b44428889002201bc803816d110e006c6f9806500ce08ec6cf8e33234a12da00dc8ed110e356c41388290316061c0c0801b075a0ebc767401ba516221c00d85ed1bb23d2c4428889002201bc8038e69094a1a1c19086dd08ce51bc44f81b70aca18dc31285fb09e6130425f878d04363a0a098c8ed074634046db92511ab502fe476888511120044037900702da221c7b0904b0d4e02fc09883a31a0249446434131a87a304453e8dd90ec2568425b8c1a817f1cf4601406f80de094c098873680df00440988bed054e02fc0378889002204c4446888717fa2dfc5cc83ad16062f6c27c863326fa41f40268b6305ee3e3410489fb132e35e205fc13100de02fc1308e470a9102fe581873680df0a9c2a78131002222140b68889178e2ff42c888eb107e02fc5cc832d0f7a2dfc7d28b63121e245453e806e817f22140b680110b220a9c41f88eb111204c444688871c0a00fc05f80f30f520cd4a308a7a8b2322140b680110e762f1c55782a7111204c44468c1707962e6439b87b10afb) (q (ReplayFast.packedGroup 6 0x61e00892a2830700442dc4151912a295c6bb8859078d045e196889514ae323c69191bd14b2265c6a589c50c8a3abc1b7836d022e2d8442c8ea5063a002208bc89514c2364c52c8997065a03246bc8e2d022e095c1814135807214745fd888f120e2dc460580f9174e03240b68c410cae0cb489087930cee323c6f1875306de1bb487d92470c520694117897d13aa140c00584a90482097c4ac41338756034409a4057848a086c39c848104f500e66d784e510021e749bf91270c6e19ec33e803918be358c099881d2292060c6d18b3700ae10cc445820080af060c6d780390266452402b881f103a139462f91270cfa19ec31b937f0f3a1e34400888b11e605420c1cdaf0266139488787f104d505461dc8d631b462cdc0c3820104e24a4c46841338072358c2728c5f224e19f433d863726fe1e743c682091f7e36bc400877526062cdc05e87730306079c6d1888b09e208ec2c8815102660f5c1ef8275187e18845d24275914e29a469188c504c244844904133a24e19ec272803918be3efc6d79303166e358c0f38da30476060c278822b0eea4dfc44581510f3a19f43b985910c6e10cc4648a7d1b0e04cc60a41e78306449c33e84e50072317c6d78fbf26062cdc3b98d63221e481c13580571f1216dc1ec888b0c45060e0c184330072139462f8d631b5e3efc9818b37224e19f43b9867b26fe1e74400888b251a09ac6d1806909e208ec96385910ade079c57182a884d700e4272878d0a121b7413587ae84e3127c13884a08307449c33e84e50072317c6d78fbf26062cdc3b98d630cf64dfc3ce88011116060c03484f104764b1c2c882ae830700e46d784e51f7e4c0c59b8d63224e19ec9bf878d0f36015c6d1818311761b7447c827504e6126a157c56f055e0aa21dcc18102fa2cda157c2af182a448439e42a9974a30245b78c4301f22ad2100c6a70d92401c66385c9114a079e5378a69122a348c46487528267448444a405783124a2c59b404b8dce401c9858a528073222c3ce91270cf636bc0998d5b09ca3efc7c3861101c600fc40e88270cfa012c36e863726fe1e34104803903ce23e498e8eb30a6d00e607183b914ba060c67b87731f0e0f6c01c942b007e158c02b8591182a3474a9c4133a24e19f402586dd0cf64dfc3ce84e51f7e1e346d782010442169c44587e5103e23cc07186112516061c0c083591d061d0c22e813307760aa40854743a6ea4ce425083ba8dbb4dfc2728daf0932443c2d58a308b4f13943c682211f7e36bc981879b0c2213c488780828403449c33e804b09ca3efc3c68daf0402427452e801908ba4c0c3cd85a688bb4dfc2728daf08ba1b743d7850d11bd1b7642a8a310f4e14e22b7cbbb177e2e3c5dc8baf16b21b745d94537817a51441a6856f19ae14da39ecc15036222544908a5907be352c1ea8ae28e73086c77c46938c1618342708da300d116a6024827b0d26091400780d50b511cde3be86070f1d17e62d2883d049515d6306860b01be139c7f842c5942a29bc53e8f930e56229445482c50aea0da22e4cc3f1d6a2dba2c1c4e71271131e1138d5b08de38d223ec37526020e76b28839c887f2abc5f686b301ad0b0e45182c317da1ad455786b3102e035c4b38011182a1f4c5bf85c91022303c4008d6b1732004460a8875065a4ba48e98d9b132e10fc4df847c8587204416144c381b607b4904433197da1ad43598d4b155e271403b88a686071ad435989971a5217fc1a6834b0bf207cc1fe920901b507c60088c1517da195c0648d290bfe0e544cb85fd0d6a1acc3178d4b155e47bc71c80d714c2259c6c981f106060cc42618169003e458a0b4c01102d107c60088c1517da195c0648d290bfa1ad455786b31a9647bc06d89750bfe07c400584c70fa608520f8c0c90cae34a42fe86b50d66352c1ca899723de036c4e6897500e6160c1a58e4b03e2093a2c1c65701920e544cb8d290bfa1acc2ff833f138a17e40f9873709a10cc61ca80c91d3a160c1a88331049e0ff403947378fae0852393c0110fa23052390c3fb2a791c6e420884518221c5e4458c1888fb073c23e471394b200c45cc47118706110437f92811bd11bfe53e8a831b0e245c44a872708f11bb61968eb88dc34bbc8b546dd872a20e438646dba63e24f44a885f48d730eac51e46b794c23bd452b8d230fe51a6611291728d2b11041444103814a0db200bc017020515962b284d08d1b2a0477a8e7717b212dc5c9468b972603245ae468789824b9233fcd2118be138c90e467793da2654849415582aa0f5a337d2bb049508de42382371cc919ae524899a8cbf0b443984653ab3e15ea328c985049518ce15587ec8c434484745412da65e04b42d6461d81be09420a4c41d029222f2164d5310f8a577a096d0610dc64cbc40e85f50f12139c26f8d3312f22a4449e82c91f0d044e2b78893025a044c2d6412d9ba214c2089c56f0362044caf78530822715bc0898c8701be1812089c4d70b1e06c42b792d711263e64302882f113a035416982d7025a507c9cf8c4d27f6044c0b1c049255904b606a88a111261b8409681628c0b1f14195456f8362224c64a86511ac1134e36c8f870d8e0a746a04251875609420d8c63718ae224c62381b10c86449c64441b19126311c62b863703610b3e02483a509a615ba0d8d127275906a60d481b10279) (ReplayFast.packedGroup 6 0x2e640b489970696030c05e834903c2025c55789c50662082c1278253094e1dac0278c11002a4d74abc8f2683e315bc1968b9883b315bc04b8805182620d440885910b42205440b81f116c6025c2b78b990d4e1d242dd856525de0a7ca5283d90b6e499c4e1415f8ade2e6404b8551182e0b8c4028c13106a204460785910b42205440b811105521a9c22f8b630b76159497786d30d9e0a7ca5283d9152216dc933815f2e56438c04481d9268a31ea2b2cb6302d2004460a8aaf17da2a3493f86571c5a29642f187271a52352c3018eaf0ac916ee3538011182a15bc5cc83df264622a43678a6f17da361c93f445f8552004460a856f012e154460b82e3100a304c41a8811181e16442d0811103c2117c99185890fa21d743418bda88bf128424f82fb0756475c9a294a50b6e499c87142a98ade025c2a88c1705c6201460988350b22168415481f103c21d643ad84a1093e1a0c2d883ab01ca019c8eb41f1802230542b78b991022303c40a8817155e2d8c22f8bed151a49fc32b8a591a52352c4cb81f10e4e3abc2f18b2700b6228c4e784d10c05117e0088c1513ca117a2d0c011182a17ac3dc885518210aa62b78097106a154460b85912646154460b82e31022303c088856f1732004460a87d10f722f6c6088daf111e176472282a88b232e645d8855b80623cf22a8c11111de22dc47781111406107c45c411190020444171c011182a15bc5cc8aaf02d21f4c3e887b90a622dfc5ed8c11111e00e45fe888d17da0cb415491e50c7a0784341804916a60eac95a8a57124203bc0c88c8f07fe0ff475c815085532fb444681690022305455788b528f2045a0a7c32d2379025e04b81118b92305a04bc56f173216441388c19055229643898d4b132e2ec408891ef012d04460b4816507fe22a44538eaf02ee20044088bed06a2303c104878f022234c204bc59105c618842b78b990552296452f8a570e26352c78d8d23191e2ec47fa85a110021fdc3fc82a50b760bb445483df07ae0a9414f8097001e15442ad814e85db2abc40a80d7132e1c7435388a305c20bcc2b78b9904961654422800f050a0bb4652866d16c516ee0088a0d182916866a58011182a11a438e88a50b4220fc42288471822191c35985bb17d9191e0088c150ade2e645578073141a08422d0c011182a2abc46288c70c8e035c2d089e900f245fc4314647802230543598bed0c8b060c2dd8c108b23004460a856f173211a45578c13100a05bc1548c4514b2297c52b8d4b1f6e3c6c69191ef1ff63bbc8fa8e9507fe153c17485a10d662fb43e88bdb0d4e19d42c845a1834a01cc06b82111326166c3e980c68a9f1fa43f5876f0ada16842a7854a8b23304c0088c1505c615bc5cc82a90f72296452b8c111a463a54373875703c216442ddc7c5181e1f4401c8bda8b232d8c5f681f1111e0472171c011182a15bc5cc84690b82172460b827118320aa452c8a5f14ae0b8c6a58f1b1a461d3c3a591ef0b22304c62288051ff63bbc3e2887b0fa60ffc60787d1018e2f6c4c9916b087d16462b78b990b92305c1388c1900223054154825f14b2352c8f78a571bc6348c32288a7114a0ffc3e8853117b6223c01c8bfd17da10fc44689e30c7a28642b0c2f304950aa60088c1502d21ee415442e38b9209c460c8011182a305c2e0856f173211a452c8a5f14ae352c78d8d2323de060c60885611826311440291f51d2a21ec3e981a505c6031c44785bb132115860c18c110b92305c2b78713176229646a586210c8a229c1ef859103be07642b085d50b1635b22b0c06914ca0a7c2d5856102be0f622c8c011182a172460b856f173209c452c8d4b114e0f7c0c18c1123de295c6f18a5f1e3634a460c85c10c42128424f830b0b4e21ec42387d30fa22dfc5ed83ab111e00e45b1950f0b21191640088110fee303c2d592670f1111364778d33165612740ef844c8c43004460a856f17320df431042a985523042310c011182a09c460c84330ade2e6438e87b918220aa452c8a571a46323c46388c91afe211c19691f12d760dac117850712fa187c4e281f919b50aa60088c150fa622543e8853116fe18dc5ed888f0552449c717950e8bd7115c67945c9802230543e28a51181d16e640a83c68b4f0044954459197da05a40088c15155e2ff444680f72cb205422bcc011182a1f5c3e087cd17b6304401c8c0e83a3065c0e8456f830e303c0088c150fa61f445bf8bdb0a6f0e7c33f45038bd6304224bc5d91c8912066ae850e863b4604157c211092d05a6157816916fd0abe157831d08bb1c9c5ed43b99faa2d8a18ec011182a0e0c1c48bc700762d8a181c03b059f19f416796b0855f004460a837d17310aa60088c1517fa22548f286370362191c5f686e117b5064e1d28740828b11a41de81451d0e05be1388c18828b0f840088c15071e0aa4531891708f20cbc52c8997069605bc55082bb1c9a26b41e0943303de064c053814512be25d43e282148553004460a838f0f8a1ee444a8c0f18221f445ed803917da18f40f342718022235a135cc0f0f6642da12fc183182108060088c152206004460a86b30402390c5cc4201802230543598201114a303c4008d6b21562dfa12bc63d0d660e3c78088950af23b0c52c42018022305440c84cd0d6622945378f4b0f6630444478bfd0c7a4e1a0f3c88f17f9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11ec39983e307ca0b9416340079afe0cd403f8007055909563538169182e04445e38011182a00546068145173205bc21d826b119229f46c38e79112a2fb432e8255036109ae0888bc70022305400a8c0d05c60f7c353843b1182401c38f889514ae348c135893d23ea304a171c43b0dfe4a043ef416982222f1c0b7843b0022305400a8c0d02d20f9c39288c90dfe3ada0c1c67d1aa1055e070941c8223060c608888b0222305c0088015182a05a40c18c1102ae225452c8d4b181a44e40c18c11002a0b8c6068c190de2044460b856f1732004460a816902ae225452c8d4b23de295c69191c920222abc06b856085c7004400a8c1502d2060c6088157112a303460c8a611dea295c69188c505c64894436873085c7004400a8111182e30540b481831822055c44a8a571a46306495d856f173229646a591ef181a40445308ef5155e0b8c16380d70d5e1caa171c011002a30540b481831822055c44a8a571a46303460c91c90cdd04460088c150c8a0b8c0088c150ade2e640c18c1102ae0df444a8a571a46222c60c8e951826298477a811117fa0054606896f1bc629646949065176210342348bed20be26743e28c0f127a1a9c3e88504866314cc39842fba49a066a171c18318220054088888b200d0b0e2be84b28513238c68a4271880e0d741ac839f045909569bd8b6283e305a400a8c0d002230545fe81b11af5061e008889082bf207426982212cca139c7294157802a004460a811d911e06c204bc29f140500560888011182a047460b815f1732061c60787d316fe00544148d6a802b057c5cc811d182e07c42b4846f002230543e98b7f030e303c1138de71832025c12a8bfd0c7a00545018157127a38d46098ea91a4a47d20f8c011182a14c40af8b990022305400a8bc703e20e641cd83b916fd07c60af8b99023a305c6f38c19012e004460a825517fa18f400a8bc7155e479452c8a5714c634a4691891723a247d48e68c1310760ed423b83df127a1a9c5018f010982420a0afc015178e004460a838f04aa025c5fe863d23ca29646948a63122e473452b8c8f1a46047460b814517621c748fc826d24ee057c2b4931f0b4e31c44708c1923a247d41808c130db62dfa0afc2550022305400a8bc717fa0e3c8f28a59132e298c48b8097065a0aec52b8c8f04da47e431e8d29239a348c08e8c170e3a2abc06b8967039e11ec1da91d103e10476138809702d200545e38011182a09545fe863d112a298c48b8f5d14ae348c52c8d4b183220ec2218288812f025c0088015023a235c47a4157802230543e8823b17b5047600a809711c21cec60c40978022305400a8bc7070600545e3811d182e0b0c0ab8a03082a108c04b4157823a305c0088c1502be055c60c415f823a305c0088c15002a057a161c11d182e22ec08e8c1704aa004460a8bfd23ca29647db8a0302ae10cc00a8c191d0e0f5480a8c710506304c6228ceb181d057e743931d0a61047612a8011182a00545e38bfd23ca29646a584330bda057c55782e307f60fe423682fb0d4e0b0c359843f13d2047441a871b11ba0e2c60c411d94ae378c52f8f1b0022305412a8bfd0c7a04740af871d10f617043e8875517b617443418aeb248d0bee12a8011182a479452c8d4b1e022294260880110221e2460742e384aa004460a8bfd23ca29646a588a904aa00545e385ed0586229a12ac45d05c63044008825518290bb6318869285c7004460a8bed007214c2154c57916fd0a260b48011182a2ff4557811d0c7a3b740a842858c62143a12acbed0cea1ecc8938c0e84171a0c4ab415f82be05ba0f8cc1911c2055a0eccccd242d057e0088c1502222ff40b4815f23ca1f445f68bdb26fe14c20afc0150dce295c691873b1191055e2988015178e379c1f48097973205145d8404f87ee0a241968254802b004460a804f1832025c00a86e7106a15bc5cc811117fa231453e8d8702ae1f1444a87d123ca303c31b8bdb224e2fb20abc01106fa3052088c011182a1ee485b404f802a025c0088c15090621749194015802230549198717012e20d40088c150ade2e6455781110aa2305c0b482e31022201440b8815181e304c2c8815f03b2078400a804f0306304442a832d03e2035c0ab88c714fa24546c396bb112a1f4c07786370fa22dfc22a8bda83e305941ff80691362529410492670f21055e04b8551182e0b8c4088c0f100a304c0088c1502d204440af81d90306304442a845110ae003c0c8824b0fa61f445bf8bdb16a636bc44780ef17da2ff40ab8008809f04442a88c1705c6057c0ec856f1732025c41a8811181e205440b8aaf03e22fb40278a5914ae352c6918eaf118e035c12f883508a2223c14241f180ce019433c8d52802b04442a88c1705c6057c0ec856f012e20d44088c0f100a304c2c88815102e1c7455786a7002a17b433c82e122ca05940f880671aa507c6b2e8a90802b04442a88c1705c6057c0ec81e10ade025c4028c13106a16442d08815102e23045578bed0d6a035c0278a5914ae348c46388c5034a07c400a932309360bec17685b110ce223c1798284802b019400a41f1802230542a88c1705c604440af81d907563cb2027c169002230543dc91e50a51005640a8817155e2fb435a8073114615bc5cc809702d2201460988350b22168452c899703e20d2c2f98bed0ade) (ReplayFast.packedGroup 6 0xee436e8d848b6719f46c5443d887a16cc34f470b980a2014604470189a6200c1cc46fd900a134a18bcc0909060c5c5fc437f87060dfc29446a389a60e6ca5787691dd118fe3758df0818318fc06043038e160c0a28cc0630a31001e35180068d371a6c003469f8d3e001a0bdc17b000d15662ac80068d8b1b1400346cd8d9a001a34bc697000d05360a6800682a7054c003415982b2001a2a9c553000d1b2e36580068df71c0400346c38dfa001a360c6fb000d1afe36180068d7b1b0400345e58d7e001a2afc6bd000d15762ae80068aaf157c00344af8aae001a247c32f095d0f2e22083ca829f0df40a7423788a208da22dc67d08b501c624780708b5f0ef4a94452b8b5e14aa060c5e5018109be13784828dcb3f241cd46398c721b921e8c67507a1005658f80148b3b019c2ce40959a12025236fc4130dbd1f0e1d28e088853019c66a4025804a10a230ec67d0c390dde1bb8dca80ef008c03b47b7a51639a23dac58113f11eae33a88428f4f115c6c1432b86560e623d1cdcf0a091e8636c8e0087470e8c1cd479fa0da11723cac8212f511e463d183e28f1f4e7c1dc478398da143a3bed15908b907f60fe85028ef73a340794763ae16120a3aed63108d91d4ea5383988e9f292c1f14749a84a04423a3d57107351d0ea8f8110808b0114287474195de0e6239ecc5b07c51cee62e83b88e67403c29447279bea1412392c4d91c451a7634e80068e131c2400346a58d4a001a115c22b000d1c8e26c80d11fa51c7eb3e80068e370e6c38bc7bb08d91c4e1cd87bd0a511c0e75986dd01e6143c1dc8503223a0f843f18cbb14f62a0c4d689170b920f0405f847701560acc0fa8cfe8dff3e542414513912a1ecc28996dc845b01a4520944f28e208b2370cb13006229ea008c01122f10ac600882b08dbb0044764403f802200fa164c0110591039e00880e689f3004427c46db802228fa10fc011043d1b4e00894f0838f00440e346138022184a084c0110211014600880508163004405840bb802202ea367c01121bd1b2600887028d8f0044526469380223582348c0111a2d195600886548d1f00446a646898022214a2d6c0110b5919fe0088a0e8cf70044a58466f80225d5a328c0112b4d191e00895da8c8b0044af6463180225062310c01118a11726008944c8b770044a0245b18022507a2d3c0112a1d168600894508b2300449f4457d80224eda2bcc01115f515be0088ada8acb0044568455180221a221ddc011077514c600888f48a5300445c4450f80223082282c0111585140e0088bd089d3004447c44d3802230e21dbc011076d132600888f28907004461f446d80222f9222fc0110d2111760088c06887f0044623440580221a3a1f2c01118cd0f8e0088bf6877300445d143b580222db21cdc01118650e660088c2a871f0044626438bacc6001a1aac6ab1e3222a2177c39b1dfd0bb630686110cc649b20f1c011266e078c5e842e58bb214e2171c0112769060e3d987bf173a060c5c9410382221ecc0818c36855300446038ab11d3d09ae58f88ba84cf10ec845425f8d8e001a12acdd9058907160e481c48403465400341f194fa13a474241e78406271a0bac651051d05be006811082db1b24003400d801a001a08ed0d5000d03ae075800680bf001c00886e700be22f48ad869e81e703cc5dd411182da3102081c11d112902be7c382ec80ff082472940158c221df427387872cc9001e0088c1502222f1c0038b9900fe305c00a80af1c8500560088c1502222f1c0038b9900fe305c1fb816f002a1c4460640af802a30340088c150362001c5cc807f182e04445e3816f1c4a223c08180af1821055e46386ff2369040e0038b9902222f1c03f8c1707ee004460a816f002a303439d8711236901fe12f816f02221cec0b78007173201fc52b8015181a348c6d381e680ff004460a8111178e0e3c00a8c0d1cf237dc44a8bed17fa19642bc8bdb16fe223c2a28502800f004460a8015181a04445e3807f16c619741cd80071a3502e67c9878100e5001e088816f1a461cec00a8c0d02222f1c0b7844500fe2d8c00388c9118e02e40818c16817304445e38015181a072c0088c15073619740b78aaf112a1c9405c8a6114c60fe477a891708f60b941c381459ebe3fb2081c111178e005460681cb002230541cd865d067a228444a8a6114c63bd448b847b08f2132415e89b3080a05e4438873280ff001c5d8833d02de004460a80150222043c39d807f1142104c08186df02ae409a081c011182a04445e38383000e05bc00a8c0d155e2fb43278c3114ae298c6918c8f122e11146f48deb118e35fc0a280a91c5a1ab439186a906aa1c42054c1f1128202a4066817519c102a6054810283e3252c108907b05de0dc20a2c881028905a63278e2d1dce05162f282ac80ff004460a8111178e0e0c0b7873b002a30345578c1703e205145f682670c9e30c405c820114ae22a469183f900fe37a20a2c11102de1cec0f8800717624dec905858d253a055c154407f88860e1a003c011182a04445e3838302d2305c0888bc70022305400a8c0d028a2e64003864f0cb219745f68bdb16c60c0cb588b7f163e4082003c25502222f1c0088c15002a30340b7843b112a296452b8a6114c61adc6918c8f1dea245c78a8da7000e04445e3843b002a303455781cb1436)) (q (ReplayFast.packedGroup 6 0xe4e19e83930e650a2601c8713035b00e42728d630f3a3bdc0d68c950922159459b80bd1b5e317c3c688011ab6209c1048cf71b460e5428a84d307360ee422e80e70ed220dc34c82890222338c53e8a7b0e9a37647db87e70a8241ac1a684f31102189234cc00d0b8f13a445d4515872a06b42488b3709ca1e341048c5f017a00e43ce8ef7192a1cec2b28d38872b00e477b84e518be145462e83950101145677b84e518be0d461a883b8835b3bdc63081ad166e1dcc2728daf19d2161400341ada24e1a9c630800d00721e7477b84e50c6e19d4309868d035a1a6428a861314ae348c0258ce28a2b145439d41ad8d4e184c34684c910023c4c94582d30b8e225436e837503591a36269848301ce3fca2e3c61314b2295c6a58d23114a4f34671459d8d7a22f22c6c6bd0d35130e3ea85288977154c25d897100d112f67b7848d81d61a7a23cc6e70d350ba62f286bf00d103c637d86c3001d006e00d82e901e110b62f5849e846b056437d869e83ef003c0b3c15907ad03c638080f107720cb436e800d0ca2140c269811102ce0f8c00d850510021dd40fb84830d7a219c13091f51012201c7328a7d0e9a43f4814823483ef0ee419685030a0a203c4068647057e1a54258874d21fa07dc065842c84ab260c16e828e81e3200400d80f104aa11de35e8dba87935f9434d435186f60ed2107c4bd041d0c7e373869e81e30f2408480f302ce0f8c26985050a0610d407883b90dba0f8438087751012201c006811104c247d47328a7d0e9a43f4831823583ee10b2078c70110021e2c0798503086a04240b383e300361c7426985051002089c114852906fe1bf42418809100e0c646ed811104c247d47328a7d150608d448a90fd122e387c536817108f60c7c0398967049e03c4b7841678792140c380801b09a6200437e848326521b44088865123ea29f448a848d0c16139cb32870110020f2437e848300361b442699329022219448fa8a7d0e9a140c48a848d0c16139c541891714f626b440388090eea0ee436e92e7213602f445e83b90a0a0f7c98f847908ee17241a8831902ce130a246c6d10cc219e422e83b51ce209b40798dbb07710f2600d82e990021bf424182b991de200a0f4c3e101e500761ac835d044e0eea00dc16f1082007426982e907c6006c0f483b9091a20041cc83c90f121304405888f08ba178474c82b913d91236460850f10021a9c3558483117a107434643c9911e10fa0f4c01b05d20f8c26988c1108220040f480f30dfa120c44782388573348c4c687dd118907a600088410732200437e87892036120c46081e901e615f42c686cd00d107a6269880110820ba400d86fd090607a41cc878b100e35ac1dc801d09a647d453e874d04120f8c8aa8a7b135a43f42878505111e11742f0884901fa03ec350848e8267076c09941e987c623041cc8d6b0772134c447844b047203ca0a1c50f0a0a117407381e8803721041cc88010036050c12a88c109d212a20a1c80110820e64389801b04aa103445e86cd0d96406c034401b90820e6400e82e90e2600441cd83e309a603cc00d82550ed2320453d921f135a29f44c790fd122a112c28785051012201c15c8f9b07820a2c14682fd04ca12340a186ad02ce171a15cc44b10020f7c45e86cd0d9601a4112859d05060f240b5848d12b60bf40cd823d1e75006e07987691182143c28288010a061b246408a7d14f643f44d6921f0d1a006c1ef84e91171006e2258f9b07820a2c15c828d100e099400d81430b8f1bbc2e38da48d93120c35586c8910b06ec02889e111c912a6254931c8bf71174073959085d317ec12a417585d205d22fdc5fb10820e64400825f10f322f45498d3290e316cc38b45fb8dfa17ec241486d89d23b7a2fdc25f118220042fd468d90021a32435c46d00720e6a433c3df07ee22f4241482d8d9a20b2431c41310bb0d641ab8853999a079a428c6dd03260dfa346c6a70bf713a445b44b5911e0e6a254c8b90d964c7a00ec16f0dfa0cb41dc8841003a23042418399021213a4013448d9012201c0394239867a039c22e850f022215f474a86a709510076084832d077221041cc82390742101c400801d025212342a344a98d1a147425b4369865a0ee211cc84107320cb41dc823906d22c7c12a436982120cb41dc88011b76095637e848284730cb41dc81090bf621041cc8e110a52101c23483e30a1e0cb41dc88011b76120c35584d3101a203c344884106720cdc19a83b507321414006811104aa223c1cd801104720da425486e70de21bbc91e869f08a212d22fdc3e3076a21041cc8109065a0ee47088529080e11a428784d3100217ec2418d030222213c4478cd108b9213e3de839a8bf71a9c34483e310820cb41dc8339066e0cd41da83990a1e134c282880f101a00340888255111e0e6c008823906d21bc437784a9247a10cc22883d7096b014466684a71a9e03aa254c88114fa29ec7a588fd1a9617f42fd8d8f115212a425a4369901a3ef43e78a8106d23bd40ad4255865a143c282845d01ce095482f484b8c6e1a248b5856e9087150434d48418eea1c02416c6cb00d1079e1ed8ead03cd20666bf824a9017223c0734803917222dc3658d3287d70fac03947fb911e11723f9c69b297a001a3f1d0cf18de558434f44f984be001c27c8141263223223ebcd7d0f9b) (ReplayFast.packedGroup 6 0x207c8a4932302fe03cc225830f1192460485a8d7f0dce08bc0de897d01de49341b943af801a015c3a48801090607341ef88a714d2348c16c928b056220c474a858508f1073636e8075077200343a48057090603940e6914905620ebc53d8d4b02ce16ea1d7d0c30565073636e83b900ea00343a48057090603940e642f985f20ee20e6c1cd14f60be601882b382ce03ca0e6c1cd0896332c07941cd91921b9c35f81b3829a1a7a072c191065a200421985eb01e600c41f692d526e20c3c53d8a6f23ea35fc8c0874d09a604ec125914912c226140b28a0b00fb43941a7405787720dec1da8075007e1b741ba8d5b104e1084200805711de1b5cb418321001e33940db8b5301c9015e40e800d00ea100431184330e921b741dc837b076a356c0ed82610842200401f850f1462231c53e8a7b14fe2a046ec89ad1e363bd402b846d0b9e21ec3dd830b07361ae4457888f0a1e1b742f580f307720dec1da832d0a0a1174073859124961cc40d9807d02561ebc81d869a836710cc36e81db02ca11a40c881b3039a0ebc4b289670e9e256c17c85430566066a02bc43307720dec1da832d007e1b741ba8049035a04943a7800f020a117407385e10d46015c01e4401801a1d2440e82b10dba0ee41bd83b51ab6076c1308421104e0cb428280750eea00fc1298375089a127c24d850f115e0c2c190800f0802173c23681ad0e9e017c53e8a7b1bb243f4082845d0bf6150c2f087d901f61a841278a32820b04141c4405fa186231402f80f28803200443d85391dd90e26338845485bf01247144075801a01d20c0c32305b25a0a03ac775007e1b741ba87490baa1c741c483b9065a0dec1da807508da3bdc3a78181103a356c15881db05be22bc186845d01ce10fc75885e1109212dc53e8a7b0d4203bc07d86a91e9643f47e9802523090c36024850b0ce21d4429e8ffd192216ac34e42df83b61084046808b0eea127c2198467263a1a9c0c581430ce21d420c0c0491c5e1c74400848309921aac89a8a691a460604418868d0b16163c91d4181a292076c0c088c9162610cc079840b093d060638e86e701ce19c42ae875103161a6a03ac38907720dec2ea871d0e92200436e837500ea452440e848309920b7c373855d0d4a060434d42df8b9e05942ca846905be211c18688a514d229cc6918ef5201a0b44397430d8d4e157408e800728de40aa16fcee3118a15743538a7b0062047407940758baa0e242e783b906f614143a48801007e094c36e846906ea0ac413082df09061eec1cd84011fe61ac403a830c880317541c4871d10150cc621987b70d350c3674a8ff314f629fc3578d4b1e3647bc20c887a80eb173c28e85050e3a01d422888c72c0a29ec54086af1a963bd444791ef01ce164419842df8b9e14741da85050e3a1654046808b100211a46ad8827084205940ed85350a72231c53e8a7f1502376478d8ef510f61eec185839b094a126c457846700be143443e8771111e11742c8865f249610043988627061a14cc16f80fb0ada132a32fc71d08ba1644200865e8a1b14342a0811c8a73356c2108827100210cc225880d093e03cc18588af10f6017c3834535925a3edc53f8a4323ea21ec185880c8a1b148c3f3880d1f6e0c2c521887a8713244c29a816507120df489085d50e92165440086dd08d200fc30e874f0c9e143440e8ba50d5644d45348a731a463bd4179900d0e760b444478e0f0e5914362ea91210dba14d401f861d0e9e01240ed837d0e920dd415887b9173e14344478739172e21241ca80ef0e4614e229ac37d224200fc36e87b9173e1f443ae80491c5e040429a80688bab0dd436e803f0ebe0df45cd912103c2175415891491226175e02485d70d061d447fe8ffe8bab1d7c1be86dd1736294489087db0f361b0c43380691e26175477d891290cf448401f86dd1c5e244a3afc749007e1b741ba83b90a1e0dec1da81e110ce356c8a48483056209843af839b0d8622440348f130baa3bec38b48918ed220040338323101a5814291888d8d4e210a3afc749229209841588d5b09061b741dc837b076a07841968801007e0dd43af806706463b944068233048a231cb028a7d14f61a9c48a8d4b06e63fec1ff8571077214143a4874f0d6622243fd475fa292356c0348f130b0a1d7a444c5e1065a03ec1b188c714fa29ec87e8d4b0d42093c443d1ef00e515562f0832d1d2a3fcc53e8a7b0d6a376487e8d4b0d4243c48f780fb0aa9219e28786dd00ca018c52888310d861afc420c55d0d352036219844b09364c8c07946398e3a039c22e88c91dfa29ec1ef834507da352c31c80f3114a0f8c0a986a7075d20260a9869e900f0ba43eec55d0ebf1b0c34d412f9aa6037c097473382a60eba395c19f0a0d1c3e41a92f4827b04f468587588e03108411d4017a572005a364c55d0fed024e34181e10092223c122850901264ad234cc8ef14061d7a1cac9130e9e1ee43e287530e1e1c7468785c1007e448402486dd06ea1ce434c851507291a66321837d0c2a4e4c0778e0f21e2376450a872b0d4e001a28ac04909b204cc080439580921ce438e8d0f1c5e0e52279c0490e7238bc260871d21e2274c07784f30a72343c1cac3950a6a01a48878132872b1c7477043938f7a1ee42944289835a0a2401c937f0aca0e4c44a8a571a461ee461b93cb19c5))) (q (q (ReplayFast.packedGroup 6 0x40420d9cd23062225bc17982d08127024c489418390aa1b22068c3af0fed024e1be8183171e00fc88b81b307be017436e83750092223c0688b9b03c21a0c5a9842f08624ad49c9849f03720f644dc827d0126082c3a5869e81a3445c1be80d1085a1d3a068c37d00ba00fc88b888f172e190c70786dd001a2e9c0688ba5152e043c23483750bc21aac3e2802f058a1d4c74c8dd909e5060e01f837d001a2e9c0688ba5222e017408786dd08d2112c0c1874f0fa21d74024888f172e178431e832117361aac1ca852f005e38dc7be44318092223c341971d256910be0f08683016910b601c878e880323bcb4188bf0646280a1d7c4af00d10dee95a81b9036e1eac034845b00e25c6a0d9c1b3030700fc1be805700ba11fc4888f6f01aa060c5cf803912250dce48884bc86c31ecc49d41b386fa06cc5d280d18fa21d7402e803f00920df402b86dd06ea1cec3c78361111e38bc39c870103b61e2426c851501a24e4c366818e86c30df402e803f0dba1f443c7875d1c5e08ea1a8c6cb0af906ce1be81b306422e6a198cd231e1a3e44125432180ba1b740f0803f06fa0dd43e8875d0d061cec05a878e802f0784341875116a6005c2eb807c836700fc1be874f00ba1b741ba871d0c9e1aac3e288a90ea629bc7a58dd90fa21d7439d888f172e026427992f680af015c02e418189ee18aa09fc2d705010176890835080af015c02e85ac820b03f407d805080bb003402e40e5926a0a8a02ec03f027e015c36e837500ba1a0c0359177020a1882035c1e101ca20aa02ec6dd007e015c3a9813f0e9201ac1ba838f111e06cc01f8057071e223c073845d0a1e1d241dc832d0ea61b741ba81811a5227143678777190e01740ed861d0e9e10fc74c85ff0d4e02f47e99393031d06ce22e80490bc20f8c12f861d0cfa182c643810708621a6a0c0c9fb14f63a546d384d306c6321c2a1861d07c501ae28780490a3a0ee4196850510020dd4241882b0c42223c22e80e703663a5c1f1867d03aa29ec4628de51b4e20d407984331fea01ac14083231066162c0c041d59d2e28946a589c51f16229cb4790110bce016c1a189cf039b133c3c241b381ce11743d8850f0a3a0cb4282837510fa1d943b38777036634a46a592f71f162294453968f20220f8c06d86a7068a19f413281070d3e03ec0a080b2836721f44fd8a7b13c640346d392bb045e0d8c4ea8d990c5906062c7853e827f015c23f4105911e01240f0868316a64ad4b8e81b9020a4a2cb8d9786820b1d643ab80710bb25c6c41940e591de0604417858b0d3101d60a98d65031e03442ab800680af00fc02b837d001a2e9c072810522961b74890914900ea0dd409f89130267012434185bd0e7228c400784991e4e04ca09fc03f0dba44840ed8375122602d6024875108aa1ce405a85090e490416072805706fa00348a140e5807e03943a78105027e06b43ae410581ca1d3c02b9121007e1b748a4861d1225039602b837d007e00345d3912100ea200436e83750bda039440f9149103a076c5d287d10eba012403e81050866112c5c79323024a07da082c049001a2e9cb0286a70d562e6c3418b53256a4e4c0dc869e81cb015c1be8a97001a2e9c40082b1020a039443f888106c20cdc19c91f50a4629f46ec87b90fa22e7c255888f172e18f43144105827e04143ae413f8fa2015a082c05706fa04143be888f18b9041602b86dd007e4484717804906fa00345d38363056221245cd8683198a294441840e5807e015c1be800d05622e9c89080750dba0dd48fa8a7d1e9624546ec87d10eba0124072887d0ed22e7c44785bd0e722e5c00788650c7a075408280ef1e4e0dcc2848460820b223c5cb8b531fa62e6c04c80bd09e617fa072c37d131e17843be888f0e7501f633880490712041409f800f002e06240924057801a1d241dc837b076a0cb403a8801007e1b741ba80570906039428784c9036607540ed800f22920c8415881cd14d2348c8068e9500fa1b9c7d587b70b0a1a6a0e6c483114e16ec1ef81bd8bd612720d9c057001a03942648483077201d440086dd06ea06cc53d8d4b0062229c07983df085906ce02b800d01ca132428784830e920ee41968075007e1b741ba900d037a0c84007807d0f6e127c0d9844b01e6102c99191490b0a0ac474a86e7066106ce8fa88c909a61b9c0d9914880fb200421985eb23ea231c6bf80f309a6211c09d824b07da4b549b8830f229225844c28a6f141605943a6807c837b1294251928b05b210cc2f588c9085e1b9c0bf869e81cb015c241800d0e920ee41bd83b500ea200401f86dd06ea0784072800f0642073453d83af093610cc8fa81bd2292134a1d7c3750dba20041dc8057001a120c1bd83b503c201d4072800f007e0c840e68a7b0e920b641d780f3085e112c0de43af801a015c3a4880109060f7c4538a7314d229bc94583750dba0ee41bd83b503c201d4072800f007e0c840e68a7b05ba0cb420593232292162c2c282b123ea3a541b184530dce1d5c31b86790cda02c43a7845d1aee263c87e87710d3a01440a080c3126507366a58031114e03cc1ef8457093506f646488c70dce20d441f839b111e16f412380490f5e40ec35f869a81cb0ee41bd83b50dba078402b8483001a1d241968075100200fc129819101ca07341ef88a714de29a448a8d23075e) (ReplayFast.packedGroup 6 0x1da496586ab0de21bbc53796051d220d9447e84510586363a03cc1e105d2015e186807c805f024c01e848300ba00fc058804900ae1b741ba802f0dce01e435380911b5e1d3c355850f072a07843418b5328221a7a048c0790d4e00bc373809300ba00fc05886dd0c42223c0738b5327261a7a03cc02f0dce024c01e848301620ee4282805d007e094c36e837500f21d4c3108811111e229422e80e714d21bcc37a81e10d062d4c691875101de4e4c17980bd049608bc4be809107c6157c34f409192ba229453789150e9a3d2c534832d0bc23a4430082f515ce1dfc4958f3b069e05ac0a34079805e00f4058809300ae017401f86dd06ea36bc3a78079111e10bc07340799b5e38bc3ba84831182012428e83b90a0a0dd41cd883f2c5203cc03c88c708660e5426480e70ce206a40ed810100d20244257956c8353127c20582b880f30cb453e8a7b11fa352c8f78eaf166622a403980db068a27444e68107096621f417e823d0f4900be3ed8093007a120c46080b10a3a0ee4196850500ae017401f86dd06ea00bc30a888f0ce218841cd8775224e20fc3a788c514fa29ec47e8d4b006247bc7578b3300e6036c4c189d1139a113428786ab0d8e0d141a1810710fa178c17e823d03fe1e9414980790a01041e7a5898f2e621802017c093007a120c02e803f0162012436e837508ba00bc0f0868316a64ad40db81b9020e1a9c37c87570bb206a431080712e3601a417c8a7b162601d407941a9816201743418093007a120c1dc850500ae00fc36e8375085e449c1cd874f0bc20f3c226410781620174017803f06ea1b74049803d09060ee402b810710220e64217839b107e1152083c093007a120c02b86dd114a3b8c5348835107e348c102839a805f024c01e848300ba00fc058804900ae1b741ba802f0cfa3bdc3a98621102216f408381a9114a3b8c53488351a4608160aa8b1301e506a635381830d3e06a4007402f8126143c22e803d09060ee402e810f0dba11a43a7843f0bc21aac01785fd2ea20d1476d88a919f2082a0d9c5e108ba02ee447838e807b1b7402b81b31a6622f412f800d0e921d3c1b1803d111e024c310403d8dba00fc0d986cd00d20c8c46083631a66017402b80b1036a0124049837508ba039c2f082772d0a00f405d8205071328a41b9403d809216f40c196df001e00f46a243638dba06cc699803f00ba015c0588e2f00d21b3445e427781260ee419682b10d9e410c74a4205840a09da15cc6710092350c1c441b380ce0194058823b0dba06cc3658067007e017402b80b100920dd47668493117906d647784011d5639142ec8d328163024c05883630a1e1b7402b82b8831b060c2579285000e1a6c0da818c86c702c404980570dba0d8c1f183c910f216b21e4c0b101260d8c12f83e286c7024c058846d00ae00fc1b186cd0d9601a43e3901b07310dce14f94a50bd61a5cae2436386c600340588057007e1b741b980b10bda00343a480930e3a11b402b82b104c21f1c1cc878900be15f445e945314f603cc1ef9317000d0dce2f6871d0afa060c2ee88bd1a66107c2578593250a1ed49be84ec86c7024c38d42598d5a1aa4201811f136906ce02b88030db902c600680930772015c02e803f0dba1d240d980b1106a098441f839b04b21d4c24188110ff20a0c0aa80f3061f112c18742598fee1e24a2983c920364bba058c1b30e92024c241846d0772141402b805d007e1b741ba845b0d4e16b405883c90e9e1ad435980d706c609641b988c686c700fc02e805707921d3c049848308da0ee428286dd06ea29ec540803101e60e541b182b10dce1b0422e863b111227221b9c4830d6a141412984690896114407983730dce231453d8a7f1a963c6c5998419072a006c43d43c98cf2183480d8cfc86e71a9c1b1c373079102c63dd839b03c2120c1ba91ef102e29bc5388a691bb23c6c69188c5118e3204373843306c603cc058887b0616086c406849b00ca1182058c5c10a4e14943ab80b10cda18a422e425985e6231412c88c688b706cc049846d08b616b43a485cb0b8a024c1dc84832c5203cc02e86dd0e3a015c01f8375072a0ac400d8eef1fe658145378a7106c611442298dd9125a06ec1cb89e10a4e149427a86290a9611fe43e87e688b7024c1dc84830e9258a4079805d0dba06cc0f0846d00ae00fc1ba87bb0b5a0e6c22d82b100363bbc7f9960514e21b9c2198f1b10f60c2c24d880d0816086c2f284618d3612ec246421b8436091413c445b89061156b14844d872a03ca216c21b07b30914b5c43af8646102414f975c872b078416285eb072a1024b8d439583c20ba41be84af264601d4034437da9da003c37d869a858b157428c880683671b7402b80930772120c3a4850f007e017423481b3058905568dd92c10fee15742ab84af0bd6003c99181548643211c2ed431185e640342ed88c485a30b443978da51426284442388451a96348c8f788a5201a16e2168d0110d62281a162c1bf08b9082e179900d118a211416841bf88da1eec25a41b388da173c1968505021e185432086eb041616b41628cd90e62428c35581bf03660f8c5348995122247bc80d8f6f0f161e2405180db0a660824273894508a601a4067863911460d3a162c6eb0416284c5088d4b1a460c444b791ef05e63a1412588691fda035a105d0331db2)) (q (ReplayFast.packedGroup 6 0xb2c21341b3802a00bc0938693112a295c6478d230da206cc0d282a71c2a1b9c34f869b0ee606e20d9c15f002a00bc0938693112a295c6478d230da222ecb6481b3054e3854373869f03aa1a6a0d9c11d02a643a49b5869e82bf005401781270d26225452c89ad14ae1b442d682f907be0694468830d1ab622dc1358141036623446918c8f054e47d40af430d831205fc201861085f316b400a804d076e1b4445d88bd061a20a413587730d0a184439f84df0f0e1a6c2b1808d064e0a04696426b8d3e100c9b541a58da24c7c1868cdd22fa3afc00341278da2049c36087730d3d057e5d08b6b187a03e4ac496ba802b003400a846f0db2057c9bd81a482bf00340af85d309d2057c1358014854f2f541b18b7084d711bc36c8413095e1fcc17c415f802a104c468846f07be057c1a2832504d61e842b2889514ae298c6918c8f122e0a9c1e78bd516e246a460543cf9c2a369c0cc89d916c109ae0af8015082611bc36c826b064a0f3c4478fe2879f117c19cc3cf0c190c9600a832506710d8e5df8e7118150ce600a846f0db20ce217cc6d90c220be42c79334802b097c00680152d92038c2e98363080213a200ac00d04be0d8c00a84010b8d100e00390cf0d3d100636886750c19005612f80150b8d0fae0b581c6802b0d8c3688675002a0f3e3f987e30c1500563688dbb002a0d8c33a828501c60f4410e829b012a11940469587071d0d8e12f836287930d7410e835d04461b4a1b3cbb306ce3c521e1c7df221a23121d8ca571a4652ca1bdc6f7175d0d8e45e80150b590d7e22091f4802b218400a43398b5a09ae2378413104e139c1d88610849314a40e0c7d508d9069e07983df04c210ec50d89bf137a26b469182491195057e0e0889d034e0704368815f0cea0a141358325884610941e8426bad92038c1ae835904320eea0afc1a70ba60704368815f04d6038cb64841308de12bc3f9426b8da2426c308873f21d21a6a0e0c1a70ba6003427441a782de134c0af83990a060d14220826123ea177c53e8a7b150624546ec8fb719d609ac44e86d10506150422083b506b6117448780f91102042419c833706e2104c1ed82e7028211e422e80f90a0a18b415484ab064a07040d3435b87321ec425a426b82be0e6426985030882177c2a088c109d209ac12f88ba84d711041ef841309f203ca0afcb1f06b60444135893d103a00540af841308de048439b848086b72c7c6f380150dbe038c6ad9665117a139c1d8426b89a62c7c281844123ea29f45418915122e09ac44e83b506b61174487810908262a621adc12701c6356c69b426b9182140c1a2850f0dbe13a4079826b07be11bc50d858307690d3e22f860c868b078c5af80e106863864181835b1f0e18448748345001a04441a79393000d0d160f1834306062d7c1a2435b884615221a2c38306890d3e1ba81e306be0d0c44e8e19060603845af834f0706039c6f48a7b135a03cc82d83df08de3e6c36c81410c22136c1ad82191d050d7e209905a869f140c1a2cbcb0f962f021a1c37f2b3e140a0d2c25f113a5ac42748645266a163cb3a4079805e107403c88bc83031bcc0c041a1834a0682186c2f90ee6001c34f858126d50be630686110e7e160434d42ed8f12406c2738f8727b90b0e41780691f0e18340c488bc856703cc0848ef085630e6c15888ef0daa125c38b42b18d960ac41dc841d05da22f2158c6cb07361f6c00d800d02220acc53d8fb71eee15040038141295e0c1415883e30ed215a416180f30afa0bb6413838e858726b42828287051a40f417e83eb1f350ace00681110d963a54373869b0b0a15f486180f285630e6c36c887084ef09dc36c85b30b590a4e0888cdf1d6109de4138a928493097c1ef871d11821b9c375869b0d3e059c0a084e9083a34cc2c086110ee642940d9d69b07862eba0b5c25f02d606cc69988c9118e369c373869b095e52bc44781f6836706cc464420589ae443a0ffc25f117a5b244118153023a16d42f587188367097c37386eb0d361a7c0d981d503ee223cb1241f7a3ea30120eac25f2d9224f40be81b9a1d218420d9c25f117a1a7c34d81b32d9224f4412855d0aae1fc40a6817d02f61a14007861105da14b49fb82490f5d06ce2a096250072223c9d985df1809047e35d811f140905ae12f88c109d2059c37388c882cf22dc45d82d90d361a7c66e974482ab038c6b58c5f09ce137c0348083048a11c2058d32d0105024eb1987f306bd01e61ba808520b614a41c283b480e3101c0c1805da37617ac0fb403f906a098441f8155073500f62ab87f6805f024c0b78093007a120c058851d07720cb4282805d007e1b741ba802f0036098403c87530c421b3c447845d00e20f8c048850f1d0a075453d40918cfa1874447804903c20dec5a940718126017401f80b1007a01e4310888f08ba00bc367801b090601241dc832d0dba0dd40d98e9704ee263c748850f0dce29bc35381e10d0610c43ac85bb256a01c40b34079812600bc130801b056200f4241805d007e02c402486dd06ea38bc0d6874f01223fcc74a86ab14f6143c6a581e10d06331403c85bb256a4c8c22c82f8812338bc02483b90a0a024422e80e70bc207843418cc5085e1d4495a806907365c740c483cf0565024628e83b9065a14144478671073601f428781e10ea2015c0c582b880fb) (q (ReplayFast.packedGroup 6 0x140c0798f1514f6006c25a80cf9f6e033c7bb40f7812a16b4000817d003611b41f1845d0bc218ec49f84c308da117400083e30c7620e428180f31e2a29f448a800107c6042407b890f18be35ac1da858f098d05f604a800102961f445e08a1d1c7905364478f52819f150408f40958002025406785ac823f1b042c640cf8d821af4067869f079a040e0a99326819f0fa435e80bf117a1a6c20b8b4e812b000404a80cf0036134c22e83e308da18ec08885e1127e03de2f0811110720ee42818505005e1944463832d14fa29ec53f8a8319263d2c3a689151bb21a8478d8917239a0aec8fc8dad095a04142b98fe910f5033e4d3800102960254017889514ae348c3e88bc106be2f8a05fcd5b116206e204ac5ad07d20004209809508da1f5481c85290f8635ac00e8d5b02fa425a053c0f7076902562d683e90002104c69690390f86089c6b581d9212d023604a847680535a7c6669096802b2f2c614835f185d0006006808d005200042748e128003029c05f80010222023428780150772140c12f83390cce13a41da88bb071a069a05fc0010222140c05380f3087600541dc83e1011a143c014845d1b4e099c53d83b5135a17240a0825f08063c7a000c00d0001012e5d783e11c9a10d480291ad2039000600a808d0dba00a40258b9117aa029c5d4832f000202fc5e084e500721514248938b036206641ef8895127a0ec205fc04b014e2ea40468bc917aa005436e8659112a295c691825f005202342748e1302ce1b9c1e140a7811a21b4014404b814e00540468029038e13a40258e131dbe06b408640a7805200e4025c015011a1b7401487750bda071c2748edf05fe10ec025832f07c2000c05b83eb14fa29ec541874d1b0e26b448b8e4d06960aec1779433078202fc0f78215014e25dc4a480ce816f1f445ee404b802a023436e8b931736196468e83ea80530034014808d038d00a62d681030cc6005402583b90a0600a407983e10876097c30680bd016e1b9c3eb40b784be42f426b86630c1a0ce43d0869f02824fb405b885f029a332414e870e8207005402583b90a0600a407983e10876023428785ad01ce11743ef908b14fa0ed43a6867d002a0ee428180f307c2097c30680bd0f99012e08185ad0096198c12f860d0052062453e874d023e2f2c3d9888f1799047e00a86dd017a00a408f8f0b176a1ecc4478bb6823f0d845ce41038b5a012c12f90bd09ae198c306802906721e8400a808d111e1a7c0a093ed016e217c0a6829d0b8e3acc46892f507be20d474490cd1901012e00a808d0dba06c444a8a590052295c69189ad04be012a04cc5570409012e70a86e701320664a90869f08765a72014c5ad011a00a40d281b280530054046826b0e8630bc0818a63122e298477a85ad1816044404681b1184a2f545658015174e17b4450825f009607a45b881cb005210cc907811f0acd09ae04681a50b5a09ac04681b38cc6005412f81e9036509ae14d85ad04d62a0c48b8a811dea0234073850f002a0ee428185050bda228412f81e9076a15941c681cb005210cc2b380bf023d09ae04680e704d50a6e2d6808d002a097c0d281e90536198c0d9d0bd0366183214dc08d0b5a005436e81b10096225452b8d2304d70c6c014411f87e6047a0f4c5b3263e171a014c1a504be00540f4931f082e13842d986110ee600a421e41e984be171a0dcc15307ad012e12f80150b8e105498f84e1009506962748ca8823f1cb43c0811e83131b9c70a4163848a1eba0afc45f0ee6100c305412782a6100c308860b01be117a089c77307b503563e2832b112902be30584e1015e1dcc0d2409582a6356a046c00d02be049c33c86d1011a41c43d090bd01be135c06a81130da241c485e84d701aa037c3d080690cf20254643829d0ff21b04447869f29ba4fb2089c33900d24c7c14d83d50d8201842b1869a811b044c046801507720444281815f024e19e43688899012a02f406f80f32d920f441f082cb0f9a4bd40c489948227005404683b9065a117408886510a06057c0938679005e1b44269826123ea399453e89151b5a03ec8b584d323ea29ec6498fb70a0a0e643e48ceb05ce07d43d88632811b057c0468c9509f502360af81270cf21b4464a808d012a19e43688015113216cc30580df00d2135cb6482d501aa3dac1c781630cfd025665485b309fe4c82046c1270cf21b4419c801502be049c33c802f0da222642d9860b263e0b0c26b88bd02260b5c16680d5112a02542328a57011a348cac38c6f08f2288a0c4cd2311a5057e09386790da215d42d6412782be005401781890a06194408881b9024e11720dcc3b9065a0ed433a86d1121e268c48a899714fa47d4269909b017a02bc0f4834a831300540938188834b4c7c1619183117906260af81b90cca07540d28a56815f1dcc1358189082a00a4057426bad92359403180ae834b323c69181b902be19d4368801521361dcc003869f0aba1b9c37d800f034a385415341a5834a3ab20dcc15f0cea00540dc41d58c0a3aa20dcc6d10c16426c0d9c7730805057e00a815f0ca20444093801507720cb41da85030da2117413689a3122a26b453e91f509a616b449e881d07be069407983c1246e3c520afc015005e1b440938693112a295c6918c8f02be06cc49e881d034a0a9c70a87a90dce20d434f87f902fe) (ReplayFast.packedGroup 6 0x23401e4081a95e231c53e8d87112a1cf432b8080811b089c7ea80010d7a1b0434f8167199a40c400e401980da03dc00c806101b10066030844900c2319403094af0032025401e806d00021cf43dc8669173e55fc4638a7d122a361c6d6927f01de2da40248cc50119023e45e89510f150236360811f041e18d2030c88f0079006600c806c807b01b401e8059805e078c7ea8342807b01b438e8001007a140c08883e308ba194403080f302120164269806d103a044400083e30a06025435e859d07be018c23783b90b422d2c1da85f51fe21a0c0248121030a05fc09b8c490d3d018e2ec84e3034d01662f0850523ea016453e8a7b15060ee448a90fd0d42245c9598e7101fa03ec1da824f1faa259414b852880c301b407b865100020f8c08885030a0a01b438e84d300b200641dc4059a3ea2a0c48b85e114f61a8453e89150e9a0cb48fc8dad25ce09b4649898f205203ec12782ab0ed225944bf8171039e3d0c120403d80da000402c8061007a2f545fd8c0b23ca29644cb8bbf013a17d43398ba6807b0184468805900da000401e8a7d1b0e22540fe80630f72012a01ec06100da01643d48e15106a1b9c40e87f90d7a1674165803d040617d2031cbad066a02742fa8b9504120f847268d9b132a21bc69d406180da03dc02cc06d012a000402c8bc317aa44345e78bc523ca295c69187a923ea0fa421980bf011d016603680950e3a000403188d100b22b2c61e8bfb120e302c5df91e5066a296452b8a630f72324c3508c8f122e4acc7b98e7101f60994151896912f605c466d405991a2000404687b9009601643d4404b8eea29f453d8a830e9a24546c389ad122e22542bd91e50b4e27dc0258fd5172d016600088d1011a1ee441c8845108e018455f8c0517721c142f091e500120cd411d8a5914ae298c190898d02ca26b4647891712ba261419492b31ee6066c02c81f9052102365fa83b3175a47d43dc8a7d011a1f4c48a8b7b1faa5eba031c063089200040318bfb1816479452c89971a5218f448381b2839720f42d285f9045e0a8c4ea80fb1b3218a20d9c06d012a00045fd83e90d7a023c00c8d5b11622e9c09a815303ba063c05e8dbd212217fa031c00100c652bc39e87b9180655fc0f288c6831315dc1d34063812a01b400c87930e3a00040308063011905368fa8433017d023e2ce824d0f11018e35e80010882231c53e874d122a361c39a91e5112a15ec5b08b970c6e012497396bb198a08cc0778ff100c6054c0ee8137017a36f4104827b011e488c1ee408d954e2fd45f58b95065a110473288c70fa629f453d8a83122a361c649891704da5aec44a80fb0c321a84319826512d205c2030c3b3107221144239143180a5624892832d23ca002452c8a5714c608bc4cb8c8f122e25f4814826d25ce0c040dc40198d7a104c382808d08ee35c4af28ead104e360403080190ac61a72060c33305e901b605d84fb03120254000814d0396140c1f1845d01e617840608f1514fa06cc1ba83990a060004084802f03c60dfc4c781e90d0601243b08c87073602843fc87fd085614ec514806c8143023c13f8281044602820d9c1cb029a030422e800107c617841cc871d0a0603cc78a8a83122e29f448a843b0a0a0424732898f1c3e243c0fc87610eca03ec17a896702e21f24319417186260e440b896f08183072c22e8399029a062404a8835108a211c0608a7d036618c41dc8375122a00041f185e101e6140c08481e306fe07a44c7804925ea1d9c3b2808f020a09fc1198f3a8367117400083e30bc20e6448a8109131e387c3b381d88183062441a8503012a1af40608631077206cc0f4c1e32d860dfa060c847108a140c41d821112ca08bc48f80f3064210ec00083e30bc20e6428280950a3a1c740f489bd0af221bc23d81710652011c0e784cd01820bd4be341e9821203cc647833b131a387c0ecc7650209072e0a681cb2e9a00043e28bf1296e30040f588c68397053404a80010f8a2f2c5f88c01053207ac2f0863d108e21145da94b71796147438e883b042206ec4b289d710de0e0c19a91e523b6296452b8a631b3234a46478de3122e18a48e6890f2de211ea0dcc1f9048106ce64380d100ce5992053c3e308ba17842d380a6834f12bc2c9414d831205341c74189817613ec0c48001034e140c1f182610d9e117407985e11e2a29f4084898e834f062400087910f8a2f2c3948bb5180207ac78a418981760622067c0cf14f506260c48001034b069426983e30d9e11741dc81b314fa069a0d9c5e11961069e088865123e906969d687c517e218f436e889514ae348c00a41998826485c1ab83a5005106261c78477012a19fc7cc84130002062401492170792079c10c8069259a03ac2c7910e83130e94a0e804906ae4e040f382d701a6217c28484d505c905f640e817c812f104c6dd809701d9053635e814d03121bec3618a2101a2003c20b81531d5905f635e817d023d062642b885503121bec007403d903a00f4068817b0d3d053635e8189144205320c4c85710aa003c0ac869d095e1fc499040098dea03f400440d1990e03420a6c6bd0b1a12bc2ab931f00d212340a98d64812b0254000814d1ca216b20bec4af2cc9053604a85ad01ef207416286bd0b3a0df4257931e812b025468984d2812b02544d38110812b03dc04a8839029a))))) (q (q (q (ReplayFast.packedGroup 6 0x2fc48c41e5813e047c2a280b68373047c04f888f03ca00bc3448895037207a4104822503f506e652b8d23229632040dc41fb805e07ec0b58eb283f7225452c8997013e0d241ef81eb905a24f20f4c5f5013d07960008545025906e60b58b8e827f00ec33f409f813e00040dc87c5027e2ed408f802f0f72309c44781cf83624ecc83241238246097c3338338827f000404f81b902d61f1404f802f0cfe30a408f8c1b000204fc134864f112a295c6918e952766223c625413f80020eac206825f117a1f445ef80490b6620bc191813e837300d437440d18e1206d204fc09f0cfd02be000840d0402048436686cb00d20a7c80a83db090a090a04fc09f039e047c057868919e200de52b8d23006d027e0dc81cf013e047c057868919e2295c6918de30176069c64090b5106a03449e541d9a16a3b1c4cd833508960bea0dcc11f015e027c0e7868919e2295c0dc8de31a46069c64085af106a03420dcc1cf023e02bc3448cf114ae348c0dc41cf8002027c1cf80af02d6218a04fc11f015e1a24017889514ae348c04f8037013e02bc08f8689005e22545308ef514ae323c6918a59132e00041de82691912071405d82c8838b03b4017800108d2228474a8b6b17420cb42cc91d31d3a056c16081c384b2070a04fc0af023e1a240b580bb059200bc44a809f14ad06e64479528836b210434f8159001d06ce3e8851e81a300041cf841d02921b34a6b80d0834f54844d0409f9bc6348c58989a081371a6c34f809f013505ae09080010d9a1b2c6438069053e0e22090c001081a22f4b64811d0aba1fd42f58d9c815f047c090856f0362069c0178741111e144c52b8d2304be02bc0da4123823e54e40b8816b2a41048612f81210b5a047c0d9802f112a295c69181b50246097c0d9802f112a295c69181b51d6654a446288c9112a295c6f18c8f20ca52048f68bae836b198c447860d2a521dcc18f41b38002069c0a48186834f00043d08086824300040908aff1f0e05241c74121823e000401781a504be15f444a8a571a46048415040af8cc602bc30641a58002103412f81ff10125b220b5c44b02d505c651b8bb280d700040da917700d5047e0008a51071e19fc0ae811f01fe223c31b8001029605c42d3411f8002294408f4199883a4bc20c2c3ab085d05fe8618b8682fb36cc0004003800606e4763417180d606d20b3ce950c921b9c4214161972a17845cb411f8d7a00048bb811f000223bc0178001112a295c69187c5123213ba0aed1770001048674a91f50dce10cc34d96232599047e35e84fd000103fe00088ef0da22464371880314a245b416c92cd1a661fcc65b4001801a000207bc7970fd103364a6824b01fe1bb2012c3bb10b900668c48bf28003009400c84e902c20002046c7b1073500061c780cd000203dc00c80250fb613a40468503038e03cc21d8702819b000400c880a80030064274802502c200041c7408d9ad21b34365931f202d0006012801909d20584ba6808d0002033453e8d8718621e42066c88f019903de012801909d20802076c7a3152d033600c81c7011a1f146f58c00815b1c9c555408d804a0064274816100323222012c08d004a0e6c00d80190a06071c13084e909a602b406687bd0a5229ec7db830515023bd453e874d00020f8c3ba87690a1e141490f87bb08da03b404a80f302120acc146828705fa25cc10a80f70bde1a247ea8851069a0ee207bd27300e61aa479440ed8dde1bc404a80f302120a2c87e8884819b3c5407b40ad871e009644780ed15023bd453e8dd90e9a3d2c53d80ad0eea1e4c00c81c7011a134c130801b00020f8c28785030a0a10fc22e80e70bc2212493a92730c4a047c2f08fb70a0a282407d86a109561f9c43f876f05460994012824f146a036c2ff89410fb2145c066411f95023bd453f8f1b0b9e24fc43d81c50e6103de04a80f2815b1e4c00c81c7011a134c130801b00021b3c1cc87c701da29f453d8dd91f6e1f9c3f4888f07c6143c282843f08ba039c2f088490c4a271405681fb095503b604680190a1e071c2698eb10ff5033e32888c6811b0234632800100320234067878318621cf2067c08d18ca295c69180cf0032071c04694af09d23c5404a8fe4819f02341c7408f9786193c5e4408d80320004067808d17862f24327808f14fa361c44a87d30dba11f47ea8b76811f0064447808e811b223c046409787665912046c08d0032025a067c019011a223cba68097836228740e3836729823ac41bd408d911e0064274808d012b4c7425486cd1ab5023600c84e9011a1b34365931f117200040d2806905ae00040cc867e811b000404681a4811f071c88694c6811b006420985c680db0a7c07640618d7a1b040b3403da8d22efa00cc019022200f4036865100c20e6c41f8095077200bc19687bd0a52023440e88c70bea023c53e820907be266204ac06d012a207404b809c812b0064030839b0ca2044401e808d8036134c06791f48033006401e888f01ee057407b80191d660254036803d011a223c40e866900023dbc04785f502c21e241ef8f7f1166048426c8ff1030a047c3dc813797e62e7c8e98b68823f01241fa40f780da00f40be808d8032234401e806d0eea223c06c8253011a11240178eb3295e231c53e8a7b0e9a26b439d87b9179a2edc7328e4d07c22c3a046c09500da) (ReplayFast.packedGroup 6 0x4441dc8399007a057400d84d30d9e098407f845d076a03e419683e30b4e03242f089c511064b0c07b89fb1a7a06842259247248a0d2c15b8174807b000401e841d25e202ea021c00111de233201ec03d000223bc030403d801a02ec0028111007a0984269801b077200040178043111e0e6c3dd846d01460eac15886711c5e01a40ed82510316015a051c00507361da41f1832d0eea094c0888505076a028c079844b2186399453e8a7b047a1d344c78fb705fa35e418289731529028e002850f02220e6c1f183b50d121414000846911420ef40ff86e70e123a5416e8a7d14f62a043a68fb71dea35e4652830502b60ad40e14043800a02ec04a81be807b010c002803d013f04342d040438cfe00f6002803d02220ee4447839b071e207408680f3216a29f47a5874d00861c5c000809f1c5e20b2021c3e3076a1a24021403d800a04b4447839b000a1ec41cc4005801a001483f80af0002066401e4095825a06b201ec005007a41fa03fc095000210346ad88af03b6054c0c7403d800a11240178005174e047c090851b112a295c6f18a5f1e3629644d68bfb0002048c1d5807f187a0cb40578c2515961e4c09c851d1c5e0124447823b0e0220b439c85bd1816241c207816503b622f405a88010266022c0818bbf007a119c64986a10396126c185887b0b82173424c80a3091d040e08e85b5020504e600289a6824b137c0bd4123800a41fc08f8005184a2e9c5b8918d14b2265c694865d015e04845fd8d79041211245b88ba717f603243c6888f098208c2090c00500fe02bc0d689a680ff02bc002811f00fe0434a15407f824202bc0028ba7065a00bc08f8001025a146c44a8a59132e048c717807f03d5048e086812d1ca104860578005174e047c6128b710cba463452c8d29132e010c0968bfa815f00149fd409f80020eac40188bd0842125415c4005800a02bc0008035013e34b205fc0010742151c4138350813f001400080af006a027c0be8f52815f00bc05f8121024602bc53e8d870fa622543278b7a815f048c09080af269a3ac43e987b91a5e1e7a091c121023e0112090c0af005e02fc002809f023e000409081391c5e20b4091812514fa361c44a843f0c9e223c39e4125aa721b9c37581250ce21a7c34d8c911a1e094408082de824b30148618bae82470014000809f027238bc416804902420eac057802f017e047c206809504d215f43278d5b112a076c0a98a5914ae04940c789971a4602f40918ba11b7a0824140827d090e3f441a04139815e00bc05f8005013e047c00095a3112a295c691814d2a721b9c7a98139105a20a480d413987561a7c34d8c9128a613c40ed888f0aa24e4c09c414d813e02540a6882d115e406a0a6c0bf005e047cad1889514ae348c057809f0afa048c6894121815e00bc05f8005013e047c0008c1f024238bc416814d14ae348c0b881230af905363dc90c507c9048e0a680948243047c05b40af813e043405f8005023e02bc326407f80020f7c699834909c601fa086c81d0002048441686cb03f502be000810d1c5e02ba086c16b1ca102fe002809f04be31ac12f809f025a047c00280bf067218dc0178d1d024502fe12f857d0aea356c3338126815f20b40f24043819232946bc83df0365001604f811f03123f140af8689112a295c6918de3000a010c05780272a721bac05f888f24ca1f4c0bf40bf834e112c0fb4027800210740138863090a0f5c66681532b52356c416857c815f000420e8c1f02e247d4013843307ae02fc666857d2b5220b2021c00502be027c057809c800b047c0af868903123f1444a8a611dea295c6478d2314b2265c002810d03d2071402186eb0f3d010e0f4811f02be1a240c48fc5112a29644cb8a571a46323c5308ef5000a04340e286e7013e223c932809502061a9c457801900861a247e2889514b2265c6948ecf019243fc6bc41c59d2a07145fa41e9823e0624022410d82be062408f80050d123f1444a8a571bc629644cb809f000220740f4882d0d9607ec0d3818902be047c0028001013e20743448fc5112a29644cb81e9105a1b2c0fd888f021907ee1b9855d0a3107a649e812107be15fa0d9c93d04121a9c46a8e5282bf027c5af809f036607a40af803905121cea0afc1e90366047c22f825f02be18320f4c189013e097c86c8d2c837300e469641b3825a027a0c4c09f00020664129809f0eea047c0008469114200bc0dc81b101da07ec0d9889514b2295c69489971f6e348c0c481e90dd61bc43778e0f180a2d845f581f708a2430c41c80c9194a35e410881bb058225cc4f08259042a180c3b881ef0ad61fba0c4c1b1005e225452c89971a5203b45b28b9b17fe4c545f780c9194a35e48e791cb058206220d9c1fb023e06e40d8802f013e06b444a8a571a4606ca0fdc09f025a2074000901b02d620b472881e58e0224f2096c81d000236bc09641b9805e027c08f81b903ca223ca5781fb0d12225452b8d2303d21b9c0ff87b919022eda0ffc10303fe089441641ff812a040c457878a8207000420681030d3d07a6017889514c23bd452b8c8f1a4629644cb81e9000107ee447809f0a8a3d4a0f4d5391626071413441e5823e2e6c1968b650372307c017809f000207943448bef112a334c52c8a571a52265c6918e9d02e247d410484330f161e3426086030d4e)) (q (ReplayFast.packedGroup 6 0x2f12047c64f011e2e540938aa717e60fdc22086950f32055a0e6cbad01ee18fc5d741cb82da01a20dfc16d037d070e0188a59112a291c32c8be903862f820dfc6c500d1068e4088031061e156c370844b134629ec17593712a861caa04ec55f046a1f74683800f0bd63a9a000c09f0732000428183b9027231fc5348d230c42044444780e71bd1000604f81110a1e0ee41cc81390a0a02542f681e501ce117433f85ad10221f1c0df80f30396134c36780011d620a4c0f886af0d6229ec2f38a271a96068c7c5805b00e6273c04e81cc8397188409c83991022039c08881cb013207a453d8d4b114e22941ef86a7036a40640958d070aba33b411541e9919223146598433106a3e7401f80990fea371c11541e5813e0d6a0e5c24710ae115c15291c2838b0de47c18210838700c44d1855b0f323b1a0dfc6e102710006000868c8367000418b41a780021c2a0d2c0010dfd068e000821e83430004309419b8002170a0ccc001168d062e000826e831300043724183800224da0bfc0010f3505f6000876282e300049e6416b80024ff20afc0012a5d057600091b882b70004563414f800214c20a6c0011875052600084c882730004241413380022f4a096c0011749049e0008bf88247000461a41218002308a08fc001188504560008be682270004604410d800220ca081c001185903fe000882a81fb00045c540f780022ef206fc55f01be06d425782a51fdd037e2af869a813f0e3c01ec00d27f64e7c06a803d0f8a2adc60d888f01be06c460088950e1a296452b8d8710d2352c6918f93114a47bc35780d7062100f633f80d5273e025401e87c50b5a03f45da8031013e29ec07b40fd8002025404c86750abe08d40658d071e9a10dc08a84eb154a0b6414f82d305ae044c2ae85a8813f02ec3e28ab70cfe03549cf879300624b544df8a5914de027c3a680b5179503de2af880110d2032ca75403d8cfe4e7c3e2888f01ee29f453d8d871a96027c01e40f7800202549cf80d50cfe1f14394888f180230a49fe855f1d2a47d44f186e70dea13bc1de869b0a8203dc52c8d4b1f6e1f9c3f5877123de05d207bc09f0029037e44793b281ab000417140cb846a03060c18d6c817f2f2422082be814b1a4c196810f017e0fdc63e894323e629bc53480a5122a348c2208de9118e35fc0d1861b055902feace8bc0816b110402740af800230245b7826f1cde3f32051c5570ffd027e06a80910b5902761068779067e122c4e24091812a0eac0484095812a1884017800d012a04441f183b90732027c53d809d14de1d344d18505111e11742f089e3065a47c4179898f04961de4060409d8002120c2828eaf013a223c22e8f9113c6158204fc001090614146a589971d5e3e2c5998073111e11742f0832d138a0e043bc8332813b3e2c59980d6812b1e44006838f00021e3c01787c5185a30bc21c8079013a479404a409d800230b455b8a5914ae352c69191ef16660bcc06b8331012b223c600408d80020444287848301ce0d5203fc0010906143c35580e71972117203cc3ff0d6a032c4564061912a295c6f18d231432054202fc0570a422f1202bcde3191e348c2f088591e1a286406b814f0495010e34d8557091900f60008bcb185a2bcc63e40279e1a0a52002d11b05d10006000800514a2015a002c027007a015c002805e804f010c02b8027021a0272013c0050086015c030811107c600f42948001004e03cc3de87d5073611b4382823b111e019422e80e7087e57d42f08e0b0769009e002805700861b6c05f802680d71a2401a95a28087015c0028043007a017e29487bd0faa21aa021c00d00ae010c00284d30222015c1dc802f00f2001401e8529111e213a02bc03d0cfd010e002809f007b00140b78043007a001422e800100be0f8c2f0805709a60984035839b02fa0ee40178a5100f30cb4002845d07c6178446087750a0a143c073843f1d62212453e8a7b1a46010407e80fb01f243f44d686a10cee1aa435683b5017a123c079807f047101ae01e8005000229443b480e7056641d4708836880af001402f83e300861dd401e845d000222848a0881d0a1e039c3c48f6f00ae150c82f80ef076a14540b5867a80bf010c01e8005025a134c04a846d0f760e6c0be802f04c2006c00080ff04be0bb4287805f1ab6173c53e8a7f024e245478d80f306723b1c43d845f04660c2c1d580df075a09e2030c0050db5010e0028399008600140464043800a05bc0028399008616b4030801b09a61b3c035851d0a1e00f422e800104c23ac453e8a7b144e24546ec8fb70c921fa403c83ab009209dc33e861d062a01a426083231f821e1203cc03d01ce1e4c22e8505000215941da80f91d3e3f342f4825f0956052403c81f524de0ee2035c005007a1174000816f07c6178428788c110920a4c07c83b900760ed2030c5ad000a010c000888b0222018403583ab009209dc33e861d190e01a4b6f81af0f5a14f2035c50f007a117400083b501f2097c0d280790cd603ca030c0431116001408885ad007a039c287879307321174282800107c6178402b854320be03ec1da803b077200bc196816b01e63794225844714fa29ec3b3876505ea24544d6826512f63b1c4af800305ce066a02bc03d000a143c22e816b1bb2333c0794043808616b4341806a80870014021802f1116) (q (ReplayFast.packedGroup 6 0x4c2878139003e0f8c3558111073620fc0a48001077238bc2ad80f300ea15a440a80692c0a076c21981a880eb004c09c85050772044428780010736007c1f1832d107e156c0798e2f0a3a01e41d5810f0d560524234807514d2348c46288c7007a10cc06b81a9102e0ff40ed807d136201a408084d30412347a03ac0790d5620fc8f78225226a01cc439803d14fa245403a85331b4a1bbc108823f08a20daa03ac6f1032e0b4201ed00d05e636d4125401f80260e6c000879d0e2d004e006802f003e0334009803d003e047c096815b015e1e4c129832d0136044c06f817d024e22548ed800914b2295c4cb8d23191e3c34179824b00f625fc00180f7022e053403a819b031607cc1204117865a324c3b882a304822b7a06fc01f002600ce01c8022803f00bc00f9113003e41fc00f8d2d003e004c01e809b007215ec52c8a571a96265c6918c8f00422834179879f13c6092c1128f40803f026c0d2801f174e2e5c5ab825b14ae348c4f18a611b26378c6478a591f6e352c694864b152e004c01e8253015e1c743c9846905e63e4407c954300f608bc0dd8b8f12fe278408b8b9309ea00cc65f836f086608cc1208fd903f207d479291db1cb61b9c5ca80df1741045e17989e31f2208444b2891b01f2147401c8047172a0464b2c8a16803f0694009803d003e04d44d3401f834a026c00980af003e045c0ba809d023505d6349889514ae323c6918a0d065a29646a591ef1f6e265c0f480ed0fa22d745ec8be30e8a03e413680c513c6201474a8eef0a9e49bc0fa8174822f1a4c0f482fe803f004c057803d04a61c74234851d0072169c076889514b2295c5308d4b1a46364c8f7811704d208945998eaf12ce007c50b8e6303fe2d8208bc5a703d22eb4a4093db022d06960d28013007a02bc0c290b0834b004c01e80af030a269c04d81a48367035c19041a5802600f4057818502e2052c10680ed112a296452b8d4b1a460bfc13482250fa207fc5ec41718756157c2b8821b0646355a090d65900c1046e32a889514b2352c8f78a611b26295c691899701da02bc38e846904a61f445ae8bd70d160cb406282251666259c00f8a17023502be00680ae816f07b412040af802600bc01e80b7024204b423481a1013606c40898171112a295c5308d23191e378c4b78ef523920bcc462822f106a27540d28115042640cc105810f015d069608987930a3a00e409381b31b324492066c7d301f902de006802f013606c40d0801308d200f444a80b717362e5c31f8b95007242c205bc09b036222545308d9314ae323c6918a59132e352c009803d034211a405b8d19019a2d945ff91ef065a0bcc50689e3018a04ec125896b044a035c50b8bef102a490c01c88a5017a117c40940cd836222545308d931a32295c6478d2314b2352c0d281a0816f026c0d080b7008a06c444a8a59132e008452b8c8f1a46073452c40b7821e033405b809b0362225452c89970342008452b8c8f1a4607366a581a4819b026c0d8889514ae348c52c89971a96004c01e81a108d200e40e68269004203345ff822503ff0bcc19840cd813606c444a8a59132e004c01e802108d2068401c81cd04d2295c6478d231a9634a431f86ab044a472435b9111019906961798a0d23de404409bd1c9049644e406b409b911e004a011c7d10229004e091802f18ba03640d2809f0f720cb409b80130136300c10f802303fe1bd4379822b04621f8440b83fd124247cc31b8747074602f402491e0826f01e409b4231813e216409b422b85e6114453e89151b0e5aec30d889480470cb40098c03295e01d45b485bf14ae323c65f8433004507fe04f81ff026f3d4c9bf8bf2804720d4a578ea71f3a003c14f82e8804300840118dbc8137026c06c412f88120dcc7dd848c81371ee4196800d186e2aec04f81a50e3a11a4129812f01362da409b8bf30cae03241ff927f14b2295c5308d4b1a46364c112891d12ce285c08d87d1008d04be3dc821f013e06941d5866d025e005c7a24225a3de2ccc75780d6843f1cec10f87b9176e004c601803103d2112c37089a30c365aea10fc615034a1c7400687b9186e07ac5db400f846a1f74007409b8abe279404d4215827608bc4b5891f03a23a6a0f0c55f13ca3d4a03ac3ab03c20e54410914905d2102c03a40178756005a107c6f5089e2322097c6c103c2157c09782350eae1a6c3d385ab001d070e006811e834b069406c800d0e761e0c0d082152242070c107889514b2295c6a58d23202247bc8e487b905e6403489c87e0842b036400681230e761e0c234810f03860684017820f01da225452c8a5714c2352c6918ef52022085413491350d56205435b91ef05e60b6a10ac02f013e3bdc7a9420f813e18dc3278269224e3d4a0e1cc5d024606840e190bf0ab62eca0e1c02f038607a47f241c3834200bc04f86370c9e1964107912703862eaa107c77b1f8e156a091c7b90245073652c8031039a2eca106c14b03d1080e3a68d87069a22541dc420197862a9c29041ff9e4a47920fdc69f0d36054c42d41f784b6295c647954283e3352c7db88a5111a1f9a05ac1f1112a55fc15f84b10e9a17dc05a92211c4907c60918abb1b0e14820f5c03114f6268c197844b0ab647c4178850683d300c469a41e58f821efc5bc409b8abe1984360809a811b02341f141578c7e) (ReplayFast.packedGroup 6 0x1b746a589971c4a31f48f7881510d200c4009802b002e00046a58c7d10ea1b744cb802123de389444a8a5714c6361c48b82010e42017a018c02107ee11041bb871102e617dc170402b801a00ac00086dd013e000c01c89a68057004c00086dd013e000c01c80170fa22a8c19684410a4212e46c38209112a1e2c40080a4802f000419686dd013e000c3e88bc100722f0c03c8a9f001a2f540098bc503fa479452c8a571a9647bc02b4013911e000e00680010006004c09c85050772140c323839b0222188441f86dd0ca20cb41e584b10d2a293c2ad88c7236a12e42f9823309a603cc67a86a704120f8c1da96b90ae1004e22480170026000436e812318ba027c3ba87b9157602d45f9401780023192009c0010dba027c0f080038002068400181390a0a0ee428186470736188441f86dd0ca20f2c25888c7236a02f42f98cf50d4e0f8c1da9071107e143c09c80010c8e140c1dc845d01ce1eec74287cf08da29ec5408a830d4e00ac6a58ef5122e212c1da887718f9000e3c181a100021b7462e81230006023c44a80ed1b0e148463240038342000436e8c5d002606c4001889501da295c6c380bf1a462cfa009c0010dba027c3ce8f528007000436e81b1112a29646a591ef14ae348c5ff8aab178a40442218445026d0006017800d0026005c1f180010a5200fc22e81110006098401883bd09a60ee409c803d0dea1bcc196823700f201f201ec013007e117400b83e30bc20444001826100620ef426983b90a0a04e474a8ff314fa29ec35a86b3122a352c8f7807301b6256c19680470d4243f42fb826501f602cc1b6819d028d005e00980010a52005c01e803903810006009803f08ba000400b803d0222000c1308031077a134c09c86fd07721414196804107c6178403c805d08da18ec49f80470dea01f4179845114fa29ecb0289151bb243f46a586a10d6647bc256407d8bc20cb4282813904962574112814714de29d487e898f0ee20414072405d82720cb41f1807904a611743ba87930e3a1414234851d030a0ed42d380c901f2011c37a86f300ba29f44aa89150dda085202ec1c514661f62023cff30d661552020c71d002617b401c81710abe11b434980410dce1a6c0fd903b0b6e15640b1848c80830ed413084d302721bf41dc85051d2a3fcc13a8a7d14f60ff46ec8fb705ee0aa42b6847e807f223c00b4031802600fc0884003807a005c0008003003e4c8c01882c500b900c600f932310424524174807e8007004c020845d002e1e4c08883b9027216840798253065e00c44d18a7b041e46044f1807b027625fc4b086e11336000c0ec861f2825010601e80010e3a004c08883b90272185402081eb01e500f60098505027219fc04a80010222005c1dc85ad0e3a0e6404883b5034603cc19687c70af21e4c234888f0abe027422e84d304c21b3c07c803d13c623147c881c502ce246c4b28a3b008e25543a68915131e03140e88617023100f61968a7d14f624544c78fb719261bb493785e919d607d4319401780260e6c00b8716803f179440f84af058a0df200bc0130772044401e83e3002e04e400f86fd09a60e6c3b4845d0bc2141409c832d00f2451c3378e9120ea29ec53786b30dea1bcc0e28886803f004c1dc8111007a0f8c00b807d01e60e6c3108001003e0e4a031c5e500c5007e00f82e900c64c8c034807f82a63ab40074063903e018a03ec45d0736141409c832f00620fb453d820f2302278c18e8a6f0e9a19bc1a5876b0eda030c02840418d8201d403385191042155c2ae85eb025d005e009839b07260104009803d07c60e6c3108001077204e400b83b500fe1bf426987690192094c30a8111107e1c74282813908d21b0419681f100f201f48f989a3145a290c53d83fd01ea23141cb859b0b46031c20c8d8f13221acc11e82fd1d2101fe00f807480fb08fc2288e6480eb1b0438f4017802600f41cd8001002e1c5a020c01302220e6c41f803f877204e42ad80f2807b0004009862107364dfc38b401f90420eba000c0130a1e04e401e83e30d5600043ba811107721414234801f08ba039c21f832d00fe050c03c804108a2114c10582d11db60ff4163401f911e007a01ec01f0002004c01c846d0986004c2878001003e00e423685cf02220ee4282813908d2223c22e80e70b220cb401e8e8514fa29ec54089151bb2352c77a901123de1cc485181970a6603e40c086ed060d00f600983b90002007c44780e702720444287845d0dc203cc01c859108da20d4130842d205e4c8c01e83b508be03e401f8cd9142a284448a8dd91ae624bc937403f84c21a9c3069165007e368c8a4403d80260ee409c81110dc203cc2e7850508d2043c01e8cd905a2284c5088d4b1a464044105403d84c21a9c01f914903b61cca00fc0130736007c1c9402b8d4e31aa00fc01302220e6c41f80010eea143c1dc8139003e117407387bb1d0a11b453d803101e600ac1f18ef7051236bc8a4840b02a605b408e869f0aba1fd48d9812a80571aac25b401f84a6004c00f83e300ea0ed4344801307361eec09c83b90a1e1aac064832d115a0ff403c8111073620fc00087750a0a00f440a8b331dc6581453786f10dde11447a588fd040606ec31791110056275c25983650f4900f606b80db007a273453e8f4b020e180c2f184d080eb004c1cd87170756)))) (q (q (ReplayFast.packedGroup 6 0xdc00b802b012229bc6c388951a5a11d434740918122023c01b8017005655240af86a70126225452b8d23012f1f4471e4089800200dc00b88010111024e0008637255e1a3a048c001006e024c400914901c605b4308860d0f0e18dc0484093800200dc00b8088811f00dc00b80611a59022eafa8000811335ac696407d80022c5c8a4406b813601aa03cc00121060f4c0e5861080d700043c589111a6e1e54110808302da223cafa834e80c327d40004037802e16b2019c895111e052a010c55f2a7d005e006802b006600e401b807900d615ec52b8d23002e29646a5815f1a52015caa480970d6a00841e1807d034e228ca21863d1aee1bd4030407d80f200ac0198039006e01ac2bd8a571a4629646948057002e352caa4815f012e1ad403e4081800220040c1878b09c61364114822102f601a2035c001002e00cc01b802b1ad63f5446888010d1e22544908a5914ae3de46a58d2323ea057a00bc001005600cc3ca8039006e223c46880170af6296452b8d291a96348c647805700d620048a4816500fb008472790d080d7000401987890f16138c26c822100d229040bd81651d0600840778e7c804300ac0198039177e023c0104017800200dc015803311a2223c01c8d6b1faa20048a4868f02ca225452c8a571a52352c6918c8f00ae098c153871d1afe00841798017041e0abcbd74033801a00dc0198af300f201ac03b8a591a9651cc0af940f011201f47bc406b800200dc019807900d60c0c33f406b83aa296452b8d4b1a46057ca0794230f5100ce019807900ee0204035867e810300cc03c803700ee29646a5974b1c9e5d3203bcc85112901ae735880100f200cc01b814f0056296452b8d4b191e51cc35380650e3a01dc03582a680ef00043418049074a028409e87f903ae341a019c67f000200ac04c888f006e0c0c0ea8a591a9651cc3538077010200ca010c03717522eb45d793db1e8e0082044c1fd1c9e023a032c7910d56015201bc00d000200dc015808900ca03fc29b8035011501960008089006e00ac03285371042207cafa808b911e41fc0158691112a29846c98d1914ae348c52c8d4b0f3e42e410787d313c60c745bd40658002022401580350d22225452b807900ca1c74ba584fb00d71f1400b81f716cd00de000808900d6024c01580370f121e2c27184d9045208840348a4102f63a0c4478faf0216022c63786a4806f00ac348803711290226000802b0072223c03b86750abe349c01983d10cfe00041cf8245042d01de0d087c5039e2ed2035c0010056024c03585370f121e2c3ca84e309b20884034921d111e05ec5208e831f5e042c0db81ab0d3e022435f934502921282035c67f0056024c04e888f00ca00041cf802b00d65c84174406b80d6019c0c6406b80020e7c90e835700d60864111822c80cb00ac348889514c2364c68c8a571a4616c403b8064813b000401580390136021c33f409b80ce1b140c640938126025600087890d021e2a049c13f000102466ee8920811f26ec5d64081800200e41228219086e081c14e825c80ff4fcc5df407d924205e444a8a591a52015c52b8d231f6e352c03e8e4f07de2f145e1820f0bc2054495d884d0516153a03ecd2317522eb45d78bb5107659840134077912a296403b81f7184a30bc5fd8199120e3ea203cc88f005501de0d8889514ae323c6918a591a96302c5ff8c0113ee206c8ea968f215a112c8de80d7103101965b88b651bca2d82015c00d00550176980800080570004015838f0f72062431b80d91ea6449c0c9804197e6195c5b4403f9ad60002015c123089201741c7802b00ee1794032803e805700047f2802b00ba1c741c781e10082487497840418af6296452b8d291a96348c647801700ae01041078f0d063901de1c78fe500ba07847a98001006a112c040406b8002155c049403f807e12bc03591492ad901ae04586c3078a1a72030cffb063a2fd202fd15f000101760158fe50362225452b8d2308964fda02bc0ad154d013e000855f03be106c071818f0c22353c092402b8c2a3f941c78f530f3a013c38e801714ae22543dc802a809f000439e878300d639e43558a5914ae298435b8d291a96348c77a8d59098a0c72023c1e5032901065f98ea12e2100fe0339149095e4a1201ec357000100ce0008675050900c635a865a805f2ffc21f8bef135e048200bc44b066a348c6478017162500ae0008bf32b7e195c01a8b68802f46f46bf91f1072d004e1c382110171000e19e8001805e005c0b780310eea005c009845d1182000428183b90a0a04e400187930ca212c415f874d122a013c8fc89bf137a352c6918c7d1c4a47bc4f18443005500c600b801308ba000428183b90a0a04e40018793073215e463f8a6f14d21d34691883b13c6110c117897d0d2a02dc974402b902a05dc1e34017805e005c0068ba700022e440968a9700064e7c3e88b9300722e540098b9702c2479431e8a5914ae3d1c6a58d231dba00862218060802f005c0e180170fa6008409380010dba004c08991e514ae323c6918133224a47e4001879313c6110c9739205045d008600b80010dba027c0198002802f000436e80170056004c01087d3001a0fdc5fd8c0b0c7a479412b9125065a248452c8079132e01dc9744021802e000436e8021137e29ec22088c710de47ea010c0170002) (ReplayFast.packedGroup 6 0xc0108691002e00d4447801300661b9c02186a70bca0ba445280e500da0a7c059880129521192019cde91301009e0108017008200ca012c0170042223c01a85ad00060094013809903aa03ac0418a591d06352c7d788a50d4e010a032c3370fd9017e00b80b90006033402ac8530185011e75683d71b021a7a010c00d0246011c010838f01b202bc39e8f5300ee000c00b80650126015435385e50d7e039407b8029017a017c75484c11bad015600b80af0006026c072805501ed026e27180da81270e3c00b8075823a01d40c340218f720082032c38f01b202bc023873d00061e0c34486ab00ca22547208f1d14b20f7c4008d29018a1a1c02f4055999a015203bc38f002e037406c4047871e011c03b8f53035a036203bc077071d011e1c7801701ba011c3ce8186812306dc02540798122182403c40658006078c001801701ba3f1202bcd2317ea562417981d3066100260018d191a462f0c5e78b5b178a3c34b2c8009038a04c44b288a7142e0f7c0329242805f223c001868f002e01dc03f83bb00ae004c00f82e901ca01a40a980548027000c5308d931a323bd452b8d2314b2352c6948d870126110c7a3802f2392111400981c9026d024e04d8bc280ff02bc01f881f229203940a980fb1d5a001a03bc0170006046405f80c9003901b6072838a80cf1b142a9869a80cb02f400e405780ce02dc0714019803201c40078dc705d2024c2f540559d5a03c434f4041803201c4068880125c500d605683d88067005c001801900e2200445286a70d5606d400789af0dce53e452d8b64805702e4052813301120014362813d0162181c2a98593097e081434d852b00fd009e0428070804b200401280712376056400386c502da03940368068800f06d40038d81095e041a009c1450025008600180408033115c152812a800b044c09a4003800603543e9803701f9000e0158003006a005c01080050cfe34b43cf80590ca6296452b8d291a96348c02b80331002229445386a707be00648a487d316ee2dec5b98027170d00ce3c4878b09c602dc07282e900d200660a980c703ba063a002c0030042003400c802b006a005c050805d0b5a025c341804900ee03d452c8a571a96348c00288a50d4e1f1423180152b4a1b9c0214005900205ac01280cb02b25c74002401980320e3a015c88f0176006601b80d880070064001888f006a00340e3802b0fa600dc01940038056006401a800300aa22945378d87111e027202ac02b0f8a4ec2001c035001a071c00b802b00320154012819100ca223c01580350f22000c04ec09700ed000e0d8803514b2295c5308a63013634a46918c8f1dea245c23584c500050246362816d01ee02dc034402b8056005c0488d2c805700d4050805d024e16b2012c801018205aa00cc025003200d400681c70056194c62d8a570136348c22093f68057003401b8035038e009400c94d32e3e38342359058804b00640d88035002e0094acf889514ae348c0068091038e4fdcb13957f0f765a62012c12f0055006601a800d038e043c01286150f06027400c89db0c9e30c43558a5914ae298c35b8d291a46323c48b8d7f0005043e01b838e804b0e3c0978ef7151d000e08783830882231c001816880030094000407180e20002058c0b1000102a60aa8000803b00740004003800602a209ec481000104d6138800082670ea4000412f88ea0002096c549000104ae8ec800082531c540004127859e0002092c547000104860948000823f1224000411d8f2a000208dc353000104663f280008107020c000411786120002069c0d300010216042800082272bfc000403b80760002083d60b0001040e58b8000820310a400040ffad860002016c003005903eea41800081ef519c00040f5a7020002076d21d0001039694e800081c74a7c00040e1aaa6000206fcfcf00010376708800081b7317c00040cd9a8e0002064c0e30001031e06e8000818b0d7400040c386b2000205fc411000102e62038000816f08a400040b584420002059c223000102be1138000815b086400040a5873e0002050c3a50001027e1d080008057000401a802a813b11044ed402180420002013c3f90012009a019c03316f9026e0ab8bc881230004070867d2d62183c0b686c509ae01a4a33821d01d610a2047c6c10d3500d60008017080e023c8b38034811f19fc0478000802f005c048959f0002005c1ba9301002e024404bc7c51d1d024600b80911f8a00040488035806a34b2049c8550aba2992048c017012201843e294648123000401d80610b59023e01d85ac810f0004042809b010d0226043800080ff00042c485870c89012e4618000806f3f54000403396ee2e042358b7a80570b3c7f14017801a005a011c0011ad602140494017802e008c00b802b006600e4093811f01ee1e4c0ae8037026601fc447804a80ff000401c8127230247d478a8d7f029a20d43ca888f205e044c03491e5001237940b28a5914ae298c190807b135a323c48b895d12fe3b1c738830103b100de0008537019900ce00b87c50205005e006802b002e00dc048803314ae348c52c8d4b011e053c044809d114a01fc3538097111e3854373869b000212bcbbf94530eb61d54841968908090276047801704c6568c7154093800235ac62f847502fe163c026806902aa0b6400e40918002)) (q (ReplayFast.packedGroup 6 0x6e33f8003003203cc00d85ad000e029405c803b00aa047a00dc01100060064079888f003619fa00cc007000a0024007800300260044367839902220984861844b14f60efcb0285df1a963edc2b6940f103633ac1f88073051a122c3fd4013800e000c269400f800e001400186fc800f003400181110032003c0098007103e4524072806d02a63ab41ed8d810fea1a92003c0110006001c1f18013001e00ac08880190a0603048dd8159004a11b4013801f01e203942328d65053e0082013c003000a117428780e71bd61aaca4640258022003c060815900261e2408e878b09c6136403480b5012201b2003c00f0026001c40f914901ca05b408140078006004400780130222006406091bb02b2001c36280788033004400180050056003c05c801300e20064400881f2292208428780e700da054c045843308b217ac6b2810b0aba012c6b9851120d629a489a83e2801f00340028009000603cc009800f0a520444084844b004a140c1a183e7063239ec11b8347138226fc4de8283122a352c4d68d2326364acc8db8f9b1afe47c40778233028202ac18e811700a20f8c25380831d0500960088003004a04440798013001e14a4447845d004e11b401783e30bc218ec49f8029122a3f0c1da8031103e208404540319ace004a017c013009e0462013c0030022004c00785290072018c08e83e3011617841da868f070a382caa186f3122a00a2012c0050006143c08880f3004a11b401383e30d5600ac22e80e7234a3792015c88f0021009e008801300d6207c8a480ed02da01f2012c011000600140098039111e0f8c22e913f1bc900861748042802719fc007c00d001e018403f8003000a003c030850301e60f9c088802704a6229c788936f1d7629bc5348847108a067c48a8d23135604ec03d896112fe01640ec400f8b5a001400880030222009c447845d00261944015803500420f8c0129605118e1a9c3558a7d0086143c6ec86e70df6417c683800f076900960088003002e009c08880130ca200ac01a802107c6140c447845d0732094c41a8847108a00bc48a8dd9001e029c1da81e300f603e4487806506e1003e0088003004e00d401083e30a06223c08880490142003c5348a731a463bd46f480250dce1a0c02185e505d201b40d7971d2729003e0028003002202840248027226a229428786a7001e3a9c1238b3a805f00140048a6f14fa3b74b308b331f2206ca010c0110132020c0758021020206fa015c005000600440098503111e11741cc802701e6042456783e71e223aec5378a69106a039c48a89ab121e0f041da82830092028407f87ff0146329c3fc80f5095e034c096810c802700440018005111e1174013803b076a03e400980190036143c1f191351fee150a009c0030022005c002888f08ba00ec1da80f90a3a0e6412980f3010e04241f186910bc200ac6408a7d14f63d2c6ec898f1a96491c3148d9913a2014c009402b800611741f185e1076a03e41cc8847108a00a448a8dd9131e3cec053806f15cd00a6002800914de29f47c8831c804f00140018801102200fc1cc40178f260046015800d000a000c1cd84d3106e1da437e802907c6009c28181110ca2004406796050a4603cc53e86a70d561504287808f002e2204337402b80560e3c01f8801001a0014001838f00520f8c013850307360444328883f2c0a3c4435580f300ea143a014c00307360e4c1c7802909ca036a015c0030e2500a6001871a804f000c1cd862100c20e4a012c00500060f8c28786ab02221174073808d087e11ca010c0030ca2044401080eb008d008600283df01ca3bf437380670919006e042802a802f000c00280090ed2140c1f183bd022219440679605286229ec35986b5066e352c7db88a70fd20f7c1fc828300e609542324015800a002435986b501ad004600180050222006c0088f108027000c0028009073200c440d80728013000c28240058272000e00b8003000a03543e987d101fa045401f80af01b6004c2c7801501ed00160068003000a00a41ce8021004a1a3c44a8a611b26346452b8de31a4629646a58d291b0e00cc0138017111e01743cf8f0d005e2a6c2f08a190012015c000829507be203c45340298042222c001800500423f1400b80b90066223c3cf80290032010402e885900990176002907e809b000c002802500423f14347892108d2005c1de8033112a29646a58d292cb229846c98d19005a0af42f08a9b14ae378c6918a5f1e3634b428e8f0d14321f4c5c381c5107201164f38ea28083005c0028d2d004a200404081e70f1500ce01380051e8100a6002879f00063f1401080250d1e225452c8027008a2a6c7a04027804a00140dc8020804b19fc002c00d0042000c00b80050d1e0374057803f01b63aa4400858f14b2039407b8d4b114a1a9c0098ccd008d005607284d9002a05fc0144015802e02bc010803f01b6163c07b805d085a046a009c017015e008401f80db0b1e03dc0018039009a02a2002c0210006004c0028691004a025c00a8894804b001400980a500bd001600980050042000c44781d5002b295c69187c5002900162d68021002e02e40898133014a047c04480df000a0f4404181490a1208149c2854d04e606f2009c02100060094348879119e2296452b8d4b1bc6009c04b84fb14ae378c6918a591a96) (q (ReplayFast.packedGroup 4 0x14a401b8047199a0072000c013000a005c0018007001e0024281811104c219440678a7b1a963fec1fc960500220f8c00a8a350d56143c1ef8f1101e62a0c48b8a7f1e361a9c0a7800b0eea147402c87d904a60c64000887b08f61a0c2e08c528023001c0088003001600e4236802309850026001800b0036037429487d5000e003c009801700060044005801b111e117400c83e30bc202e40888261001229bc5388a691bb224b469182f313c63e4446381bb0866275c1ea82830fd61fa43b787711b32008408286290ad21a4404f81248013001c0088003000a0024009800f00320f8c00d888f08ba0ef4234811104c23fec77792cb166605e401682b7057a007c3f587e90ede008453f8f1b10f6165c64585d08043000c08882f313c63e4426e854a803f001c0018013001e0444130892d1f6e29fc52189e31f220714022401b8006002c0308529038200140098003000e0044005811101e6430c53d8d4b1ff60f7c0308529111e11742cf83b5013e025401e80e102fe1e1c09084f1221d00660088003001600e409482488017000c00380050012004c007811104c20e64367801901e6006c2818651019e58142ef8a7d14f615b45138d4b1f6e5984a078ceb07be0fec14180e900b611944c589cf05ba0a3c00586a103de1e143e385f1099d) (ReplayFast.packedGroup 1 0x1a001c00780050026000c0888261001600242818651019e581453d8f110d4e352c0798ffb07be0044000846d0faa))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  intro h27 h45 h52 h56 h58 h59 h61 h64 h120 h122 h123
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z2753,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z821 65),Z3724,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1502,Z4125,Z1502,Z1502⟩,(R Z2142 u58 58)⟩,⟨⟨(R u71 Z303 71),(R u57 Z2928 57),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1003 u116 116),Z3885,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1618,Z2266⟩,⟨⟨Z501,Z3320,Z501,Z501⟩,⟨(R u71 Z1152 71),Z3967,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1768,Z2412⟩,⟨⟨(R u70 Z668 70),Z3512,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u27 Z1381 27),Z4040,(R u27 Z1381 27),(R u27 Z1381 27)⟩,(R u70 Z1938 70),(R u52 Z2553 52)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2786,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z880,Z3771,Z880,Z880⟩,⟨Z1523,Z4144,Z1523,Z1523⟩,Z2185⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3158,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1041,Z3914,Z1041,Z1041⟩,Z1637,(R Z2326 u125 125)⟩,⟨⟨Z556,Z3372,Z556,Z556⟩,⟨Z1194,Z3987,Z1194,Z1194⟩,Z1801,Z2437⟩,⟨⟨(R u7 Z703 7),Z3572,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1413,Z4058,Z1413,Z1413⟩,(R u7 Z1973 7),Z2610⟩⟩,⟨⟨⟨Z141,(R u56 Z2812 56),Z141,Z141⟩,⟨Z921,Z3826,Z921,Z921⟩,⟨(R u27 Z1541 27),Z4166,(R u27 Z1541 27),(R u27 Z1541 27)⟩,Z2228⟩,⟨⟨Z425,Z3211,Z425,Z425⟩,⟨(R u6 Z1074 6),Z3930,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1693,Z2358⟩,⟨⟨Z580,Z3412,Z580,Z580⟩,⟨Z1275,Z4003,Z1275,Z1275⟩,Z1852,Z2468⟩,⟨⟨Z745,Z3616,Z745,Z745⟩,⟨(R Z1450 u61 61),Z4090,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2011,(R u52 Z2656 52)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z2854 u120 120),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u52 Z964 52),Z3863,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1575,Z2250⟩,⟨⟨Z463,Z3293,Z463,Z463⟩,⟨(R u7 Z1116 7),Z3951,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1730,Z2378⟩,⟨⟨(R Z630 u69 69),Z3446,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u27 Z1325 27),Z4022,(R u27 Z1325 27),(R u27 Z1325 27)⟩,(R Z1900 u69 69),(R u57 Z2490 57)⟩,⟨⟨Z784,Z3670,Z784,Z784⟩,⟨Z1482,Z4107,Z1482,Z1482⟩,(R u57 Z2067 57),Z2707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u56 Z2757 56),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z845,Z3752,Z845,Z845⟩,⟨Z1509,Z4130,Z1509,Z1509⟩,Z2161⟩,⟨⟨(R u71 Z311 71),(R u123 (R u121 Z3028 121) 123),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1015,Z3900,Z1015,Z1015⟩,Z1623,Z2270⟩,⟨⟨(R Z524 u91 91),Z3325,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1158,Z3973,Z1158,Z1158⟩,Z1775,Z2419⟩,⟨⟨(R u70 Z676 70),Z3522,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u27 Z1385 27),Z4045,(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u70 Z1946 70),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2797,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z889,Z3780,Z889,Z889⟩,⟨Z1529,Z4148,Z1529,Z1529⟩,(R Z2194 u59 59)⟩,⟨⟨(R u1 Z376 1),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1051 u69 69),Z3918,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1644 1),Z2340⟩,⟨⟨Z564,Z3378,Z564,Z564⟩,⟨(R Z1214 u120 120),Z3991,(R Z1214 u120 120),(R Z1214 u120 120)⟩,Z1821,Z2450⟩,⟨⟨(R u71 Z714 71),Z3579,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1417,Z4077,Z1417,Z1417⟩,Z1979,(R u123 Z2638 123)⟩⟩,⟨⟨⟨Z187,Z2817,Z187,Z187⟩,⟨Z937,Z3833,Z937,Z937⟩,(R u27 Z1546 27),Z2232⟩,⟨⟨Z437,(R (R (R Z3234 u59 59) u61 61) u64 64),Z437,Z437⟩,⟨(R u70 Z1089 70),Z3936,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1704,Z2362⟩,⟨⟨Z607,Z3418,Z607,Z607⟩,⟨(R Z1291 u58 58),Z4009,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1864,Z2473⟩,⟨⟨Z755,Z3629,Z755,Z755⟩,⟨(R Z1454 u61 61),Z4094,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2022,(R u56 (R u52 Z2660 52) 56)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u56 (R u52 Z2860 52) 56),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z979,Z3873,Z979,Z979⟩,Z1587,Z2254⟩,⟨⟨Z471,Z3300,Z471,Z471⟩,⟨(R u7 Z1124 7),Z3955,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1741,Z2387⟩,⟨⟨(R u6 Z638 6),Z3471,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u27 Z1339 27),Z4026,(R u27 Z1339 27),(R u27 Z1339 27)⟩,Z1905,(R u57 Z2499 57)⟩,⟨⟨Z790,Z3690,Z790,Z790⟩,⟨Z1486,Z4112,Z1486,Z1486⟩,(R u57 Z2080 57),(R Z2722 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u56 Z2764 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z860,Z3758,Z860,Z860⟩,⟨Z1513,(R Z4134 u45 45),Z1513,Z1513⟩,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨Z315,(R u123 (R Z3050 u91 91) 123),Z315,Z315⟩,⟨(R Z1027 u5 5),Z3904,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1627,Z2274⟩,⟨⟨Z528,Z3333,Z528,Z528⟩,⟨(R u56 Z1170 56),Z3977,(R u56 Z1170 56),(R u56 Z1170 56)⟩,Z1784,Z2424⟩,⟨⟨Z686,Z3545,Z686,Z686⟩,⟨Z1389,Z4050,Z1389,Z1389⟩,(R u70 Z1951 70),(R (R Z2593 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2803 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z896,Z3789,Z896,Z896⟩,⟨Z1533,Z4153,Z1533,Z1533⟩,(R u123 Z2202 123)⟩,⟨⟨(R u1 Z386 1),Z3199,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1057,(R Z3922 u45 45),Z1057,Z1057⟩,(R u1 Z1653 1),Z2345⟩,⟨⟨Z569,Z3385,Z569,Z569⟩,⟨(R u57 Z1225 57),Z3995,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1834,(R Z2460 u64 64)⟩,⟨⟨(R u71 Z723 71),Z3596,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1421,(R Z4081 u45 45),Z1421,Z1421⟩,(R u71 Z1994 71),(R u56 (R u52 Z2648 52) 56)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2824,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z950 u91 91),Z3840,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u27 Z1552 27),Z2236⟩,⟨⟨Z448,(R u123 Z3242 123),Z448,Z448⟩,⟨(R u70 Z1097 70),Z3941,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1716,Z2367⟩,⟨⟨Z613,Z3432,Z613,Z613⟩,⟨(R Z1295 u58 58),Z4013,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1881,Z2480⟩,⟨⟨Z763,Z3642,Z763,Z763⟩,⟨Z1468,Z4099,Z1468,Z1468⟩,Z2033,(R u56 (R u52 Z2664 52) 56)⟩⟩,⟨⟨⟨(R u7 Z293 7),(R u56 Z2869 56),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z988,Z3877,Z988,Z988⟩,Z1593,Z2258⟩,⟨⟨(R u27 Z477 27),Z3309,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u7 Z1130 7),Z3959,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1745,Z2392⟩,⟨⟨(R u6 Z647 6),Z3479,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R u27 Z1347 27) u59 59),Z4031,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u6 Z1918 6),(R u57 Z2506 57)⟩,⟨⟨(R u1 Z800 1),Z3710,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1491,Z4116,Z1491,Z1491⟩,Z2122,Z2729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2770,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z873,Z3763,Z873,Z873⟩,⟨Z1518,(R Z4139 u45 45),Z1518,Z1518⟩,Z2174⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u123 Z3085 123),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1034,Z3908,Z1034,Z1034⟩,Z1633,Z2317⟩,⟨⟨Z552,Z3341,Z552,Z552⟩,⟨(R u56 Z1181 56),Z3981,(R u56 Z1181 56),(R u56 Z1181 56)⟩,Z1797,Z2433⟩,⟨⟨(R u7 Z695 7),Z3566,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1393,(R Z4054 u45 45),Z1393,Z1393⟩,(R u7 Z1965 7),(R u52 Z2601 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u56 Z2808 56),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z907 27),Z3803,(R u27 Z907 27),(R u27 Z907 27)⟩,⟨Z1537,Z4159,Z1537,Z1537⟩,Z2224⟩,⟨⟨(R u65 Z405 65),(R (R Z3206 u122 122) u125 125),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1067 6),Z3926,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1670 65),(R Z2353 u45 45)⟩,⟨⟨Z576,Z3401,Z576,Z576⟩,⟨(R u57 (R u27 Z1232 27) 57),Z3999,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R Z1848 u116 116),Z2464⟩,⟨⟨(R u71 Z730 71),Z3610,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1425 u91 91),Z4085,(R Z1425 u91 91),(R Z1425 u91 91)⟩,(R u71 Z2002 71),(R u56 (R u52 Z2652 52) 56)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2846,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u52 Z955 52),Z3859,(R u52 Z955 52),(R u52 Z955 52)⟩,Z1563,Z2240⟩,⟨⟨Z454,(R u123 Z3255 123),Z454,Z454⟩,⟨(R u70 Z1103 70),Z3945,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1722,Z2372⟩,⟨⟨Z622,Z3439,Z622,Z622⟩,⟨(R (R Z1318 u89 89) u122 122),Z4018,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1889,Z2484⟩,⟨⟨Z775,Z3654,Z775,Z775⟩,⟨(R Z1478 u125 125),Z4103,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2048,(R u52 Z2671 52)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u56 (R u52 Z2878 52) 56),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z999 u116 116),Z3881,(R Z999 u116 116),(R Z999 u116 116)⟩,(R Z1610 u64 64),Z2262⟩,⟨⟨(R u27 Z484 27),(R Z3315 u120 120),(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1144 71),Z3963,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1754,(R Z2406 u45 45)⟩,⟨⟨(R u6 Z653 6),Z3498,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u27 Z1377 27),Z4036,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u6 Z1924 6),(R u52 Z2545 52)⟩,⟨⟨(R u1 Z808 1),Z3716,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1496,Z4121,Z1496,Z1496⟩,Z2135,(R (R Z2748 u113 113) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u56 Z2754 56),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z824 65),Z3742,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1505,Z4126,Z1505,Z1505⟩,(R Z2143 u58 58)⟩,⟨⟨(R u71 Z308 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1004,Z3886,Z1004,Z1004⟩,Z1619,Z2267⟩,⟨⟨Z504,Z3321,Z504,Z504⟩,⟨(R u71 Z1153 71),Z3968,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1769,Z2415⟩,⟨⟨(R u70 Z670 70),Z3517,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u27 Z1382 27),Z4041,(R u27 Z1382 27),(R u27 Z1382 27)⟩,(R u70 Z1940 70),(R u52 Z2554 52)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2787,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z882,Z3773,Z882,Z882⟩,⟨Z1525,Z4145,Z1525,Z1525⟩,Z2188⟩,⟨⟨Z368,Z3178,Z368,Z368⟩,⟨Z1043,Z3915,Z1043,Z1043⟩,Z1638,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z557,Z3373,Z557,Z557⟩,⟨Z1200,Z3988,Z1200,Z1200⟩,Z1803,Z2439⟩,⟨⟨(R u7 Z704 7),Z3574,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1414,Z4060,Z1414,Z1414⟩,(R u7 Z1976 7),Z2613⟩⟩,⟨⟨⟨Z161,(R u56 Z2813 56),Z161,Z161⟩,⟨Z925,Z3827,Z925,Z925⟩,⟨Z1543,Z4167,Z1543,Z1543⟩,Z2229⟩,⟨⟨Z431,Z3231,Z431,Z431⟩,⟨(R u6 Z1076 6),Z3933,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1695,Z2359⟩,⟨⟨Z583,Z3413,Z583,Z583⟩,⟨Z1280,Z4004,Z1280,Z1280⟩,Z1853,Z2469⟩,⟨⟨Z746,Z3619,Z746,Z746⟩,⟨(R Z1451 u61 61),Z4091,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2016,(R u52 Z2657 52)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z2855 u120 120),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u52 Z966 52),Z3864,(R u52 Z966 52),(R u52 Z966 52)⟩,Z1576,Z2251⟩,⟨⟨Z466,Z3294,Z466,Z466⟩,⟨(R u7 Z1118 7),Z3952,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1731,Z2380⟩,⟨⟨(R Z631 u69 69),Z3467,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u27 Z1328 27),(R Z4023 u45 45),(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R Z1901 u69 69),(R u57 Z2493 57)⟩,⟨⟨Z786,Z3672,Z786,Z786⟩,⟨Z1483,Z4108,Z1483,Z1483⟩,(R u57 Z2072 57),Z2710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2758,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z847,Z3754,Z847,Z847⟩,⟨Z1510,Z4131,Z1510,Z1510⟩,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨(R u71 Z312 71),(R u123 (R u121 Z3036 121) 123),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1019,Z3901,Z1019,Z1019⟩,Z1624,Z2271⟩,⟨⟨(R Z525 u91 91),Z3327,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1163,Z3974,Z1163,Z1163⟩,Z1777,Z2420⟩,⟨⟨(R u70 Z677 70),Z3524,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1386,Z4046,Z1386,Z1386⟩,(R u70 Z1947 70),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z2800 u120 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z892,Z3784,Z892,Z892⟩,⟨Z1530,Z4150,Z1530,Z1530⟩,(R Z2195 u59 59)⟩,⟨⟨(R u1 Z379 1),(R (R Z3183 u58 58) u61 61),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1053 u69 69),Z3919,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1647 1),Z2341⟩,⟨⟨Z565,Z3380,Z565,Z565⟩,⟨(R Z1215 u120 120),Z3992,(R Z1215 u120 120),(R Z1215 u120 120)⟩,Z1826,(R Z2456 u64 64)⟩,⟨⟨(R u71 Z717 71),Z3589,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1418,Z4078,Z1418,Z1418⟩,(R u71 Z1988 71),Z2639⟩⟩,⟨⟨⟨Z188,Z2820,Z188,Z188⟩,⟨(R Z945 u91 91),Z3835,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u27 Z1547 27),Z2233⟩,⟨⟨Z440,(R (R Z3235 u61 61) u64 64),Z440,Z440⟩,⟨(R u70 Z1091 70),Z3937,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1707,Z2363⟩,⟨⟨Z609,Z3422,Z609,Z609⟩,⟨(R Z1292 u58 58),Z4010,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R (R Z1874 u5 5) u45 45),Z2475⟩,⟨⟨Z758,Z3632,Z758,Z758⟩,⟨Z1456,Z4095,Z1456,Z1456⟩,(R u56 Z2023 56),(R u52 Z2661 52)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u56 Z2863 56),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z980,Z3874,Z980,Z980⟩,Z1588,Z2255⟩,⟨⟨Z472,Z3302,Z472,Z472⟩,⟨(R u7 Z1126 7),Z3956,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1742,Z2388⟩,⟨⟨(R u6 Z641 6),Z3472,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R u27 Z1344 27) u59 59),Z4027,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u6 Z1912 6),(R u57 Z2502 57)⟩,⟨⟨Z792,Z3701,Z792,Z792⟩,⟨Z1487,Z4113,Z1487,Z1487⟩,(R Z2086 u45 45),(R Z2724 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u56 Z2765 56),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z863,Z3759,Z863,Z863⟩,⟨Z1514,(R Z4135 u45 45),Z1514,Z1514⟩,(R Z2169 u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3052,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1028 u5 5),Z3905,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1628,Z2304⟩,⟨⟨Z540,Z3335,Z540,Z540⟩,⟨(R u56 Z1172 56),Z3978,(R u56 Z1172 56),(R u56 Z1172 56)⟩,Z1786,Z2429⟩,⟨⟨(R u7 Z688 7),Z3546,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1390,Z4051,Z1390,Z1390⟩,Z1952,Z2594⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z2805 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z898,Z3793,Z898,Z898⟩,⟨Z1534,Z4155,Z1534,Z1534⟩,(R u123 Z2216 123)⟩,⟨⟨Z391,Z3200,Z391,Z391⟩,⟨(R u6 Z1060 6),Z3923,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1655 1),Z2346⟩,⟨⟨Z572,Z3386,Z572,Z572⟩,⟨(R u57 Z1226 57),Z3996,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1838,(R Z2461 u64 64)⟩,⟨⟨(R u71 Z726 71),Z3598,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1422 u91 91),Z4082,(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R u71 Z1997 71),(R u52 Z2649 52)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2843,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z951,Z3841,Z951,Z951⟩,(R u27 Z1553 27),Z2237⟩,⟨⟨Z450,(R u123 Z3243 123),Z450,Z450⟩,⟨(R u70 Z1099 70),Z3942,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1718,Z2368⟩,⟨⟨Z616,Z3433,Z616,Z616⟩,⟨Z1309,Z4014,Z1309,Z1309⟩,Z1883,Z2481⟩,⟨⟨Z769,Z3644,Z769,Z769⟩,⟨(R Z1475 u89 89),Z4100,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2038,(R u56 (R u52 Z2665 52) 56)⟩⟩,⟨⟨⟨(R u7 Z294 7),(R u56 (R u52 Z2871 52) 56),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z989,Z3878,Z989,Z989⟩,Z1599,Z2259⟩,⟨⟨Z478,(R Z3311 u120 120),Z478,Z478⟩,⟨Z1132,Z3960,Z1132,Z1132⟩,Z1746,Z2399⟩,⟨⟨(R u6 Z648 6),Z3488,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4032,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u6 Z1920 6),Z2511⟩,⟨⟨(R u1 Z802 1),Z3712,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1492,Z4117,Z1492,Z1492⟩,Z2124,Z2730⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2771,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z875,Z3764,Z875,Z875⟩,⟨Z1519,Z4140,Z1519,Z1519⟩,Z2177⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u123 Z3088 123),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1035,Z3911,Z1035,Z1035⟩,Z1634,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z553,Z3351,Z553,Z553⟩,⟨Z1184,Z3982,Z1184,Z1184⟩,Z1798,Z2434⟩,⟨⟨(R u7 Z697 7),Z3568,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1394,Z4055,Z1394,Z1394⟩,(R u7 Z1967 7),(R u52 Z2604 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u56 Z2809 56),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z909 27),Z3805,(R u27 Z909 27),(R u27 Z909 27)⟩,⟨Z1538,Z4160,Z1538,Z1538⟩,Z2225⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R Z3207 u122 122) u125 125),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1069 6),Z3927,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1673 65),(R Z2354 u45 45)⟩,⟨⟨Z577,Z3403,Z577,Z577⟩,⟨(R u57 Z1234 57),Z4000,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1849 u116 116),Z2465⟩,⟨⟨(R u71 Z732 71),Z3613,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1426 u91 91),Z4087,(R Z1426 u91 91),(R Z1426 u91 91)⟩,(R u71 Z2003 71),(R u56 (R u52 Z2653 52) 56)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2847,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z957,Z3860,Z957,Z957⟩,Z1564,Z2241⟩,⟨⟨Z457,(R u123 Z3256 123),Z457,Z457⟩,⟨Z1105,Z3946,Z1105,Z1105⟩,Z1724,Z2374⟩,⟨⟨Z625,Z3441,Z625,Z625⟩,⟨(R (R Z1319 u89 89) u122 122),Z4019,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1890,Z2485⟩,⟨⟨Z777,Z3656,Z777,Z777⟩,⟨(R (R Z1479 u89 89) u125 125),(R Z4104 u45 45),(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R Z2060 u120 120),Z2700⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R u56 Z2883 56) u64 64),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1000 u116 116),Z3882,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R Z1612 u64 64),Z2263⟩,⟨⟨(R u27 Z490 27),Z3317,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1146 71),Z3964,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1757,Z2409⟩,⟨⟨(R u70 Z661 70),Z3500,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u27 Z1378 27),Z4037,(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u6 Z1925 6),Z2547⟩,⟨⟨(R u1 Z809 1),Z3718,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1497,Z4122,Z1497,Z1497⟩,(R Z2138 u58 58),(R Z2750 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u56 Z2755 56),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z830 65),Z3746,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1506,Z4127,Z1506,Z1506⟩,Z2156⟩,⟨⟨(R u71 Z309 71),(R u123 (R u121 Z3026 121) 123),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1009,Z3896,Z1009,Z1009⟩,Z1620,Z2268⟩,⟨⟨Z507,Z3323,Z507,Z507⟩,⟨(R u71 Z1155 71),Z3969,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1773,Z2416⟩,⟨⟨(R u70 Z673 70),Z3519,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u27 Z1383 27),Z4042,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u70 Z1941 70),(R Z2566 u58 58)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2788,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z884,Z3776,Z884,Z884⟩,⟨Z1526,Z4146,Z1526,Z1526⟩,(R Z2191 u59 59)⟩,⟨⟨(R u1 Z370 1),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1045,Z3916,Z1045,Z1045⟩,Z1639,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z560,Z3375,Z560,Z560⟩,⟨(R Z1212 u120 120),Z3989,(R Z1212 u120 120),(R Z1212 u120 120)⟩,(R u52 Z1805 52),Z2442⟩,⟨⟨(R u7 Z706 7),Z3575,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1415,Z4061,Z1415,Z1415⟩,(R u7 Z1977 7),(R Z2620 u59 59)⟩⟩,⟨⟨⟨Z163,(R u56 Z2814 56),Z163,Z163⟩,⟨Z928,Z3829,Z928,Z928⟩,Z1544,Z2230⟩,⟨⟨Z433,(R (R (R Z3232 u59 59) u61 61) u64 64),Z433,Z433⟩,⟨(R u6 Z1077 6),Z3934,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1698,Z2360⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3415,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1281,Z4005,Z1281,Z1281⟩,Z1855,Z2470⟩,⟨⟨Z749,Z3620,Z749,Z749⟩,⟨(R Z1452 u61 61),Z4092,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u56 Z2017 56),(R u56 (R u52 Z2658 52) 56)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z2856 u120 120),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z972,Z3866,Z972,Z972⟩,(R Z1585 u91 91),Z2252⟩,⟨⟨Z468,Z3296,Z468,Z468⟩,⟨(R u7 Z1120 7),Z3953,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1733,Z2381⟩,⟨⟨Z633,Z3469,Z633,Z633⟩,⟨(R u27 Z1334 27),Z4024,(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R Z1902 u69 69),(R u57 Z2496 57)⟩,⟨⟨Z787,Z3686,Z787,Z787⟩,⟨Z1484,Z4110,Z1484,Z1484⟩,(R u57 Z2074 57),Z2713⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2761,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z854,Z3756,Z854,Z854⟩,⟨Z1511,(R Z4132 u45 45),Z1511,Z1511⟩,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R u71 Z313 71),(R u123 (R u121 Z3037 121) 123),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1022,Z3902,Z1022,Z1022⟩,Z1625,Z2272⟩,⟨⟨(R Z526 u91 91),Z3328,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u56 Z1167 56),Z3975,(R u56 Z1167 56),(R u56 Z1167 56)⟩,Z1778,Z2421⟩,⟨⟨(R u70 Z679 70),Z3539,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1387,Z4047,Z1387,Z1387⟩,(R u70 Z1949 70),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z2801 u120 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z894,Z3786,Z894,Z894⟩,⟨Z1531,Z4151,Z1531,Z1531⟩,(R Z2196 u59 59)⟩,⟨⟨(R u1 Z382 1),(R (R Z3184 u58 58) u64 64),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1054 u69 69),Z3920,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1649 1),Z2342⟩,⟨⟨Z566,Z3382,Z566,Z566⟩,⟨(R u57 (R u27 Z1220 27) 57),Z3993,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1827,(R Z2458 u64 64)⟩,⟨⟨(R u71 Z720 71),Z3591,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1419,Z4079,Z1419,Z1419⟩,(R u71 Z1991 71),(R u123 Z2640 123)⟩⟩,⟨⟨⟨Z189,Z2821,Z189,Z189⟩,⟨(R Z948 u91 91),Z3837,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1549,Z2234⟩,⟨⟨Z442,(R (R Z3236 u59 59) u64 64),Z442,Z442⟩,⟨(R u70 Z1093 70),Z3938,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1710,Z2365⟩,⟨⟨Z610,Z3424,Z610,Z610⟩,⟨(R Z1293 u58 58),Z4011,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1879,Z2477⟩,⟨⟨Z760,Z3635,Z760,Z760⟩,⟨Z1457,Z4096,Z1457,Z1457⟩,(R u56 Z2025 56),(R u52 Z2662 52)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u56 (R u52 Z2865 52) 56),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z982,Z3875,Z982,Z982⟩,Z1589,Z2256⟩,⟨⟨Z473,Z3303,Z473,Z473⟩,⟨(R u7 Z1127 7),Z3957,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1743,Z2389⟩,⟨⟨(R u6 Z642 6),Z3473,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R u27 Z1345 27) u59 59),Z4029,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R u6 Z1914 6),(R u57 Z2503 57)⟩,⟨⟨(R u1 Z795 1),Z3707,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1488,(R Z4114 u45 45),Z1488,Z1488⟩,Z2117,(R Z2725 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u56 Z2767 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z868,Z3760,Z868,Z868⟩,⟨Z1516,(R Z4137 u45 45),Z1516,Z1516⟩,Z2170⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R Z3075 u58 58) u59 59) u64 64),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1029 u5 5),Z3906,(R Z1029 u5 5),(R Z1029 u5 5)⟩,Z1629,Z2306⟩,⟨⟨Z550,Z3337,Z550,Z550⟩,⟨Z1174,Z3979,Z1174,Z1174⟩,Z1794,Z2430⟩,⟨⟨(R u7 Z691 7),Z3563,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1391,Z4052,Z1391,Z1391⟩,Z1958,(R u52 Z2595 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2806,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 Z900 27),Z3794,(R u27 Z900 27),(R u27 Z900 27)⟩,⟨(R u27 Z1535 27),Z4156,(R u27 Z1535 27),(R u27 Z1535 27)⟩,(R Z2218 u105 105)⟩,⟨⟨(R u65 Z396 65),Z3204,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1063 6),Z3924,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1656 1),Z2348⟩,⟨⟨Z574,Z3388,Z574,Z574⟩,⟨(R u57 (R u27 Z1229 27) 57),(R Z3997 u45 45),(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R Z1846 u116 116),Z2462⟩,⟨⟨(R u71 Z727 71),Z3602,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1423 u91 91),Z4083,(R Z1423 u91 91),(R Z1423 u91 91)⟩,(R u71 Z1999 71),(R u52 Z2650 52)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2844,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z952,Z3854,Z952,Z952⟩,Z1558,Z2238⟩,⟨⟨Z451,(R u123 Z3244 123),Z451,Z451⟩,⟨(R u70 Z1100 70),Z3943,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1720,Z2369⟩,⟨⟨Z618,Z3434,Z618,Z618⟩,⟨Z1312,Z4015,Z1312,Z1312⟩,Z1884,Z2482⟩,⟨⟨Z771,Z3645,Z771,Z771⟩,⟨(R (R Z1476 u89 89) u125 125),Z4101,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2039,(R u56 (R u52 Z2666 52) 56)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u56 (R u52 Z2872 52) 56),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z991,Z3879,Z991,Z991⟩,Z1601,Z2260⟩,⟨⟨(R u27 Z480 27),(R Z3312 u120 120),(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1139 71),(R Z3961 u45 45),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1748,Z2401⟩,⟨⟨(R u6 Z650 6),Z3491,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1375,Z4034,Z1375,Z1375⟩,(R u6 Z1921 6),Z2541⟩,⟨⟨(R u1 Z804 1),Z3713,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1493,Z4118,Z1493,Z1493⟩,Z2126,Z2736⟩⟩⟩,⟨⟨⟨⟨Z35,Z2784,Z35,Z35⟩,⟨Z876,Z3767,Z876,Z876⟩,⟨Z1520,Z4141,Z1520,Z1520⟩,Z2181⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3097,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1037,Z3912,Z1037,Z1037⟩,Z1635,(R Z2324 u105 105)⟩,⟨⟨Z554,Z3352,Z554,Z554⟩,⟨Z1190,Z3983,Z1190,Z1190⟩,Z1799,Z2435⟩,⟨⟨(R u7 Z700 7),Z3569,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1395,Z4056,Z1395,Z1395⟩,(R u7 Z1968 7),Z2606⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u56 Z2810 56),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z913 27),Z3806,(R u27 Z913 27),(R u27 Z913 27)⟩,⟨(R u27 Z1539 27),Z4161,(R u27 Z1539 27),(R u27 Z1539 27)⟩,Z2226⟩,⟨⟨Z421,(R (R Z3209 u122 122) u125 125),Z421,Z421⟩,⟨(R u6 Z1071 6),Z3928,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1679 65),Z2356⟩,⟨⟨Z578,Z3408,Z578,Z578⟩,⟨Z1269,Z4001,Z1269,Z1269⟩,(R Z1850 u116 116),Z2466⟩,⟨⟨Z735,Z3614,Z735,Z735⟩,⟨Z1428,Z4088,Z1428,Z1428⟩,(R u71 Z2004 71),(R u56 (R u52 Z2654 52) 56)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2850,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u52 Z958 52),Z3861,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1569,Z2242⟩,⟨⟨Z459,(R Z3261 u125 125),Z459,Z459⟩,⟨Z1110,Z3947,Z1110,Z1110⟩,Z1725,Z2376⟩,⟨⟨(R Z627 u69 69),Z3443,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4020,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1892,Z2486⟩,⟨⟨Z778,Z3661,Z778,Z778⟩,⟨(R (R Z1480 u89 89) u125 125),Z4105,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R Z2061 u120 120),Z2701⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u57 Z2926 57),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1001 u116 116),Z3883,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R Z1613 u64 64),Z2264⟩,⟨⟨(R u27 Z493 27),Z3318,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u71 Z1148 71),Z3965,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1760,Z2410⟩,⟨⟨(R u70 Z664 70),Z3501,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u27 Z1379 27),Z4038,(R u27 Z1379 27),(R u27 Z1379 27)⟩,Z1926,Z2548⟩,⟨⟨(R u1 Z811 1),Z3719,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1499,(R Z4123 u45 45),Z1499,Z1499⟩,(R Z2140 u58 58),(R (R Z2751 u113 113) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u56 Z2756 56),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3749,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1508,Z4129,Z1508,Z1508⟩,Z2158⟩,⟨⟨(R u71 Z310 71),(R u123 (R u121 Z3027 121) 123),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1013,Z3897,Z1013,Z1013⟩,Z1622,Z2269⟩,⟨⟨(R Z521 u91 91),Z3324,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u71 Z1156 71),Z3970,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1774,Z2418⟩,⟨⟨(R u70 Z674 70),Z3521,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u27 Z1384 27),Z4043,(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u70 Z1944 70),Z2586⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2796,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z886,Z3778,Z886,Z886⟩,⟨Z1528,Z4147,Z1528,Z1528⟩,(R Z2193 u59 59)⟩,⟨⟨(R u1 Z373 1),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1048,Z3917,Z1048,Z1048⟩,Z1640,Z2329⟩,⟨⟨Z563,Z3376,Z563,Z563⟩,⟨(R Z1213 u120 120),Z3990,(R Z1213 u120 120),(R Z1213 u120 120)⟩,(R u52 Z1816 52),Z2448⟩,⟨⟨Z709,Z3578,Z709,Z709⟩,⟨Z1416,Z4062,Z1416,Z1416⟩,(R u7 Z1978 7),(R u123 Z2637 123)⟩⟩,⟨⟨⟨Z164,(R u56 Z2815 56),Z164,Z164⟩,⟨Z931,Z3830,Z931,Z931⟩,(R u27 Z1545 27),Z2231⟩,⟨⟨Z434,(R (R (R Z3233 u59 59) u61 61) u64 64),Z434,Z434⟩,⟨(R u70 Z1086 70),Z3935,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1701,Z2361⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3417,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,⟨Z1286,Z4006,Z1286,Z1286⟩,Z1858,Z2471⟩,⟨⟨Z752,Z3627,Z752,Z752⟩,⟨(R Z1453 u61 61),(R Z4093 u45 45),(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u56 Z2019 56),(R u56 (R u52 Z2659 52) 56)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z2857 u120 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z978,Z3868,Z978,Z978⟩,(R Z1586 u91 91),Z2253⟩,⟨⟨Z469,Z3297,Z469,Z469⟩,⟨(R u7 Z1122 7),Z3954,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1736,Z2382⟩,⟨⟨(R u6 Z635 6),Z3470,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u27 Z1336 27),Z4025,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R Z1904 u69 69),(R u57 Z2497 57)⟩,⟨⟨Z789,Z3689,Z789,Z789⟩,⟨Z1485,Z4111,Z1485,Z1485⟩,(R u57 Z2078 57),(R Z2721 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2762,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z856,Z3757,Z856,Z856⟩,⟨Z1512,(R Z4133 u45 45),Z1512,Z1512⟩,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u123 (R u121 Z3039 121) 123),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1025 u5 5),Z3903,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1626,Z2273⟩,⟨⟨Z527,Z3331,Z527,Z527⟩,⟨Z1168,Z3976,Z1168,Z1168⟩,Z1780,Z2422⟩,⟨⟨Z682,Z3543,Z682,Z682⟩,⟨Z1388,Z4049,Z1388,Z1388⟩,(R u70 Z1950 70),(R (R Z2592 u113 113) u122 122)⟩⟩,⟨⟨⟨Z88,(R Z2802 u120 120),Z88,Z88⟩,⟨Z895,Z3787,Z895,Z895⟩,⟨Z1532,Z4152,Z1532,Z1532⟩,Z2201⟩,⟨⟨(R u1 Z383 1),Z3198,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1055 u69 69),(R Z3921 u45 45),(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1650 1),Z2343⟩,⟨⟨Z568,Z3384,Z568,Z568⟩,⟨(R u57 Z1223 57),Z3994,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1832,(R Z2459 u64 64)⟩,⟨⟨(R u71 Z721 71),Z3593,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1420,Z4080,Z1420,Z1420⟩,(R u71 Z1993 71),(R (R Z2643 u113 113) u116 116)⟩⟩,⟨⟨⟨Z190,Z2823,Z190,Z190⟩,⟨(R Z949 u91 91),Z3839,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1550,Z2235⟩,⟨⟨Z443,(R (R Z3237 u59 59) u61 61),Z443,Z443⟩,⟨(R u70 Z1095 70),Z3940,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1715,Z2366⟩,⟨⟨Z612,Z3425,Z612,Z612⟩,⟨(R Z1294 u58 58),Z4012,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1880,Z2478⟩,⟨⟨Z761,Z3641,Z761,Z761⟩,⟨Z1462,Z4097,Z1462,Z1462⟩,(R u56 Z2028 56),(R u52 Z2663 52)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u56 (R u52 Z2866 52) 56),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z985,Z3876,Z985,Z985⟩,Z1590,Z2257⟩,⟨⟨Z474,Z3306,Z474,Z474⟩,⟨(R u7 Z1129 7),Z3958,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1744,Z2390⟩,⟨⟨(R u6 Z644 6),Z3475,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R u27 Z1346 27) u59 59),Z4030,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R u6 Z1915 6),(R u57 Z2505 57)⟩,⟨⟨(R u1 Z798 1),Z3708,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1490,Z4115,Z1490,Z1490⟩,Z2121,(R Z2726 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u56 Z2768 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z872,Z3762,Z872,Z872⟩,⟨Z1517,(R Z4138 u45 45),Z1517,Z1517⟩,Z2171⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u123 Z3084 123),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1032,Z3907,Z1032,Z1032⟩,Z1631,Z2311⟩,⟨⟨Z551,Z3339,Z551,Z551⟩,⟨(R u56 Z1178 56),Z3980,(R u56 Z1178 56),(R u56 Z1178 56)⟩,Z1795,Z2431⟩,⟨⟨(R u7 Z694 7),Z3564,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1392,Z4053,Z1392,Z1392⟩,(R u7 Z1962 7),(R u52 Z2597 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u56 Z2807 56),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z903 27),Z3801,(R u27 Z903 27),(R u27 Z903 27)⟩,⟨Z1536,Z4157,Z1536,Z1536⟩,Z2223⟩,⟨⟨(R u65 Z399 65),(R (R Z3205 u122 122) u125 125),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1065 6),Z3925,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1661,(R Z2351 u45 45)⟩,⟨⟨Z575,Z3390,Z575,Z575⟩,⟨(R u57 (R u27 Z1231 27) 57),(R Z3998 u45 45),(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1847,Z2463⟩,⟨⟨(R u71 Z729 71),Z3603,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1424 u91 91),Z4084,(R Z1424 u91 91),(R Z1424 u91 91)⟩,(R u71 Z2000 71),(R u52 Z2651 52)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2845,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z954,Z3858,Z954,Z954⟩,Z1562,Z2239⟩,⟨⟨Z453,Z3245,Z453,Z453⟩,⟨(R u70 Z1102 70),Z3944,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1721,Z2371⟩,⟨⟨Z619,Z3437,Z619,Z619⟩,⟨(R (R Z1317 u89 89) u122 122),Z4016,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1886,Z2483⟩,⟨⟨Z772,Z3651,Z772,Z772⟩,⟨(R (R Z1477 u89 89) u125 125),Z4102,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2042,(R u52 Z2667 52)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u56 Z2875 56),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z998,Z3880,Z998,Z998⟩,(R Z1609 u64 64),Z2261⟩,⟨⟨Z481,(R Z3314 u120 120),Z481,Z481⟩,⟨(R u71 Z1142 71),(R Z3962 u45 45),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1751,(R Z2404 u45 45)⟩,⟨⟨(R u6 Z651 6),Z3495,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u27 Z1376 27),Z4035,(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R u6 Z1923 6),(R u52 Z2544 52)⟩,⟨⟨(R u1 Z806 1),Z3715,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1494,Z4120,Z1494,Z1494⟩,Z2130,(R (R Z2747 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2785,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z878,Z3769,Z878,Z878⟩,⟨Z1522,Z4142,Z1522,Z1522⟩,Z2183⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3104 u116 116) u122 122),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1039,Z3913,Z1039,Z1039⟩,Z1636,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z555,Z3353,Z555,Z555⟩,⟨Z1191,Z3984,Z1191,Z1191⟩,Z1800,Z2436⟩,⟨⟨(R u7 Z701 7),Z3570,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1412,Z4057,Z1412,Z1412⟩,(R u7 Z1971 7),Z2607⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u56 Z2811 56),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u27 Z916 27),Z3823,(R u27 Z916 27),(R u27 Z916 27)⟩,⟨(R u27 Z1540 27),Z4165,(R u27 Z1540 27),(R u27 Z1540 27)⟩,Z2227⟩,⟨⟨Z424,(R Z3210 u122 122),Z424,Z424⟩,⟨(R u6 Z1073 6),Z3929,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1687 u105 105) u113 113),Z2357⟩,⟨⟨Z579,Z3410,Z579,Z579⟩,⟨Z1274,Z4002,Z1274,Z1274⟩,(R Z1851 u116 116),Z2467⟩,⟨⟨Z739,Z3615,Z739,Z739⟩,⟨Z1433,Z4089,Z1433,Z1433⟩,Z2005,(R u52 Z2655 52)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z2853 u120 120),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u52 Z961 52),Z3862,(R u52 Z961 52),(R u52 Z961 52)⟩,Z1570,Z2243⟩,⟨⟨Z460,Z3291,Z460,Z460⟩,⟨(R u7 Z1113 7),Z3948,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1727,Z2377⟩,⟨⟨(R Z628 u69 69),Z3445,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1321 u122 122),Z4021,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1895,Z2487⟩,⟨⟨Z781,Z3663,Z781,Z781⟩,⟨Z1481,Z4106,Z1481,Z1481⟩,(R Z2062 u120 120),Z2704⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u57 Z2927 57),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1002 u116 116),Z3884,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1615,Z2265⟩,⟨⟨Z496,Z3319,Z496,Z496⟩,⟨(R u71 Z1150 71),Z3966,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1763,Z2411⟩,⟨⟨(R u70 Z667 70),Z3505,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u27 Z1380 27),(R Z4039 u45 45),(R u27 Z1380 27),(R u27 Z1380 27)⟩,(R u70 Z1935 70),Z2551⟩,⟨⟨Z814,Z3722,Z814,Z814⟩,⟨Z1500,Z4124,Z1500,Z1500⟩,(R Z2141 u58 58),(R (R Z2752 u113 113) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
