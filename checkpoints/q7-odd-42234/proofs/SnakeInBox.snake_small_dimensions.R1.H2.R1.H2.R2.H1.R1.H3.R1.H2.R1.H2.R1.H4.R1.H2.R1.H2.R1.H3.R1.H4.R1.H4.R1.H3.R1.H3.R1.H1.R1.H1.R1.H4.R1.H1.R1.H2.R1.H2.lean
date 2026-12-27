import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2479041 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (lf 128105521160357) (lf 141300197728417) (lf 7047274597)) (node (node (lf 1319057) (lf 16912449543) (lf 1319057) (lf 1319057)) (lf 4362477609) (lf 128106595131529) (lf 1135037413527748780)) (node (node (lf 1269787) (lf 109963242962996) (lf 1269787) (lf 1269787)) (lf 66524816023577) (lf 14832672917) (lf 70926621139001)) (node (node (lf 11476967587) (lf 139653278580836) (lf 11476967587) (lf 11476967587)) (lf 139101174472877) (lf 14967070879) (lf 70927023808577))) (node (node (node (lf 1122437) (lf 12885426181) (lf 1122437) (lf 1122437)) (lf 129204361732267) (lf 13624729795) (lf 8121032777)) (node (node (lf 10268876947) (lf 13422362641) (lf 10268876947) (lf 10268876947)) (lf 2213861519564692815892) (lf 1053962173398221003) (lf 131407411994799)) (node (node (lf 6241361941) (lf 128655075131446) (lf 6241361941) (lf 6241361941)) (lf 136902151184565) (lf 14899929286) (lf 16712007864)) (node (lf 99517413531813) (lf 69823350956087) (lf 14832771233) (lf 3187075))) (node (node (node (lf 7379382255801213173892) (lf 16912449541) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879686315) (lf 1630279) (lf 1049465172316979368)) (node (node (lf 84023517546408279781031942) (lf 17046683665) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 4353710855362368127014) (lf 15906611405) (lf 576521232422928432)) (node (node (lf 4228112407) (lf 119859653066816) (lf 4228112407) (lf 4228112407)) (lf 279256166205636634) (lf 14832853147) (lf 68727329235005)) (node (lf 88858040197222780681601030) (lf 106115691372719) (lf 7181459491) (lf 3195157))) (node (node (node (lf 9961593105864873607174) (lf 12885426183) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468967) (lf 8486430125394151096454) (lf 68726792478765)) (node (node (lf 48932092846103) (lf 98967321215016) (lf 48932092846103) (lf 48932092846103)) (lf 31339772813337) (lf 16040845519) (lf 8389566517)) (node (node (lf 35736342749209) (lf 125358687682646) (lf 35736342749209) (lf 35736342749209)) (lf 68723839311901) (lf 1810589) (lf 576530578674532414)) (node (lf 1384489) (lf 9371806279240076607646) (lf 61029808365607) (lf 3277119)))) (node (node (node (node (lf 1204359) (lf 1187845) (lf 1204359) (lf 1204359)) (lf 8560081976655523119240) (lf 141300197630113) (lf 8121032807)) (node (node (lf 1812127763) (lf 10200743953) (lf 1812127763) (lf 1812127763)) (lf 106114751766697) (lf 1044949476249731208) (lf 7449960527)) (node (node (lf 10404368998033204142098) (lf 126455917625396) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115288719541) (lf 14765555860) (lf 66528306077753)) (node (node (lf 29139809902627) (lf 139653412798566) (lf 29139809902627) (lf 29139809902627)) (lf 7084401006900703232156) (lf 17114587343) (lf 8658067521))) (node (node (node (lf 73735) (lf 14362001413) (lf 73735) (lf 73735)) (lf 102816082649251) (lf 55530505183301) (lf 136904835916005)) (node (node (lf 10537345173) (lf 14630469649) (lf 10537345173) (lf 10537345173)) (lf 4279914870218672078868) (lf 5436448837) (lf 1144045712696983758)) (node (node (lf 12684861595) (lf 105565599039546) (lf 12684861595) (lf 12684861595)) (lf 106115288604825) (lf 122060220711062) (lf 2072811)) (node (lf 6641602578041397330052) (lf 34638576148511) (lf 140752388325536) (lf 3285391))) (node (node (node (lf 630801) (lf 1105937) (lf 630801) (lf 630801)) (lf 11879686309) (lf 56630687948871) (lf 495455339820105802)) (node (node (lf 100615985504407) (lf 100065759117336) (lf 100615985504407) (lf 100615985504407)) (lf 4353710854812276670486) (lf 6375989323) (lf 958547)) (node (node (lf 10805829787) (lf 136352327729216) (lf 10805829787) (lf 10805829787)) (lf 855787295844155546) (lf 68725718605901) (lf 576529479028670524)) (node (lf 100616656707747) (lf 140200686117023) (lf 3984965149814424109092) (lf 3277083))) (node (node (node (lf 1302663) (lf 14362001415) (lf 1302663) (lf 1302663)) (lf 12819243183) (lf 44535120453701) (lf 68726792429613)) (node (node (lf 3246879176145877762056) (lf 109962437656616) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 66524816023607) (lf 5436448841) (lf 8121147495)) (node (node (lf 10805829785) (lf 138552827412566) (lf 10805829785) (lf 10805829785)) (lf 106115557187765) (lf 16980353181) (lf 17249067199)) (node (lf 3837138962656239321096) (lf 4722659250934311747632) (lf 4353927054535982366758) (lf 3195211)))) (node (node (node (node (lf 1597587) (lf 11274616837) (lf 1597587) (lf 1597587)) (lf 1400875) (lf 9445602264933595480224) (lf 66527500754985)) (node (node (lf 84672462880915) (lf 12080021521) (lf 84672462880915) (lf 84672462880915)) (lf 864788446778294416) (lf 58829979607107) (lf 7449927727)) (node (node (lf 837756402579759250) (lf 139650057355316) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288719529) (lf 52232775720983) (lf 4722911483303528431672)) (node (node (lf 55528894341157) (lf 138555109113976) (lf 55528894341157) (lf 55528894341157)) (lf 9298010295745849426076) (lf 140202699579599) (lf 141304358969537))) (node (node (node (lf 1122439) (lf 15301640197) (lf 1122439) (lf 1122439)) (lf 1053937981860438178) (lf 13758931139) (lf 136904835915945)) (node (node (lf 1237015) (lf 15435874321) (lf 1237015) (lf 1237015)) (lf 103915996881045) (lf 13758980293) (lf 1144045712428351662)) (node (node (lf 14832378013) (lf 125356808634426) (lf 14832378013) (lf 14832378013)) (lf 7084382990303170461848) (lf 66526426767385) (lf 2089179)) (node (lf 1368103) (lf 69823216672815) (lf 6913040483) (lf 3195149))) (node (node (node (lf 1417361) (lf 11274616839) (lf 1417361) (lf 1417361)) (lf 15906218149) (lf 118211393167559) (lf 15906726059)) (node (node (lf 118208171532435) (lf 117657945423896) (lf 118208171532435) (lf 118208171532435)) (lf 104465954168998) (lf 14027448519) (lf 811091)) (node (node (lf 10671579287) (lf 119860189937736) (lf 10671579287) (lf 10671579287)) (lf 33539064504365) (lf 14832853197) (lf 16980484317)) (node (lf 127005875314855) (lf 140200551866543) (lf 130307766132901) (lf 3162407))) (node (node (node (lf 1695903) (lf 15301640199) (lf 1695903) (lf 1695903)) (lf 16040452267) (lf 3837319124235667931144) (lf 139104127639757)) (node (node (lf 101715631349911) (lf 126455112319016) (lf 101715631349911) (lf 101715631349911)) (lf 35737953542185) (lf 14027448521) (lf 8523800663)) (node (node (lf 12953329817) (lf 128657491050586) (lf 12953329817) (lf 12953329817)) (lf 103916399665325) (lf 69825364451407) (lf 17114587327)) (node (lf 97318121824421) (lf 141300197744829) (lf 128108608413863) (lf 3227993)))) (node (node (node (node (lf 73733) (lf 12214255621) (lf 73733) (lf 73733)) (lf 10994520702001000833058) (lf 5033730115) (lf 7047258153)) (node (node (lf 29139004497941) (lf 12482723857) (lf 29139004497941) (lf 29139004497941)) (lf 3959873587) (lf 129206509478091) (lf 69826438291535)) (node (node (lf 4093878299) (lf 117659958689846) (lf 4093878299) (lf 4093878299)) (lf 136901614297257) (lf 4353827965996922093590) (lf 141303956185273)) (node (lf 125905424130211) (lf 35738356244527) (lf 14967087265) (lf 17249050817))) (node (node (node (lf 1122313) (lf 15704342533) (lf 1122313) (lf 1122313)) (lf 4094009387) (lf 125907840344261) (lf 128108474212521)) (node (node (lf 47830836387863) (lf 16643981329) (lf 47830836387863) (lf 47830836387863)) (lf 103366241058964) (lf 14832771277) (lf 576521232691560528)) (node (node (lf 1302559) (lf 138550948364346) (lf 1302559) (lf 1302559)) (lf 9150449853405433495704) (lf 52233044189259) (lf 1794235)) (node (lf 56628003282983) (lf 106115691405495) (lf 7181492323) (lf 3244303))) (node (node (node (lf 918828892453732484) (lf 12214255623) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288719399) (lf 127007486173379) (lf 8389501035)) (node (node (lf 7895918115861830975622) (lf 128653061865496) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 104465886920854) (lf 14966972619) (lf 8389599349)) (node (node (lf 14966579351) (lf 136352864600136) (lf 14966579351) (lf 14966579351)) (lf 68723570860061) (lf 16980353243) (lf 2089087)) (node (lf 127005875364007) (lf 9371810785588751548590) (lf 129757943210148) (lf 3309867))) (node (node (node (lf 270353) (lf 15704342535) (lf 270353) (lf 270353)) (lf 8781505959783715651750) (lf 128106595147973) (lf 1135037413930598604)) (node (node (lf 828750302635278484) (lf 139649252048936) (lf 828750302635278484) (lf 828750302635278484)) (lf 66524279119913) (lf 5839151171) (lf 7986667575)) (node (node (lf 2886000675) (lf 126459138850916) (lf 2886000675) (lf 2886000675)) (lf 139100906021021) (lf 12913148743045081579550) (lf 70927023841401)) (node (lf 101716705222823) (lf 106115557171361) (lf 127558852591782) (lf 3285391))))) (node (node (node (node (node (lf 286725) (lf 57349) (lf 286725) (lf 286725)) (lf 128105521225897) (lf 106115288670369) (lf 66527500755045)) (node (node (lf 1450129) (lf 16912539772) (lf 1450129) (lf 1450129)) (lf 91880723694654925561987088) (lf 936859236700815496) (lf 1957999)) (node (node (lf 50031738724379) (lf 117659824472116) (lf 50031738724379) (lf 50031738724379)) (lf 66524279021593) (lf 1802436) (lf 70926621122665)) (node (node (lf 11476983971) (lf 128658296356966) (lf 11476983971) (lf 11476983971)) (lf 139101174472861) (lf 14967038159) (lf 8658083905))) (node (node (node (lf 1220741) (lf 12885991488) (lf 1220741) (lf 1220741)) (lf 102815948431523) (lf 111063963566275) (lf 8121032745)) (node (node (lf 10537312403) (lf 13422960712) (lf 10537312403) (lf 10537312403)) (lf 4279914871868140961828) (lf 1679437) (lf 140203773485231)) (node (node (lf 6241624093) (lf 136351656640566) (lf 6241624093) (lf 6241624093)) (lf 101716973658265) (lf 14899929238) (lf 140754200363192)) (node (lf 125905692598437) (lf 69823350956079) (lf 17248788641) (lf 3195139))) (node (node (node (lf 7379454313395251101828) (lf 16912523388) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11611234469) (lf 47833655337027) (lf 1117020816129196200)) (node (node (lf 87421443301523) (lf 17046839422) (lf 87421443301523) (lf 87421443301523)) (lf 4353710855362368126998) (lf 8707854109071898132676) (lf 576520132911300656)) (node (node (lf 6375596055) (lf 125357211287616) (lf 6375596055) (lf 6375596055)) (lf 270248416591036442) (lf 14967070923) (lf 576529479565672540)) (node (lf 88859811084653856798556166) (lf 106115691372703) (lf 1876069) (lf 3162391))) (node (node (node (lf 1302673) (lf 12886007872) (lf 1302673) (lf 1302673)) (lf 7449600047) (lf 8486466154191170060422) (lf 8389501029)) (node (node (lf 3246879176145877778452) (lf 100066832859176) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 66524279136309) (lf 8781650092566125297862) (lf 7852564533)) (node (node (lf 35736342732825) (lf 126458199326806) (lf 35736342732825) (lf 35736342732825)) (lf 68723570810925) (lf 16980353229) (lf 4722938504900890050622)) (node (lf 26940786663461) (lf 1581121) (lf 4353927054535982596166) (lf 3309887)))) (node (node (node (node (lf 1335431) (lf 1089553) (lf 1335431) (lf 1335431)) (lf 8560118005452542083208) (lf 7121298999747529801888) (lf 7047274569)) (node (node (lf 10134659219) (lf 10201735192) (lf 10134659219) (lf 10134659219)) (lf 797232803100295312) (lf 1663051) (lf 7449960495)) (node (node (lf 87421711769747) (lf 128654940913716) (lf 87421711769747) (lf 87421711769747)) (lf 101717107974313) (lf 14765555860) (lf 70926621024313)) (node (node (lf 55528894275619) (lf 136355146301546) (lf 55528894275619) (lf 55528894275619)) (lf 9298023808194401697964) (lf 17114587295) (lf 8658034753))) (node (node (node (lf 188423) (lf 14362386518) (lf 188423) (lf 188423)) (lf 129204361715875) (lf 11953940561512599404548) (lf 128108608659657)) (node (node (lf 12147957909) (lf 14630920282) (lf 12147957909) (lf 12147957909)) (lf 4279914871868140847124) (lf 6241755205) (lf 1144045712696983726)) (node (node (lf 14832345243) (lf 109963645616186) (lf 14832345243) (lf 14832345243)) (lf 136902151184553) (lf 66526426882121) (lf 2072795)) (node (lf 8412490009117514285188) (lf 69823216705591) (lf 1153043565163184288) (lf 3293443))) (node (node (node (lf 237573) (lf 1187975) (lf 237573) (lf 237573)) (lf 12685025453) (lf 113812943986883) (lf 495455339820105770)) (node (node (lf 118208171548823) (lf 102264782405656) (lf 118208171548823) (lf 118208171548823)) (lf 105015777091735) (lf 6375989319) (lf 958515)) (node (node (lf 10805829783) (lf 138551351017536) (lf 10805829783) (lf 10805829783)) (lf 1548349) (lf 68725718605853) (lf 563013732344234044)) (node (lf 127004935774371) (lf 105015911309487) (lf 4280113054993776934948) (lf 3178785))) (node (node (node (lf 1433735) (lf 14362402902) (lf 1433735) (lf 1433735)) (lf 16040468655) (lf 48933703852103) (lf 139104127639781)) (node (node (lf 88520954929301) (lf 117659019165736) (lf 88520954929301) (lf 88520954929301)) (lf 31339772715033) (lf 12396576851988690042896) (lf 8121147479)) (node (node (lf 12953329823) (lf 139652339056726) (lf 12953329823) (lf 12953329823)) (lf 106115557187757) (lf 1826911) (lf 141304358756543)) (node (lf 3837174991453258285064) (lf 4722659250934311747616) (lf 4353927053985891008550) (lf 3293515)))) (node (node (node (node (lf 1597603) (lf 11275378728) (lf 1597603) (lf 1597603)) (lf 58827831877675) (lf 9445602264933327044768) (lf 57731273269289)) (node (node (lf 1220629) (lf 12080783412) (lf 1220629) (lf 1220629)) (lf 3691421747) (lf 12175256455500821782594) (lf 8523735119)) (node (node (lf 981871590655615122) (lf 102266795671606) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288719513) (lf 65426915254295) (lf 4464643554372395663416)) (node (node (lf 88255274378863047984037892) (lf 139654620758136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9298023808193998979228) (lf 140202699579551) (lf 17249067201))) (node (node (node (lf 1237127) (lf 15301910628) (lf 1237127) (lf 1237127)) (lf 1053944579064430763) (lf 125907840311491) (lf 128108608430249)) (node (node (lf 30238247673875) (lf 15436226662) (lf 30238247673875) (lf 30238247673875)) (lf 103366442524836) (lf 14832738507) (lf 8657952817)) (node (node (lf 12684861589) (lf 126456320278586) (lf 12684861589) (lf 12684861589)) (lf 9150449853405433594024) (lf 1549304248486395928) (lf 2089147)) (node (lf 30239321546787) (lf 69823216672799) (lf 7181475939) (lf 3260685))) (node (node (node (lf 1417373) (lf 11275395112) (lf 1417373) (lf 1417373)) (lf 15906349229) (lf 127007486189767) (lf 1071986469458493610)) (node (node (lf 118209782145171) (lf 119856968712216) (lf 118209782145171) (lf 118209782145171)) (lf 104465954168982) (lf 14966989007) (lf 811059)) (node (node (lf 12819095707) (lf 125357748158536) (lf 12819095707) (lf 12819095707)) (lf 33539064504349) (lf 16980353243) (lf 141304224653501)) (node (lf 100617059360931) (lf 140200551833775) (lf 128108474179749) (lf 3227943))) (node (node (node (lf 1695919) (lf 15301927012) (lf 1695919) (lf 1695919)) (lf 12819226791) (lf 3837319128084159971336) (lf 139104127639725)) (node (node (lf 101715631349909) (lf 128654135607336) (lf 101715631349909) (lf 101715631349909)) (lf 35737953542169) (lf 14027432137) (lf 8523800631)) (node (node (lf 7084274890716363292816) (lf 136354072559706) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 103916399665309) (lf 69825364451359) (lf 140203773386943)) (node (lf 101716168335525) (lf 106115691389089) (lf 131407143297191) (lf 3277149)))) (node (node (node (node (lf 172037) (lf 12214902838) (lf 172037) (lf 172037)) (lf 10994736874783114616866) (lf 5033746499) (lf 66527500738633)) (node (node (lf 10182836931262867980292) (lf 12483436602) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1482805) (lf 129206509461699) (lf 69826438291503)) (node (node (lf 6241361947) (lf 119858981978166) (lf 6241361947) (lf 6241361947)) (lf 136901614297241) (lf 4353854988144777674774) (lf 17181909224)) (node (lf 99517413499043) (lf 35738356244511) (lf 17248805073) (lf 17249018049))) (node (node (node (lf 40134926082057) (lf 15704563818) (lf 40134926082057) (lf 40134926082057)) (lf 3288703013) (lf 15369576645) (lf 136904835670185)) (node (node (lf 47832447000599) (lf 16644186232) (lf 47832447000599) (lf 47832447000599)) (lf 846777897163456660) (lf 15906513101) (lf 576521232691560496)) (node (node (lf 2214846487) (lf 139650460008506) (lf 2214846487) (lf 2214846487)) (lf 9150449853405299277976) (lf 52233044189211) (lf 1144052859522465978)) (node (lf 56628540153895) (lf 106115691405487) (lf 6913024067) (lf 3260687))) (node (node (node (lf 253969) (lf 12214919222) (lf 253969) (lf 253969)) (lf 4228259887) (lf 127008023044291) (lf 7315742797)) (node (node (lf 7896026205551422750854) (lf 136349643374616) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1515577) (lf 16040714443) (lf 8121131109)) (node (node (lf 14966841503) (lf 138551887888456) (lf 14966841503) (lf 14966841503)) (lf 35738221977645) (lf 14832853149) (lf 576530579211534430)) (node (lf 6715398561535624495238) (lf 9371810785588751548574) (lf 127558718357668) (lf 3178801))) (node (node (node (lf 401425) (lf 15704580202) (lf 401425) (lf 401425)) (lf 1450033) (lf 128107132035271) (lf 1135037413930598572)) (node (node (lf 828746454143238280) (lf 100067638165556) (lf 828746454143238280) (lf 828746454143238280)) (lf 66524279119897) (lf 5839151123) (lf 2039929)) (node (node (lf 3422871587) (lf 128658162139236) (lf 3422871587) (lf 3422871587)) (lf 106115557138605) (lf 14967070935) (lf 8658083965)) (node (lf 101716168335497) (lf 141300197728441) (lf 1071984270166769830) (lf 3195253))))) (node (node (node (node (node (lf 548869) (lf 1105925) (lf 548869) (lf 548869)) (lf 6789194545579406164104) (lf 141300197695665) (lf 57731273498697)) (node (node (lf 1712273) (lf 17046683655) (lf 1712273) (lf 1712273)) (lf 106114751783085) (lf 1044945627757707400) (lf 7449960551)) (node (node (lf 50031738740763) (lf 119858847760436) (lf 50031738740763) (lf 50031738740763)) (lf 94300641405253634983526424) (lf 1802388) (lf 70926621122649)) (node (node (lf 93469629776035) (lf 136354877866086) (lf 93469629776035) (lf 93469629776035)) (lf 139100905971885) (lf 17114587351) (lf 8658067577))) (node (node (node (lf 1351813) (lf 13422362629) (lf 1351813) (lf 1351813)) (lf 129204227498147) (lf 1613893) (lf 7047028777)) (node (node (lf 12147925139) (lf 14362001425) (lf 12147925139) (lf 12147925139)) (lf 4279914871868140961812) (lf 5167996997) (lf 140203773452495)) (node (node (lf 10805813403) (lf 138550679928886) (lf 10805813403) (lf 10805813403)) (lf 136901614280873) (lf 14430027926) (lf 140754200363192)) (node (lf 125906229469349) (lf 69823350956063) (lf 140752388325584) (lf 3219847))) (node (node (node (lf 237585) (lf 17046683653) (lf 237585) (lf 237585)) (lf 12684992683) (lf 47834058006599) (lf 1117020815994978472)) (node (node (lf 100615582834835) (lf 92369177608216) (lf 100615582834835) (lf 100615582834835)) (lf 4353683833214512447510) (lf 1695823) (lf 974965)) (node (node (lf 6375858207) (lf 126456722931776) (lf 6375858207) (lf 6375858207)) (lf 279255615845777434) (lf 999920078253801626) (lf 576529479565672508)) (node (lf 88859811120685952352403462) (lf 140200686117047) (lf 4280131071041755430980) (lf 3227927))) (node (node (node (lf 1433745) (lf 13422362631) (lf 1433745) (lf 1433745)) (lf 11879702699) (lf 8486466157489704943750) (lf 8389501005)) (node (node (lf 3246879172297385738248) (lf 102265856147496) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 35737953558569) (lf 1712209) (lf 13724936103172250566708)) (node (node (lf 10625612834976808796176) (lf 128657222615126) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 68723570810909) (lf 16980353181) (lf 572022031244836926)) (node (lf 2066251531580122365960) (lf 35738356260913) (lf 4353927054535982596134) (lf 3178821)))) (node (node (node (node (lf 1597575) (lf 1187973) (lf 1597575) (lf 1597575)) (lf 8560118009301034123400) (lf 9445602264933595545776) (lf 7047274537)) (node (node (lf 10403094675) (lf 11274616849) (lf 10403094675) (lf 10403094675)) (lf 864788446912544912) (lf 58829979623499) (lf 8523735143)) (node (node (lf 102815008776339) (lf 136351522422836) (lf 102815008776339) (lf 102815008776339)) (lf 101717107974297) (lf 1761367) (lf 4722911483303528562776)) (node (node (lf 29140078370853) (lf 138554169589866) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401697948) (lf 122610245099727) (lf 17249067261))) (node (node (node (lf 319495) (lf 14630469637) (lf 319495) (lf 319495)) (lf 129205167022243) (lf 13490495683) (lf 128108608659625)) (node (node (lf 12147990677) (lf 15301640209) (lf 12147990677) (lf 12147990677)) (lf 103916265447573) (lf 7315628109) (lf 1076488969238724782)) (node (node (lf 10805813397) (lf 117660227125306) (lf 10805813397) (lf 10805813397)) (lf 136902151184537) (lf 48934106505241) (lf 2072763)) (node (lf 8412526040113556504708) (lf 69823216705583) (lf 140752388227232) (lf 3350935))) (node (node (node (lf 9887797121271134814212) (lf 10200743943) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906250925) (lf 118210990497987) (lf 486447590205374506)) (node (node (lf 118209782161559) (lf 105563317338136) (lf 118209782161559) (lf 118209782161559)) (lf 101717107859607) (lf 7449862223) (lf 974947)) (node (node (lf 12819112095) (lf 139650862661696) (lf 12819112095) (lf 12819112095)) (lf 35738222026805) (lf 1567303803656044572) (lf 17249050861)) (node (lf 100617059377319) (lf 105015911309471) (lf 4280131071041755185188) (lf 3277089))) (node (node (node (lf 1695879) (lf 14630469639) (lf 1695879) (lf 1695879)) (lf 11745452199) (lf 48933703852101) (lf 130307900350669)) (node (node (lf 84122774184073) (lf 119858042454056) (lf 84122774184073) (lf 84122774184073)) (lf 66524279136297) (lf 114912858317001) (lf 8121147447)) (node (node (lf 106113677893785) (lf 125358956118106) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187741) (lf 69825364451415) (lf 17114718431)) (node (lf 3837174995301750325256) (lf 4722659250934043246624) (lf 131407277777095) (lf 3342667)))) (node (node (node (node (lf 873787397950718084) (lf 12080021509) (lf 873787397950718084) (lf 873787397950718084)) (lf 58827831894059) (lf 9445602263833815416992) (lf 8121032805)) (node (node (lf 15944596496403) (lf 12214255633) (lf 15944596496403) (lf 15944596496403)) (lf 3959857203) (lf 12175328513094859710530) (lf 8523735087)) (node (node (lf 981886983952629915) (lf 105565330604086) (lf 981886983952629915) (lf 981886983952629915)) (lf 136902151184567) (lf 4353854988144777773126) (lf 4722911483302723125304)) (node (node (lf 95119098552483) (lf 139654889193596) (lf 95119098552483) (lf 95119098552483)) (lf 1564735) (lf 9371950412022486253726) (lf 17249050873))) (node (node (node (lf 1368199) (lf 15435874309) (lf 1368199) (lf 1368199)) (lf 1053944579064422562) (lf 15369543875) (lf 136904835899593)) (node (node (lf 47830433718291) (lf 15704342545) (lf 47830433718291) (lf 47830433718291)) (lf 103366442524820) (lf 15906480331) (lf 8657936433)) (node (node (lf 14832345237) (lf 128655343566906) (lf 14832345237) (lf 14832345237)) (lf 9150449853405433594008) (lf 1794139) (lf 1925339)) (node (lf 56627600613411) (lf 96111964126363120197550110) (lf 6778806339) (lf 3162383))) (node (node (node (lf 1679517) (lf 12080021511) (lf 1679517) (lf 1679517)) (lf 8707709976289488486564) (lf 127008023060679) (lf 1941613)) (node (node (lf 118209782210711) (lf 125354526933016) (lf 118209782210711) (lf 118209782210711)) (lf 101167352037526) (lf 16040730831) (lf 679987)) (node (node (lf 14966579355) (lf 126457259802696) (lf 14966579355) (lf 14966579355)) (lf 68723570860085) (lf 14832853149) (lf 141304224522429)) (node (lf 127005338427555) (lf 140200551833759) (lf 130307497435301) (lf 3260711))) (node (node (node (lf 927837191354318982) (lf 15435874311) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452263) (lf 3837319128084159954952) (lf 139104127590605)) (node (node (lf 6789122479188201341064) (lf 136350717116456) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524816023605) (lf 941365585509941392) (lf 7986798679)) (node (node (lf 1335331) (lf 138553095848026) (lf 1335331) (lf 1335331)) (lf 139100906021045) (lf 69825364418639) (lf 1153061708313116862)) (node (lf 92919941079177) (lf 141300197744825) (lf 130857454854342) (lf 3318163)))) (node (node (node (node (lf 303109) (lf 12482723845) (lf 303109) (lf 303109)) (lf 96218878664867) (lf 13356277955) (lf 66527500738601)) (node (node (lf 86321931657363) (lf 12885426193) (lf 86321931657363) (lf 86321931657363)) (lf 31339638579237) (lf 981897982156300482) (lf 140203773485287)) (node (node (lf 2214830101) (lf 125356540198966) (lf 2214830101) (lf 2214830101)) (lf 106115288703145) (lf 4353854987594686316566) (lf 140754200363192)) (node (lf 125905692565667) (lf 69823350956091) (lf 17248805025) (lf 1157564759124410560))) (node (node (node (lf 110512261243017) (lf 16643981317) (lf 110512261243017) (lf 110512261243017)) (lf 4094042157) (lf 15369609413) (lf 1117020816129425608)) (node (node (lf 47832446984211) (lf 16912449553) (lf 47832446984211) (lf 47832446984211)) (lf 1499191) (lf 14832738501) (lf 495455339618631728)) (node (node (lf 4228128799) (lf 109964048269376) (lf 4228128799) (lf 4228128799)) (lf 1531963) (lf 51133398212635) (lf 2072701)) (node (lf 56628540137507) (lf 106115691405471) (lf 6913024035) (lf 3293455))) (node (node (node (lf 385041) (lf 12482723847) (lf 385041) (lf 385041)) (lf 4228243499) (lf 127008023109831) (lf 68726792478821)) (node (node (lf 1253401) (lf 138548666662936) (lf 1253401) (lf 1253401)) (lf 35737953558581) (lf 14966972615) (lf 8121131061)) (node (node (lf 8191210140627843104918) (lf 139651399532616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311925) (lf 1810637) (lf 576530579211534398)) (node (lf 8486285992611741450374) (lf 9371810785588751483038) (lf 129757741613220) (lf 3178809))) (node (node (node (lf 663569) (lf 16643981319) (lf 663569) (lf 663569)) (lf 3288719401) (lf 128107132035269) (lf 1067481769849749676)) (node (node (lf 828750302635278472) (lf 102266661453876) (lf 828750302635278472) (lf 828750302635278472)) (lf 35737953443865) (lf 6107586627) (lf 70926621139049)) (node (node (lf 6644097059) (lf 136354743648356) (lf 6644097059) (lf 6644097059)) (lf 106115557138589) (lf 14967070927) (lf 70927023841345)) (node (lf 128105521160359) (lf 106115557105825) (lf 130857387475110) (lf 3252619))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139269) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034123428) (lf 141300197695649) (lf 57731273498665)) (node (node (lf 1204243) (lf 17046757502) (lf 1204243) (lf 1204243)) (lf 106114751783081) (lf 1044949476249747592) (lf 8523735147)) (node (node (lf 50031738707987) (lf 125356405981236) (lf 50031738707987) (lf 50031738707987)) (lf 94300641436780481776779288) (lf 1605780) (lf 70926621122617)) (node (node (lf 1351717) (lf 138553901154406) (lf 1351717) (lf 1351717)) (lf 139100905971869) (lf 14967038111) (lf 70926889590849))) (node (node (node (lf 1613957) (lf 13422862408) (lf 1613957) (lf 1613957)) (lf 129205167038635) (lf 55530236715075) (lf 66527500509225)) (node (node (lf 99516339658901) (lf 14362484822) (lf 99516339658901) (lf 99516339658901)) (lf 4279896855820162596884) (lf 6241755211) (lf 140203773452463)) (node (node (lf 10537361557) (lf 139650191573046) (lf 10537361557) (lf 10537361557)) (lf 136901614280857) (lf 122060220711062) (lf 2089213)) (node (lf 125906229502117) (lf 34638576148527) (lf 122060556337312) (lf 3252619))) (node (node (node (lf 368657) (lf 17046741118) (lf 368657) (lf 368657)) (lf 15906218155) (lf 56630687899719) (lf 1925227)) (node (node (lf 118207768879251) (lf 98966247473176) (lf 118207768879251) (lf 118207768879251)) (lf 4353710855362368028694) (lf 6376005711) (lf 958563)) (node (node (lf 3468267126628559306774) (lf 128655746220096) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 12819325083) (lf 1810525) (lf 576529479565541436)) (node (lf 96218610196643) (lf 140200686117039) (lf 4280131071041755430948) (lf 3277079))) (node (node (node (lf 1695889) (lf 13422878792) (lf 1695889) (lf 1695889)) (lf 11879702695) (lf 1646665) (lf 8389500973)) (node (node (lf 3246879176145877778440) (lf 105564391079976) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 35737953558553) (lf 5436465225) (lf 8523817079)) (node (node (lf 106113677910169) (lf 136353804124246) (lf 106113677910169) (lf 106113677910169)) (lf 95507501207548606221221916) (lf 16980353229) (lf 17249067231)) (node (lf 3837174995301750325284) (lf 35738221944865) (lf 4353900032388126785574) (lf 3162443)))) (node (node (node (node (lf 1335443) (lf 10201636888) (lf 1335443) (lf 1335443)) (lf 8560118009301034107016) (lf 9445602264933595545760) (lf 66527500755017)) (node (node (lf 10403111059) (lf 11275477032) (lf 10403111059) (lf 10403111059)) (lf 864788446912512144) (lf 58829979639883) (lf 7449927759)) (node (node (lf 120407194820755) (lf 138550545711156) (lf 120407194820755) (lf 120407194820755)) (lf 136901614297269) (lf 52232775721031) (lf 4722911483303528562744)) (node (node (lf 55528894308389) (lf 139653681234026) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401632412) (lf 122610245099679) (lf 17249067257))) (node (node (node (lf 581639) (lf 14630821978) (lf 581639) (lf 581639)) (lf 837765199746654370) (lf 125907571876035) (lf 136904835915977)) (node (node (lf 6641530511650192507012) (lf 15302008932) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 101716973625493) (lf 14027432139) (lf 1144045712696787118)) (node (node (lf 12684894365) (lf 119859250413626) (lf 12684894365) (lf 12684894365)) (lf 136901614182553) (lf 66526426882073) (lf 2089195)) (node (lf 8412526040113757855876) (lf 69823216705567) (lf 140752254009504) (lf 3178765))) (node (node (node (lf 1286289) (lf 10201653272) (lf 1286289) (lf 1286289)) (lf 12684992677) (lf 127007083520195) (lf 16040960235)) (node (node (lf 100615985488019) (lf 109961363914776) (lf 100615985488019) (lf 100615985488019)) (lf 105015642742935) (lf 14027448523) (lf 974899)) (node (node (lf 14966595743) (lf 117661166649416) (lf 14966595743) (lf 14966595743)) (lf 68723839311931) (lf 1810651) (lf 17249050813)) (node (lf 127005338443943) (lf 140200551866551) (lf 130307766132933) (lf 3178789))) (node (node (node (lf 1433759) (lf 14630838362) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 3246987285079943315464) (lf 130307900350637)) (node (node (lf 101715094462613) (lf 125355600674856) (lf 101715094462613) (lf 101715094462613)) (lf 66524279136281) (lf 14027448525) (lf 8523800679)) (node (node (lf 12953329821) (lf 126458467762266) (lf 12953329821) (lf 12953329821)) (lf 139101174472891) (lf 52232909938719) (lf 17114718399)) (node (lf 3837174995301750308872) (lf 4722659249834531618848) (lf 131407277777063) (lf 3178833)))) (node (node (node (node (lf 1089541) (lf 12080685108) (lf 1089541) (lf 1089541)) (lf 58827831861283) (lf 1597507) (lf 7047258185)) (node (node (lf 29138736029715) (lf 12215001142) (lf 29138736029715) (lf 29138736029715)) (lf 3557187603) (lf 113813212455107) (lf 69826438324327)) (node (node (lf 1286173) (lf 109963377180726) (lf 1286173) (lf 1286173)) (lf 101717107875993) (lf 4353854988144777773078) (lf 4722911482203211497528)) (node (lf 99517145063587) (lf 35738356244535) (lf 17248805085) (lf 141304224751809))) (node (node (node (lf 1630343) (lf 15436128358) (lf 1630343) (lf 1630343)) (lf 1417261) (lf 13758963909) (lf 136904835899561)) (node (node (lf 30238650343447) (lf 15704662122) (lf 30238650343447) (lf 30238650343447)) (lf 101167217803412) (lf 14027432133) (lf 8657707057)) (node (node (lf 14832607389) (lf 136351925076026) (lf 14832607389) (lf 14832607389)) (lf 9150418326558640242840) (lf 52233044189267) (lf 1925307)) (node (lf 30239724216359) (lf 96114251527134608588390430) (lf 6778806307) (lf 3211535))) (node (node (node (lf 1679533) (lf 12080701492) (lf 1679533) (lf 1679533)) (lf 1433647) (lf 118211393151171) (lf 7315742821)) (node (node (lf 6715326495144419672198) (lf 126454038577176) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 855785096552431766) (lf 13893198023) (lf 531488534281470002)) (node (node (lf 12819095703) (lf 128656283091016) (lf 12819095703) (lf 12819095703)) (lf 68723570860077) (lf 14832853197) (lf 1153060608667254972)) (node (lf 127005875298467) (lf 7084410014100092207262) (lf 129757943210180) (lf 3309863))) (node (node (node (lf 139273) (lf 15436144742) (lf 139273) (lf 139273)) (lf 16040583343) (lf 114912455614661) (lf 139104127590573)) (node (node (lf 720660063086346376) (lf 138549740404776) (lf 720660063086346376) (lf 720660063086346376)) (lf 31339638497305) (lf 6107619411) (lf 7986798647)) (node (node (lf 2617548835) (lf 139652607492186) (lf 2617548835) (lf 2617548835)) (lf 139100906021037) (lf 69825364418591) (lf 2105473)) (node (lf 128104447402149) (lf 141300197744801) (lf 130857454854310) (lf 3342687)))) (node (node (node (node (lf 565253) (lf 12483338298) (lf 565253) (lf 565253)) (lf 102816082665643) (lf 13624713411) (lf 57731139051561)) (node (node (lf 99516071190675) (lf 12886089792) (lf 99516071190675) (lf 99516071190675)) (lf 33538930286629) (lf 1053955576194228418) (lf 131407411994831)) (node (node (lf 4093878293) (lf 126456051843126) (lf 4093878293) (lf 4093878293)) (lf 106115288703129) (lf 122609976533143) (lf 17181909176)) (node (lf 125906229436579) (lf 35738356211743) (lf 17248788689) (lf 3162371))) (node (node (node (lf 6198790635083801870468) (lf 16644087928) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315267629) (lf 8412634141899923931268) (lf 1117020816129425576)) (node (node (lf 84022336846697872777953286) (lf 16912621692) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 34638307581975) (lf 15906480325) (lf 576521232691363888)) (node (node (lf 2080595991) (lf 117660629778496) (lf 2080595991) (lf 2080595991)) (lf 279256166205636650) (lf 52232909840411) (lf 70926889558077)) (node (lf 56628540203047) (lf 140200686117051) (lf 7181459523) (lf 3326223))) (node (node (node (lf 647185) (lf 12483354682) (lf 647185) (lf 647185)) (lf 4228243495) (lf 7896134315035445444742) (lf 59930565189677)) (node (node (lf 18143619768341) (lf 139648178307096) (lf 18143619768341) (lf 18143619768341)) (lf 31339772813353) (lf 16040714439) (lf 8389566565)) (node (node (lf 1318945) (lf 119861129461846) (lf 1318945) (lf 1318945)) (lf 68723839311917) (lf 2072797) (lf 576530579211403326)) (node (lf 8486322024707295297670) (lf 9371810785588483047582) (lf 1892455) (lf 3277117))) (node (node (node (lf 1187977) (lf 16644104312) (lf 1187977) (lf 1187977)) (lf 4362477613) (lf 114912455598217) (lf 1135037413930401964)) (node (node (lf 828750302635262088) (lf 105565196386356) (lf 828750302635262088) (lf 828750302635262088)) (lf 66524816023593) (lf 6107586579) (lf 70926621139033)) (node (node (lf 11208532131) (lf 138553766936676) (lf 11208532131) (lf 11208532131)) (lf 139101174472885) (lf 17114587355) (lf 8658083961)) (node (lf 128104984289445) (lf 141300197728433) (lf 1908841) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p2479041 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c415085cd05b6007400d82bf102a0bcc410879714b6210440e86e1052a2aaa15fca5913f20afc1ca82fd148220421f3c29514390a8600180bb016203843d4881914fe0a8450388208543298440a801d00321c7c38d83190bfe20440f7801d00360f9c15047a990321e6c3ca8821108229a440a8a5913f20c3c1ca81b114cd144637089f2800720a405880030a221e9e16d871e8a230afc404880505ce0bcc17e8819102a204452c89f9039a149429184dd02b601d2001c0b101c220a4001871b0bfe1494220801f003211c44128aaf15222a0c40c41e5883a1182001c2bf151a000c1ca80b10742206452c82d305b2079440a41418dde0502001c003057f1e6c410400380062a320e2c30f0e41000e3bb882901c202c440488050036006400180011006148c292856b09ba0afc074813b0b2e161c2818075083a095c23085df0a2220640608a450f8e20443d487d5038a28f2288c6f30ebd0afe2b5877708aa20d4377875e81c3144441480b101c220f42988a2b104a21143bf80b1057e20a234cc6110e1d0afe373852515421154346883482831a643ad40e1905203840a088210f36281c40c87a7057e2a5a3d3c0b101c21e6c551881515360a4c53b8a9687cb1a343ad414181c22a3c40c8aaf151e206441480e10162007400d8001100629941ca814114b2030440a87c50f4e1ee41f288450f1a29721f2c39514b22054403880307460e74030881d098a283416981e583620c64408801d003600640f283e50541299654c8abd13f20c3c3908a650dde20d42f8852494cb1c842ff81b1003a00645498a64951f20a45478397074220743998844951f02c454c80b10de62a3a55fc35d07d52af640a879514d22102549c777143618c45494abb8876175a55cca311466288c1e281d1108a20d4304877f156f1bac3864ab5878a28ca559ca550e252aae1aa82a88b9b2aac2e6882095631a344fec5b10bc5173616d8a61102a0bdc40889fd0e3917262e486c70b9927f62ff801f0032293431d89fd10692aae16d801f00320bcc17e8815102227e40e8871d106a17fc31d89fc94b70ee4169451383a217da288c0bb103202c400e801b0a2614bc28880e1107a2abc3cd879515562084420839514b2296a557c01d00321c7c38d8319062a17fc4088821155b0a040f74aab8eee1e3c3af8844955311542fa4aa783a2288a552c27300e92a4600e80190bfe2a42551c3210e3d2a862918a9f8ad61d6a54ec57b0a4529de54c8a77107a148c2b5877f0ebd286636d8a19106129de00e801b0e3e1c6c190832b102a20440dd88350c5229da54dc0b10de62a665158844952f007400c871f0e360cac2ff8a64952b1b644d84a93947e20d2548c63b14c92a3e291856b0f061d7a546c78f10892a2e22a852695131574543c4370a052a1614c82c095071c6c4fb88350c7606ec4084a818c76286a53fc01b003203a253ec6ed0f0e29e253dc75f099a1d7253cc6d90e2129de41886e3054d29d636e871094e7125c2114a718f3220241e0837f0612105415982d5049207c41454a6f8d261d6a536c6eb0e21296e52d881494d715b43af4a69803a006c52d4a67803a006439085ff148229960f5881094831e3c42286f103a2290441a4a638f2a2986187871e94bf10f402c4a5d9082296e1ae82a094b30c3c1694a57869e1d1a52ac6d914a71c9c4204a518862140a527c67700b129363188a4b86561c72524c1810461291e3cd871a948b0c64521c1d105a929063bb8a3f8d1a1d7251ec01d00320a040f24a3b86421c7251cc01d00360a4c1534a378f021d7c51ac56b0a4528ce18482d29463202400b86db0dba1b64418881510820c2c0d282b3070a0e1c02c843d0cea1772517c781108928b634185f6945716142914a298f021c42513c56b0ec928961c0805894470c2c16a4a218f2e1c7a50fc7950e3d287600e801b054d286e192872094331b644208a178876157c2814a158bf211042384a138db61c4a508c6db0b951f4e3fe87d285570c5438e42a185421b2c1554a0f8d9e0a9a506c2d9101220141e683cb00e9282e18482d494131e5c503c3150e3d28164fb8824940710ec2444a018c521c6a4ffc4550bf127f6412844708e127ee3c985850b5927e618782d493ef115429249f58dba1c4a4f9c29506aa0a8a4f8c7790e1d27be2d885c693db1e3c38f49eb814a14123f3c37b00b11f963f387ff0fc9278626f89e093d31a9c26f807493cf1de44f2c6e70eb9278e2d9865d0c91278613b807493bf1b841ae877d0e8927760dd85e4837f195c2e241bd837a06fc4dbc9b7000d276e174870e93b3061c2ee49d781260a9a4eac0bb0585274e0dd82c093a302ec28b47b78bba175c31b81a88f631edc3d2c04d0f4a1ec24e7c6850bc91e7e3cf8006939b001c026879f0ffe1eba4e5c6150b8d272617489ac938f19cc3388058938b1b7415149c38c121c324e0c6f307561d724dfc663137b0d743a249bb88aa14824dcc6f50bc526de03087a310021eda4dac7b700c10406080809301211c5e14c86d68e2b1c5c36287149367033429249b18c121ba438749af83a217e24d6c6db0c2a1c3a4d5c0ab0a0d26a60d285da934f182448449a585ea24524d1c91513430bfc471499f922e14ac48c499d9336245417a88fa93370b8c17488fe9333265c4be86011309265e30a860912f1) (q (ReplayFast.packedGroup 6 0x2c6e3bb871f0abe22fc54b88a716361be45984b33831e07aa58dc7770e362a5c453856b0a9e22ac58d8b31912e0c545984b1b8eee2c6c598c789113d2c6e16d832b15460cb4447889311160a4c05d8b1b114618bc45981bb05892c6e05d84f70a5a145a559ca9700ce018c2a78594952f1614461855f117e1dec2cb8ab3152e1c7c45d4a97952e225c58d85850abe22fc4618b2b16612ace2cb8a97163616142af88bf118615ac2a382db156622ec598c9ad115e1b64042807f13e217fc3108b2f9406228a559c8970e362acc59388ae965b198c3a14ab38dbe020c040875f01820e5444f8ab308212c9e3148b269657020403f82db05c60bbc594c89311162c9605580fe963f19543a14a978b0a157c45f8b251176230c58d856b0a8e165c58f82db0db21de454b889f06221fdc4474a9785b61b644f88a970c46224c185888e963f1de404180810ebe2c7c1ca889b08260e7444f4b2787ca22ca592cb250b2e1c7a592c5851186157c45f8547062a0c3c44f889316471df4590c35d0dc21d1a58fcae3163b1cdc45b4b1b8b0a157c45f88c30d8a1b9c37986ef1176225c459859714c21c7c38d8893062a18a444f88af0efa26fa58cc08100fe033418d80fc962f1a1458ac5b90bc52c4e21d89ad115d2c4605282b895eb020403f82db05d20c0457a8896961f180c3874333866602ac19c4b0d8dc6063c4f74b0b810a01fc584c4550c5e121a583c5b113b92c163c180c09607063c1514b0185020fa257fc0c1112d2bf60c785c895f716c436b4af9819a0c4c07e4af7810201fc16d82fb15eb222c06680fc95431bd45504af3810201fc16d830115e303f44454aef831e0a9a4e8c6f913a12bb614081ec95d7020403f80631096036406d830d01fd2ba614086ba95cf19742e34ae5810601fc18c8a9095c71a1c3ad4ae18b662b7e32b85c695bb0c6416a4aab810601fc16d82ef15552b6e0eb85fc95b3075c2fc49cb8db6272a56bc6970bc52b563cd871c95a70a641614ad1861e0aca567c6db0dd2180c3864acd8d2e1792565c3030e292b1636d8ac4959319743a54ac7872e0b0a562c787158719743a24ac18376179a55ec0bb01cd2ae636d85b30cae18542e247a390021e8a3d8c7b100c12a6e041808105ea0b8c54d889e813302641524ab78dd21c4a4e2c2f5052a0d344e247af8f5e0132559c34b0e8d2abe1aa8746955708340e888968f4318cc181888e8f3f1e843cf4aa1888e145254dc89715330f142094a9786ba1e1c3a347618cb21d0a1c6c783073a1d821c5c38d00a60e2a549c311152307441064a2587062892547c4bb096e175a546c31105a12a0e4be8617133211544ac4a7f82de15942d44a778c4a18344ac8455130929c653888e90c32254a538c6250c2e23ba534c14b02ae1042533c32914cb05c407e4a5d86fe0ad252ac4530be9294e31382ff0e29291605485610a1529062958ab6947b14ac5364a3983920b5251bc60f0e1928c62c18a2f88a2149a514c6dd0e1d28662ff870e941f1a0c3ad4a0d83ae0b522cec59d01f92816376870e90831bac387482d888217f2412c6270e2920260d882c0900f1874387480387421d723fbc6230e1d1f861d082c081831bcc06047a9864e1c82070c3270e3d03061d0875e8007093c15b400181620384001883d000202ec40c80c106060bec1808811102a2ae441043b580c20ed43dd87f90fc1030600080bb1032000c41e80e1016203043d4884514a620644108845078a28cc40a86dd0f0a29b23d4c8211012201400b87a90db61b7436c8831102a2104519830906fe0f041e182d5056a0acc03a80ad014a05fc0d3801500b210cc33a8567092e13bc26147a98efe29b2060c001000620f406086d9108220943c086eb0e561cb4416881d0ada17361ce875e81830004001883d01c21e2c536404b8dd616e43048019888e178a000c0e1000620f42e687a90fee0bec025880700360064000880301d204ec06047f785f61b743fb878b0f8d1fde00e801b141d1f1e17d8a748f53000c41e82fb0dba28e22e6c829000620f40588809100a005c40a85cd10321f1c4108a3306120f041e180750f521b6c36c883110820dfc15a82b3015a02940d3819f002a016422b843314e51ea6001883d0b9a20643e388210162205451983c5108a0c2416a80e10f520c0c40881d1106a1f5630487cb8efe1b9c38647a9800620f42e688190f8e2084058881514660f1442280e1003600643d48779108203a40af8a708f53000c41e85cd10321f1c41080b1102a28cc1e287a91089030606081650f861ffc3e547c78b9a20644148003107a038405883010faa1b1451888110f8e1c545598a2e8f8f184431387c68fab20a40588a99000620f418080e10dce28a23d4c0e10dce1c422e6c815000620f407080b11012005c3d487d51042173436d86d9106221041bf87f70cee19d402c856913e702b428247f79012005c3ab85670ad201640d385dd0a020ae22e6c0e1000620f42e6884514a60bbc37687850e211736001883d0efe000c41e82ef01c217323eac8290faa1fdc412ca5510891fde37683a1146d1f564148a9905de1bb451447c7940a20d23e2c28708151efe1b482b28f531ddc001883d05de03843d48a19104a1eb631087148f531ddc17785cd8dda1c4215fc7f7054301843d687be8007000c05d881901c2) (ReplayFast.packedGroup 6 0x15c1c94bfd89ee2e325fdc03d01f92fe630a870c97ef0e543ae4bf588ba17f25f9c1710b5d2fc636e89b097df0cac3cd8bca97db15ac2d34beb807a03fa5f4c1b1088217e25f3c56d0eb52f961958bca97c7068c2ec47b58f6a018258ac5890ee9098e2238b1484c3098c13082c0824304841524be18cb21d125efc27b0d752f7631b872097b7198c35c47a38f46001a5ecc09305492f5e0b8841297ab06040d64bd389e6169a5e8c44d0a412f3e17189ac946f14ac51b4bcd8a561c325e5c6370e392f263318744978f18ec39047238c761c8a5e2c5830a412f0e22b85209783126c211467b834a1efa33cc67900ae19ea5dfc5b10dde1a342f24bbd83a20b425ddc61915d12ee64e0875d176f0e7448a4bb5976a1bcc37c896a976b2464378892697671bac3768918976326243788962975f075c16c4bad80aa014c33e4bab8d921b145d143db82ae056c29143d987b601bc1ec4ba987662e9e2bb875e974b1dfc3874ba381762e862968518973f0a041ce83e8973b0f344f04b9b8ac6159402c43f187f60fc41684b9980aa015c1c44b9782b60f725cac6590d712c3e37486db161d2e4e1e180c905a52e46398873912752e3e4bb8733125d2e3637b85b90dad2e2e49a834f128d2e262dc85e4970f0a641cb82c0970b06642ec4b8385322e0637b89d296ff00ec2384aa5806a2a925bec023004e141a5bdc2950526244a5bcc4f70dad2dde2d885b313051c5e37c871696eb063c2e347b58ffe1ed25b9c41f093d2dc604980e496df0a541514b6d879e0b625b5c6f50a292da60dd85e896cf0a4c4ea4b6585021b0a559c08500fe11042238ab296c718042e24b61869e1d225afc6870de21d6a5acc6850c912d463c8871e969f19743a14b4d8e6a22da593c54f0ed5154e2a9876b8abe1daa58ec4f715f52ac630086ef15612bae17a8af515d51dae0278085010216b43bb88bf0ed622bc36f854716592bde0e585f68ed7013c04280810a8e157c45f85ad0eee2c9c2af88bf0ed62d64027854716a222ec36c8b1d11662d345a7889315ee27c25a7c547009e2d645a74b4d8bfe183c5a64b4f963a22ec04280810b5a22fc29086d90eee2d3c5af841d089a141c45180ab111614c43864b5f91661b64425806708c210ec50185070c7202ac447888b060626c258ec8bb010a02042d688bf0a42148c22d8b1d16be224a58ec6d9010a020458e85ac95ef2cac57b8896963b1ddc5578b1c96bf22ec3ac88bf0f3a2d3c406884b16be2d84069801503ae067c16883f105652d8636c8897165627c25afc6d905b627c25a8c085010216b43bb879b0a46227c29080b116a21b1c36586e111262d545af86290e420b6c187889707420b0a5afc8a3088222cc346860b0bc52d761ca82d096b718a42fb4b59809e021404085ad0eee22fc2a38b5911861b9c37786f3117622cc44b879b0c52227c390830f1642224a5acc04f0d8a021404085ad0eee22fc2a387930e66227c52b889a96af14c438a476b809e021404085ad114e1dac5a9c6eb0de222ec3c788c28ed7013c04280810abe16b43bb88bf0a8e1dac593c8c30f1e1e4c39988bb113e226c36c8a568ed7013c04280810abe16b459388bb0f36227c45f88ab114e13dc2b6876b0eee151c5a8ca57163b1d8458e889a964f157c0278085010216b445588bf114e13dc2b6876b164e228c3bb875b0d062d4a593c77716a21d6a3b5c7770db21b8445d88930ed6222c59388a316ab18d45014b278a5a274444b830f164e1c825a9c52b0e1a14542ff860f088217d44594b51940618ac34688b2969f17fc3108b4d9406228a5a5c085010216b2501c08500fe280a5a4c6ef15c52d1e3ca871a95d72bac4494b458f1a16b25a1c43b11452d060d2862d0bb52cfe1ce875c967b0a541524b3b8b66171a3dcc7b900c12ce62238518966f18843864b2f89ee145a58dc3ab0ebd2bce36d85c695570c0c555888e9567120c4514a6d8bae17b421140518a8e1d1a027c59700a2225c0278a6d14c222ea027cab311262cdc2af88bf009e227c3708b1b152f151c52b40518b2e01423b5c08100fe0c9c59240518a8e15ac54b88a70abe22fc58d8a6d1176013c44f80511536224c3b58a6d11762a5c453856b0a9e0384455888b09ee27423b5c5470ad62a5c453855f117e2c6c53688bb009e227c028871b0ed6222c070889315370d743a3476b952e229c53688bb1636157c45f85470a5a228c31a8b2d115d014636486df0dc222bc44980510e36038431a888b0a5a228a028c0e100a1013e5598a6d1176157c45f8791009e1b84551889280a32744445404f956629b445d8b1b0abe22fc2a3804f077e226c557874711260d2c190876a809f2acc53688bb0f22157c041808100a2013c209841106420e443998ab294db2c6c2af88bf152e229c36c8b39113e2a6c59d8b2f11161bac041807f14da1c3417783030bfe182444b8af3111d1dae041808108161dac20a4b2f95362ce444f808100fe2cba59dc08100fe14bc4458b2f81560c7c07f4a9b9126157c45f86d9152e229c58d8ab314da0b6c2cb8a9a95e72a4c4594a6d8dd6021403f8a6d135a1c3c29588af0bfe2cba575c2e906022bcc44b888b018a02ac5754b398abe22fc36c8b1b1566151c52b8b378e66226a53ec2e914f92cd61aa874a966314bc5364b1b8abe22fc58d87851175))) (q (ReplayFast.packedGroup 6 0x330631485d8997f06ec5424cbd8a0632ee20f84b1004d32e660d870e996f18ac55d4cb594fe14ee14a853b068132ce2128470996329bc6184caf8876141a656c5ff0e4132a62918505011632a2655c6290e41146e017802b0a35319e3178aa881330bdc04c8c670f4930f61ce8351869a30f2154c29506a20aa2654c5050a0630e4011841d0a8a015439a84d7093d329e4c585b312f92bbe0498aee994b148c651c0b10585196e274865b0d7120b60d8882c994305540484c9f83b217f264ec2f90fed326e0e982d09873049c046802282430a5409047ff8c562aa2090c3530241026614a8353013112b61d783ad136904fe14c8c388213224c004800d00161ffa044c13f0112042208dc29506aa29fc3a284ad18ce326408d83409933153402687f2992f002c3fa4c9580162032649c0b101cd27be33189ee855306341544c918a0a323e2a38a7e991b024c2824c8b90c2307c4264c898876140a0c4c1891399321e21a8502985730ac4644c858b66242a641c68d12113206343890a98ff16dc2da87a298fb060c1174c7b85861d7c0588a3498f325341cb892698ef03344fb4c7598e6075c294858d18c531ce0eb845d18c531c603b807b03dd2c6644b888b1632229a637c68d128931b63468c5a98d71a1c4bd4c698d0e251a633c351031a2dba632c14f0821318e00680090069318633785dc88eb00ec23a4c5f8d0e270262ec68d1381300638f8c2b18ba0cb46004c5d93a6245262dc9430c52251262ccc190e1d30b638f83151859315e45888750f61315631389528373033429141b5837206d44db49c5830e2712629c5db0bae09440d44c51987a23d2621cc430a09313e2818757087a2892626c313189703341694c4983762b32623c92710662532622c93d062a245a621c5030126173c152834b0ead310621281870bb530fe31a871a987b0a0417883e898770cb43924c3987560b0a61bc4df08bd30d631485f4986710d42114c31875e0eb43d84c2f8e52262a616c9d3124930ae38f831506362332614c31b0e3d309e08389cc984b1ca44c74c238c5e1c6a455c8ab001a002400587ea984326043788960983f0cb438f4c1d92ca1a744b14c1b98360bfc17a88e09837239c17c88fe9833306417682f911f5306647082e311c5305e17c871090870d3442149f1960627c260ac5910b260032609c4d309ba121a608c397181f0d3c1f44c0d815a0df415a4c0b9816238c18188c898170bbc17688c4981310f42ee4c0784e209d40c24c0583aa17f2601c03700661492600c9d311912f5629689d0977f13742324acd8b721bbc5664bb7873a0eac48a4b038ebe274c5db4a37946e263c32e898095cb274c5718920946f263c4f0898093e324a4060891293c316cc2e249d38de62c6a443c15901b1220e21b848290ff10b4241487b8c32188c4be487780fe010a439c86f11c60b9c462486f85fa0b94464486b8cb2198c4bd486791ea24dc486885312f9218e28381350a05217e06982d290b729fc3a18663120d215e01b80350bf920be0c0882e9083188c4204853831e1442427c91d06362352425c2b7056a093c0d54849804e140a423c62f0e41210e14a82f1160520ee1cb82e507d120de31a872090671bdc415482f848606a2415c299072e0b944e948278dd228da411c789137d207e36c89f0802b20ac00a48179046217a409c81b10b5203e4218856901b20fc429480b908e213a402c83b1095200641388488fff205c40247fd901e20023fdc8370ffd1fe641987fc8feb204c3fd47f1903e1fe23f5c82f0fe91fa640687f08063202c3f54021804200c200bc0170fd100960128ae480eb09944f040438042010a01fc021007d01060108040801b003403a400b801601d2004c00900e90056435801490bf218c00a485b90b6005242bc8830029214e43f8014909f221c00a484b90f60052424c8670029201642b80149003213c00a47ff90ee00523fec87300291fee42980148ff3217c00a47f590de00523f8c84b00291fae424801480d701ac00a406980d2005201bc037002900d601a8014806300c400a47e9900a0052036c06d002900ce019801480c31fd403040078fea001a3e8c7f50fd51eae3fc87aa809b1fe402647c38ffa1fc2372c8010dc91f0640087e88f7b20043e047bb8ffe1f423d9c7ff0f851b963fd86e480c31ef403047ab8f760182026c7b30099001e3d58006837b00b40de4ba98f0a26b24dfc6df137d2e963798ba897471b9c5d24b9d8df22e8a561c6df1585012e342804a93e31b9c4f84b938c022efa5c8c03717392c361898b9294ff1b845574a778c0e2c324f4c62314ed10ae3cc8a7e82cb00dc4f4409b80f2059200dc01b01350a0e03d8282832700740c940bf805602fa0e1c02d0385070601681c0803f007c21544eb80fa13aa572c24317a927860418c008cf70c7433d41e5806e079227ac63115c9119601b846488bf00dc22f4463806e118a230c03708c1010e0188042815f021427a4023804602ba145c08305150a3e041828e8523020c1484173810205ca01fc031007d01060188040887f00dc4f040d78066035a06cc03301b1076e01a81da81b700cc06d428d81060a320d7c025035d077e01a81de83bb00d40ee4027804e10fa0d6c025035906ae01281aa835300940d44b7389622dca5c7cb91171d3006120828c97ff) (q (ReplayFast.packedGroup 6 0x1e7a68dc1bb0dee179268cc32f0e3d345e34686ba939b16d42db89cc90770a0441d4d158f362a8a684c4470b723422689c56d13a1344616d8d0c9373111c4dc4d0f85ce343637c89d49a170e143ab82510565342634289b89677064459d4d078cde19b402c4d05864e340e05582b4937b1b844de4cfd8dea1462676c6f519d933d62238b9c99e30e141c3805899db111c30985e699b3111c5d54cd3883a119265ac1a50bb132c636f835d05e2063c64847f38fe6171264ec61913c10d863718cec82c70d840b183ee9923171c36982a2829f053c0b947ef834a19bc33682b3056e04cc02c44eb8dbe0d8c334874488d316c430086ef0d1a11a42f144a9861e0b42234c77b0d1a1bbc3ad84cb08d200bc3ae8c91028a18042d886630dbe33a435c87b50fde171426584a909d511a634686010b621dec33186df0d7211a42e24c9184be2e4a645c791183d31b60a880d6988705144da4c2d8586097c1624297812e0a5c1524a5f8a0a141c09b8a5e8fcf30343f34c018c7200f424249cf8b72273a50ec00b001a00ca433c5ff103d05062b881409033149426e81e4902314c429689668fe7109428145798ada25821f3c08b00450aa60b8840e8243157c2a78974823715e402181210ebe1d7434388f30fe6046a090c3ab073a238c47387c311ea04842b583ab11c60d5415482fb118a06e4475856d11da0f9c3a245338c2a23ba1f3c6590e6a23ca154c85110222234299412186aa29fc3a28cc70cb223cc3ad8851102222343498cf502371cd447640438af2010c09082a902360bc416f82db05ee0d543ae8bc9180230ac636872082370f9c08d8853115a1ffc4588a010f36336444e47ff8c1a14ee3468ce885530e741d581210ffe0bdc154889d111214ec44a42a9873a0eac17b8a1d18020eac1ce88190ad60d5453f8745198e151c33286590552152c4338c2d0f36206a616c39d0e6a251a3ffc7ff0241219e4a087c312351ffe1d5839d10ce1ffc40c853386aa29fc3a28cc70a6530ae3cd8c1e980323343cd8c2a8a771e6c614411b86aa29fc29d811a824304843af4a1d90c21e6c645412186aa1d143318121187a0f9417b82db18021c843cd8c5a82430eac61e812110cf22743e1889482430d543a2866514fe331c61e83ab10321ffc0908cb0903320643e188208fff218442c87c38f36281a2a6c24b0515010e2bc8043193a15ac2a682f705be236c49187c30ada06e44b347c3993a25cc1aa87450cb232422a6c54d0f861fce1aa8cb48f87327445c883d0235153664e88b910fa20f41aa8a7f0e8a331c32c898b0e6a25cc2b88cf48a67048433282a9809a30c43f985710a99010e669857900861d7c1ca83ab05520b6c17c82f712ce248c62588da85531d6c62186930d1a1a0c14a8355143a0eac19e87f710fa219c4b38923130a12b43ff887715f2236c04c86650e89010e2bc8c2d05f20bdc46d81710ebe30b417c82f711b622e443e88bb107a0b6c678897309ee0eb41d7875b0d261ee43e182a9012603fc07c80430162119c299851685530aa453f8cf58a92152c6184cf185f22b8c648c7351315310e3fb88b8985b0a541aa82a501263242577c5470a0927a603880d8907f189c40f4579907e15e447b89e90ad61cac476856d15de23aa40dc1710b5115e641f8c2d0af233f43ca87a710352bbe3ca855f19c2148c57780eb0b512bbe3ca855f19c2148c2d4808b025a008a40dc81b052a2bbc1a68cf105492bbe4a18aef19c1206e14a879518861c6a2bcc79b0af2206c4bf818f19ea25a43cd856b052a291c38f82db054e024c2908d018a0a141c2ae8cff88f233ee20e802699eb15b44ba879b103625fc503892505be063c14a82a701262d2e2a785049037281c5008925130e0eac51f4579852a1e6c503881b16962704343872919e90afe15f857896972474394861919da248240dc7290ad61e6c503804f19f61a1c4e0881b169533ee49089c1148e1a343148982985b30b467d8cfd987a252a67dcc3d15c633e63948946999b16a42d784d3015d310e2af8c42999714b46654c2d907e33343cd8c2c99ef15740134ccd8e52333267ac79b140e25ec490818f05be33ce1538cf181263382676c18f15c133363cd8ccc99b718a41554ccf8eb62b8c3468982999b281c572483f907e23dc66688e7073a1d74343872911e5333641f88f713d215ac66688eb0f32157c39485a911e605c434389c119da238a666c8f70ada1cac4764c518b0e160c63149e98e522b8c479483f98a227a46678ccd19b615ac64e883f1176157c5a5842b0b521694670850302e2008c25b8011004d33be32b86b899db10ac670852301a6008a675c029005a2ccc4384ce980fa01ec3604ce7875a33225a5cb4b0856293e33a8a4e99cb31c40c788ac99c71ca43958970989f04b42d74b4b8abe313a027cb4b0102021402785ae99bb10f40574af982e22be24f4ccdd0ad632744c88ce312ce1ca44c58521088227a422a898515af16e456b4ce38ada1cac4b94ce18abe141266fc02f0056146266ecccd19b732743ad8687185d333e6678c5199ae1fdc4a4839d18a1334e66b8cd319b30e7466a4cd785f20bc44a44cd5869a2c02669c7f7129133462a78c8898a325241a68c50999f1e64666cc9d1321332e22385e30da21452664c6950eb9331e1ab8cc58cce1d12661c5cd11fd) (ReplayFast.packedGroup 6 0x1b643108db716a62f32453c04f0aa622fc03f889f0f261e6c46188bb0c4236f4298852b1116229c57c88971656207a6dec553117e013c44f879b11761b643c98b37118536ee18d87209b730ba41634db7810a02044538b271b6b16142d348938c521c72041c08300fe0b6c17e82f3111e224c27a88b308d222bc0d28637041d36ce05c85770a2d36c61888bbc9b5f1894556c03b05fa2ab26d6c34f0e89133626384cd0d7136ae3438b3e8aa7013c3ca88bb0eee1e342a94da58742275259bc6e70efe2cda669c77f15c52dae3c58b56968718b44d745538102154c0428bed11861b9c5718729116d019604280810b4e15ec03288a6965318845ab4af185f61c3a567c2d903fa0b4a559c52b15412a4e33185c494071e543c788bf08d2230a3f4c2811b111dae307871280cb2acc45980650a56228c50188af0c2a36b2032cab31166368c03280b10ed617fc3f4862d111e1c54040807f15e11fa65b5876b80ca02c45a188a3156622cc6d187ad010201fc567455981fe03f404580da80cb334c3f4876b0ab222fc36c80648fd3334c37587e90a2e1b24032cb4311462acc4598da30dd61434041808100fe018c54987110c4e0b6c5558065111e0834445801103a2036c07e4a93956622cc6d186eb010201fc54987150dba0b6c5558b2899a7334c3758b270fd2145a669c6eb1b462acc45985ff0d922a4a5b5c5ff156622cc6d186eb1b5622ba5a1cab31166368c3758b43115e1b6c5b585ff15252bc616d830315e12dae5598b43115e1b6c4598da30dd61434042807f090e122420e80650e211fa6042808117d90196041808100fe0194031806705b62aac44580fd01fe022c06d80ab0fd2075c084820d05f2223a5a1cab31166280e3158a02959f0b6c07e8aab11152ace3ac850d010a02040318067156614ac4518da5115e33442ca876b0b4d2ace6d7850d19a6368c3758acf0e1a22bc3648b6b088e2d0c5594daf810a0204032806300ce15ac2b688ab0a9e169a669c5df010a01fc03385ff0c1e334c4514dad8dce368c6d5c6db152536a6055850495271434041808100fe019403180670e1e1c3416d852f0a56222c45180ff01fa02ac050810901b60bd417c889f111e18cc5494cd3890e334c2444da78f3211a445f4da59b46180c37386db010201fc032806300ce1c3c38682db009e11a429788bf11161e6407f889f01560bd40844da38eee013a524c3b90612014c6d08127025a0d24205873704ca29241594da186120ad26cfc6570c9136763bf875a9a7f0b5469f82d29b371bbc3ae4d93856e0acc0998d929b330acc6cbc37106e601626cac2b7056617642ed8133097e364e12980589b23096c6644d8f8c62286a6c6c325064e00fa6c5c27707c201c43574d898f121aea6c3c52d15413616260813700b104962a28739029204940884d838eae360628485d5057135fe0e785f69afb225c0058009001a204a6bdcd7912961e044ca4d798ef21e1c4a64d77814a02b408947fd9116002c00680090ff935d614982dd058135ce09980229ae31a144854b8396fa1be416082c3037602ec46b4b7d92c62e0c49647e796fa1f9a678cb7d19e131465be8c50943b2df450e4a4f96fa293a683cb7d1a0d1fbe5be87ee94bf2df452f4c7396fa31ca631cb7d18c531d65be8c7480d72df4035406996fa01a2019cb7d006501b65be806c806b2df401a403796fa00da42bcb7d10ad2e6e5be8b9a944b2df451247b796fa1eda02ccb7d00b1271e5be89c69adf12fc0134d6d825a169a6b5c60b1a11300e5be8c029ad312c424e4d6384960a32685c7730a51292e31186150fea06943fc4a0b848608ba28ccb7d0a3120363cc8b7d06fe01ac505880d063a0a2c1268d68901b282c1bf880d16fa1fa41598249173520365be8a0b06fe01ac3ab87291a161c9c14582b3101607fc52581a5101a1fe436d8d6294172df40348035006601ac6b58a0b1acb1c9c6b24d6b86fe10342088321101a05bc5be837f0fd21ca46b48a4f0ff21b6c6b18727101535a62af87569acf04b42084d658e5a0f82621c4c71885358e2e186150cf22e8c5be88050d0e1dfc4f28395006a00cc16d82d710260eac39687f09ac31a742fe45198d061a3442b87fa82f305e40e144cb8a32132c28b4d5f86220ee45de4d5d878a356e18882d681c702ec0714d5981aa0b4a6abc15101b135562b68ae29963186465848438dc6210a6a9c0d505b1354627b856d0a2d353e2ff87149a9b111c67e4d4b878a2ef26a4c1d1177a08146a3c269051935161aa87449a870bd43874d418626033452d4d3f84e6077269ec2810c1a1aea69dc16b0b4d34e634286ba958f0bd44d8417b84be2b1a0bbc17b02ee0a8a563c25907d120262a385a486b70a4c16e880884770d6c151823b07d1145614982dd158d06260c68188888b15d422285149a6f1a1c3ae4a7b8c621c8215fc75f14f60afa69ac71f0e3618dc1984d338dc21d12698c1db0bf9050e37983b30586050c3af4cc586c6331205bc6f3076602dc16144e989d21ec2697c621103d34b61d58d2b853234323efc41909250d9e1f985a8809b01343ef836686c318641b04d298f0a26c2693c6f705da1fda692c26b051529be2ba8a6e9a4707341e082d69a431e0437382f514e9347e1cb834b1a3b0b945804c7b85021e24608479f8de631ea2dac5b50b6e)))) (q (q (ReplayFast.packedGroup 6 0x13c68347ef809e1fba52fc04f14bd31ce0278c7298eb013c63a400b809e002a004c04f00110036027800c982b013c60a4b91809e2e425cdc04f173528960278a2482cb013c0b2403f809e00fa020c04f008110fe027843e80b3013c02c49c7809e271a34cc6e90d31396e22985fa9cb325d453589948ab7013c2ad855700b1395e05581310a093956180852f0e29394e2958b38958f1e2c36e8ac69ca30b4407882d88fcf0c3405587e69c9f1c9c395897695cf16cc5734e4d849e06b2725c37f056a022c29080d89c93013c10289ff0081391e18b8c4a9c8b094415c4c95809e003464a4e4389ba138456d4e41809e2e6c33f4e3f809e069465a85db097e364a71ec6c5147d38ee370811a940b0ba45024e398b5216b425c80ae940b1e2436c8a049c6f1bdc58b4d97809e365a3f3c04f1a060adc3f38e35849e04dc1c74e3384a6094415d4e31814e0c7c15a4c97809e003464b4db7809e0b542fc8db70bed38be3108e2d86021c52715c6591b59270e37489c29c53148c713c08b01ad389613a81da9c47013c2ae856100b13886027800b001200343f84e1f9af6264270ec04f087632242eb85db10c6130412880589c370cac53d890916a2244438f8bdd0f2e380a70cc4d70842127270bc6310bed27fe31989fe9c2b034c16c4e138332301a708c06f00e6117c707c01101b1373e0a88dce9c1b04b40b94e0b8cb2242a704c5831c0f11442904e058d2e242a701c90708d2243a3e7c2ef11f51eee3dd87ce93b71bb44ed4e01920214ac4814dff86be09fc1f44dfd82e216b26fdc3c9078e04226fcc56d0ec937de0ad85aa9beb160c2c381089be727844854df181a201a26f7c5470e8537b64e088fc9bd70eac14c82c88187030c0344de9815e16926f3c6f30eb537960e68a8c9bbf1b346ef4de38396082a6f0c3ab0ec9377e30b8a929bbb13745524ddb83aa06126ecc56b15c5375e5c6890a9bab23f414c88fa9ba724c40c788e49ba3198c4984dcf811e04426e6c04f001228726e4c5b11b91372e2d88b629ae335c44844dc98c02178a6e3c0cb0a4537160e682d09b8729dc47b4dc1809e002c0068009101d36de0ab843e9b6700f41074da784ea2c9a6d1c0d50a452c9e0278b26993b198c53b404383c2010a5fcc6df17f12d9e32b8c9c96770b9c6d14ad785c22d9a4f7c60113dd197e32f8b3a8d571bbc56b46a98d5201cc3554d898cc63622549c6df15252fe63c28bf89b4b1bac53c4d178ef6345a08dc29b023506d601681b49b471bc46d24c918dc63242665c6f51995315e41a8c569b3f1e2450c4d9d8dce36726abc5b31b3d35463788db28fc31bcc3f04b678df22d9a222c6f1088933163708cc493df1b7c4f74b3b8dc62cea5a7c6df169d351634b8d9a94d71bc45354d238de23542621c07d188531f61888d22941709b463e406589ae01920c0c181141531b60478c6c98c712142688488982f013c0058009001a1fea5e6c66316ab1e246d64817809e002c004800d102d295652a8b4c96a7023c6ab4b4d809e0024006800b10ad2cae47a81d113092a960278aa4964f002c6314b1983521772589c31b106d2c3e14c82c496170c241e282d0950b0eac5424aff87422bd60dd8d7495d706ec2dc8cec95c31a1435c4ad38dba305a555c3cf05a128f6066830d05a928b6007802294330d3c41d4a038c6e22fa4eec0ab06460ada4eac6e11a89230e18e82b2917f0cbc39048bb8db21d0a45bc3a11ae922ce0d88a2c915f06040d548a783920b42451c39715a5227e14982c4913700ec576489786022d5a447c3c51519222e30a86db15c1219e60f8aa30045201e00880228f43034c0484553812603a227ac5b10bc902160bf81aa81070bfc03f40818de616c430389dc80ff1b6c40340678d0e2eea032c42108c1018e37989d4809f02140408b271b46013c2d3856b00ca22ec3c7879b1186227c57f8081164e021404188a30b4e013c03288bb0f1e019c0318553117e2d5445788c308d222cc585859500fe18bc24484250dbe198c27a888f193a2d32032c081164e021404188a30b4e013c03f806300ce226c46180650b2a3224457886715ea2cac44f88971b4e2be4459888b0f422aaa433c08311462c9c04080850b4e226c0338063118601942ca8c89115e368c4338455161e22ca433c0831146021444d88c30aa622fc03f8867090d226e5018553117e1b6404280831146013c6d1807f0f26227c575889b1432122244dc04f0f26227c57580831146280c6d18b128107368c2a988bf114e020c45d86d915d6226c4618a3d1b6d226e45b889b010622ec50188a71b462c9c04280810b4e15ac2e64a038dd61b9c6db88c2810722dc44d804f1b462c9c04280810f1e169c461856b0106274c44b4083940622dc44d88a7009e1e3c461839d0aa622fc1a78da3057a13d458c888f01062c02501c8b71136229c027878f11860e740408b27010a169c2b58da316a61d7a27ac04f09ea0c644598bdd140522de0278da30aa622fc45b8bcc9b7b1b64386408381060b9c44b48b781022c9c04285a70ad636f46d188b70eb5280e50188ae916f370445d8553117e36f44538da30de61bbc44b88b309ea1cdc44788b70c4a19645744dc19b7a368c593808501021b9c54f85a69b7f0d7414982a49b7b1ccc39b88c30d0e22da550c56d15412f36461878f1176) (q (ReplayFast.packedGroup 6 0x61c56f4e4b89c2056c13b800a9c9317fc3138ad908aa25722f9c6e70dd203d44c486eb12d600e42f98ec108ba11544ae8ec31c9223e431380f50dce1ba44c486eb12d63b0422a895d0072237c2f9845d1d7a253418085311c961c52724c1d706162a9c0cb81571b9a09a47244ec38dce00e407a88df0be61bac4b586e913123b0422e8ebd129a0c0422a895d0a62116c725880b01a62a9c41288f89d831b9c07a86eb1d813afe4ae8acb8a622b2a75dc2890465392e2f986e70dd203d44c486eb12d600e475d8ebf11f20c2c55381570f16253475e845d1c953afe37380f50dd63afc760c52112d53afe07a86e71d76157c75f4ebd87863af275fc6eb01ea1b9c01c88df0dfa1bfc4b586e9131211544ae803b088232cc2814ebd954a0c241e08dcd05a93aee3c289948f1b002c75645f38dce00e407a88df0dd226241e788f906061bac4b5878d0be6148422a8ea112b93ae6350869f1b9917ce29085f305a20c2475bc78b12991e3637380f50072237c375896b0dd226241e788f90f1a0b442fe85f7061211544a6895d0f1614c42ff8aca8f1b368c0ec8c730a4103d607a878d1d6b03545154eb18b2603542f98528958b2b144bc4ea18c4e2d5a3c6c6eb1d3e03d41ea86eb0dd2258c1e7878d127e28cc184814b05a23a841bd8e8f0f26104a750c40b1d1e0924159478d8dd61ccc39789650dd624b41a787870d8a2f821e7c30b177903d601c86e90dd603d455a878d072a0f3c75888d112c624fc4968aa7060223ac750872712d23ace1a78b009d6303d45154eaf8cb21fa2756c45b08ba002401b4eab83ae002c3528bf4802b0034004800b00293aa6294845d16991e3607a8ab50dd20b643c68777162a25143938787130d2c560ec8b270d4a2c523c6c0f505b22ad437586c51d52076459386a50b121ccc3ba872f1d2624b43c68965127e38ac4b44ea98dd21bac51589629d27076463985289787188c4784a1d8caa176207ac0f50b0a2f0c70386e9143a03d42c28dcd07a61c9c4c38e93128a1e1437486c50e6624cc397834f17c2260a5e8cdcd01a6074c5e880329d270c243c982d11b4e1dd25e1c6e9143a00e446b80f512aa14c43108e930dd216140698eab1d5223c418582d103922f0c0194eab8dd2188401c88d7078a25141808b6a851b0834105824905193aa601c86e911ae188429886e90e4e261c3c28aca9d2737341e98727130e1e147488acb11e13a461858dc4943b03d40698e95143a17dc2fe845b08ba115428f80331b9a1ccc73c830b06121c9c748819f030a087474982b91d4f388c54b8ea580b23a7621e8502952f01540968a969d270e3c02a812f026e2a5e05785a6943b03d406981d9143a31cc54b4e918df6191254bc5910a4103d601c86eb01ea24fc06c808b0e4e25a457787870dd61b143998a57125903d607a86eb0dd2258c1848e790b123732539c249051503d637586e912c63a5407a893f078a3a720fac30b1c7d03d63758ea10e6624b436287270e5e25a4715896480731bac37d830d1d2203d40fa8e93007203240668e951cf22874539806d03ae17dc16885fd078a114c26884dd127e2a5c5a282b7032e1912751ce230a093a863c38e9f8e4e25a25a2c19f056d2a5e375892d0d8a03ac2d68b450b4e1ddc54b896894e700e406481f5061a03d47498e79143a11640558a729d3b1e4c3ba4e9b87a60b42539ce9301ea00e40648e950bfa07445394e958d4a1a9c6e64a739d26004c01c80c903ea03d4748830d0bea17f40ec8a1d1d2a0adc15a884b0476174c5394e9580263a6a01cce9303ea03d418686eb156a0b541698a43036207640eb83d5006a2a9422c86a51d2a02ac01c4e9b9a060adc425824f0e4e174c1c78e99826e142201cc8eb127e0bfc2fa85ff01f60a0401c81ec9d2f069c6c985dc9d2b30542944e938dd21bac4b180f5061a312c1ea83d3182e16440dc41f5861a003c062809f05aa3a4c69f80fb03ea0ada749c0f5061a031416a82d307aa2a940e8809f01f63a4c22988769d27027c062830d05aa0b4c1ea8aa50d4a074400780fb10ee17d4315884a81eb3a4418686e90dce1bac4b58989189628f406681d903a2075c7498035013e31dc048887702a603d463a83dd02da0452749c6e70dd22624375896b019a116c2924e91861a1ba437386eb0e6625ac4c48c4b147a0f340ec8c7313653a3e133828a9d1b0c4c52d4e8b814e0ad23ddca3d019a312c5868a31154908ee1be837b00b1078e2828503026612fc02c4193815201620bdc35d02f60fa437082a30476078c0e187bb03253a2618d8319007d3a1e31d83190e413a1637486ed123d3a0e1858d929d033a0446682e911913a0618082ef122939fe46c8301128d053e2d7814f0b4939f60e480349cf70d3439989329cf30f4c73bc1d905a139d619089ec9ce706642ed4e71832e0aca61bc5f7186e17e2737c2db1cdb1e6c38f422b8456002a735c5fd0bee18ac22f4e6983ae07243214e6786da0dac02c43798c5629521bbc37906ee0162732c48d0f6130265278c0886670acc19982b89cc70d745f04e6187720b42559c56d1565397e16d870e9cbb1b7c37089069b0b3614477861112f13616301861d11e1013e0278d849b1b013c6c64d93809e364a6ccc04f1b3136560278d9499e3013c6784c51809e314250ec04f1439293e0278a4e9a0f) (ReplayFast.packedGroup 6 0x24b439389690072240c374c6590f0a2752080c6e901ea0404725880b07a60f543b78ea91d560b3c75f480b8eea202c16c8eb11d25392e2c985910ee21db47258b4c820303d401c81010dd21bec3b48eb51cf6076473c82d9019a1e4c19d4eb59d6a03d273dc0f50dd21d9c7558ead0a41392e0ec82d9095e147c60246e98dd2392c4c38039121203d43c287330e5e24cc59989829c971c9c07a4c158f0a261a562c727130d1fee066831305ad040607a86e90dd604044b185850dd61ba408089630072242407a81b90ff62554703852301aa034c5e8888f128a1c9c4c3835d0e5e35ec4c1843b15891fee0808467182a1fec23081010dd21bac29089628ff7392c01c86e9020224243758963182a03d4362872f130628ac39380d30a42261c3fd84df03921dd44478777128a39ec5f04e4b82021ba437589630372235c07a83d507a6305c70389550a6201041e289450072242417d8c150a46034c16582cf0ff61c9c4c387870e2a17fc30d8e4b0415305608086e901ea1bac4b18c151d8b16142904c1580721ba408080f50dd6258c22b8ec5182a1074763c0111af53b161e983d5001935ee28388630045305606681b9062e30540e682d69aa70c5c6a94ad98b2e140a080c6eb007203d408081d1111e2b6449f4c1d8c66342a56cc03901ea3b1408086eb0e4e25a46bd86e90d8a0d7456c851317c2307256cc62d10462582080c1d115b20404763800f1d5601cc1e986a71cf22ebc72385fd0bee080428f8185043a3b267118505152e008a763c1d11d7d3b1601c80f50dd6240c56c890103a20404393890f0c421e1475f8eab07a639e472382db1d832d5c4634ebf820212bc1e9876f1d5a17f272dc2870409392e0cc89789a171a9472d4ad98c66074422a8ad90bf612bc4058d0a9af71e1474f4d5387aa349606482d6966719644ea49c588b600da405c0d51d2912be08082d91c2a3a5456f803282030f546a940f58dce1ba44c486eb12d6040406a80f503b231cc5e28b2681eb040437386e913121bac4b580cd095e00e437d80f512ba11544ff85210bfa0cec59982d081eb040437386eb12d6033446f8039122212bc4a682f501ea2ca2080c6eb0dce25ac29186e91312149422d8d2505b2056c22e8039122212bc4a682f5138a040440549c580160f2c137893b138a0612080c3950d9e1b1400483cb12760d3415281010681349637386e913121bac4b5852303b2075c6284b339c963b0250ac62d0bf1283606a83c305b11e3622e83c307821e32257c0f500721b9c48886e913121bac4b584af001e034c50a89f70dfa257447c862105f22ccc7568b0d14192cce37386eb1d8e25aa506cb5711bd12be01c86e712221bac4b586e91312283446f82fb01ea12bc4fb8d24895f35ec01c86e712221bac4b586e91312283446f82fb01ea0354765880b095e07640e88b2711f200fc59986231d7d12be06a8a0d11be17e42fe8eb91d8a00fc76489bb085a2ccc43f8423095e15ec2504ec58bf217fc7624ecb8dce1ba44c486eb12d603546bd80391222283446f82fb01ea075c56c85ff1d963b164ff8ec49d971b9c37489890bfa3ae44c786e711f2244437489891d9218ac1b089809d9323e42ff8ebe9af700e437389110dd625ac3748989141a237c17d80f508aa3496594895c941b0334292831308b628344054adf88b617f250ac1d90782385237ec311148503d63738eb70dce1ba44c486eb12d603d40668c7706262be4521887681eb1bac373896b15be1ddc37489890072349407a81d10622285437e8db105aa003c0ab83c10046002c09681350b0616a250ac01108b6008c2908055025a04d4380c5830dff02bc2d746fd85aa034c40540f58dce237c01c86eb12d61ba44c4877715be34944ae88f900761c0437f86fd12221bec3c289950abe140c2128d7b142a06c40ec81d701ea314440580d30a4535ee32285cf087a35ce51287569a4b11544fb89bb01aa034c2c18dcd1ae6008c0ec83c113fe17f4029812d1a4a10425b5cdb71b612cce4dd84d310fd2b7e373878519c226522f9c03b01c903d621a8b33130100e637486e70dd600e407a88df12d626242f98adf16d6117428f845b08aa300c553895d11f23b2475e8ea11af602946704ea186063a82764c51f1d992dae37380f50dd625ac56f85f30dd226247648b6b10163b2c70a4b6b81ea1b9c37486eb12d63b242f9803911be3b3c0ac8ed312ba2dac2c18dcc96d726241e788f90c4e0c0c0ec82d106122dac4a64ed38be63b3c0ac86e70dd203d44c486eb12d63b241e788f90b0600340ec82d10bfa17e418486831d7218ac4a6898f13021e2c768c65717753b3e37386e901ea2624375896b15be3b242f98ecd85b23b2e0ec8c509d931b9c07a86eb12d617cc0ad8ec90b062a92764c6e701ea17cc56f8ec10dd217f44c44ec781a61492762cb5712b93b060ad84e104ee3926004800d10152b7e2f986e70dd203d44c486eb12d6075c56f8aa7079e147c72585fc95bf1b9c37480f51312075c2f986eb12d61bec47c8e4915be3b0422e851f05b20b540ad800b04de06140c3819f055e260436686c50b963b0e21285069d83075c56c85fd09c2392c5d781591b9a301c0cf864495bf1b9c07a86eb12d61ba44c48e4903ae17cc36686c508aa2b642fe862b09c226047258baf02b2373475c8c07131e))) (q (ReplayFast.packedGroup 6 0x4441ca87311de63d4c1f08d8b00e609cc7b1857b1eca3bb43cd85fd0e3e0cac7a1847d0c813bb6212856b176a3d447768f4b0ebd3d4e100842507820fdc3e18f529ed739747b54dd39ba623f21fbc2011ebe2dcc26783f69c0b38144844f73924a243c4b48ad711b93dc649382e312213dbe68689689edb0c244254f6b92fe1b8c4874a79807229e27b4c00d0012300a7b3c5231e4714846e680d308ae00da779c731040204441ca84250bfe0f741ec807304ee09cc7b1856b0af63d947b385fd16ee2ec47b481bf9de63c8c4bf890f0dc606fa7b4c50513f236a405280d89ecf01cc7b284250bfe35e47a48eed0bfa18f4791842d0a0a02940354f6588f23d72100c07104013d8e039806f1ec32dcc7afcf250a893d7620e845e9eb724dc4ea890c9eb31e2447f4f57926226b449b4f5586460ad2792cf250a093d4e2be8f529a6318c46984f53801a002464a880515721fe24d2c1bb139d266e4cd892305ba25224cdc99b13493d464c0898f1572264a7a4c0391e92264a7a7c039130a1bbc4c94f4d92fe263447b8361121d3d2e3c2877b13252f3e4c98bcf12213d0e1fa8f429e4b02347924f498de2259a7a3c08f01b23c9407f4f458e3e3d0e1f985ae9e8321ac3a24f3f8e561cc451b4cb9807232e279ec1250b4d3cee02a8057071d044639c81109de73bcc79cc9950f06252a779c77b1de53c8e3af8ef29e33250c1ae89069e0b3cac49386f7131112c60cd8254822312c4100800b04de2a9408885d303093bfe48a89211e32238a508ca111d771b64370890c9423264436e890e8403056c0a985450e6a2dca088c7350e6209bc139806f0962003c21285ff16e604441008ebb030a284431d85050e563bfc3bb871f055e06bc029886700460c6c1ec4eff9dfe15ac1ca857b1e093c2614089429dff26044ca86df146d2846037827304de08040c2800f09622dcc75d843708fa0444398842514212f3e01c8981179e249a508c5ff0e5628443bb8d790c7e06542d7816f00b128461ca8efd0072061c2b58b770ebe28444c04ebb9e461512100c11109622dcc39884251d7618f477f87770c82080438f4eff872a17fc79c81870e5617fc77f8f2f16ee3c2279cc1870e563ce2088c277022211e4602411189622dcc13b806f0026003c013805502221514602857b08bd3cce4358f3312fd3ce64c0898f15ce265279bc0390de6248a79ac22903093cce32b898c9e633a0438749c9807226044a689c9124d3cbe4bc8d4512f528de51b89949e5b010c4864ee191f226544c08989131e25341408ee09e571bbc379891e9dfb3bf44c941bf92fe06fc4c64ebb9d763c9e0ad81530a893aee0058aa504de0612258c7390e6212c42408479087610dc39a807100e60f841ee807300e2003c2828f251e4e15f428285211d761f0c31f4ebb801e072418882d51d7606540c980d89e533c54056819b00b13c9e56d8e4309b61512792c127022112c639c87310962174c39a807100e60f8411983dd0f8603b63218e691e4a0c4416a804101da1412654cca90a413c963218e6906223aee0c28ebb04093c2e01c870c846701cc038800f0e6a075c0c28e430466014c088854509ae136c56d44b180e21ce4009800f004e015425881111e153c8e08881270a093c864c2895913163c7e6b589669e3b2424481890b1ad624021fbc5a507ee169a78dc6851d5d3c6614086851e2f196435d4f0d80723c344b34f1584763c4e18482b29e2311e42904f0f88fa169a786c0390dea2612785c57d0a893c2636f85ca9e0f2654779ce5d146d2ec67798bb112d53c165d8875e9e071c34780c6d90db625fa70fc31f1a052b9e36f8ae69af335e470f4eff931a35144c34efd931635144c24efb98361c5277cc3251ce13bd677a895a9def32744884ef592d226346b5898697631bbc5d84b7796ee25ec2dc89789de71bd45d84ef185120952777c98d111625fa776c991131a2ae44bf4eeb92ce258455c89649dd33ba437c86f712c53ba648c86f5123d3b9e23e85a49dcb00e449186f912cd3b8e486803911f6241c4cd89ac9dc31a146c44edf8876121276ece0d0b4d3b6e23487f89db309cc1ef40db82a2023c06d4deb8de637aa76bc0af0b4e127c0924ed580aa015c1c84ecf81fe2f7443b43a9874e0ea44da4eb5834a0c7415d476b80720bec3b54eb18b0e160c724c00b1c912f6625b84bd0b5d2ade14383c108251bb636d8ab687a31b745ec8508807300e437683d09af335e44a4877d13253a2e02c823b1d153a1625b80ae976712f411d46e7919214bc48c43d187a22ecc37389271daa3b3c49287851d6a01c474289bb122e188451587e30296232471c85310f263ac275acbb31d0a0f446be845d1d693b562c885931af93b4e3f488e29d9f1b9c766c727124d3b2e2fa85fd0c5a076a75ac03917661b9c3768ec5124d3ac674087149d5726ac0558505097a2e6c6788e2b83420aea3f1c5210a4611740658dcc876f01843f183b687a31bb401c83d10dce249c74286a717661b142c287270eea24943bb87930e661cbc48a8e2b12253aa639389249cf718b42fb4c278206309a1e8c6ed00721b9c49383c7122a1e2c1e889130d8a1c9c39789251c5738ac490480b88ba14823b7c9bb13ee164c2c88dcc8dd719544de41018d9a1b145ba40f58c56387201cc1010dd603d439789650e66) (q (ReplayFast.packedGroup 6 0x3345a5857b046b38342d442338ba6044411a80d3006608cc5b98f89180e215c28f8f5e846b3f5c63a82d883ef1cc47fb873503b604447fc82350c5a07dc31f850483ef3e4c7a48f870bfe1e7477e8acf03ee284472f857d1ebe133c7ff4e5f9b9a073472f42358e6a1cc47c38f4903b604442e98ff71ff210f411a8f1514223cb43218f7920323f2a80dc9350236242a7e5c6431e923e1c2ff8f8903b2397e72f82d09ef317fc7e5408f811e00ca11ac73103b604442e98ff71ff210f432182351ef2406611990019fe614127bcc79d200108d60ed81110ba61cc439a8ff71ff210f43218baf1fae0a3c7c482351ef201b280bc1d3164d31e663c893aa02b2b34809c933073a2512807c15920253fde0ed900f00e210ec21e80af1fed403e0ed87310e6a10ec0388b73087a02bc8074f939f26264a809c1510a89403e3ce8581201e15127f4cfe90eb540464c986d91329403e0a485aaa01b0164805c0a91d4540263ce85a4a00f0884802c28504a9356e01980351ab5400e48882f5129940060578fff8a0a16bc70680f3014203ac16b8e6900693ff618582b29ff7253450289269ff310ec0ed4ff78b0234ea12ec9d111b108fe360823f0d71086e1a1834104ba086a784c35d125129d601c8a7496fb24b448c893f072e2df26b3c1331acd301678488ee969b0a644914857969a301442b41db8e56076a7fac6e305493fce0458032957324744908ab91245076e39a81da9fdb0b8c17d88c89fd31a3449989d3123d3f460ca82049db700246e08c1700163b6c7244fc5838e061273ec1950309394603786b0979f198c4ea4a0f941e3d422e5c6a7039e17f20edc11103b6153c3988f87084a17fc73e86330a0a3d3c72885cb0ad6333c7e845cb8c663d3c5bb843708fa12047c38f7b084a17fc7e78ee70b4e2dcc3ce816f080e1004204817100e601647ed8bcf00463f1400781df0b9608127edc1a105653d962bd85209ca311f4567863f01161e7401985af1dce0724728857b110d39f601384b70c7a32ec7c384250bfe3f3c2b585810afa15ec7c48f651e92073c2fe86831fd92a36234891c8c7f2b3c546808b1cf907de567830b05a207dc0e4803501163eb20edc1110e62191423e84790c7e17fc7f4854f1696076c2fe8ff11f9e15ac2bd8f491fb60b64168808b01de221a7edcf871fb5076e7c3863f0c8a17fc0ed856b0b0215f42bd8f891e9207647edcfdb179d076e23e8fcf1dce169c5b9879d02de101c03981710046003c04582d303b53fa6322843708fa18fc2a78b4b015a029402c8fe90bde3fc47e7857d0d5e09c4035819b03093fc626d8b729fd311f423c88571fd2066c2a18ee70b4e1e74203840105653fbe0cd8185048a0ae27f6c75b1fa13fae4be8b6711e93fa642b8c051e7a16042be800a9fcf260436d89929fcb25f4371890c9fc724a41d089129fc314940458c029bab2dec6ea4fdf85a60b4401981d31b993f76468852b119d3f6e7ed893713a6248a7edcfd9181636a460c4fd99ef61c3a7ebc1d905b13f562c6858f0a4a217c6e68c9b18053f4e49c83ab12491a5e34b89c09fa33dec51b4fcf8a8a169c0a48f5e9f9b24c41ce89429f97397c1694fc992720e744a54efd926e25241ce8efc9f8f24d41ce89469f8b24dc49183ab1df93f0e0c7890e9f33264447b892505da3e627e0c75d1f7f1a34343898289c715f42714fbd8f16252a2e5c1870b961c3c7ddc91d05c6241a7dcc1571b993ede32c89209f5f1a143f44f779f5e24427bacf7512d53ce67bb8f389f6b09a41024fb3954a17f27d8c6830bf93ebe71e89089f5b0c2c15b4fab925a02ec46543f587e60fd42d64dfd8f2637f27d3cfa71f531e143c489489f4f252c3c589909f4b0a645c64fa392ce248c4868ad711b53e8647a8eaf12913e7e18682b69f3b055c0a9c153012201a27cdc355069e23fa7ccc98713221a6447b4f979262295c4a141118a9e04427cac9391f1724944a58987106623da7bdcf0112fa1b7c4c84f619e661d0a088c73502213d166cb82b89de71b7436d890687ef25f44c9899108d226121f0c91d05de2352088c7390221080634b8eae82f71bdc4d2417782ee05ea088c72b1ef63bcc1008731087610f408887c307c201cc057879b1e890446100843d086a1cc47bd8ef30ba604441ca85ff1f0e0fdc1f08f8d00d62c445088f610ad61d7c7c54b33926e262c59989909f173e344c98f710e1d3d861008f7b0e623bcc7b083f79f0e10ec779839507ee15ac7c58f4f0af63bf43af8f929f170f047c54f93931e25744c4804b12d52c4611d8b109ec30f840398f6095d726344928969130e23dc575895a9f2326344928987189223da7c7cf8d1f1d3d4e49d899512223d4c4ea4f8f98b23cb27c6c0391e6e264a7c5c57d1f131abc5a64f2d926e264c79688f49b7b00e46de4f839f0624e27c3cf4b132a1dfc4c84f85927226547c1c11b121d3206640891086cf0fd41b34b33966624327c0c68d12653dfe6e7854496fb24645be88ea9efb08ec15c4f7b8e563bcc39883dd022209a413782010ba610d421e806b1ef3141405280a30716095402c4f778ef61e244a64f75925a38ec4814f6380721c3a7a9c659131d3c9e49f893d1ad62512779c07116e63c9a776c0af0b55362e4ca86ef130d0f5e03983d684031ce41004ced837633b2100c72b0402) (ReplayFast.packedGroup 6 0x20ac49e412584e240a2088c54f00cb01943958111083e1ce40088125085a10c479e85a682231cc439c80650e6a15fc088820090cf0c8415942019e4e01cc2168431015e10d4037856b002210942ff857b0a0a219c3bb87190f36080481886410bfe08042bd856b160602a444382d3176a215a433c8670b5d40c63188f0ea00b13843574f278afa16040064f259e4e251a787cbb1199d37ce6f989e115fa23ca507ce67200a0162433c0110a0a1c7c096886701e605ca2bfc0650afe004420f81251e1e107c2a287390022049479280711d0a169a2bfc72b0afe019421687310af63d242c0857d001a10d439a856b083a109431e8645039e283c2fe4fd980723f62817ceb713261e0c4a44eb78efe3ada816c9e112f940ae571901ea00b087c802502984da17f2813c92307422522812c94301822472811c18f15cd268e4d182e905da239a810c52b127d407e4a380c11241019639c80648aff15fc7c3501592420e844a34be193162f844c85013887a01627eacef903aa002a7e5c22303093f0e3bd89889f133f0c47b4f7f8d0e26527b2c9450742247a797c91d12860e847974f3f86d2387a5cac68517293cd600581d31df33cd400546a992aa14ac4b140658e560192031c29900c5163e035806d00d23b6a0dfc98712fe23dc49280818d1a0202076c4691261019607680650e62044421285ff0a9e06fc31786311976009c02a84b70e6a3f3c3548f330ad615f42c08f890b1e3dac58187c3176a150c42b8ef78ef625fc4f0898c960717fc79c820116062ed44f84b03a03a39da2c7cfcf0ad61aa45818d15176a3ce44f882018e6a26044ca86df1e7d06fe0768b4b00ca153c39884250bfe080465d80270c8212dc7e786a90ad615f42c08edb0b1e06fc3cd8ee186561c7a0dfc7351ed628dc5d88b77037e3f347e484692025163e0528d1500d63cec77c420181da01942a78731084a17fc23e863b1dc20804119879b0f862ec42d781710a863f2c7ea45439302265447c8479a0322442100cee101da18ec23e8b4b00ca153c39881111e723bdc10080a3025a16bc2d387190afa16042bd8edb176201ac64d8fd484031cc403280ed0c763b8477b8f391ed611f423c8b4b0a9e044421285ff0e6a3dfc2a1858f1dce169c38c80eb05a6080277bc981132a262477b88f89dc303b468a80ed169601942a78da90c7611f423c87310bfe3ce47b28bb11dc21cd47df858f153e3f3a770c7351dc13f564f4858d1ffd3f2e3bd8fd31ee53dfe2ff8f391efe3b84100c2011f213dfe79c85ff203a1cd479f82d105a62ddc0d88dcf0a8a15ac7ea8bb1203640540df4b0380ae0c3c2548d15010a3cec15940658e56153c03249e99272261c62e89248b1b38ec4848c5d11f5138e34685e888131a344014065887a03b431a86290e62163420487350f86138c0328f3d0d5315ec7e744e38a0a024c31a86370c521e6c6158c3909c61aa42b589e90ef63bd24f4c4e31f7e3c143ad46a98a8a16942678b7289c725ac47c895d1222249c46f803b05be02ec29680e48813163407686370c521cc42ff8f390e6a10241008f91132908067828c47040238ec231c90911c223fc41988fa881303b439886370b1a174c21e87350716044428289e90812118a100c8e5126624ec49482011269019603285430a41102654e80d50811118e31486a90c6a118c27149e98152028418d884100b200d464d81831f95138e282843d0c6a30e42c78f3d0a8a138c2c08e0d0b5e1c64169808b1fbd163e5b9854300e2133c76e458d887a03b42e9858d064208ec159406385d6018a2c6c0ed0c6a18a42e98731022227a480f87350c6a18a42828da9015a2c0c7bf858f0b1a389c2308524960718d421e8b031e7b02bc03884d31ebd2c0e28280a50c523c1479c86350c6e3cf42b58fbd1606311a80fc73516e601c426c84cf0a0a36a405681730b4d311e49d8989188e23e24f4ca59061e0adc05580a50e6a27a4807840901b127a639a854300ca2dcc29089e8a03b1c6418d814e9eff3dfc29150198cc62bf2804c97911e2251442189089fff24c46e989ef12653fee41589249ff31b7c6d64ff791de250c419891c9fbb20cc6be4fbd92563ef44994fcb851e09527dec92d1ad624d27c7c945072e247a7bcc2811b113bf67cd8f0911f903b62a780ec9daf03246e64e5f8f0a3ef2693cd27122503b639580ec98eb1a3459f4ae58b9a31bc3ad4acf8876190a461cb3f11fd210616880ef05b107de7ee88110a5e253a0edc92b073a24f2076cff70e6a1cc40ed80ed081207da31fc4dd08c110262bd8f5f16e6135c29041f788763e347c385d303ee10f4420862d1f26141456788c30c7e3d7c5b984cf00e6169c0b78171080e10240118041040a003c0ef48c38476230a420c43b03ee3e1c2e985ff108224dc4c5899318be248a420cf8d1f0e210463a8ae5142131d67c68f8718ea2b965678ae498eb3e1c7c74ae5887a2c4411d8f5f0c7e3b5c26785a7080e0aca420cf8711f2249c4b5901105da2102567c56b10af2b94571893483ef10ec2ff81f68c7f215c2d241f7887a07dc7c68f87126e262c4c98dab129107de31f8f8d1f0e07dc8048857815e133c7af463f9ff62652119c57b1e2107de2b589f081db3fdc39a873103b6174c08881f7087608cc321863f0622217c6ad8c9b01d918fe321879d159e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c6a887c60b137144363bd896a90030024006800b100136ce14481a31b65442e0b485a88a2b1bcc28a51098d0e42c25e8c0d517a1398e3c48e629c630df471851078f0630f2836c77d20d94416306817a8ed71b743b54eab86463aaa0f1c04f03c529261b98a488b1b3cac2c64ac99cba2b22100c6f50401440e37883e4a10b1bbc8424f0f8eb23c3a80ec3152039272675b89c894df1bc45374fdf86123f7a386c0390e193d1e0a88f469e6300e47984c5980723162514c03914513f3e2a78fce94af1df452b4edb801a3b6a54bc135152d3b3e41b8ecea2031df46d640438536010a42dce5d10b5425e00690968cd31b7c334506d8dbe41b2781c0391e051dae298876a8f770c343dd4dff8f1237fa729c0391ca52fe601c8bf88fef00e43fb4ba980722ea285dc5df2175078e12981e2956f0c4455b46ed8c061bb2875c585037139062608e40827f1bcc09f407f807201fa041c039010531ce0ec8c7295a700e456947c780721f1a4fac03913e91c4e01c87128e2300e438849ad807226b25dbc33d176d41a61f190ea9bcb0f046f24eb1894a41a24cdc29b133529761848a5c83ef1bec0fb4d698b0a3ac23efc4a50fbd107e20f8d68809f094c0274db3865236ca87fc07900f60fba347c68f136915fe4c4857f0c1a23e287ecb0111d543ee4ca8d8b1f0543e630685e8a1ef182c30688e8a1eb1e6c51d50f3834a3ff26cac19f1b290aae3cd82aaa1e306ec44f50ef92c623ac3069030a1db0eac56b50e992b643a449250eba1be0b9c46350e999ea2372873c1bb03d930ee3cd8c3aa1cb1e3c38d50e38b5a169409890e1829605ca687c3971a1d437e16e82e11199343e14c8d0e9edf0b9c1cb82991edd437617982a4959324a44a189471f362b2286dc2f711bd436649888e511fa435e1b08934a1ab0d844b250d3920e195c48540678cae019a79ecf3d1f9d43463c48b00a16f23a485b88eaa0633ba481850cf95ae2312866c2df05ee2322865d03702221cd433c50c993aa2442863c2f10a2143163bd8742a18738ec48350c18d1a265285fc68d130139460388e50a17b13043404ff79fee24c285dcfbf0d0a263a85cc679207142de6b588f2a16b3fcc42550b3816233f2076c0ed1275423e004908ea013402449940638756018a5b7c2f716dd3f7e75e8fdea1631df459f4ffb8022035a702ce051221080649c88f71ff6252a00ccee900320802857c785131942b616f890c966b2cd4486505b8176416a855c3c707923252854c1a70bb920ae4158982a14f06947d650a58d0a258a1ebc07107ad428e18088c6a14317fc7b1509f83423ff2119c7310465427626f84db084601b284dc07100de1ab23f7c31d0fdd2d662dc8b58a13305340ab80fc9f2f2cb47cb50978012002c33187f8a12b0c740cb82baa1270a2420545e78376179a848c3c70ee9423e005800d0ff142361948412a1173e6c3a2504580a64112063c0c7006542260c3888a9a87093c12582049767251417a890884671cac119470f9c66156a119c70f132a412c4c08f870a6a08cc488866313aa2e3a119cf4f209618f41fb870f0bfe3e1c781905711be14bc119896a95e326ac6d48bb31c3d1c3e82583f70e1e25e43468d9d0e1e412c7a7863d1ef60fdc7c38d430bfe42244838af102e215ac2a7908aa1131c3c8258f4f0c7a0fdc7c3823312c217fc82b88d50a5e3c0a578caf111a91c3e6a18f8720960fdc31e8f4f0e1e42246ce87351f7d42262ff856b0466258c781852f0a9e423446b470fa0960fdc3468d9d08d2350c7c3904b07ee3dec31e8f4f0bfe15ac2a78f030e1e422448782fb11ba42360b8908b8b4e11f481b5089a0ae08cc46e852f210141460e38e5a846708cc81b422d845a06126a1c79d1f0e412c1fb8f7b0c7a3d3c84590890bfe41444a18d43120d41462349050a117153c82b8b4b0a0602b423e814ea11325e44c3890910462512843c2f5118d42164a58c751271420e096812f05694206234896898cb056c632507f8a8e1d2a83ec2511b2541ee1c08756a0f3399c1dd84109ab70c44453885f1ab5330e66188fca0ef0dc47ed46698cd20d5c3a25075832a089412a5073865205c420a5071879a0f2c64a44b1844a12c2837c07900f60fb264bc009192d41b6334835f0e8941ae1848451089a3af442f8fde915f090c457506989921f7a833cebd05a53a5e02b8e96a0cb3a0c79d8ffca0c70bfc18088c49187230c47e482b91e6248441589468fdf06943f785dca0c30314019505f8ba219b46c94d279a4e239282ec90105c6245a82dc2eb05894116056904493b32764288505985f20c0c46350578a9e36a282ac5cf0221019681b85cf00c9414e1408d16a0a3243c563894aa09f1d7c3ad868d1ec941362a38760a09740e42e79036a0930e544f35027a04e264a823c95b088e25a2822c55b0a11410e2208b16a0832c5c4c6503f8b4a10042d34e8b863e3a2a64ac009192940f6005800d0012005429588008e1b1c3438a86d911ee0c0c46e503b834e3d1281cc111206f153c2814acb9596237234cc2ff0d310e4e1278392a06b25241ae890ca067052c71c4bb7976e31e2818c8eb12c6259448c81bb171140a601c89850dee248a581c98f12162c8c4a345e78b72179a4d2c0370066149a2bfcf05131223e44c789a5124d098e37a8262840324ac4748955122e) (q (ReplayFast.packedGroup 6 0x3f8c3ae4d7b9fb6016257ed1110e361c7c68c86370c620c9418c833715fa206640c852295fb18fc4e6c07102b20794290463f9c4e035c28280110ace009a19bc5071af6022c00882a38a4618fc292411f8f1626b204bc8df05c20a4c15e86e3053623e41988337031e0a8c1538093012e047c30c89cd0f2e26543318ec315f927361b08619031e1b8c4608885108a493c6128989132a308c1b1866312ba2bf42e384291399495e49389891e0a43c292ac1a700b1494e009817f186d49460e889fea49f063c1b089ef184a2652926c6310e39492e68280ab0eaa49266789247886e142a26bc4d7093d4916106820b051206b2921c51316860f0c21f416d82da2faa920c985139e262a225c44b090548fe19480ab02e22faa91ec1cf050e083291dc07300de0a1c1068aa5081548e611d8e2b00b148de840896aa46b065c0e4820aa4672ef40e88db6a4631ddc3cd922f937a2532916c4d509c216b2915c0ad00a63a8a74cc0ad061e071415b82b50ba63a62914ce230a11395e05683271cae03fa913c6d119d9465e29180cb232d48961288058a1a30d7486852239226275447d522185de26b290fc2ef16ad04f6488861513e904ee09e813b0585487649c87891251486e17388daa433069c2ec4a239b9a2c9c5114a058c42281290bc62d1969201600680090016201290ac8e706062332909c6110e2542360b3908ca4232eec475520f977623928cbc009232d2e2601c898d0c122e22906c91905c6240a121c2430461482e1cc83509aa72d0c0e891db1aa605928edc1d11cf530760e88c1c90f7188431188e88a6721ec29988f4a3b3476c8ec8958a3b718548ed49a185d22682904c629231d288e0848a23192d481e3188d7ea40b186c4bc52038df21b5a900c2e90e293fb620880f30819342e0e88d0a9b0b36147b14ce5912233944464e45809e39124cec97f13fa261a4cdc99b133a2432739c6391ce51f3e7f687cf118d47fe486893713aa2642103c1a3040d2fee1948bfaa1bb0d3486e51fd935a241a8fdc98d0b6625fa8fcc44f084547de30a8906a3eb1b6c8f9c6151e1547c67bd8742a3df069c63051ed8c1e1c528f5c93d05ea24028f4c19d0bb1479e301860f12a5478e30491e2857702ac15d51e5864638fa8f1c62112a947866b58984a3bf3ab42fa44b589ae2dcc2eb9129096947767408710a3b718844a951d98c2e25f28ebc61512fd47563f48948a3a723d45748948a3a3186c30e88e8a39f073c73d51cd82221cac33c4cd5929623dc49c8cd5121d472e17888c49cc71b8473151c98d0a34f2596c6df1659451e331891ca26f451c6d391368e1f36a405583270e1e0c9c4d581110e41471e36f8960a38b251488a8946a25b3ccc8968986a3870c644f64f6f92963dbc4924fdd992e3f7471051c1864a41da896d12d12fd46fe67684470da22e728dec32b13d946ee21a8c52a373260c1b089089aff1a846bf445f88be463a8dbc1d1063236dc5de4eaf9252239449a8eaf127146d6495862511c946ce1938846a3632b0c4ca51af92960e8449251ad89ba13842fa51ab9302185c4ae51a984d6099c2fb51a78b361c6a138c26d04e217da8d2c5970e35468e47c8bbb130146863438956a33f31ac4c04bff80aa2ffa8cec4590845466e8c78aa5087e17da8ccc2770d5d355e3438d56806b00d401b85f8a32f003400589a4a32b40546ba51938bf217d413a86aea3230d844a3518f8bf2369c2fa44d789b6135c2fa518d8bee137c2fc518b864e27b28c4c4d10b592b768c48dcd15b9462618c8dc4a30f25344c08823132946168b488dca2c7458c8bc51838b72192a8c0cf39132a252c8b18924a2ff3ce44ca897f129623dc033898c81d703ac2d34af593122534493891115ea23e28bec34b0e89455e8ab8994a2e745cc4ca517b8c1a1fa28bcc4691289370e4c3897f1b86243a8bbc9450fd223c259cc0bb167145d60098c52a2e7252c49283a11ee541e61429078a2e30cb40b88558a2df3464320871aa2db1e0c49e4add86322b7455282d2896b45942eb84b500b117ce05d85f2a2d71dec3ae5081a102258a8b4c8d708d2235288ed11d1289459e30586aaa2cb176c12885d6a2c73efc4015161924e447c48f50e992d243a44c3515f834e0ae2895cf332255380e4848e0312211ec641c8879116a1ec2418c83110e222b43d8515d898219fa0d7c1af180d456e28c875ca2b3033418d91331895455e4c3890f129623dc57f8924a2ab06ec3f0515381aa37328a8c293229f0e848a6c2dd0f3d452e782904ea22f18dc1929116a29327e45528a58a28f2c9c14650f7a1ee23c43128954a28b0c645e5514386c224428a0c945159a251a89fc36111e144f6571897a9b8b0f2c6e2513b85ba0b944705139923a195c49047638ec63d943b18b49202944de135820ca26b033451c5133954a0b52898c033006a0b52897c56b209d44b64a5898d11ee1a145dd512b92f2250c477897f12f63ebe3068fae9e5f3cbc4c047639f7e1d8a894c05500a619fa893d10511f1449631b83251c7d448e2ee81110bb12db65938dcd16da35f2890c63b117d42068408960a23f2a34492511d88d2250a88dc1bb20b5446631c8e3ea22f06946ca820f0416099c0ef425d84ba248288ac8e7220a2452661ccc312213dbe7b788dc8e470cac3915113930219ac4c751118c76) (ReplayFast.packedGroup 6 0x1dec3468817101e1ca440285b9006a49cc8878800806b002c0068009002e00847248783102e325c01a87c3102500d60058009001a00c460b860d002e0084724877b101e1ca49414021802e1ddc38d8edf002a00c460b86f5002e002c004800d1b9a2c9c2ff81b5021200d45328d7d0042200431d8635192e1fe40dd82df031e079c35984f480432c9c6e6803514ca35f476f80150e6222ac27b8031182e002c004800d0042111c8b886fe806b00340058009006a005a0dac017001600240068e75006b00d440b4031806239240da88171fbe18c464b8aff1cea04220dac0311c92002c0068009002e00d63c4903c8063002c0068009006e482400b87830ef600d440b880f0c62325c006800b00124a243fc4017802e392476f80150de227bc40b800b001200346e68b2700620e848ad4031902614645fb82d8802f1e3c006800b0012005c3fa80311a321ff2018cedf002a1cc445584f70b1e1c7c38d83190c7618c46be8ee910022ce460b40179dbe005439888ab09ee1e3c4f78817001600240068031002e37345938b07182e1bd4601881316da27e43f88109052a0bc4421908f187e30a440087fd007635840da86d70dc240f20a3c10502c20e6c2b780b9028d06d6178834d0c1a0a0436385bb0bc2139c14b81b50ade332a273c4e70d8135863068aec9807002c004800d160e305c4f788171066300a583c9ef102e002c004800d1dbe00545838aff0212462c3fe8d0f18071ccc3f84b07801a002c004803724121fe45938dcd10262db44fc87f1108604224f7cb071cea042452389ef0c62300a4f7ca471dbe005460b89ef0c6a18dc3e18c8b1002325c6be91bf0ff927be60b8e750212002c004800d0ff235849398c97031e27bc1b0880f0e5220126b0c00d0016002460b8a471dbe005439888ab09ee00846e68b27100219042238a671aba1ff45ce8d7c960f1e6c38d8edf002a3924378879b00160024006858f006e1464736832b062a0cb464b8d7d0ffa02ec5838801237e305c9048d230fd640dc39a91cc960f17fc006800b0012308c31a8c17160e1fe2601cc9715ff00340058009006e48243fc8b271ac24a1a532c31505af0f1416b46ff973a1ff22c7c009001600345328c03002a163c40086ff15fe14b43fe87950f36370440b8edb1afa003400580090042373407d80ab012636fc0844edb801a002c00491309b7f1b8416e8dbe95ff1bfc38f8a648dff2bfc2c78801001a002c0048c03002a14b43fe8edb101e157c670850301e62f6437f4edb95fe29942c788010012002c0068c03002a14b43fe8c1f102e0cbc64b8327021200dc76d8c17241232c43fc4edb821229942c788010012002c0068c03002a14b43fe8c1f102e325c6148d7d0df206ec7ee8d7507421ccc7244aff8b1e2004006800b0012300c00a852d0ffa29943c78e490e32002c0068009006a305c377879b102e36ec193832f1afa042457f8c968b1f2994005800d001200dc01092850b1e1c642428b4708761e3c01a8eda8b1f2994006800b001230fc8888c230ff2325c60b8ee71b82163c84b8a651cea4a2a84bcee71b82299461f800d00160024611858f0ff2425c60b9111192e205c3c48bbb0d0a1cbc402528b993a0422773c72714ca1cac006800b00121c6c6e680370a4a16542af8ee70a054a26406872902124a1e1b08804a50b00340058009250a44c44095285801a002c0048a65106e1fe44238c170e4218ec64b928501023922942c9ed14c92c162b68b04a5073124402488389e6220a532c00b0012003464a8a650efe1e14724903d8e4e203a7b4ca2517b2140a532c00b001200346018c9514ca005481e852f0ffa4a0c7b48108a507003400580091b5202ac2af85071b8210ec5d487f89ed332545328a7d14512996005800d001200846e682db14ca205c17a830102121ff405580fa94cb002c0068009006e373453287f50a4a003400580090042373400a852f14ce1ff2532c2db0016003400480211b9a0c0c53287fc9dbf002c7b44a7d94fa305c2ff800b001a002401b80210c02182c8478edf10013f7e0068009001600d253ec009164e002c00680370bfe17e2525c6d914f2292c53e881694973c2c52589c3182d292e2ff82db001a002c00480211b9a2c9c7ef87f50416292c08482e31486204a7efc00d0016002456982ed02123f7c4094a7d801a002c0048a7914fa0bfc511c2f51446204a940c24b0411407e80f850693d705644f580d8a4ff1e1448744bd896e12f42d5527d804a01d41024bd38aba2f4a93dc51f02b2463a712d1ad231e05642924e159c4a17e2709cb4308b60744316918d23b6385401a8baf1c26454a93cc5a50b5a49de0988172a4eb0c645ee52738f361c8a938c31d20ed49be45487311181440e2b69102a4db37bc281501f897a1412658c66319613f8e4f88737203d31e64e88914976f31e45db8fe2a4d725b44ba865d12e149a648d83a11281499e37983a1058d49962c3852299431bcc3ae40d181a2328429152639202275449552618b0a169292fc81903ca01c4713525d863644ce0dc8c4b019a26cc26e83db22653c260e6888e9a6727547848d32a4b7035c0ac85208fc306c43f04afd8f2a2bf292cd02b203e1bcc48a89130d0e0e3231fc5250a42056431f402380aa015c011800f0359493e4e68e269d8705647134bb99772))) (q (ReplayFast.packedGroup 6 0x1b2c1a04b738a062dcc2a250db89ba05640044d25862e3492863c013186d028e49d85c30c8e1c6c3bb910f0145423e04980a921b60a92051c0a316df1ca44ca40a38bb2061c05188f912762dbc46f8c3b218e25325b7c93b06aa1b842ec818701462dbc47c4fdf8f3636bc4a640a3927649d449391130bae176421e8435030e068c0cc805900d2028c28285470ad226542888fdf211d444e38d87771276170c323910f8caa444c84bc9d51329423e17088dea07b46342fc8c371eba45d2809c795185116de0a6814b05b1070e2d885b7038500c60388030a00b277c4a04bf58d3e2fd27fbc31114b53f8e22e91ad0a413f7e61d922b12221c6c3bb8b2112993b1e038807307b93af631d8b469d4f256c4a9846912a92f1e5e380408b27164c0044e7d9d4a14146438e73814601a2724c52b1e051a6e1878d3f00de055c0ee84a8875b1a6c1d689e49c331cd470c8652806b0f241e380349c8310ec7394021832a008473e4e25832e01b40c28d9780ea082213cc00903aa08ac35082789a77161c69d4c6183aa301c2fb4c0388b62c46712852094d3015c1118d9706912046292927b0a411e860fb896711b614b44ac40d18f42236c07a8959245620447528057034e034453485070bb6177481b80a51d7929a63d088db01ea256440880d124563a940d38057086a2c446e68df7048e09341298d93014a300c0348a2b030a075c0e5833901ae1e4c5344b11886a1e8446d80f512b22044068922b1d4a069c02b862d20aa3b1a068d22b1d4a069c02b87350e6e341c630921701a217623d0ce490c5618b40fb922b1d4a015c0d38e410e6a1cdc63080d1886a3a9c0528b1101a20adc19c81150f413a9e03482251d4d3a967118ea49c833904724862b03ee18b402b81a70bba044421a8ec79d8e33847be8f45056e0ae439d8339048a28ac16681851d7d3b1e02b80a50a0201a47538183043a3b1c22e80af1fbb0024773c5870a463b7e0a585a69d8f14842fe858520093906724862b03ee173c2e88df70a0640dc0528e4109823af61238ea700d22714211852109b313642504ea7830a075c2f8925b0a49392607a81f7245637346838df7014a300c2c28a2b0a42271422e819f1d4e176c02b8501015e169c2d2814b0f2605ca6fbc5051c8a39026e6c5d90bae069c8094c0381ea300c034819f1b2a176c21e8d7d0bea17dc22e81d70396075400480af0672161c7be816b1b8314042d34d7d980e401435784df0a41300e0098435180535ee46f868711b135867c38f629abb12ec33e4d0b84a206aa679d1ad231d332e3168e3e992f18544b64c9583960612627c69f182f1a8400443bd877a0022601c9c50bea42748c941ff83fe10525f4c059051241ca5b6c5f7231a1aba59cc79902d637dc207406b9d7a0f3a034c06900d52c9e0368b07897e13042814aff8176348a036c31d181a08ec6bd406b80da01ac0044ad3932625cc491893712ce15b44e94a7d83ee3c2a532c94d124e1ca439b8995182224ea525c17117f51dbe2b689748b9711542e5876e94471e64512840e93df24cc4a2891f1a1e235a4d2c97f0c3223da455c2410515205e1868c4a9027140c2828437015a0162407c5470a05203636c8f62900b186c7b1480188c2079476347fd989e053a3fcd08302e51fd693b85a48fe314bc38947eb81561f564ee81a11d451bfe0558ce087ab0f4c1ea8d0b00111bd631c91e48d67476c70981d1168610fc0ab82d48bc300ac016889f10b1163e2c2829b0f1e202c290871b0e3e38e42f6863106620fcc3ba4527831e1b8c6794519924e24645da8be689eb18945768be908e1139e2b68d551fc50f7e31a8837087630fc6c684890b3e322216bc8f3063224820dac3d50011042636b85b11fed00de1908a20806301cc1ef4015861e0ad2006c39514d5002e4a9865712ad0026005800d001200c440780150e4e3922018c017192a163c0da4015802e32543bf8017192a163c0188015192e005c64a858f001a002c0048037102e20345698108806f005464b8017192a0bfc00a8c97002e32542c7807f104a423c50b8800806b005464b8017192a18442c7800d0016002427a8035101e203408482f90e2500d627a80351c92005464b8017192a18442c787791e1500d601a8017192a163c3938030806b005464b8017192a18442c78dcd001a002c593800909ce205c27a871305b60bb416b8812802b005c64a8015102e1e2c593800b001a002401b8519211e285460b8527002e32542c78035101e285c8f688008a4f005440b81e1002e3254006800b00120ba45114519802e325436d8015102e163c3c58a7d1e15139e00b878b192900861208208802b008400a800d001600242738d691349139e2c78021002a139c4008017192a2cdc27ac017192a003400580090db21b74407880d0211139e00b8c950b1e002c0068009006e373459385271ad227fc60b87d50db21b6c4078a17211d008600b8c950b1e373459380211c9235746be84e702120b8c53e89f489cf002c004800d002e32542c7880d1b8206d63c28a4a8043002c0068009036a00843f541b5802e32543bf856d001a002c0048035101e1ca44028017192a00e45714035802e32542c78a4a8043005c64a858f00421cac018ca4b1b81008600b877f1929005e006800b00123b7c00a80170062305c0108e490f06) (q (ReplayFast.packedGroup 6 0x413e39b8a54a00b401448189df127d4016827856d200a2412827cee9209d414e88189689f0318dc70e4ec9a5de4bfc335866d1a0e1cbc918922f0e6e4acc3368d070e6a1cbc829873725fe19ac918922f25be19bc7c092e925f63b227c0cbb11eea3e042b689051c7624ba764c00f0ac2141492e85211d9204b426885a6a5f7414c3368d070e5e1cdc2b092ff0cd648c4917856b1f024bec28185870b06175440c822b059a06127c0cbb115cb1d6c5728f80a5ff1f0c82952fda26225a297dc8630b9e1c82918c7771e7230fc97b522fa0a61cbc96f89110cd6265432a9231140e3ce491752318caa19ac4ca92311221028e31a873701454be651f896ea0a74bbc8298d070cda4bde3cd856125e705bc66650538cd61cbc32a92df25e643dc57a8737176d2bd679c8f0522ae2bd497b8af525f2238c829891ea5f3277c401890895eb3c1457a52f798de1d72979d2df25e6341a8d7d1af13294bd60fd88faa2f71a341d0917b11c54bce21d8837148a0cc2232c01308c94bc63c88a06a5df18d470e52ed91ee4bae4b488dd237e256a974c5611cf94b9e43988cd11ce0bac48a52e585023042971c19f03094b862b68919074224fa96fd22b1a0d4b764ca8969130e440c4ba52db91da234c4a092d99b5e254220ac41525b2103a900c68d17714326900894a9f0b26547c286f3124942764ca8f850de225a20f8cd7f03e1217e42f88a700d13f1686489949d1f06647e24da7932624dc58d892294ab028c48843fd82e2169a0f8c0090d3e2952045d2db04760dec1688ab507fa099c747858b079e229c0f88775097a1cbc84d8da7213a022c15b52db85a2103413382b303e229ca098c4c1081e1034098824d00b1284e01c861d14254b661348a72a5af2c9c90b52d5865e27b2969ce5700b14b4643b92c701c13e7e0558f9ea59f033440c52cd95b206e2965c73710d54b263179296a58f0c9c8e3cda90b462c928d8c45b102145665908dbf0a8e3232834c78f1401271618d81b9136641a442f89c4a0d326cc22e81b902b64562749d19b231a46b4749478d8f1a0f0c2fc8cf31d270b3c74949c5938a147c5d74ff182b6466a7a9d04b0e413c9e8258e17821e19025b9d1c712d1043e39586792072043a392c9810dbe2652355cb4902232dcc355410f8e5619e40888f33021e1cc4390832506563dac7019037084a1c945b1c7391a651c967998b7712fe2d8c4c341118e621ddc79c9037065604443924ca98a9e15ec45f8a1b19512dce2b584410a4117ee4c791b11301117e83488c911f60bcc48a41fb91fe0e84488410f821e18c438d877714f60c64195872b1b1e45c43988b4b206e153c61c8ff10a8a1ce42b592591ea5043e53d863108be385c0fd80090bee17d40e5844f00d2043c2a7858116e507ee22985fb03f613c4243445f9e4e117c70bc1cf1c2d3c9e6c791710af6153c654445f8c62363c8b88b4b206e153c61c8cbb0a8a3c9c8d6858108bd4a5e94b8aa8a58b1e6c52652c385321e7a960c31914f54afe8d48208a57b116c2fa43898266093c1588388a49b0cbc92652bba24245ba415c6d70b7220ac49a52b98162227a204c7830dee1022401c6f70bbe23fc4888c8310054ade0788e38a56b01c40b585871c713f0e7e18986a23b44744a552b3a10a261a758c8ff1d62241a958d0df0feb48b426a87f4a55f437c956c14d1c713de64708f79120d46168c288dea557199c68b51cba55623348e588c6a5574aac17b82f311cd4aae47f82fd11c1437e71c8de902e51c0638085a8a0d341a486f88fe978f18dc45f9117064a2f1a4ffc1cb13fd39962478e64a5532534378893ea54f231c6c38902a54b23b42b688f899db33b448152a396ee1b5a443c2d305a2221c00781dca543158c512529f8da213dc4a888ed123633b44b7529d92d613dc4bb515585260b7c8aa529b92820e744974091812201a2642cc85120d033e49d8295122100ce0678032a013258c2b6896e8af315e44b641099baa042480452978c5e11544dd84e110213ac632b86190fa31e0c5744219899208643ec87d100c215cc7584c0f8c8a29c45158c0f12fe1e544c085230ad64a5a94ccbd919fd4a5e4a1902514c21cb448391071261303e46a8981252e250c17e82810e6e24c47e68c0ea52f250c140897b233e3c5a6f4ce3900aa04c46f452958eee308c94a88f70f121dec47388f91a2a322c47087c30b1d4a563bb8c23140229c4477872711f21e0c4738d150e52238447986e30cae4a4e2af8503084a37ca31fc55f0c7e140a746c3c70825090601c88e10dba4a4c60d82db18320bec94c879311f2046c4729295118a312c47587390e6e23b46aa88f2818b102c94b805304820d2439c8b0d1d1a03140895299918a05c447086dd00724a54209840f00721b7494a824b84964a5e74782d0a52b0f141dc88f902362392949d2930efe23e2949c7270f0a23da948c8e511e61a1c94141db92ae076c69b4b97972e0f74947c5a700e202ba70ace150be94a361bf928b8f321d5a944d28312914a1e140928585fa0fa2877c9650c52429487752838f062cfa053c0a7061a0ad293dc6772431162e2c4858aa4ef0c9c655525b8162348a904c325106d473692a82b2a31f18940c38aaca2eb103c20a8269051545c631888be8b17162c004515b873a38f2898c6c71371444e16d83e8a21f) (ReplayFast.packedGroup 6 0x149e49887c31a2a23f46ea8a2105b60cac29388e49fff1e4455187231ffd483e49489350d0a24c432b920ea3ff1e3c8b751f1925224cc96a893b0dde1e0c34691f11272404c5dc51f1925224ec3c1893b01da1bbc3469275176e1d728f2c3e30f2a157c614871f0e3630fc2818ce10b9e10f480ec7570266407411ac0af00e2134c11a51df904624e28d8c1710626104a8c9c6211ec5431651e81b9039a3142788d0e5145616143c785211e2211ec28385ad0296389a584ca81007e166e6118b0908aa166c2904fb1878a0c442064f5f8db21b7449c86ff11f92e9e1d28ba687471a541d1875c9c8724ec6e890c49c4b15ac28f8fb10eb5325631692431b6129b66838dcc941b2a742bd854f201e3d7a26cc5d91b9a069c05685050ad2156c39d44b58c5a35fc3288a0c8843066464a411182220cf421089930e4e1cbc2ff84b509b229b470e89590c4a23d45998b41086a32d48f28b411bee010421e806903963892536d1d90b9614ca26cc5ff130a26643058e1d12b112d626c842113261c9c4c8872f131619642ff8111067a29b44c284b51666390c5b089491f9e23d4312895908762aec8b285db23f245740cf80690a113f3e5938cb49c8717fc2a38c8912b2189447a8b41086a141461b81cb00d129b626c842113261c9c39785ff02220cf4305860d12b223d421d85db034a2cca26cc9670842264c39389910e5e262c32c85ff02220cf44be89990a663dec2d984d9124648cc18591fe89b31cc44b984f70e2e044223fc455162110863ac85ff08fe25648ec860b0c4a261447a8e431f9e144c59584d92466137c61b83171eba1084536864f22032db48cc8feb9c220b627e7c7591e92044449183ab1fd63f3a838cce1205b157c0548c87149e3a948f480a09fd7259c39a8a6b12e53f3e69b898a9c8711fc4ac91d90eb2390c7e7892313161a1c4e081109f9f256431288f50c1626148ec85ff0a26136470984df2331390e2ff860b130a189447a86511afe283429285230b0e3ab2506ca0d1d72477a506c071236237c2328c19903961764328818488ff17fc23f898b141a259c70e899913ee26ec5548da782b23ae2506c5ff1c3a28325afc10b0121283623f898b0e6a25cc2b686f10e5226443ac85ff02220cf44be89990a663dec33191011292369c26bc311246511fe3ac85ff02220cf43238687141a259c7a48b5f0ad615b44b98e1d0e562d2c81b854f133214cc4c88437085a42c426b89491f9e3d7c2a2806d08fe403c5338c38941b17fc70e899915064a9a088c9370e661cdc39c8993131625cc088811312cd278e2828c87014113664c285ff0c4a2cac2fc4111926e278c088930712b247643058625205a2612088c9370e6e262c399899309b226147a7811115c5136649b872d13221cdc4c58feb13c6196472191f10e5a264439b898b0cb21ccc4c986870e72136481687e912920ee49898a0d175e4c2c2818583261140b62ef87370e6623d4595862d1c260f2c5b64e439fd6278c49b872d0e721cdc39985470a06141481684d9087a28343ce8701178a16940a78583014203348388bae978b02bc2688bc4941b1cdc39c84d90e660ee498981d7175e4c2c7218a0d0a3e464c2e98f34a05b151c2818425126e1cb44c88737131619647bd902c9fd7278c49b872d13221cdc4c586590e664c547bd83f724a21d0c2a38503084a3faa98ac72d13221cdc4c586590e66264c343843b01ea387428388631e9e18e447a86bb05022524571856b0372148c29080d5089a41ac51680d293c724dc39b898b0e66264c79b89e315c54c1e2ff8e1d260d278e4f189370e661cb42b589bb130a0fdc98a930f8bfe38724f1c9370e66264c79b872d13221cdc4c586590d0e1ce44b98959262e26149878f7b12fa2b8c3a1853913c54c5e49b873313263cdc39b898b0c162b8c98ac9370e6e262c399811113254c3e49b873313263cdc39b898b0d0e1d7449b873313263cdc39b898b072a409c9878ae289b3116c6438c330a42157426c5313a61a160c2c3800920f2140c282843d1ce6023473380592623087c1a450798aba388c2cb859920f14c36290852308ba4c32987c56b0a42148c22e845b26164c360478ff31be21414004855d1c46087c7338348a617148422e85232612140c282843d152e0164057819d1dce3f52984c55d1c46399c0ce8223069205447ea53078e661cb41fb84550e6e17fc953d193235a26ea8b6c6f109cd44ae9538908a21b1b8c5ba4aada1ee2ab254dc6e31535076e8b681da9fd33cac7f447639e561d8a868c73d22553dd68868f749c2f0bc486840678f06019a5f3ce170465044e3788d54814b1bc45f34069814a01a2085c10b00d10436086806881a7034c034409d813a01a2050c0a100d1027e04f8068811b02340344087810e01a2008c0110225003e007811281af003c06b40d9801e0362556c8f111ae25545568944a60b237447b8ea112b54c0e72f8f629b7300e46dc47018ac214140968700a60319ac4c38ec91322341c97f85610a0a322491580a912b6284446e853113854bfe3978f86a5f702a42b0843b0a1540164ba877b12ed3b26764863725be341c7c09005117e0cdc93a88190ac2493c28252f78dc21d0a802cec91f0218dc96f87351a0e19b4335865525ee49d487287371e724b748028a54a463244448491031205)))) (q (q (ReplayFast.packedGroup 6 0xcda07dc0a101f5164e2c88592a403388c40d51f18a561c4a8f2c5471645477e16785fca36b479c902518f862e198286cc5870011435e2928521019633ca330c0cd14851976330865d106141a61bd823b086e48a27d5c3c1078600226e9c58b0ee9090e2c1880a83070da452483090772296c1688151069209b40c182430f7d05466e98151001d374e047815100212a663c98a9895771b747854a9b9b6e0b4249ac52b12591c762b983a50ebd0e7e18c86b2851f1e5438e412d825a2a6c314839f11fa24d4494828f21ca2d1c49d8b2312712a6e49a8929073e23f4147812d153618c455d893921ca2c8c49d4b658ad626ea55dc12d153618c45a34a9b873e374c4728931153624d4494839f23be23f254dca9b119624d4494812d1b5e37444954935873e23f40968b650f2e1ca4526893511ca2aec72b812c96cb04b45b28e578c52291a5b2c12d258a24c41cf88fd1272239472b877b16c9395e1cf88fd1272198c370828f0e8537463ca8c2295372a6c3bb8c1f125248743c1872712752a6e096839f051e2a6c60f832d0f2e32ac49c8f6b1ba21d0a54dc929025a45c4472839f11fa2a6c72b893895370a3c0968a9b164624c4834893a93db46cc968439f93da0c847d5921d073d3eae09689ed064224a419288e51caf1c9c3ca87291276280449a806712610e7e09689ed0642395c4898939073e18a4872893b176e1bcc76d8fab0cde34dc49a4fab93da04b449c839f0c523b6c79d85db087a48ac02c4f3b855e069c2ea92289db717646e681a7033e4ba2721c03b15da06c45ad868322d50e7e1478b2d126105861cf816107d927b6096828f13da32ac38f89310f2a24e436f8e429caf0a3c096830f14c232ac3bb8e5715a20d2c3a789391ba21d2272bc12d061e363c47284011196061c096884712561f0c6d7892888030c3c423917118523e7c6828877049e395c592805908021e5479d4eaf861e0b444fc81571c1d275e18781d713ad3a1681b8e230e76066c8f849d785a227e440ec15701b10a3e4eb828f14c21e5449c812d038a18a449886df0cc61ddc2ff85470a0610943a2834b0b92061c568428f825a275c96088e50f8624a42a388fd1d0a24e440e8823125a24c42818629190e03d421e8fe316222f141478ee723363a6663982d89d0b04b44eb92c10f2a280439490d8903b275c3e18939025a487447e8929103a226442e81e1104624c431490e512761bc41d18ba71d0a24bc6688735236a24d43438eae9d0b151c2a58549014a1a0c3498b5b136a075c3d282371cf9275e2a3891313ae1e543cd893912523a1447e8c8d991a36fa742c12d1d32151c6d48b091226275c3cd878f12761bcc3bb85030a0a27c42b58e2910163a147734e99825a363c47289d70f1e24ec3cd89290eee24b474c83df1262019c49a916d0e6a24ba74cc92d1226275c3cd8929025a363c47282e50f1e24ec3bb892b25a2232c7d5803b0a5a45b44978b711695275e489812d0a8e308c38d871f125618c416d88e513ae4b444658c41125a3eac2968e2180762dc42824c419a2a140c915814f179712dc5e249d7825a1c6c318871f05b62804498854711fa37546e986e313ae14125b2c93b0e5e435a55dc361126120b63128b648a4f05fc0d4441f85fa00ec27a8c411b5d07b60f6882d08e10a3e09680d301aa075c8db85f7236a1a0c75c8eae82f71e6c611412d82f61f0c29392011d9204b431a8aba825b149c0bd91e5125224cc3c7893b179623949008ec90eee24ac096892d083e3884891828e9c43061c2e98dbb1b5e232a20fc12d125a4794499878f12761ddc81b828fa20624ba096d1e502f604b496792cc825b24ac5e588e5125238848f287950716149c9008ec902f6232c19b843d086a20645e291bd01aa04b48c785d8825b1cd438c85d304ce388c7528505025a169c2c18edb083e08ac603865284cf089412a818504ce0a3a710c52723ca1e3c49d877702f62f2c499830f07be071474c8877209624bc881892d258e3a9402b81a71d2e2f1456882b7086a2064122850100d203540c287f903a6169c2c18e20a40324cc8f2878f12761a343ca8bcb11ca183475751e592662f2c472860d23ca24ec393872f126a1a1475751e58a4e05ec38d904b125e30fc614871f14c224cc5e588e50c1a24a4346878323ca3abc881892d066e10f421a85d310321c0402c91bd059a47c61128184a38710d48dec0d3103105ee5e588e5237a24a448982e502f624cc30681bb0a4e0f7c49592d11136232a8decd1502f724cc5e588e5122623f40bd893b22aa24a461588cb05be06ec37b85270f3630fc8de892a82f7244c5e5872f12662394306817b126946f68df892d1f7b0cdc95c881897973ef45e5832b125224cc48986f70a4e18dc872893b176e408e3c18a3e97972f2c3bb89331f7a244c37b878f0f36480449d4bcb9796149a7ded2750a4f149c7de91c30a4e1e3c81189291f7a24c48de8afd23be1c7c19288fca37b149c7de91111256408c48991f1119624cc37b8731125e24b47d584f71743111c5d050239f7a46f42934fbd8a4e24c449988e50c0e1c9c49c8fbd1252345447e872f204624d27dec5271f7a24cc1f1872f241d3ffe40c85069f7b149c3bb871b0c821c9c49c8fff2439149e49d893301da24e429387950e361ca449487831266483c57e863b1f79) (q (ReplayFast.packedGroup 6 0x321625b850298f73b4c48a4ac98dbe0a643a5834f12822b2449f45b78b6e1fd63c7871f21ca04243b6872f07ae47fc320909b06561fd490145b78f1e1c7c87281090eda0f5c35386a50bde18c471c80090b6e05a40b5833097fb01c49564843908604b21ebc71706ce1e3c1eb8d150e661cbc3918c2325e237543938c8512062f3686a88ea87af1c5c1b3878f0e5e1ccc39390e50e3e308c861812d0bfe0b6c5fe8a6107ae3e2a407c2771f711c5e515880f21ca18bc3c781090e3e161438b852108f616b4078927925e23c42407c78f0212161440786a70d4a28ac8198008901f04242c2852109be480c38bc72f213504263c78733021234548c58a61101e1c5c2c28e36940f3fec230471782121e3c5308d150e6604b41b38717122a1c9c16b89248e2f042468a8733025a0d9c398872f140e250449f894709ee16cc38b86df0e4e252a503ca071d3e04248c58a0716ea1e3c3998a61101e345471b856b0e4e256c5ea88dc96eb1cc4393896909ee25d2503c78f0e6604248c5871f064a0b6c0968a0718f623aa503ca071b3e2312503c3971a55203e084878f0e3e0c9416d90e50bfe29848c58d150e6604b41b3862f101e0f5c393894b11ee24941cb8a0688fb11f42814a07825a0a645c1480f8f1e16143ba85210a4611ec0ab927887af1cc436f812d07ae3e3c397858f072e1e2477f458f9282245449f894709ee3e921ebcee905ae239c4a28cbf12290b5e36f8bcc8213281c16b878f0e66163c4078b750212258c2c28a2b0eea055c1eb920282130b5c4078b750b1e2554503891f0e6225bc3c7873309ee042495d8e3711ae15ac5ea41098e620b5c407896f09ee281c48f86f90e6624245ba83670dc604225bac2d70b1e43943c78b750e3d203e2c7878f0e3e439416b880f16eb0cac3204afb91f6240467688e0901f203c2c78901140e23ec398890505ae1e3c399916f118e38dc2b58585120613dc5ea480f86ce163c3c78a07101e0b5c399873116ea4aec71b858515f61c9c78c893f104625a278cc4f712ea208c4a04afb9dd21b8c57d4e378eea0f5c9574b758b1e439416b86408b1f1c9c3978f6b218643942ff8a07101e0b5c1b38b771e66321471b8b75121e240c911858e9c6f23c447188f311d616146ebc521088238da642cf6b21860d9c3988dd7190a14347748b771ed62de26ebc909120a23ec27b8dd697fb3ccc5bb8f6b17f9281e16b878f06ce1cbc3938b771ed6439438f8a070bfe0c647998bfd97fa163c4874c859fd623b25fecbfd227e260a5fec5c714ee3e2441188e6901f1ccc6ea872705ae1e3c3978733025a0a5448790e50e3e281c2ff83190b1f23fc6b88f7885af1e3c3978733025a0b5c36582951baa281c39388ff1e662ff216bc72f06ce1e3c4078a070e4e0b5c48590f113190b5e2c7878f101e281c1b382d70e5e3dac7998c8506c223fa642c733025a210c5fec733025a2d54487480f8b1e0d9c16b872f11f60d8449042d78e5e1e3c872871f0c620b5c4718a0711ce1ccc09688e10dc6195c3938b5511ed163e1b3880f21ca18c4470872f21ca18c447985b30e6223b415e86e30b1e23ac564c6f916f1203e15e83670f1e3c6440787a715921cbc86a858f8f1e308c38f8a2b0b0a202c95b858e95931ccc0968903145616140ab87271016243c7ac8008901f078415e880f22764c1c16f8c8b11fd203e78c83950e6604b439783670f1e2ff464290e50e3e17fc86987271ed6243c68685c5118e10941968d9f101e2b225fec7270e6604b4397836721ca17fc5fe4f198f1e1dd439390e50e3e17fc16d8f1906ce1cbc3998bfd025943c641189469fd70d844b84f199fd6243a5fecf33221a214c8fd43678f1e1cc44b6930b120e3c641b38bfd0eea15ac2c289610e3e322c97884f705b60cac46a891d11de02ec37c90f118462f544a950f1a1e225e25fecf190f1e1c7c19588ef25e2247487285ff0d062ff4397876d2626308c3538e3902d60022989c97920ff2ddc68d4bfd86ce1cbc4bd8f190e6225b498589070f1e01cc2c48dd30e66137c3528727025a14844bc92f11ed60a544b08bfd12390d9e78c83c70b161cbc1df812d2616241c3c787271ed625fc79983550e3e41fc1b34f199e321c9c4bf4f19a616250c78c878926254c5643589d4a6274c2c72e872f1e814c2e399872712fe34544a1878f0e3e0c944778a61123a367c096530991de367c4a14d0f9a1e04b2547ca8f015d4c1e86688c705d623ea145c16b081e104c1bd828aa5cb46fc490522399163c42901c78f0e3e4394320916f1bd238e419581729fd71e3c5008e5d21ca18c4470872f190a1c7c16d8733025a308c39889050b0a162c48186a709ee3d647f58dd5240623ea7f5c31b03b23fac64f4f59878e0f4c47f8f5925ca23ea861c63b21c942764888c810149316648386631ed60cf48458c59213a375491183ab0f361c7c16d879e98b33dac483866321161d6470188e10c3224348618ba318b231dc82c50c391c2186443b8ba318b22be482c509d920e198c861812c98433dac0968759213a308433190c38f86422a610c7591842430a96ac75911fe4aa408d52cf920e071479752cd888227f2963c86b13794a9e49e89bd1201145e27b856f0172145a90ec5931c0e465a6d1c5871b45483e1868d029d873b0c2904833906604b2902c31b061e) (ReplayFast.packedGroup 6 0x57e1eb899481e303c43ca871f0f2a33842af80f30b5e2f2c28140f181e2038c61580071e72057c3188e03095626544a689bf130112ae071800701e230ac0af86311c0612ac2c7916105263ce48a7911c8b1f368c0dc858315b912ae00380f11856057c3188f3909564acc4ca44ab81c6001c0788c2b02be18c470184ab24ba4582255c12d052a3ce415e8bb707ae453488e43d7929a0b5c4c0415f81e2038c32089c51ed6001c79c815f025a3e141eb80ef129a26044888cb111f103be7b580ef18b10f5e48e8915137e23ea0afc15f000e038c255894d1302208c488415f800e038c2558f390e6e3ccc1eb815f137a13a4470415f91ce464447f40f181c6001c5238b470e4222fc6dd80f102be12ae39b917e82bf001c0718a47168e1c846dd8f39117e03c40af83d709563ce44a6891106ba1cdc2fd44ab94e212ac47f88e10e6e13a6033890a8957057c79c89bd11ce1cdc0c78ae7128d0f5e4838943137a25fa0afc7371e6503c679c8f6b01ba04b47c2908b0cc62604427890701df1bcc08d40e3800e280c0718a47168e1c6c6dd8f3901de2c44601845d151e03c42cb8e230a46032c0af80c681e32d1c003872118062c4422e8dbb148e280c28280f1015202842c38ea502bf00248f4819d03aa19547ea8b5b0d06057c48088ff11c2244431287d082bf2edc0968d3312960d4447b40f18a4603c42d340ef968e291c003809921ee3c148ab87370afe0f5c57a8f65202a45ec88a40e3940621dc07187770f2a1e6c38c80ef016203340af4463848e0d220afc629000e3c148ab80190dc2057c23187370afd118e003862900323c142e1846318b6239c48a81bb05be227a231cf0522ae1b840af89df0e6e0f5e78291810afe382c7db865911e6260c8aa894682bf3c140968c470236118a077c59d0a45038e3148a030e3e307c07185230a4a15ac2c181e508c2004c077815f01e6141a0afcc290c52001c2d7855f013218a40af4099813204b20afcf390e6e1d8c2bf40ef815e12ec02b87b681c71c7c07880e30ad6057a071c71f01de30a460f86291406001c071872d1e7200640038c1f140618a461480b10e3e03bc071872d05b6080492b88f884033ce48a540e3800e04b467080999e0a3ce462391571c760066484880311f5001e3c7810921ca1c7c31a8007003228ac07883f2803304243c780071852038438f832d21ca18d431b8a010132038c3998201003224247318ac4803317fc34285b900310806399812d01321cbc084878f000e30a4070871f065a439431b85c30e62316c47f858f0dc21c9c10040e382121e3c0038c2914021cbc38f832d21ca18dc47989830e662484419894681331cbc4b281090f1e001c614891921ca18dc4758a01220a258a003c78f0212439431b86351402001c978872f01c60fcc1b3873102121e3c500871f21ca17fc31a8637000e0f8c68a872725e21cbc39980e307e602642b58ef51baa4a7c1eb895511ae2f5448f40998f1e0424872863501c60fcc00392f11a2a1ccc6ea872f07c61c7c31b85ff14021cc471c922d0eea0e54255836701320f5c4c140999baa0b6c04c88f11706247a255c78f0212439431a80e307e6001c978872714022dd487443f38b0a057e29091891c71038e39980070e5e042497887271a2a0f8c87286370c6a17fc3c7871f14021cc40af83f302d6038c3ba86830956148429184df140d12ae57590311baa0b6c1eb895511ae23c448f803b0a5a2af2071c78f02121c7c003815f25e234543998dd50e5e1c9c1f182db21ca18dc31a85ff14021cc42c285991dea1414049836707ae255446b891f0a5a038a1ebc09912ae23cc97288d8813316e43428afb0dc202621b3c96512c623ac8828918831b39f40a3ca2d0a1502662dc929f13722e3462240078e5e042487286350f1e280400385850e66026471b909b256102662c2810921ca18d43c78da30a42437c2689278800f1e3c0848a01000e258c4c180990e6627ba04cc10921ca18dc3c78a0111e2251414088d70c6a2554398896f116220d443a871f05b617fc1878733121204b40a38aad031a1c9c4c386590f1245dc416920b02c61a2427440078212439431a878f14023c9408490e50c6e18d485b810921ca17fc3c78a01000e2594852828107ae3a7a003c0070212439431a85ff01320d9c78d872712b50f5e3c48f1686cf001c04c90e50bfe342210dc6591f5d026608490e50c6a17fc3c7871f0e6221e445a883912e2255c46c8447007614b48df8921061e1ccc485812d028e1c9c4c687890dc226e42db847114fe12ac04c4007800e086c2dc87271319086e003878f0212280456240078f1e042438f90e50c6e17fc5008731000e1ccc09640078da61b1c16d8367061e3e6c1eb85b90b7616f443c88b5107225c44798965128e23644858297028e1e8c00387d90b6e1fa43328667184e086a2dbc6910d1d0f5e7cd86c712c621d441a88b112de260c48488d7128a23c414b85bf0b8219643c481470fd21e8c905868913690d9e19e86d30da21b34363882b13de2df2084c78f0e620d9c08486830e2e0f5c2db8d1514c2439438f85ff064a1fd439787330d4e1a94096858b0e4e3ccc63d88090b6623cc3f48946901337a465f8057159202bc4044c7b8f1e16dc8c58d150e4e1ccc0968a610e2e3dba564cac918f532fe02c8e230b4a))) (q (ReplayFast.packedGroup 6 0x10d406980310b7e16ec4a345bf8c6e2c8404040318e7a00c22ddc5c318b618dc88a4031886a10ec2a380071c4615848d280310a4116de15b81a714be0ad22d1c6d90db61b744a58943095623fa2cec73d0b33001c79c4543861e07147a98640895712ac173cb9b070a0b9a255c4ab09d3293c05683871b0112ae281850501562334056843d087633c402c893d0eae069c93d82b30eee17fc16d871916ae2522173cb9b034e0b9c15c4393886a1772173cb9b034e15a452785010bb9042602b867516310206173808112221c9c4874081821202044868c8307250b9e4708081121a0424484861111fe3aec3c38f308213020448688ff11c204244878a110f0e0b9a084c7270102243448883930e523202040c331010223840848903108e32ac0114109800e23fc48892f50f0629ac4828cab0e6a13a4483408191c223ec484833111fe44ec25589070102042448844ab921206ec46388371202184c44d443f99561c7c3ca8f6a87271d6497a88ff0f022792173c8ff0106241c47d89db0c4e03be07a8900803323fc3ac87830031025e0ce838b0e76341c13340218082035c03881e50c5232ac19881cb004100c60208df101a6117c0d68031132a25345908910806305440588031012e243a018c0310e6e03bc0968bb711fe242471e8a56835b18a46558ead23520cc40e7812583460822018cf0503ca01cc01881df1f822edc2558637024a068c6cb8348824b0e4c94040ef8e6e29fc0964097a35e249414986f3058501d611086528047163c16380970046165c2ae85610a4614841f38cfb0a0d008e16380970f2a1e6c3bb858f0082001c28185051872049420e802700aa015c0118bff145a3fcc291881924ca15ac75680ef0c624b0490381cf1e6608246a38075069204b492c8fc481df140c092841d0a0a163c163802700aa28b47f9881924ca3ab404b8795000e35bc65d879b14e203bc8c3891081df140c21287951ed61ddc077890711c2243c62c8b67025a1cdc48540ef8f36472c291856b24ca1e547b58777000e06b417380ef1f090b9e28184250e6e150a077c12d01de27520d6c79b0f2a1ddc63982d9072a0f2c21f826f19aa04b43299314824b163c16385050126140c65d8425012e1e547b5879b0eee001c290852508f2160c2c3805500a604cc0048e270d02009c00981ad024a1c8440883191c0646148c382e712fe23dc87d8b670e6e2632173d11d1ed6208c868873705ce04b2092c0931ed61ddc0208719024a18c46e281cd040a380c8c2812d24fa09ac3298f33212e0b9e14a90dd2239049661c8641193e0494350919906923d3479985990259025e2c780970a4214942c3859d05ce389c80f459d812e14842c385830012149438d85ff0e3e0b1c2c780070f860c64166864107f215842af8f6b1e7211e42838425193e1a0c3508f4d1e6628dc9538e251bbe301435d4479900e28b47f043f98b1e140c2828e0d0b5e2f645e240978e3e0b6c38d82c70b1e001c68080970f860c646d186411c1a11742f88e390012147c16c8395079604b41fc92990a050fe62af8f3919aa16743318598812f1c7c16d871b0bfe0b1c2c780070126025c212841d0a0233fc92f8d6f00aa015c5ec84b70c6232fc0a7856b07f21d5c7b584790e6e3ccc7838ef70a873ccc7b580071be624748cf8de688f33dac09684791f0a168c2a180ef81de451a23ccdd51ed64a542db899508f2260204bc0930e3e0b6c38d82c70b1e001c19b90370a06218c318845d0bda116c2ae8e230abe28b4198849d1fe64ad4291800920f204b439d82210ca619542d185bb1302249c04b89108b7737547b585b78ef625fc4878f89054d168e7b58f850b33275462c8910858f163c00382c70e361c7c6208a61064a1574711855f0c820b9c67f845b0be2141c03482af1f963a12173c5210a4a161c7138ffb004e141a163d22b0b1e010416385210a4a160c2c3859715b200242828e27061e0714173864103b239dc40785fc85cf07347488269040a06840cb80590862034a163c7950eee345400382e7038a1c8450d82db058e166439b8007038a1e548b08f0514361ddc68a829b259e45fc8b1857e8b3345840968bb72586311a163c2e70e42300c22e82c70a06141401382af00d212dc1eccc611fb90b1e6018a1b0e420b6c0e287950eee48ac68a858f000e151c2a785970aba388c29180270162054428382ad055e01a471483db14d204b45db8e850e7606c4133865502be0b1c4a18b2d12950b1e163891d1ff22492163c6f3058d0b9e3ca922b0b1e0104003871907b22b6428390370a06148c711815105ce368c2d186411016116c2f880090b3201a41e58e848b473f6c6a181cd03923d9a173d0372456148c0a880b11c461e5400387190eee34540208e2900e201bc1ed85990c82461423091c10342004c09681df040a09ec8b085a3132a25341738c108b474474173813e8b33388c3ca800708b617c40348a691d090f662ff87950eee34542c78007084a33fc20e80570aba12dc25f8505207201a42cc85830b0e147c23091490c6217c414883d90e6e3be479981870b92167660788ee87b30f6413c873a8b3348ac68a852321c2169a2c7c0f101c20c9c3d48da9135602ac2d185970aba3b3c67f8520895712ac48a88e3123e24847db91c889573f047b283a1222a40521ebd1352189) (q (ReplayFast.packedGroup 6 0x244428e8a6105561cdc68a8c4690730aac4c480a310721ca428e483991f2260464e89948557028c3178b471072210c1559186908723e44c08839031e18bc5a38995124e1f9416f86d0907318bc5a3851d122243d40af87370259028e05183df1221028e051851c9023304409647e58e6e1472358cc070d611b56039806f0b2917ee48d9269194115fe93492f88a3b17ec28e898f130216cc0188d150afe2a046c7895d058e46ac4c489b912d515fe2bf8995129a14744c781ad1302195c01891a28bf714742bf8995131e26042d986571222398c4a6879b0e3617fc38f832b102223e22bfc98f0a3a260432b857f12221e5438d85ff0dc609762af825c8aff1e54070879514c2147468a855f168e1c7c192857f2456140c6e8814f096e02bc67f802700e613540098d308a3b14743ca8c3f0abe1c6c2fd90131412338428185cf087a1d5c0998235029d17ee28e87950e3618dc500857e8a3b263c4ca851d1222398c4a687c30f36249c38d8a010c6e449c4c4451d931e265432c803107be257468a894d035a449447c835f8c4a2ba212ec503017310944f040b5817202d44db41eda2862602018c1610bf61a0c0f68031000e263c34586890fca20e4421894d0e7a06b4731891104ba0a645c786d50d9625ac390832711be230442288850bea110405d86f90cb21d843a2854b0a920d7c3d289b50ade147212ec161000e1a0c0f685fb0062263c3f28839108625347318911057a001c390832711be286c47c825d036217da421c1ed148d20e6003816103da249c155800702c2249c3f2898f03da20e40e289109073001c731894c8fcb058400381ed168e26523f0c9610dc6240a1ecc5db02fe314a12ec96b124e2ed482d403183da291c0f68721000e09741ec85fb03da1a0c95e8161132a3ce438d8aa9004630d42fb8fe3151e1f8429182cd0fca2d2c2828e23107200c46fb8eda9073141c8f48df700411f961668ff31c4e05fc0a58dc10bb51f862cb85871ad2141463981cf03aa01a419847a78b2e14121ecc1ed168e0c9c2fd92c902c2001c48880e3230d07ce28083d900d1058e630800882c307b4343825d131a0584390832d063607cc634892110461bcc0b18c6a83e71d640f687a91901058e0b081ed187631a43438fbf0eb21a0c93b8b5b1b7632040d8919512410586343875904ba26340f68a4702c60584581868702c6058412e898d0fca3d8434381ed1f7e1c8418789210de60c944798a47202a0b6c63487591af609744c683df23421894721416383da3efc343872105b6291c634875904ba263434186cb0dbe1b846358c81061e2d6c3f0892082c307b4343872105b6291c63487591af609744c686930d2a07cc18783251242405447982810fca37fc1f4816302c21ec45c585490e7225c20f9c1ed0e42291c63487591af63204343825d131a0d743f28fbf03da1a0c4ef8f410caa32dc5ad85d9234207cc0c38daf11e509765a381ed83da1e9c3ac884318d21e5c60f8d7b0f4e3efc41c81ed108631a439587b70c5e4684343884f12ca15b429687c312ca1e5c60f825c909f1e9c7df86290c5e008a421c7a70d0e1e9c7df86290c5e213c3788842909f1e9c3c18fbf03da1cac3db86290c5e008c4b2856d0e5a1734096483983da1cac3d387b71f7e18a431784f71072210e011896490731a1c3d347b78d0e25c23d3c0070f4d002e4ab88e912a6002c3db8900905b0d8447d4809814203da3dbc5b322191e9e0f687f50c6218a447c919f0f4e1e543e1894d14c21cb442189108f4f07b43ca8927131e1fd4314919f0b66195c317895d0c6223e42ff80230abe1e9c4b5910d19024b4446f852d017638820f6c5fb0c5242e42fd86291e6618c43db85ff03da20244c688f3105a30ac46c482d8fca25ec36f89711a2a242c0c782f710a604b4399898f0d2a1a4c648836506c620b43a148338a5a348a416c7e50a921ec43e1802312422594415c3b314d51f963bd87e49013001c34385fb0c5207b431888f91012467a408c79b15464434488480986c2345464041ed8bf618a43db800710123dfc0f68c69129907b62fd8629000e467c3db863110123ce434486870d1607b447c918712ee249c1408c81169e2b0c2a4835f05ca001c4608845110a2d3c561854b06961e9468289b502c2237a404c0071e72467c799898d12e2251c4c786df0d261a543a1906d0a96152401187b112ca1bc45d3480392da0d8448247f5a17626222fdcfbf0bf6001c85d47b78c5e3efc3db87e5800e263a3dbc62f1f7e1a142fdc007131116764c38685131907b64ca81ed0f6e16720f6d0bb131218a431786310bfe1f942a3802303da30a43cd91871902483c1a585fa83db237c4ae896b0a5a23e401d90bb13121a0c3e1894d05020bf4281842503d91f964c790bb131218a48cf8b4f13291f6681c87208f6f1f0c7c3478fa182261a38bc9971e021bec6b046d38a4214942c38ffa8da3144409644958fca1252366cfab0012424c0e68d428d2318cc548468f819a368c0dc8c7d0b83160c004424b878a0c4c0b891b10496103a2dfc62706061c4a0d6c59d1f4d00c60d68031190e40020d6c5230a4a13742df843b086a10f440c80410c523fc42e085051ce6016493280091fae06b22e0c629234916fe2918503234a16ee3148635066d00c6018850710c6201c7f940318a8e) (ReplayFast.packedGroup 6 0x1e1445e4ad58bde22943c5889d06fe0acc18f8309111214c42af88a10a06115452a842d1fc1144628886c38f0a22f415c837f0f162272288c623101a0fbe45e82b906960dfc87f889c801b1ca445e81e1001a0fbc28886c315aa43d445c86d91e1622e459088a110ee14c44448b45863e2cb60b88b24964322e423f88a50bde14bc444831f20d2340a56ac6c307de003431190f511711b0e006872907de144445e889d0d8622e451dc6d905fe1fda361c00d0d86282e16d87208d870fbc44e800d0e52144445e90ff069e1cdc44c4511917a06b43bb8a3b11721de450543ef8e5222f403d805f00ba016c024804500fa011c1f788310cc61864361877b14150fbe39488bd11221b841f78b2111710fbe1f78729117a003403d807d0a221764341869d0caa2b54460451187de224439488bd001a078403d807d0bb219543978737118222643bd8e3b0de21b0c452862518ce22821f7c729117a224403d80790a2222741ae82f1035a0fba288c51111212b563bd86be8a23061c39488bd001a2cb445c851105b62b52288c7370a222262596c6e116430be458fc7850fed2c6636e8ba294af2a4445c400d8e5222f452b80470092016c02e805f008a00344188b1911720c0c17682f91112225444886df0cc61cbc46087790e8a0d2c9074b19808e012402d805d00be011400688310bfe01ec03e8007012e198c3bd86c294af011c024805b00ba017c022800d106217fc03d807d14ae22e458c8729117a198c68a80071e721b0a58cc1e1001a17fc6724b0381aa3ae252bc0470092016c02e805f008a003441885ff0db62e8c505c72f118120fe22d85fd0a42369c29245ef8a5e027e0558888801b00343158629117217fc04f889105f21b744fa88a1117214ac45285210b0a2e8c460409f801a18a445c862b1142027c2f780d10a56229439b80ab1b52338429088990b6e151c45e8585063e1b644608a571139027e31488b90606027c44445ef960622e204fc00d0c5222e416d82ff05da227444a905f161a126c2f781d703b2027c00482b7056a069c1b4823b045e1264329449b8bfa3ae416a409f8bde075c0ec809f0012126c32987371416060402b8f14801b17c431588a10c5222e439787350e5220fc46088a91f0e0b6c18182ed05f2222444a8891147a0b4400688a4960720943c28729117920fe45c872f0e52230441f88bc850736441414afb98163d8a3dfc31d0f7d2bd6144805895d701647118a868a3b1b6458f40978a3a025c7c089811d7a26543319273129a2bac79c89bc95d7025c28e8a8112212b9e2eb85d9087a06640d192e900b11476573879b129a1e544ca851d012e2bac50d89111046413c4c04aeb95ce1e6c4a68795132a025c31b89810a3a0b5c39b893a95cf2b9c4ae80970e3e1c6c31b8631004626244b5929d088e025c197831911be2e744934ae78e6a147256ec199034639f23b6c735021d16fe29885be897b1e4c353876d0d4a00240b585ab097a02ba564c13709aa16aa562cac510f926de43e883d136d2b163c38860958746b47f84abd8ef62f3a556c77b1523001c4604a7f976a046a532c09711f20be44c94a5f8a0216da52ac9bb13ee056406b4a378bae459433f4a2d85ce02ac2844a078eae360c0568a4e93df0bd47b149e99cee3b5c16949d98eb602944e0856b120606e447d404391da2414021892e937f3c743708ef4932f16344f4498f849e04cc02c4845908a1d6a44fd2370af240242b6889b88d225d2427c6ef250521163ae92e124d1057e27984390911033e6f88b5e8147036485a4099815616da04bc51d02be26043948995012e1e6c4a680a312220d7447c82f101320a043bb8845245e033c0bf8737188e29541f4871916b921164c08629209d033e28e87370132025c3cd815f1302147439480a30716033c4ca894d12220d7447c86e104ce3a94711908f0a09028e04c80970f36253428e815f1302028c4ae88f90c4a0aac0cf85d90e322d14159813301563a9446f822500760bf4971884383622bb204cc09702be260404c82ab24563b6c7528719034e16dc41cc5dd0fcb10d403442ab8a3a057c96f8980813314740af89810132341c33792e8813314740af89810e52025c04c82ab132a1e6c4a689110eee2c842a384350da3028428242ab82be260428e8729132a025c3cd894d122223e417885dd030e1cdc368409982be260404b88f90146257446f80990bba061c7ef409991be147439b80a312ba025c3cd851d02be2604394843514aa18a48258719131202648de8d3f12d62ec494e80b11741025e28e815f13021ca44ca80a312ba23e43128a01131248bc04b896b088e0aac3e18c2914c2472c46f8911007614b439b812d19662762155c0a312ba057c4c08a011312025c4b5851d0e5223e449382ab11be4b4448882df0fca249c41c895c8557249c4b59227055520e660f91bf11bd025e0af89811402262428e8729014623e42c7871f05b6025c4938f05107206ec68a8fbd1221025e38d904b0e3e280439487c3240a298439b8da3086a10f48de83f90e02025c711483991f21c7c16d851d0fcb253479c828114c91c96314841e855725ac67a892682bf14745b787e5025a1cf42e1815f0fca04b447c8d150f8630ac48890cd10a5028e051898105561e543cd89950e4a253428e87370cc62d5409642ab9072)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1140248c570faa1b0c45048b18faa2284295826d00be017402d8049008a011c45888310db61c42458c7d5114214ac136871107ae2254006888d0d921b6436e88bd11221bfc0d28889141602ec0568e53149e485c4584a0b85ce142421e8cf105711f5607487d51162112c07a88ac916b185467747d581d209b43ea89b090cf069415947d5801a223436e86db112222b431c81a50876176a3ddc03d065205c4525855902b2055c900828921191b361eb89db11291a6e03d807d0c121a6a361c26d23d917f6136906e8aa702a475242a986520aa21ebc553113a0f5c13685fd11321ccc460878111221afc39688bc8bfb154c44e83d7112209b41a6878b21fd154e2fe8552826b05c41888639149600f45f58db30192057c02c8133026a48ec00484f118260ff22fec5fd114a1b0c006888d0a5e14ac44488a125f618e46d98ea48bfb016c02e804700be011402486c3001a223418886b318ae17f41eb88910dba09b41e285ef11811b0e023804900b6017402f8045106203a422545fd801a223416982d1114e03540e68c511ecd17be3bf89b08aa70f5c448826d0d9a27d2239c4dd1f55112e13689ac87af1b0c44483d7001a2234136807700f2112c4568553214d112e44483d704da01dc03c8c9307ae0034446826d00be017402d8049008a011c55386ed18ad0fbe185911887af0034446826d07ae2224298852f114222946d18e0900123a441e983951f56230444e878120dd0f5e006888d0bde0034446830b07ad09b62258473112a0b8c17782e91122222444e800d111a48fc1f788c104da1e143dd426d91421884393826c87df0034446923f114218843bf85fd0d0e0fbc45a45fd8efe0034446923f11421884674447388960b6c2fe888905f60c04448889d08e61f523ffc67525191f56006888d00be017402d8049008a011c3ea81d1192a2c2c41888c10efe47d23eac6cd001a223402f805d00b60124022804718ae1f5446087930e5e0f143d887ff01163ec23ffc07d06fe22f43c28b948fab01ec03e877f0d8111ce006888d0d061b4c46086cd08e51b4e3c983c51e12374a2fec44b0d86224417a86dd113a03a43668f0a88e71a0c006888d00ee01f434688b103a217f428984410c6611cc45046cd801a223430a8609115a325445846c3801a1fac446444b85b60034446844b113a0c0417482f51112225444883d70bdf22942f787d488970b6c006888d0896229436188a10a622224347889505c622445908da92456157491c46c3801a2234361889505c60bbc448923f11111b0e22588a5001a22343618889007a2be2361c00d111a0bec44886bd951201b2225c2db001a2234286852f0a562224450923f007a05c4525889101fe0b8c054889501921af436186d31c461b34278844a8da70034446803d149605c407f80a90d7a140a361c6bd1fe60724361805917a613cc44184890c662efa361c2891fa11af621b842d00b23fcc14481c91fa11846834920e87df1ca4136cdbd117900361f7805b00ba011c02f80450092003462b826d117218443bf853a8d330dfc78943ef87de22f44608699113a09b445c81e10f261af41768303112a092c44446bd84da22e43c286d900b60174023805f008a012400689b118ad1a6613688b907de22f43c286d900b60174023805f008a0124006869918ad09b602d805d008e017c0228049001a315c30686bd0f86345444a826d11211af600388c1113a144402d805d008e017c0228049001a1ffc62b469b8d1a1b02136c05b00ba011c02f80450092003462b807b00ee0b7c873401595a200542548a5902fe077434d8ff304da0d2439c81270021189e2168502813f116c369400d808e017c024805d008a016c00687b1013e061c31388310b661af445c865713951af6023804900b6017402f80450c4e20c404f81870d7a186463846bd808e017c024805d008a016c00687b10c4e20c403d807d141617fc01886570d79189e04f8187001a03d44508627117200c43128c7105b6224c3bb8ce88d7f0d7487f462781d203d445086270d7e23043618f630db21eee39388bc8d871afc460809f05b60be417682ff0606224444a889d1112069c0cf8ab51cf22c3474590610012125c219919c8d7f03d44508627008e017c024805d008a016c00687b10d0e33a232ec0390eb503a63c2877f07de22f204fc0e91172027c44882f90dba197458f88bc8cbb027c44880e911721b7417c87f70efe0fbe39388c081d3011c02f804900ba011402d800d0f6203a432a8657198222b2074c00d01d222f4018807b00fa1e5461188a10c4a1af2074c04700be012402e804500b600343d880e9155a01ec03e80310d7d03a602f805d00b6012402286551982197204fc09f117203a455688bd07de2274288c78315210fbe1bf886681d3027c45c800d008e017c024805d008a016c3d8803100f601f435f8ce90caa195c2ff85d91159027e28883ef0126027c03b8079060603a21f7c7bb11120c0c36183ef0d861eec44483030a2229e23ddc7bb113a0bfc3c582b9069643fa3ddc31f056d144628882db05da0bfc1818895113a222415b85ef164222943dd88a08a23144456a8b5f113a02ac37d805f00ba016c0248045008e0344041883096bf14442f788a51642228422a81e1015600fc4dd89f71106161c78a8e26964314c404f4ad595aa) (q (ReplayFast.packedGroup 6 0x21a40b3888507c601e443a807d10fa1c9c4408ac51b4a14ac43280f500fe21440e883170c660f54168439f82ce2214398886d05be21a427b807d10fa00e42978cde85bf059c442807910ea0f8c03e887d0b0a0a3c0dc8865109a1c9c2988301110206b453c416780fa21f43c0816710a20bfc16f8869073e21342258ea110c9112e03c844b10e90e7e6d1807910ea01f443e803913660b740668c73001228f416c885507961b7408d885c85bf01f443e816710a20bfc23782df00fa21f43c0802b09c62194668839e89c701f4529887c88df01f443e816710a20bfc3c0807910ea14ac432844b81ea01fe03e887d00fe21c20b3c07910ea01f443e844b02ce21348c7886908de14ac07a886488df01e443a844b0c5a059c42683171c7e215403e8d2110f9059e225807d10fa1e04180846f0a5e01f443e87c702ce2152237c07910ea0744316918d10d21acc70982cb1fe2148a225c07d10fa21c422588650c361b6c3c0807910ea11bc55389ef10a911be03e887d0896219430d86db0f0211bc44b884c88df01f443e80cd08a72904434444b80fa21f436d807910ea074431983ff0896114c237884d062e36dc4f4446f90d201f443e878106022cc2225c07910ea18cc4d743ff80f2494443a43ed86221aca16fca1310e10a3e2c289ba849718cc22a90d683d31e4c125407d80f221d40f488650c5e01f4523886080fb0a3c42c807910ea07a4432807d005a00a4003888505be21548d98a8110e6214457683df0c3221c216fc8690df200b445b428f80f221d40f488650c5e071442a81e910ca01e443a80071ba222144408823164621c42a38c8883d301f4434807910ea00b4014828f0a5a213461582df22e22184428828115da07a417882e5030e21547cf8858873f348c436428f800e221403e8869005200bc147856d10da40dc212847105bf001c44285ff0c2e18945238b4710e22144430888115ce19541cf428f80fa21a400388850de2146a03ec3ed10c20b7c42683ff10a20bf403c8875051e308c432807d10e2187c016802915d90ffe03c8875051e18c438d43ed80f221d41478a4d10a201e443a828f1846219403e88710c3e0b7c4268aa310aa0bdc67542df80f221d41478c2310ca01f443889c501c2216442a924d10a20b7c30f8cea851f01f4438807910ea001c3ca879b110a22044308663073e214430c8823051e215431782c6873f01e443a8d8f13be2152147c07d10e200b4014882310aa1ea40e2886f15d901f603c88750c5201f41479297073e0c54432885110c20fb43ca8da3162222047498c730c4a17dc16c86831d721fa432c887887db01e45008874851f216403e82db051e215400388850de61782147c28f00fa0c8443082db005a00ac93343d79bd6216203ec079195621d203cc07910fa182403e8885007200bc58b872f10f10b762c181b882cf00a401581a507de429c4ee88650126213429880e480fb00e403e4079805a01e443880071726221203cc28f00f22144377802d005e059a147c0071109059e34690f880f301e4892885480f3059c44286ef0c6e1c8493a807882cf18dc87240e9800e025a03ec02d005e1824271407b887626aa03cc2db0bc101de0e8805f879e0c2c6db405d82ce030c5fd405b8ede25a2024c3ff041a083c0e58e4c808f164c3f14045812e380c5408ea6801b011c022804900b6017402f807918ae0fb445e83d7115249bc00688a119a20b72006c3d7115201e481b8425001a0a3c452805b00ba011c02f80450092315c03b807d088e14b4237400d911203a445c8a9101d222e4006888d065e0fb445e805b00ba011c02f8045009201e462b80e9117211a403d88ad0c1620dc45043ed87ae1cac454407b80f6016c02e804700be011402480790a76315a1ebc28f114a01ec02d805d008e017c022804900f2315c07488b9000e440c460428f81d222e4006888d051e2bf445e428f801a223407488b907ae0c9444882db051e227403d86be87af0f5c07488b900b60174023805f008a012403c8c57001a22340038795118222f45ee82dc87af03a438f88b8851f03a445c8a9101d222e402d805d008e017c022804900f2315c006888d051e22f45f782dd88d220c2147c00d111a03a414788b880f703a445c800d111a01ec45e8511113a0a3e1958a2080f703a455688b880f301e43bb83d701d222e4006888d149a1e0c44e407981d222e4006888d00f2363c4484079801a223407488b900f24b0444a4079801a223407488b90c6201e4523889c80f30f5c03d88bd00f20e8416e8abe80f703a445c807b001a2234318828e80f70f5c006888d01d222e403d807905b60cac18c889d07da22521ebc0e914ad09b63048ae081d303a4006888d00be017402d8049008a011c34d826d0c5a112c418426d8faa2284136805f00ba016c0248045008e0f5c41886db10090f5e2fe8889001a22341eb87d5114209b437d90711f9e28448c945fd8faa22841eb853104da003444687c716ae22442ff861b164e32d445643d7913a0f5c44a85fd07420e5c460873311311a6e3ea88a100be017402d8049008a011c62b860f0d8614c4444869b113a1b3436c86dd117a1bfc448469b8faa228436185311112016c02e804700be01140248c57116222940b88a890d362302544c79307e50fb61d083ec8d87016c02e804700be) (ReplayFast.packedGroup 6 0x13a2253c6fb094e13a63938fe6894f1b6c253872912f5129e3628cd28053085410b8028893f1b6c39389810e5225ec779872d0d8a4a344a18fcd0f0234da032c0650e56127c03286dd0db624144b682e7099a10f42538cf10eee1d5a266c2e70a05129e03286dd120a127c36d896d087610f44a88cf1094e01646e681a70bfe282c15980ab05b62d5c46944a78db625b403286dd120a0b9c4f9449f80ca1b7436d872b120a25b4150c2e709d108e63bf8e4e80cb1b644ba848b00ca1bec39890110db21b1439a898d1f0e3dfc3ae40658df61cc480886d90db625fc50882390e723f247e98309181a01942ab855b034e3c52032c0651b9908e611c87310db21cd44c686fb20223dfc6ce4259897e175478a42398df61cc480886d90db625fc508823900aa02b482287390baa3df47e442398ad61bec39890110db228441ca87391f923f4c5198dcf0a9e151200fc4a5003d0016304800502471a3437784cd0eb500163778ae30c1209646a2814505421fb430886d90d1a2d648c187450e86048c11c84a70a72146c002849284b31a3435d825915990aae128824704a6015c66887310e6a415c81b843505720acc0348407030a16042be857b0012071c24f82ab1f25127e6688251206e10d412982b90e6a015c82b82b3080e15ac2bd8f0e880f153c3e2849f099e01c42d285a7080e38323e2c54f1e790d1e01883468f7301cc1888fab0f890ac615885048f6b065c3df47af91ae14bc4b147ab91aa14bc4b0461d817603922a0c1230c390f6e4c5890b05c624821a3c6871315054e60c88f5215a248a085c45d08b61dc422e845b07b6054c8cd86290c5a042c06980c7025316dc2838339087a174c7be410b88b60f6c0a98091068e042c284812b0a820452085c3db08ba116c21e810b0251054e6f8815287b711741ed477180d20f6e1ed8009154a09bc971412980b2069c22d82b705723d145058f7d048a094c90b8dcd224618a42f885ed1fde386439d8ebf0ee207ac19c410b812204a408582b90ba6466a3d4c90309ee24123b7c76f12051e960f092ed012e1b341f247a391d6433c470476f920233d446346f992d236fc48146cd8ef6025a05ac8eb016a23b488188f08d87261c3c79047133902d63bd88f6801b00344db40298052003405a42bf8052003415f46bf801a00a473243b5805200341da42198052003410c4189801a00a40c4404d801a01321dbc00d00520eda1d4c00d00520ea22dac0290b691ace0148c428d3700a463f44ad80520034256461f801a00a4618461d801a326230cc0290f451846014800d136917f6014800d0f71178600680290f690a86014800d054114ee014800d0f550186014800d00c1146e00687a48a2300343d741bd801a06f2271c997025911c6478846911dd11be8e88c5511dd114e2e3898088970b5440e82d087ff388c40943d78a5a2bfa16fcb4d126d07c631981f084cb2fd460b41eb818e148a0b3c2651155046637d85330e2502265d4898080ff0cfc1a28119011101f60ad859480f31e4c2c285a88057160c86c402980fa21f403f8861005207ac16f802b10b20bb41778851247e2132015c2df02ce07ac014807d10fa00ac44086d900fe218403c887507ae21341818851192a01ac4388c1d1e9647ca1ebc2df00fe2bc443042df83d60b6c014807f10c201f443e807910ea215417c82e310a2216431981d116d5059e0f582db005201fc430807d10fa01e443a816710d214bc426817105be215417c82e310a221643198beb03a236dc42042df80fa21f40b388690a5e21340f5802900fe2184055923f10a20bb4308885882cf07ac014807f10c201f443e816710aa2bc4426830305de21441ff885883d700a403e887d00f221d40f5861501ea21c20f5c07d10fa00ac440802d8db21e147b1402990ca00a442a807d10fa00ac44086d90c421e14016816708a500b603e887d00562034440402990ca00a403f8861164e214443b802d168a2132016c07d10fa00ac44087851d4100a6432807d10fa00ac44086d90f0a18842298865005a22140f5885500522194016888505be0b6c03e887d005622040f58855245601fc430855d1c460e7c4388bf90a6221340b880ab164a48e443b439f834e297c2ee42df80fa21f40158d2f110100be3108ba2805301f443e8621005200bc2818da9084a2134298847083d700ac440807d10fa1b643108ba302cf01f443e82f902ce2142016c02d00fe218403c88750f2628ac2c292b51d2a1dd41e3800882cf01fc430807d10fa0b8c17d88590d1e2132016c079048621d2015c02b00fe218403c88750f32157c07a802d0eae19d49798a4e805b00ac03f886107020e0c752402b80fe218403e887d007201e443a872910f21cb442e816710a207ac42a82950e4e22143bf8687005621645fb8db0805701f443e8039005a00ac17182c483d7059c428855f00fe2184593928c82cf01fc430872d10ba21c403e887d005a00a4015861d05be2134181816710aa0dfc393888503d6061c78983d682cf01f443e830302cd0b7e03e887d05be215417c816685bf157c03f88610f3205c42d78729251a02ac18f8e331ab9059e438807d10fa1874675407f80fa21f403f885905d200e4016802b1b72228c1d0885d0e66221203fc07d10fa0e7c426807f05fe0bd442887eb10a901fe1cf884d05be))) (q (ReplayFast.packedGroup 6 0x1d4e0188ca0898706b42ff806509862d1c7f244c3835a01940ed84c30e4e264a261c1ad03b614cc0d681db10b2122c4188cf1070e159c37f91d9086e13cc0a78753098520c603281ad03b62164418896703b625242ff86cb133201dc491885d1676236a42ec0ab1ea921660d681db0a6621563cc885186fe2c9c3ab856700d920c603281ad03b617fc54191d9133226ec4fb815919e5076e2ff8b46835b17fc0ed81ad1ef63dac50d86df10623dec7b588ef195a0c8419388d514e218344bc8b09000e21365b986df128624743658b3b130120c67bd8f6b0bfe071240ec45b186513060558323034a0ada0d6c065098206b447a930f0c4a25620d6c1db09823aec2ff8fcf0982076c03281ad0221130626091250982280c0ed86e1118e2fbc47f85ff0d961b1400380970e4249d416d88fb25ea1f54481881d234a329240eca030bfe322456e85050082240430589091fc61fb46fa81cf257d1fb62918a9707cd1f563658b3a8e0f18944a744c18bfe387400380970bfe291c39082db0e361ddc0ed86e100ca1c1c260843d038a3b6c79d87d50c4a239c47183a10fda20469158a6c8fab23a448b893d05020e843ea8f45015a29b43f6c34719411f56408893c8e0f17fc39085ff0bb61304157850689832384312890083b713042ff89870e0e182c0ed47078c0225fa260c065132213047b58d8f13491306032899109821c1c090c48b00ca264407a895b17de252c65592c1124a28043bb8a0311ba1f544ca91af0fda25a45d58a6b018211044ba81210ad630cc5a587350e72063420347ed80ca26445f78a010eee32ac16d87d5258246bc4ca89250d961e7a092c24d02491f56032800713211f160e590c68e0f23dc31280f512b513062ff8d8f11ee18940edce1d12b5019636c806503b6256c31084c08e0b02ac18685b68be7495478a4581887a08ec8af80588983019436c81db12b61b6c4bf86fb142213043bb87050e0e160447b87c50be610f43ea87ed012602ac46e803b109a25a4418881c909b1b6403288dd0c3a2492418cbc524c1207637d8f868fdb14143eaca11087a140471181a71efa3e9a2f9c5810e0e1c143bb81db0db2019437d8a110be625a428389ab1f0e3e9c95a8e27145517ce03286d90df6284449288f703b6256c2838093015617cc46e47c589821ddc03286d90db625fc37d8a111f0e3e9c18483c50e1b022c206837b04760f4e7118e9c836b0f4c0da45818df601942c08e230db21b6c4bf86fb14223e9c74e806c8b03015c508806d1f4d130603286d903b6256c36d897f0df628442c084c1087a01b44a587eb112e2372381cffd061617460e48d4289831bec0328a110db21b6c4bf8581034a177403286d90b02076c4ad85030df6284436c86db12fe156c0d284c1009e3a0c49285d10156487c46e45d18db21b6c4bf86fb14223ad486445818db2019447b81db12b61b6c4bf86fb14221c0c386843d0b0214c446e809901563e7c18f8f45057224944a58d1f1271160637d806514221b640ed895b11ee1c0c2c086fb0ba22842386c0650db2076c4ad88f70e061bec508855b104a1c3416d80ab056d1c0e36c86db12fe1bec50881a71c4636a456545d588822dfa2e8c2b705b620922c0c0ab2609156e29889ab11b9076e36c86db00ca25fc37d8a11091610ec2ad85811c3a17fc31c89ab11ba076c36c86db12fe1bec5088e1d087618ac98091290b3a261c4b485071d4a155c123806925c606c45c445818ab61b6436d806512fe10ec37d87030a0e28447d380ad1a0e1b1c07a8e1d1912261c2ce85d10c72157478a88f71a3624922adc6d90db601944bf843b0df628442ad8caf015a42a402c455b80ae129e21d84779c46140a0edc52f0e19019623b8a1708ee129c266843d19e213a43bb8477094e0a84173928d094e11dc393855b095601944ae86ff1c5e237a032c4a708ee156c03282a10dfe12ac394872d0d8a076c2c08fbf242e4a4483188248b031b143ad856b014a12ac59f82e70e5a13344968bb9087a14145e28da31db9129e36e86c50abe129c3948727122216043ab872d0eee1e6464088c28b031b7423b855f0e4e24442c088c71202156c52786750c4217542d1879925e517563bf8e2c894f160436e855f08ee019439389110e5a17543e288ff0f02129a3e2c55f031a2892253c7271732129a2eac56b0ada240c282852302660f9a0c6c43d00ae01540c645818dba157c23b806520e2140c39385cf087a24442ea87290e5a16022eac7770f021d5c51285a28b033d7c36e87271902244436289d88ab711dc36e8203120214c4463872712221c1403286c50e521cb464089d91ebd080e37d82e71b52321c28185050f42034421e80ad00d233c452780591b9a067c32182b3178a3ff41018ee704aa38a410e85c08aaf1134619453987121772274c2e7140d129e36e86c506ee330a24fc621120111de2af849f094e13a429c856b0f32140c2d284bf178a11dc29045398db63bcc39389810efe1b142ab891d14ba02b429c45578db61c9c4c0877f0d8a1d7c36d872713020eac396893089d313a424f8ef30db6250c39389810f021b149158539938e44f2274cef3094e36a424f84e90ad614142818da30a42383420e85a708ee35ba274c56b094e3bcc6d4849f0e9a141429185a9029638a2253c0650a6a1b6c37d84a70af2) (q (ReplayFast.packedGroup 6 0x3dac31491b710d200ec3e188ff239613d2090c121052206cc0d688ab02420a440d981ad0dc207cc481412182421b8464141218eb21e3a079c0b30eb206cc0d68dbb01e60a447b592750c52048439b827319061b843c742738eb21b1445586e11eea07ce8988908824302cc6dd80f31ed618a414881b3035a00c446188aa81e7404c059c0b3016e03cc09084cc81e71fac96840b78abe1e5467085030e3e03cc5ec8ccc816706cc0d681f3123202cc3958735206e2dcc090803120aa449468a8edb11d624fc32a87d0816706cc0f9891911a2257c05981b303e624643628b73024227649158d15108a00c43468a6d0c52258a059c8290d961b14394872d0f2a2d1c4b2812d0e3e123c24883ab05b60b0416180b7016606f44b18a010c621f8468a883083e71b140f98725087e1ca43968273006204b44a883ab1bf110fe392843f03e61b2c0908d1501762cec49e883312811c960f9872b0e6a1ce409089d90d8a34540188bb8887f07cc36288cf04e6048446e8d15119a10fc39a873911b24424096443f960a234a139c6c50e521cac3968031025a0eac1398df911a509ce3ea872d025a09cc15087951a6a2202150ca2105b634b2139c72b1a2a14b43648d13128107ce0d981ad0d92232448b81f30e521cac5a38031123615b46c3891f0c5218c433591391a2a238c3e8891483e723242968931099a449468a88e30b3224540f98725123d07ce362868d1ad621140f1c735124104860f98f6b03c618a4139843f148e0484198427383e61dc47b581e30c5206cc3708903148e1f5447f41f39ed6078c314875903661b2c3628a0318761c8481e82db036207cc37092f5058107ce7b581e30c52280c0d9903d036230ec39082db0eb21b2c36291af0581078e1488f6b0eb206cc0f18a030ee207cc09683ab04e6243c3bd8f7684e71b844c38cd912d107ce39b89be83c71d640d98869115a30ac3b786e125d6261a0d9c2730b1e078c0f982a110d21dc47b59307099a277419b8819117210d405880d7010e06cc0968007027e025a0d9c4cd10d21ccc39c8737012e21bc4da848f09221b2c36280b7185a0b1430881bb036620d430c49dd9ed618a46558861948e0cc2266c9250dc223ea150c1f30b1e09cc43082a10c52008a150c1f30b1e09cc19b88191172389c67041f38b1e09cc01181f30e521cb439382e70542133428284d90c5226a20f9c1f313b31ddc551859883e703a4011848b24563a9402b81a7178a276440e86291fc63b6c536916503e637da4ecc02324563a9402b8bc504e6163c68a89d90d8a277438c8201225e148a100c759040215ac87149dda4563a9476d8a6d22ca26a46fb49d9995616dc0568ea51d2e26a6927881883c7078c892802283c72bf42c7804104e63dac31b8bef000e32a457381e313521cec8948ea503464594123824d041210d44e68819117231b476c8348939b3f8c0e581cf18a200246f88522935318dc5738d071d9219bc32792e9039639ea4cec8b7126206b436386c5158222c23b8c8dd0dc2231a148c95b0dc22402139c99d004649d424580070b1e1f0c6d180970b3226a42828503190e383421e8bc50b4e15ac2c1857b0012273439d8771052209cc137827716b63b2432942918d8a26dc0298e73052209e45724771861e01a43b88c9a939b00241e589c7061e326c03449c780120f2c61c89b71ce604cc1148348936f11e41f38e9908c126a6011899d07f21f0c2cc80070b1e06b436285471c4615842cb854f0aba148c0a889a90e7626bc1f38507086a034c0ce8fcb044606c40eb82cf06920d2c4da89b7139e261a4dbc6e11c161d224dac98d0dc2242a4d7c30f034e36624d4d2750cde26a4187839e935319bc39b83e70716141c21a80d3033a099a1fccda30f86163c0038a0114c21c6c38f83f9066e412c71184350ba620648de82cd1f960614112873a933b28242af87951b460fe24cbc52313f22964292815b1bb924c648e86df124923a668a891491871b8478e48c181a634fa45ec43b0c6a12242cf85029173273440c48b791ee1b7c477476f8d921dbc48448b192f21b7c4c348ad812e1b1400c86e122ad22ae97e898691530c9c04c4481864e1c8421b848125a5220644089428147028c4fc48a59ca20f72451d10512f21b8c48440a389523abc0ab80a29143492c070475581562e6c3aa8872913b157c54348998b22381a44bcc890c86175a44ac5dd0bb63a0c321489180ca261444688f5037606b43628507015a17746839240911b18e44d4488996c224da442cc5b11031b8c47f487d92161b8c4bd4879832e3eb243ac1a70ba648a2439c3231c5521c603485048c3b0bac30e484d800e2132060c9251296001c04b805b0181213636f884d11a921be4ba86e1120921b67ae916490d323dc37088e090cb23bc37188e090c31c6c57e87210f2e0cc242cc9050dc625b2418c961127e23ac03389648cd7247437188fa8ad325cc0898992898702ac75185611c8a3732210c0ab1c3e142421e823a83b702944b941ad898620c40d68a4f0ad201940ed866b0bfe216421d843512b2182c312898511ea1084282485d92921b144c9902f068e2cfa210ce7303961084393827116d9216626181ad1062218c527483183b6130c0d68065106217fc2eb843d0e4e0444817855f1ae520c603281db0eee04420edc1db0359) (ReplayFast.packedGroup 6 0x2ec4918aa70306474a0f9c0650006264432c8f7b142206b407a83ff08763874915898500ae069c31c86850585076e00180650216259c0f989850d0a096449b872d0e661ce47c381db13250966032800303e6261412c82910e4e157c67086ff1326140c0548fe5087a293c11b8949205e456a148c1f3000628447bd8da9015613042618acf0a0d0966032800303e62614342810b035a1e84148897304b21c9c4c88a111ef6196491583ff0876015c0d3888d0587224447a89230fd217cc4a4429180061cac6688f7a84b3000c032899302161e8446d833d03e6261434289670c8e14d42b6873b0abe338450b850305863f920f9c00300ca042c4b381f304b21cac39687270abe33844b989371326140c2b682911fca1bfc46d87a105870ffc216838500d2066c15982db1a5a248c34c838d12910a46032800304b2157c281872d126e3384393810b0c8e03d421e87a10152293c139c23710b909660f98003035a01944c88a111ef6196491580d1098202ac47a85070b0247520f9c647000601941a389930e4e1ccc4c88a111ef624dc91580d1098202ac04c88f50a0e160418681b39292367c49141218216259c39587270ad1042e0d9810b0242191c00181f3142248ac7528dcd00ae069c8b282471bee094c5e282b30a0202ac773814f04b23d0c7138a9d14561cec6bb8348829f053c0b98db50f3907ce0d9806500061b1439687270abe24dc4c985030d0e10f41488a4f04e506ce032800302421b147bd8fe50e5a1c9c49b89930d0e157c37f8503250625249468d6f097e004c20e806d1a161a6431f410b800601940858f7b0e4e264c343872d126e04843228fe50d8a157c915850303e6016425f81b283e7157c2818eab00ae06841c28cff1ffa18fa085c065000604844ac848b03e6261440e862d11ea0b0c3938a11245628ac2c28ea50162148408585ed0be21dd43c98949067e236c068803b05fa2dc40018727142218b40948fef095d0cfe0558fef018d0b0e001806509160b0c4b9873914190b0e0018065091607cc4c2881d0242191c29a82c314221cec9158ea500ae069c7a280ab00d23f2c2f88e691d861492161c00300ca264c03280030e5a24dc34386c50abe140c21e85cf04e74a2411bca25251507ce2e18065000604842ef8643046625cc0f987270abe140c21e85cf0ba60a4475282370eee35cc8174237846e000c032872713261cb449b873d0c8e09cc108885d144a3bc2148c06500061cb449b87270242191c380879910b909ce246848f04e6177c32386c50a7e333a139c065000620f43658345068612b430f83530dc907ce0328003142213040d289910cb2177c09081ad24563a9402b806d12923ea40f9892304e60a4471385871bad0a4600180651e8a2bbc4444273800601945158993204e38f20f9c057098201040d28003214e225438187e48243191c00180650916048421d855701ea32242838a17142201a40cf88910bba248c8ae8247030a38246d190168243000c0328f7b1fca04843968727130a24dc4c989bb13ee1a1c2b58159071a252457883ff0abe14149468e2704a21a62090c0031ef6157c2ef8121000601947bd872713261a1c39689371fca1b140d9d28d2511048600180651ef63f9432381ad0d8a1d446fb8503102610b4128824700d206140d8924081830dfc27440b380ca000c41e86cb06820cfc0818105042a028e10986be800702cc05192ef0e521cb43938097018203cc001855f168e11f43ca855f2456053a079c12d018200c43629283110103065048797006e308c888866b10fa228c43240a381664bbc7b58d15000e048405980c125de18bc4588f6b150206b404b911d00061024498830f01e606c405140039a0a02ac19380031d45048609080b301821664977862f1ed62a043978733113204b40d98931225a1b7c98441b394c2265c0da876717a212a2090c0b301824bbc31788b11ed606b42458097223a1024498830f132e03541ff8e090012015c07981b10952203c1e5826f141a1cec83e865281e71a3436386c50bc9030605992ef1ed62a040e287211b1a0304964899d088214848d38486818302cc9778f6b0e420c84193871b0eee0714540884d01821cc439a917e816703a405980f3061e287c09081f30c5202cc960887701e60c3c0d9848b0f861c7c8e389d7109601a475785f108461404218814d04e60b4c70789eb251d09ce05980f3061e06cc09092c110ee07cc31487c30e3e471c4eb884b029a01a42458eaf0be2108c218850103b2166445b8759035a2e5c39b803122fe3ccc36f8ae912850536706814d02960b4a0f9c0b3038a03ca090c0b301e604840e2401f8832129424a801e8243048407981b304e60a4407988a9224a07ca148c759035a1b243628b730c8222c475386c3113e1fac6c3916884e71cd479341f381e648ac05987c302420c3c3ac81b3091619042a185b71d4a015c4d781a71d2e1cec5688d93086a297c12280690ca6301c72886b109aa22944438edc824302cc53180f3816603cc09081f304e606363e187950abe338438f8503063219040c685cf203909ce5a3812083e702cc09087290e5a177c09680310d8a1f0c5a392831109048607980b303660a447b581210c5246dc81e83d91ed618a48db88690ee207cc4b4852d0f86107c4a541f3884a1b8448187710a5a)))) (q (q (ReplayFast.packedGroup 6 0x1c04b80f70f2a1e6c4ba89410cc611a44b78d8f028d03de00380970146444438f832b06320c944a0891b120a008c1498b3b12bd03a61d88cc8814703dc051879b1281028e074812911da028c083896f0c1a0482051c3e301461a0c346896f0c5249dc2fb8dbb120a06c448d926903071bcc6ba412187c603dc0518777020e25bc09086ef16260c6c4a8858f12be111c2f481b116ba03dc083896f0eee366a083c0a307c603dc3bb86291b7617ea051c8d3025223b407b83e3007e028c45e8951007625bc34681070dde1ddc3ae839505fa048430689751b5e2bb40c381b105a21c6450e87e8824325bc377857e814718a409483e30146176465b8120814732ac314812901ee0f8c3bb86550306246c93483310de6204405141839956041c4ba830f028f277c4824129a4ea04a45018041020e25d407b8777028e24146c79116828f456448d4129820e25d490489050252246c6df8093195d04a618c8836820f1e5407bc0f71282001c04b81070de60e84500902312dd041e48d8007020e25d404b80f712821ca40188129061e1cb4449812d109e25ba094c90512364514003809701ee25043c188ed025230f40964129820e1cb44ba4107923645144768007012e03dc4a0873d0efa2804530896f10de1bbc10d8107008504860c392da820f1cdc4b840f7800e345461f8c1f120a2f9447688d305ee395c4b787c3123606ec04b80f712a246fc7de895e81ef1bbc379896f19b6246a051cd3712e101962fe87d30381007e0b480c301ed006e03986a71cd50036346860b2261000e3628065035a000c006898b0e521cbc39b899114223dec4c989370dbe006c46d80a3129235e408380d10b9a262c39a89730e5e264c2b584c90ada007c4b38a35137612d44ac85210baa23d2083c065000600344c58737126e1cbc4c980a312921ca46bc86c518ea2612051c0650006006c46d800d13161cdc49b872f13261ca47bd8a110d9602cc47a8107130a048449183ab014504860838065000600344c5872914223dec0598309181a341c2f9843d0aba225a083c065000600344c5872914223dec0838309181a042e2f980571d49041e0328003001a262c39787291ef603d47c38a11003602cc39a873715a648ac7528a6d1a0e015c0d391ef06f604a45e290070a0234ec081c5c11c5102ce3f7843d00d9028e1758b8080370194001800d13161ca45088f7b0036252404ace1f0842157411d401b80ca000c006898b0e5e1ca47c38a111ef6130447a828100ca000c006898b0e6e24dc3948991069e1cbc4c9839d14223dec8898098801b000c032800d00361bfc6d480ab0fd626447bd84c30aba21d447a8f450fce3df40d9893680370034323800300ca28447f2872d0e4e157c83889370a06173c21e8272801b076c00180650216259c32386c911b60034395872d0e4e25cc49b8993003623d404a8959154226140518fe5121a18b4876892323b62cac5a184df2201028e03280030d92042c4b3800d0e5625cc393899303b602544ac8aa1130a006c47a872d01461ddc428902e8147264c4b9896715a6348c0588aa6812b0194001801b11ea00342af87270e5a1cac0858a170a0614147f2842d086e01a41ff8cf100da066c7fe902f15a5006e0018065001a1c9c4c986870216259c39589730ada1cb449b855f11b6076c36489d11246006c4ac8a170a0614147f2842d086e01a41c68f291291006e0018065001a1c9c4c9810b12ce1cac4b981db1a460194001801b1fca00342af8727012a40bc0f080a3046e195446d89930d0e042c4b3872b12e61244247872d126e20f436380290c95028e02a843d028e042204ac06500060484006401b80ca000c00687271326236c0ed810b12ce1b2439589730ada274449181e10226019400186c90216259c39589730e4e264c0ed8aa1130a119c2af8777205e4a3406086990c8a094492981aa801b019400188db132228447bd86e103e625640c1893704b2028c7d3873f0f12006c47a83410019006e00180650216259c0d692d7130a1a14898400d80ca000c3988973091e076c08589670d92078401d80b3001a248c1618ab5130a02c46a6400d8166123c0ed800300ca042c4b386cb01760bac1d483a70f7a00341a181070206006c072400d8922123c0ed800300ca042c4b3883d0426085c35f800d012a1872051c06500061cc44b9883d035a1b2c14889850146252496b88f504fa0cfc2a587410a7a0d0435f821306850d0603280030e6225cc0ed810b12ce1b1428b433f80ca000c398897303b6042c4b386c50a2e06b4032800311ea09f43988973091a123c41e833f0c220d641ab851a84fb1a2c13e8f16867f19643a442c3872a25243c9875912460edc1848b0b04ae0a2c58a40a38cb22d841a7854b0a7a0194001883d0d9602cc1a1839b0732028a148c0650006042c78f425980ca000c0f989590216259c8f0864700ca000c46d81830e76153c29a8f8703e625640ed810b12ce1b244c98a6f126e3dec50881ad0d8a09644a492d711ea339c0318923052208ec2518d510c221f043ef849308362dfa148c0031ef628442458f13061236840cf806918661164833900f1c1d09660328003030624dc4c886c52211060e032800303e625644c886591422076c08589670c8e06b436487330e72264c7c389730d0e2a8469189850162) (q (ReplayFast.packedGroup 6 0x18d431d80370e5244140bfc979237223c202dc0071ba22d1c31d80970e5a1ca40968031238a3c14941402180b62374010897f000e26540bf87771e721f0c68a8a470e3e24944878f6b0bfe0b6c195829311ee3e241488969017606fc611895b0a5a0822148c00702fe3ce43bb871f065623dc52385ff0f862494010897f004605ec0dfc9870f1e0a420bfc05b004205fc0df82a70c624b0438d8c03004629544dd89f71fe61e9a153c1bf02fe016c010803f0b36008a0dfc17f00b62374010897f000e26544b481bf11ee0b340bd87c31a2a256c492890f1ed63e24983852d01760a4c104c2a701262d2c10442cd804206fc4d288f702fe016c46e894b05fa0c6416689d7061e212c423806912b63abc01d8842863306fc003802122fe25a439b89251296016c68788dc837f25a40bf805b11ba001c3188d8f2582291c4878925235e2b5a0bfc0071b1600844bf8995130e05fc07b878f1b92414c00389950f1e362c2208a9f0a4105fe0038995004205fc75383190e6a19e43ec81bf061e3d3218cc05b000e2a049398e870c7646bc6548f7282ff00844bf89870c02001c3c78d8b08ce008c82389fc80b7001c02d91711b1622fc2ff91210042163c361405b8042016c18d831902fe0cfc6e186550fb10cfe18c805b18520c6c899833e8683056c552433f800e03dc4c3877712d2001c881899482ff001c02d8c290eee0c6c010870f01563e7c425817f147a12a44b483951cb10c6602d8c290eee36ec31789c525a20b360108007132a308439b8f4c8413348c07b405b80b6008400381bf1329016e615892513da00847b58007132a1bcc2cc917f0e6e3e0a010c007132a4bbc01089690de2016c4a582cd0c52082493b8dbb1406243c81e8925235e0d6a104c2cd00b618a44a5802112d24bbc4ad88dd0a5a082401082cd1956016c00383191b1e45ca166c02100b6001c16685990e6a4b72166c987131a4bbc010904712b6001c8b3899480b7395c4c38007132a0084161805b12d21bc49778bef11ee1f0c61587a512490b0e8258a468413107c47b4021a5de001c0108bef11ee345452387c30b1e243c2dd8629124a4c1c40c8d8b130e06ec95c4021800e008431486371b1608247ca87372301082601086370c524bbc2c7820904ce470c2dd4267a4560c3c75288c1086a3a5a104c0210c52261c2cc8007132a08249158ea500ae26bc84242098412368c010863711ee001c977858f0b32252c4ca890f0b7610f42e98bc504ce14140a685a70b0630f479a893884cf0084977858f0b76174c2e782090e3e18dc82586290bfe001c2cb8e230a421104161838b04ce1cea161c987000e362c39b904084130084977871907f10086977858f0b32252c00389950e421c6c10480130042368c18c830f11ee243c16185970b0614144e3812d1f920d42161c721061e368c2c785230a420b341619205100210f426883251c4601646b68ea2864b06748f4824703090b0e40585f70fda3ae46be819d1d45008610492ef0b1e0b0c291852101ae01c40a58a8f0b4e388c8b291e90042140472242c38e361c842cb85830b0e041c004827103aa4b8c747833084134bbc2c7871b0e42010416185970b06161c2828c871cfa00240348fe11ce611848d48ac3136e0cc40d189cd04110b0e390852305860c6418791bb01a50b0e29085230b32001c4ca8925235e1bcc1618c031be23fcc756850504e215742b08d370eba26343418d071c310b0e00389950de61e3c3ae42bb8c6a20dc74488bd0e350a462d88d1a84fb153420742738d8e000c3244259863e0aea124c43d07a107de22b8bc083673bcc7f2416d815205b203ec1b300fa1c9c395872903e626b44b0897b022625b20f9c9ad130107064d687aa80fb157c3bb87290eae2eb437d87270abe1ddc3ab8503097e1cac02c902f049a01f43bf896b0a5e237a03ecbf310363fb4269807c8367157c0d9877703821d5c52780a9142e07da0e0c7270abe140c21d843d144a0704295896b0f0224fa0e0c93d0f0225720d9c6fb142e1e84850907082db0ca40b641ad8a92152c28d41298c2a3d8a07dc03d062e04a402c8c63085a051c0e4906101f5051e1058249041904a621b84ed0911048600380f7812e03dc0d68783200a250468a8729024225c207bc147025a025c379891b01ee24140e08975141206cc1a6894081ef025c378895f0dde25bc379891b138a234c09480f711da34545688b091282061c96c41ad83e634540d641f3828e025c07b80a310b2010a0d6c1f311a6051c096809701ee23b4051896d12824a6c17e806712e21ca40d641f3828e025c07b88ed014625b4615894100ce25c439489750dbe11a402189ed12dd06b67598974825306b468a81291209076e1d58b80825304a44ba81c1828e04b404b80a3157a25b2094c1ad01ee23b4051896d06fe04a20d6c34b028e04b404b80f711da25040d6891b0f0620ea0d6c34b035a06ce0a380972536250407b88ed20260a043c1928511a506b64a0809712ea1df40d641478e6e051a0d6c0a312da25d436f8bc8828f051c48281ad1a2a25020d6c0a312da1cb49358975012e03dc476877d00622eea0a3c971014625b407b836111d904a63948feb1209048607b88ed0146200a07bc0a312da03dc4698d1922e225bc00387951136025a083c5031352141207bc0a312da) (ReplayFast.packedGroup 6 0x48ac76d82ab1d49097607080071e0a249c0b38925123e0d1434682af0e6e2ee468a825c855f0974003892701c2247c3468167124a0d1419688e31f6e34f4474425d82ce24941a280e1065a001c97788e3123e245c309892709c61cdc355892083c71c8419b8507055e176a0b3c73d006d0386070862903c6008c0b340e183c6059c19f807101c2161c163926524563b6c547814b14da3a946fb85a70a024592070c32d01c20cbc12e41e3865e0c6c0f1432f867e059c3cd817b2569059e19f8071065a238c0708037000e1cf41a2832f02d634543cd817b148e38e447d9307099a395c2ff815502b608d448e8663031e32441a58c6502ce0d2219fc33f06a300dc1a2c77b0687001c493433f867e05ec48b834311f600dc3708345123a198c1a8842524d90d4619688e30c4a40621a2ce57067d0d0e68a833f865a03840f1832f013e008c121862919560024198922b1db629b479d8df718c201a2197c1e3122e00dc00389270e7a0cbc31490cb067e2462197c0e1119224642968007124e0cbc19fd16d12350cbe070832d11c6232401d891525ce40dc21284f483c700dc00389270e7a0384196803f11c6166c423891906620f7c48e893122da048481b842516ce078a196c32f0c6200dc5238d8f122a23ec196832f0c6200dc523831b1b1e23ec48a86eb15cd0cbe01b80070e7a45845f79125014623ea078d1031235038607088fb065e30ac48a40e1915203844f692d11142001c8b040e19152247405580e101e21c642ff8a7b123e16c46d485070eaa10945498924865f0f8c07080f10e320cbc6558116865f24741978823124903c60788720865f1e54070c0e111f6307c48a871b006e045c314832d9046247218dc915006e001c3be892681e30cbc471832d122a0c9c47d80f10e62249c8838739025903c65a38925065a245419388fb104624749778327065a246c87289270e361ddc0788919176a139a166d02d0a090a9e21e8a2c84ff3aec59a421ba0c648520decb53069101e60b88078822f045c01b4161948a293a051c73d000e025c08b80a3223a0aec49e8117000e025c4a286ef0ef61b84051873d223a49d408d812d0e6e251c473860d08ce3c9435580968147045c48a81bd128a0a4c00380970dde1b8439e877b223a046c096873901461cdc0b041bd822e24541498007012e1b8439e877b223a086c4a3865902c22d8c0514161928e31bc3bd8945104206f42b68161127d06f63778cce82c316e4377856b0ae615c429086d7088217ac27e84ff0379045e08b8161104625e20b0c007012e1bbc13f877d0dc2046c096873702c109fe0038097022e1df439e827f1d0e45648b0427f800e025c0b081170efa1cf401190810e6a440c0904161822e001c04b886b13bd043e0878007012e3f0466783a1113e45847438022822f045c0b0821b8c6e3b245734161800e025c3be811724ea3c1473190151f81045e00380970efa1b8414d821b054e1bbc08d812d0e72028c39b8161059a398c47982810c1a09fc68b86650dde1c740a080a507461d6c3d889650ad6045c28281b907ce148a18cc3a51a890b3600391e5012d0a9e003809711e2441c09687371cc6260a10dc007012e086c4788f651c2d086e00380971e0a479404b877d0dc2046c0968c8d11c6086c39b892084ff09fc95542a1927e2464475834f1a390a466368df11d5a466c138834881fb05a406480fc84bb0cc43904235825a025c6108a7e8413001c6118e02837f11748ef8528816f219c5a084390475016e1ac861e806f00843ca8037016e016c1f1855f0a06141407bc7fd096e08d202dc0210e5a008401b805b01ee008c3e18b470c5206fa0f3c007012e289c29041bf816e157c08340f7804200dc02d818d000e1cac07b8729037e13dc4b08b470f862fbc87741bf804200dc096805b031a345400380b7012e06fc0f3890711aa2584876891c83cf001c5da872b01ee1ca40188097016e2fbc72b83670ada378446489171b0e247a0dfc021006e1f0c02d418d9a2a170c003872b01ee1ca404b812d016e1e545a380230abe1f0c2ff85030e3e2ed4212832b031a231c48182a111f5063601886e3179a15b40c685b312420a8446c418d8b8617143b283ab2271016e395805b031a12ac4a1418d800e03dc3ca85c3016e233449e8007012e008c49f8a6109ee15b42968c7880b724f447f8729128e016c0c686170dc6195c12e418d92861e545a3855f0eae173c281405b816e1e545cc805b12862d1c314818d1a69016e2e180b70abe14140998807109100de0108b470c7618d40038dd1012e00dc5318a0900b6239c47088f110ca1e0c377811b0e5a04b202dc0210e5200dc5048a63168e18ec31a8dd1000e025c02d8983128e21f437787830e5a406a02dca0914c62d1c31a8007012e016c3438eb080b72d1c31a8dd100b603ce1b0897880b7001c04b86471412298c5a3863b0c6a1bbc1b089430f061cb409680f3023500de5a3863b0c6a001c6e8809700b600dc394817f037e1cb409683ab227223ec48e8a7711c506fe6e88007168e18d431d87950e3e0b6c02d80370e5205fc01885ff012e06fc479892112f6242c0dd818f14ee328435a81e6837f016c01b8729037e2d1c31a863b11de195c43285ff252506fe6e88b470c6a18ec01b872902fe06fc882891c837f00dc4168dd1168e))) (q (ReplayFast.packedGroup 6 0x25bc09089730c1200bc4a0878b0132195425386770cde25d44b88005030625da04cc4a7087625bc2ee802f128204844b981a7158e2412041c25912e9017e04c80f512da00bc4a0812112e61e2c041812112e600bc4a0878b0c6607441a9805f120902660908973005e250448d82e901ea0262124c0a100d20cea11cc62710e107e60908973005e25043c58352830700bc4a0833f065a23b20bbc52b0e2902de19789048133047c4b64083810623b2021c35d03060a4c0bb402f824225cc02189770efe00bc04c856b0d061972021c099005e04844b980b7120a1b742c2858b12be1a9c4b7860900860f6401780990b161a9c4b786a312e216e409089730c1209ac3b987930d0605c48d8841312360ca468d88ec808700bc04c858b04d61dcc3c980b7120a04844b982db05f6010c2094099816e02644bb81f9074e08e20fcc09912ee04844b981f90f0a08e6393897483f304844b981f912de02dc5f8890483f302644bb802f024225cc05b89050d3a393c5c789710dd225d20b7c31313d102660b7809912e905be0b7812112e61dfc05b89050f3207e40b888d305f6157c3ab823706960dbc497829504920b020fcc55f0f3216a20b7c12112e602dc482809912ea1e640b782f905f623b44698381103505be04c8975024225cc05b89050dba2e8c64b842b149d02660908973016e241404c86210c120d1464b40998132048458c8972808705c4469402f808625d4396804312ea04844b9802f047205ba017c04312ea1e6401780b7120a04844b982e305f20bec48d88ed11a61c9c0b8838112ee2adc1a8416f824225cc05b89050dba0fc40b7826d03f2246c160812112e602dc48286dd23b626c44b742c18242106c4b9426d80860f444ba41f9925e317c4b8416f80861ca44ba4043824225cc05b89050dba07e40908973058202dc48286dd008625da017c12112e602dc48286dd005e25d40b7897703f304844b98785013226c41a1416f824225cc0178975058202dc48286dd00871e4c6e9812112e61e1404c89b108321fdc4b781cf11d900be39382c112ee00bc0218a250ac63212025c62113e9010e09089730efe1e6427283bd082205bc2d080590eae19cc33b89710f6e22d44b6402f89ca012c09089730efe010c05b890512360b8c3cc82c10dba0a245cd802f077a0fe43ab83c119c619540fc8e7b04da25ba017c02f11a60e64512402f809604844b9877f008602dc482891b05c60b0436e8329078213cc0174043816e241409089730dba00e43968042809704844b980b7120a1b7402588d305f6108447686230e4e2e8c4bb44218096234c3cc82c106220f046f28dd3073225da1e0c799144a288c206816f15e90e6609089730efe02dc48282fb09e62ca44a8404b8f320b040908973016e241436e8039062605c48d8840f14461c9c1b784ef09e625dc49789510efe046c14380090e5234944b881d112de368c025895e858304844b980b7120a0b041d382e305f20bec4ba891b11da234c3cc83c507823eac0b8897707020d4426985a887031e642b28b9b0ac60e045f44351824225cc3bf8171073216aa1a1c96f024225cc1a1881e85830b044bb812106a225ca1a1c6210686325a20fc62114510ef62b184bb0ead0eee1dd83bc883726b44b6402f805e2542160c395016e24141e283bf16f61c9c48d812112e602dc48286dd007225d416081b1083304844b987850fee26c47b188ed12de39ec64b4351883202dc48286dd0bde25bc1a88b18883304844b980b7120a1b741fcc12112e6325c5d143f18fee23b21ecc7f111a5096609089730db202647b1409b8276026a05bc25907b225b409089730f0a026436c83f112de3d8c09089730c4618844768951063a02da1f8c78515290f66090897304b21e1404c89ac84b325d412c83d18e4e25da12cc12112e61dfc4ba83d90d32246c1e8896d06fe04844b982592442234a1ecc97507a2061c4b6872912e20484445897287a31e6406042ed80b22e6c3ff40b3937627dc28285871c4d0266090897305b60e9c1978941016623b418182ed11a6246c0b880ab01323e7c5928da1049e021443b823b1c460fc42798bf2871b02ac751837b10e502ce1d380b3024225cc36c838d065e2504036855d076e0b6c0cb917d056502ce1d3832f1282198c32c896d016625c21dbca5110e10cbe090897305fe0c0419788ec875321dc57c43a7920a04844b982fb11a60b8c48d82f911da0bd44a082db0d1e0e340b883a707321b543c98ab6874f1a3c4af838d02e204844b986d9074e25bc4138951026a05b45e9896d00b211a41448a9912ed0e9e347895f024225cc0e883a5074625421d2c171007a18cc0b68bd3028e01621d1c62114810e660908973007215ac2c589770eb61d7c1ca868d1b6225ba1c6c1210f0a25ca1c5c7771ba50d9e31c8e1c86a704844b982f50dba26b45638f6312da25bc1a8c62106850d164b7834381ea254219fc731024225cc36c878b1ec60bd41808905065f1fac469432d824225cc3c28a3a863725b43988980858f0b3c6db42af833218b46f142ab80aa1c0212ec1591dbd007e050801e81e33f3c2608e8081c30d0c01b80f101c22a3448f40f186a20aac47d80e102ce001c12e8919124e249448f80a3058603c2155c2ab1a2a0c6a155c0e1000e097448c8927123e440c090904b0e72) (q (ReplayFast.packedGroup 6 0x38c08382db108e447423882e505fa03848c28f9f241e02ac71a824f0902142a083c019001604b401b873d000e025c0838847223a0d3c1ce8b0108e1041e003800b01c60c3c5db80e1064e04b401b8097020e03ce07982a0820f002c09680e3061e03846c68019006e1cf400380970b3644746cf847081e703cc6cf8d2d118903ce69688cc81c7006401b873d000e025c005812d1ed63bf404f884705b6005c0fc8234813f00dc39e8007021d006601b8007012e0f7c07a80a305760062022c0370e7a001c04b80230b1e01149158ea500ae2f140468a6d23de18a440c810704021c6452f408da4563a940d38da3061e0714655905f0ff2099c1cf8225030a169c0e9802a808b002c0968007012e00dc71d8efd002f23845cf88fe802b0eac3cf400b808a002c01b80a30f363b8439c8007012e002c00b809f201200dc39e8737002a00c47e1808c813f00bc0058037008a028c52385ff000e025c00b8737002a038404f84f712ca3124475409f801600dc02286e1002a038414980171dd21cdc951802f001600dc02280a3013e1e6c370873d000e025c00a80e10526005c7748737187e02d43d286d70ada16e44b2409f808a00dc0058c2b01450116022800b000e00dc04b873d013e23fc07980e311524472079c037008a027c47f873d000e025c00591252239038e022809f119a23fc0058945002e24fc0038097002a1cdc07088e703761ce401784f719ea450449e860707be250a04fc007012e002c39b801501c234544858909148e386c2ff8c4911c10236774875a810307fc20a4045808a001c01b877d012d011637d8045000e0482022c01501c20e840058015002e3ba439b8fc0802f011400b872d0b31005e022800b0e6e005c00a80e1000e00dc04b8f0522c63cba022c167002e1cdc0108031008a002c00a80e1000e008c5238d150f36025c10485ff08e241fc0798982808b005c0058afd0042001c011846724e6028c0224017802e004c21a80811152280c629863501c5020600b84350a0e218c0058737002a201c3968733012e0204714856b1a2a16643b14081802e10d400588630a0e201c97781e3190e499403892ef029605647118e390e323a5a00bc00b002a005c9778081178e4b4415180d700e2056423085208103005c977800b002a020419b88191172035a040d2ef01c5005e0468ff30a0a15840468ff3203e016481d808d1fe6407c28285470a0e32bc06380170016005404f81510bfe174c2e7872d0e6600845e28155014602020aac00b002a3c140108737006203843cd8e67141e1c7c015852107ea11041a4821102aa19644c18b6911e5055604b802102aa1dec97b41558e6e00c4005890b230624220a8c8610e41027e0058737002a038457e8bef0042028c0038e0503f6025c782916a811b002c291852509ba118461f843b15b1005e0058017011a023c6578ffe802f005c39c8151001e0554291400b8e7200540708007012e1bcc39b80310e5a027c136800b01ea395c65585990662038c422400b8e721cdc0188007012e00dc04f826d002a03840fc82030bfe18bc005877b061a30ac160430d805e0c3446383d712050c3601786f30eb602945e6857885831ce400a80e1000e025c379873700621cb42cc884484071ce400a80e1000e025c379873700621c6c5238202813f027c148c739005d027e00a80e1000e025c3798d150e5a166439b902b0a6a15ac00a80e1000e025c379872d1a2a166439b803104da27b401f88450eba166c04f8523101614841ca922b004631b4752862906e229a4148426da58a1cb413692c90c6245c439b80150082008c04f89cd15ce2c1c092867e819f39cc067426d8c621c6c00a87370eee001c04b8bb500621ce442242038eee2112095c4e109aa169a093c6f9127d043e0518e02802b1ce40038015006d005e093812b0a09005639e8097005e1bec3e18015002e4b042cc810f12864b2c4778203061e32b40c18ae88407250c965873d0b3226f4483410f8f861cf42cc92c1012e03d439b8031021e080c13686250e0e044c4ab426d840609b44a3893f25523552136c7e90cb202944b2420391e6044c475410f8c52071407a8dbb1b46090c6018b111d26271c6398ea305b20c9406940178f861cf404b80a3002e49d415d859921ee043c47f8c8311c21cdc1408e0b0d75043e187810f1c4639f40cf8e9d1b31043e02b89ae802f1f0c05180150e7a025c0178907128625e40e2877d217e17fc00b88ef25962ba200bc979012e3a1c0119103210100563e1873d005e025c2e187370406005474380230b3245e45d8810e802b00bc3e187370406028c2e1873d012e1664701826d038a48dc3208da307fe38241b8801707960052101c5c30f861cf404b92c10b3207e41368203127d09b601880a4840700c439e85990b8621ac90841f9a592008a0c1c737068d05e609689368243025c4c940a7861a33c405391cc816f205c0da80cd0b2228ba03fc17900fd02660e88bf51f5636c202fc30905a100be01781f9120900be0178941024225cc3c5809900be254409089730c4226b438a8f6312da1b641018974813300bc4a0812112e60bd405b40838bd216f4032405f80be25bc0178941024225cc3c58609013225b436d8183010509662128dca830704844b9802f12821e2c393897706a602dc2f7409980be) (ReplayFast.packedGroup 6 0xc960038f988643001c55c4315800e3d42187c0071ead0c360038f208587001c7d142c1800e0cca15dc0071f510a8e0038a108543001c796427d800e3b92136c0071e19099e0038eea84cb001c7714259800e39a211ac007165508460038cd68413001c6174203800e0ce2100c007067507fe003879c83f7001c47a41f9800e20f20f3c0071291078e003898a838b001c19a418d800e248a0bfc007132105ee003895882cf001c4b34155800e24320a6c00711b504b60038642824f001c4c24117800e18f2087c00712f903ce003864481c3001c4cc40df80d221c467b8506816b00e458e40a38a5e237204fc7871019025e0038e811246486c4a4408d800e3d8c9204063a3ae01160038fd8806f001c7bd8d848063001c7d0898a80473ab476540218602237a006c0070b462522005c00b214623fa005c2f50f8e2332003c00d1a2a002c00386cd006d002e018800d258a0034737800a803309f4209400b8046011400c8467001a002c01088e111de2194003818d0469008600c8467001a002c046818d011a002c096802110a6008c481800d001604b400387c31856025c0708063118d023602289070046002c01b873d1cba001c11a4023808a00642338022808b00c472b800c8063011439a8030808b00c400c8467001a0b0c5f38a46806300c40068007012e1f0c7958007012e00343cd801908ce002c096871f183e1f0c16d833701c2375440c83ab194500c60178019001a011400380970062240c3d48c2b0ada44aa018c007012e002c0968295001a307c3e1871f01c20b6c19583ab17061e8a00cc08d013e00c400c817b001900c6006800b025a1e4473a8b510e4630fc16d8031120623ac4b0885300420d8439489648063003473a87910e4630fc611872f02fe028c43288ef11e6195c12c800d0f221c8c73a8c3f11de4bc40708c8b18461cbc0bf86f700621c6c2ff88630a0e4b3423c40a3801a4bc40708e750f221c8c61f8c230e5e05fc5bb80310e3617fc68d409f800e025c046894f001a002c09680370f86345461580e11baa240446783ab05c21dec3cf408d801a002c096808d000e1f0c3cd8c2b1a2a025c070871f119e37541d58d10811b00340bd80070033003400c831500160c84195812d012e00dc3bd858c808b1e6c00640199cda003200bc731005d003601b873d0b32002c0038097001a005c00c808d24ea280c0708bb71baa117c3cf8044811b003400b80190016001c04b809f258229ec8b8863101c22edc16d86f3008a008c22a8aa90d06079a022c03700163bf439e8007012e04b449f890311a2049c28a80df07d5006601b873d000e363c5409125004648da00bc00d002e44943b6800b025a00dc39e8007012e003400b91251b1e011488e4017801a001c04b800b002e027c9608bb70eda054200bc00d000e025c0059275176e054493a80e1000e025c39a8752801b00dc0038097001604b400680190de238ec00b910912161cd40038097001604b4022c39d02a1005e00c800d002e01144548007012e1434005812d118a023439081c505b634b4070408d806e1cf400380970c52412c05a4045800e025c005812d073a01140e2904b02a10116005812d006e0d3c41d80e08033005c00c80a3011a00bc8258155038a011447540a3801a005c00c8007012e028c47588e101e6454407040f3806e1cf4003800b11d623840aa81171b460532051c00b025a00dc006834f000e025c1ce8019220e0a04481858f23960fa2046c535001604b401b800d069e001c04b839d002e006445480a3011a23ac94388d08147005c005812d000e025c070829911524b9c006839d008a1e7c4754045801604b407080371432003600b85c30032002c01b873d000e025c49e8167005e043c36286e111fe22a4466800d127e028c9738044801b1b242b6800d0a5a03ca0b3c8e7002e00640038097006e002c096904b02aa24fc9548e3b11fe22a40e288cd00c603820aad04b0e4240dc21e854f190e2d2c005858f0af61cd4203410f803224f400b800b006e1cf400380970a6a043c49f858f0146038497386f3008b011439d40a3806e1cf4003800b1b46023447f80a3029b18a45888c730e7609945ad408d8b1e00dc39e8007001648ac7528057178a023439d410f8b86002c096850d0ada13dc96a88a9119a14b488180f393a2316c0e280e0802f00640038097006e002c096802314e2005c49f893d12861b7c96a92d1119a14b4079856d09ee2744070810f072a496c52c410f800e29ac04b40f3806e250c33186df005e40dc212873513c2251a00bc10f0032008c005812d006e001c04b839d069e005c0178a6b21f9005e005812d000e00dc04b810f069e0e7400c80230e7a1cd4435867913aa40e43ec8017038a0c9c07980e0821f006416d87210c82008c43b800b025a00dc0038097021e24fc49e894325521b7c96a92d125ce23344eb852d109601a40a68155072a29640588f471c1e05640b38d23005d059e2a79037197615120aac007012e1d7400380970df6041a0a8ca6b005d043e00c8023006e001c04b800b025a1bec1ce810f11d61bc43af90b1254a1cd41a3410f801604b401b8007012e0e7416d87210c8229c4011873d0df60b9417e828101c2308420088d511a23624083c6f10ebe0d1c2b680e38e6a00ba00cc0370e7a001c04b800b0032))))) (q (q (q (ReplayFast.packedGroup 6 0x3b1c8838155054e01a406c8bae82131c9c2bf832b142e04841a3855f035207ec2be8155220e079c11b805500ae10f408485dc8afb1c9c090855f0af915fe39381210abe090c6708da30012140c64381d9087a08dc0f3852702aa15e488381fa8af3476c8cc8e128a4f01a491592e3043a3a92176c72d02f21c9c09083470abe0cbc281843d0af106a65a1862d1eba175a084cfab02120bb429381a91cd60b4416c86af062601bc06c457da51a15ee94181e6806700cc316853e8af308dc0f383a7167d0426009928d021208da2b8ce7722a60b4a2b4c6d10701156e008808e8aab0b840a64551a08614822a7cd0d02cd15362a681e307aa05fc3938121066a0cfc1d38d368a9b0f7c32a83d502fe15162af8e9d046d150e0b38aff029910ce5bc816684070ad415c81a5040500ce3168b8523b607445a185d70d4a10740b281b500660b62084c433021114fe0e88b6c8a7b0cd419f875c8a6b10d42eb453398be0632296cd6b02cd14a63168be285cf29ac0b342a781560b9c28240a7854e029a285c73302f113fe2e681788917441409342f785ee053223ec155031a0f441498ff487eb0dd490741bf836a1a9472581be87bf078c32b810e87ab19640f143c982aa0de447f878b0792241c39383df120218841518f6307aa3c2a1efc0f5013d0f260aa837911fe1e2c1e489ad07ab027c1bc88ff02aa0b6c1e88c1b06022ef446383d5231e38021e4c15506f223fc3c591f4878f183c8f8409f8e4e243c1fc837911fe055404f837907be05521bcc3f502aa0de41e2872708fa0f1c6d881e911c2188c82c8f62878f0de41fc83f502aa1c9c23e83c7120613fc78543c78e5e1c9c4878e0b0f2611f46b883f902aa22ec35c854709ca49821bcc3790f2605541e385290a161f3c28a81710916374c9168008878f05541fc845f01df1884077437982aa0f1c1e48dfb0a5a1f3c29483f908be18843528379120114b66fd83c70b1614b4480817102aa1884544850b8a1614a40aa85150b16054c3e7879307e20a24900450b920614a428581550a2a162c3e783f51bf60fa4296c4f11bf914a61fa81550e4e11f47b1451782e22a2228ac1530f260f1c14383f08a171c9c23e44ff82aa14bc46383f785ca07a21fac72705450fc616d8bd70f9d0fae2c980d51e450f6639786dd053600e47b18ac701fa0be417d824107b2223c17281b1139e23621ecc6dd1ec60b8c39389250e5e0a6c36e8f6307ae0b8c39986e912250b966f28b0d001205c43c9922d0da50b2e4d0818d05ca07ea0a8c1d7153503f61f888ff05f6233460d83d101fa0f6c49f40fd87d6251407e893d0c12003452040fd91fe0bec4668c1b07a20fac16d83f10596054401e80fd00120fd421d83d887eb13c4244863907b3250c1ec894d0e661c9c4948bcf12950f664a28ab112850b2e1e888ff05f6233416d8c1b007a03f41f883eb08820f642418c0109e200241fa872f05950f661f589450876250c212800d1b96198c32b8cf907b10b2e1fb894c81170c2404540c58772031202dc62d00b50b1e16582c6800b196400244fd8a6a165227ac5350e75003e29a800e802314d400844a18a6a128224ec5350939045629a8114805f15f401744ed8af600ba273c555005d138e2a8802e89c3153c01744dd8e5600ba1fdc01308b6385207bc50101ed01261fd8048851701bc14540c5862603121abc2bb1f2d03c619b902a80b707d4078402986ae016a000c0010051134602a92f2899b2e240bf44c99dde05fa261c339210912de19b8856896b272409044af866e27c2002c785000906262ad817e82b7056c5fe401d803a06220b7cfab02dd12a631984d6894f1bcc54244a5861648d2098c04f0261128e316865087ab18cc1ea44958c5a490a248c7ab021d123e3d78126891b19bc90c448b8b0e371a240c467236911f693f815488bf47dc0aa4459a41a059a21fd1d702fd10e660a8126885f42bc0f1442ba0ba05ea210cfbb021d106e7b8812088331aa40934411a0060482203ce7f03c510064cf818c87f3269c0aa4241848207ea119c42f180105461e88c1b11fe0bec46683db127e073401e83eb05b63a6c80182d1072a09a4106823302a10fde281855f22390fd61fa844107d62ecc3048039162e251a1fac3eb1766251c3048039162e0fac5d9800d13860f4460d88ff05f623344d9893f128e0fac5d982db07ea400c2878b4887eb073474d43eb91fe0bec4668c1b07a20b6c1a0893d07d60fc672f87271d6d0fae16d83d1183623fc17d88cd0cc224fc00683a2868300f41f542499c8e0d0412443eb8c66074434881471a8e2ef21efc3d1183623fc18088c707b6240c1ec82a30e663bf41ef88ff0f0e0fa61d1890087bf1e1c47e874705ae151c644890687b706e401581cd04910f66487817f05ea252a124c0cd062e0b52003c007049109fe003827e87af001c1ed43d1800e266a0a9c00702a506ce00381b2877b001c5f0414f800e053a16fc00705bd0e9e003902e873f001c6534111800e04421ccc00725fd0e0600387a081a3001c068436f800e49021aec0071eb50d4e00391d886a3001c2994233800e08ca1a2c00721550d0e0039028867f001c813433b800e40d219cc0071f4d0cde0038f36866b001c7c64333800e3dea198c0071f0d0cbe0038f4e865b001c1fb432b800e3d22193c0071665) (q (ReplayFast.packedGroup 6 0x62c10c408180ba00d41e8815305b60b8c1e48081041a380c027c24b007a05c4525855921320564119804f212642f2119c6330b52169c02484f321261a02106c05d02a60f44394817102631e640f5867d09760832040c08102a60f440b8879903d603e65cd8799041a134425d805881030b6c1e8815300ba00e401a82e3079224444878171010203e43bf8d9d0eba27042b5839511fa169c25d86811cce424a07cc04f217a45ac1ca909281030f4401a82e302a6017422f83c9122210ac4878e030efe1a0c72484590486091412181b30caa1d0c2a38d3b0012073c56f8d6f0a0501ce01e8beb17f60abc7f9844f046501760a9805d06ce10aa02ec46702a600d403982e301020f5c3e7805d07a20b6c0b880f90cee19d4057820c81f305c41e48911121e44a400289090c5a3a941448253040e459420581cb086a2a940ab80a101f1020603987cf0102341a039c36d02fe04c419882a30caa45f41e88153006a01740aa82e1029a04c420d833506da0cc40bf838302e20b6c84980731a0e01641eb915d09762fb4571407387a20b6c01a815505c205340b8815300ba04c420d833506da0cc40bf8383081609ec0399128870719541dd89d502f10db601a815505c2053402e815307a20b6c527867507060db43cc856520e60a1c0048b3902ae292c057436d87a219d40a982db078104c61e8805d068a00d40aa82e1029a054c16d813086d71a9c8e7413182e21e4c2098131050e00242c5910a848b12ec057405d806a054c1e8805d07920b8c170814d0b121e4c90081eb8512094c83940718caa09ca02ec41b006a054c1e882db00ba1f3c171877f00e2243c15180811a0e0f5c1b3800508562424099c2430746240a040c053201501c633a807080bb0cd420d803502a60f4416d815505c205340b88081149e341c19883d7068e376402e805922ba13bc1fe405d866a015c144805d0eb90206029803502aa0b840c9814c80e7195439b80e30c9e04440bc83ab0ebe345c535856b024e077c0b3407180e601c46b283c080bb0e541d5840b1cce05e201ac18d006a1e143bf8ecd124900d60c687cf07a205c401a842b0c4223ec36e805d124e2904544845880bb04cc01a842b031a188402e892513ce1a0c3468081123d077e31692bd1cf6072c0f54081810200d40c688fb0dba1f3c0a98f0b239e077a02ec18d026600e4394805c826700d4215818d0c4223ec36e87cf02a60f4416d8395048a05c439387990782106c20985630efe0a1c0994245831a24943c28395006a10ac31088fb0dba0914785818d0f9e0f440b88081006a054c16d84011512064c20d80572126399c12985291fd109160c687cf07a205c44928785072a00d42158621010223ec36e815305b615ac52084591512106c0c980572126399c1298245122614a448f800507ae323c095c5a7015e133c09586528327402c752409d86d60db47524081806a10ac0c688fb0dba1f3c0a983d105b6020404e841b02e2064c1ca840f08161e641439161166e077e20081c780561f8a0c9c18d0f9e0f440b8809d08361dfc04080350856108430d88fb0dba054c0c9879920e60a241438b9b026704cc7854193831a10844928663013a106c3bf803911f634dc1eb89d50e6e244a04ecea9031a020421087cf11f60f4416d873d02e21e4c20783bf013a0d5448940818696063421088fb0dba02041e88a25254206343e783d1028f140c0b8879917b104ce200802b0b5102760c688fb0dba020649287851791017669b83d6806b06343e78153007a06341e882db02e2020407f803509e60f0402e89270f260fc420782890266399c1c8405d8eb201740c6815307a20b6c01a808109e60f0401e817101fe299c04e814722c218e4119820b03323fca0a3c6330bf102760a9803d05b60f440b8818d010213cc07f847b028e064a02ec15307a20b6c0c68035010213cc1e084f1007a299c0b8809d0012032c02e815f08ca077a02ec153007a0f44533818d010213c416d8171006a13cc1e0809d0012071c31981cb090a10b402e41c782a600f41e88a67031a020416d8171006a13cc1e08483013b00f403781cf038e15648b08489018d02063e7803502a600f41e88a6702e20b6c04e841b0102121c0378287039e071c2ac8413123e031c3cc911f091311341194487807a299c0b8848702b200ac2ac4487807a05c407f857d0b5a1e640af848383be39048b0415f82e200f412581cb089e01742ac4081807a299c040891f0c6648f424390db074902763e783d10a2a162c6fe4081807a05c407f80810512083488f863902be121c105848900b2066420e809c841b1e645cd85ae8103083420986390f32447a01ac2db02a600f41e8817101fe299c0ab85590496247c2a6803513f6121c241857d083618e42c1802b223e2a94143879917b2020201ac15307a20b6c27984f1001200d4143841b154a020610682050c72263c88f8799010115f601e83fd0a02120a2a6c153007a0b6c1e8817114ce055c2ac824b123e1134228851f018e00245528035050e414420d820d033211ec88f87990b590f7e306860903f50bb62708c88854f0a6c17c824083533c2c1fc87c71386235a084c16705f6234206cc2fb136100ce32a854d07be0f540bf87270242157c396817905da15fc084807100e600cc0fd850319c2321c21e823703ce) (ReplayFast.packedGroup 6 0x3e7c907824f010e021416a4087839202ac0af920f1f3e093c5cd838719e20fd406e81e7014e062c05882bd053607840cb83050a121f7421887b3010e024405f8139022a13720e4c1e702be0b6c0a682fd03f608140e48cf100b202b415a41c982be079c0a682fd03f608145cd80a7031602c416d8a39076d071e0208117041d029e053814d05fa07ec85381a521e602b46048cf08317079c0af818b038e07ec17e814d1f3e02ac907824f19e22e6c92341c785b6057c0c582051736071c0568aea838f492415a418b8e4e062a0d1c1c90895062e087818b02ce057c0bd81e7034602ac0a6804105fa07ec1028b9b0e5a071a102c385213d071e0f3815f034602ac0a682fd03f602b416d81c70566427c0fbc19703bf0edc02c41c783ce057c0d180ab029a0bf40fd812105b633c41c481c7038601a40ef8aa705aa049c0d88605159a08220efc1fb024203540ef82d11d2206c411a80090c0a2b340fb81e283bf0b3c7da83dc838707240e188a6838f10c41db885f0392070e16a820502ae09a41ee41a385b60adc15a824f173614120c5c12103ce057c28686f109ba15b4691838107ea13fa0afc6ff012d054e16589a303cd051e36e80390dae171c14e8f62817b02f4512413783ae112a099c18d0eb20cd46f08178825746647d9412591f2284c4c040db8372312c23989b2817b159c0a3408186d20d24007829080bb02b490b862d168210f421a805900d2072c09240359ce201a2012c0250102048401a805d02a60f4416d81710f261eec90e82871d1902060128081006a01740a983d105b61d6405e832d009305b41258633007a05c40248a4a817b00d41b38152809f092c0704035809e01740a983d1006a05c43cc812b25423da2028cc5f02f100d601a873300ba0f44012805102e21ddc01a815305b605e405e840f08263b54144828700b20e2c2c581371dda162426a8dfc817b00d40288777004a05fc1e883450b1202f402e881b0066151c13f40bd8e5e00d2028c0350e66009401a80510e5e00ca028c02506ba05fa01ac02502fe0554027805d02a6106c01a83470d1a049c02884210e6e03e2028c1590a52388a01ac331066a106c012815500ba00d41e880bd00a20d4c06d875d02fe0eac1d883b302f22a7c09941598a0a14a42a941338a8e05c40fc81330522152c28d86110a06131466e85a680a302f419883350836151c02e83d102e2009401a875b138215ac0bc805109ca169a099c5490521014602886b881b733140bf40bd804a0554151817f066202f2065c73702f1030e0cc81cb045902f655781790e86014639b8032804b0094215803505c6032c47e8081121e0a8c05e80510696054c1e4805d07a20b6c0b880c308160a1c06d81c708b1036e01a82e307920204151890f004a10ac48887790745030e488877902660eea012c03505c6032c47e8153017a01441a5805d07a20b6c01e8633049605c4525807302b2156406d8349004a082c0e5815f018610b42424159807a092c84c855880e705c403940cb806a054c17183c912220eac040890f0ef202f4028834b009e01741e889e713a61a0c640856b02b2092c12181df0a42148c074845b0196031c14390750456388c65e865282b3017401a82e307a205c414c8153079224441d58081121e1de415180bd00720b6c48183a3085600f452585590162056416481b1074904ae3cc90730eae0a245cd40bd806a0b8c1e480bd0102380a05ec05d017a40341e980bd82a600d417183c912221dfc64180510696013c1e882890346095405e83d7044e37b205ec03505c60f244888909000a020448740498ab205640ab8bd300b21eec024909280a302f421081b300a200d417183c9122232043bf87291792243a074c02b232d02f60288153006a0b8c1e48911017a18b464140bd80a200d4171815307922444027805d0a6a2e140508c830a523a8a028c03505c6013c02e815307a202f42ff870b0e12117c29a8b850a8a028448780510a0902f604082a302a600d417183c91222243c3bc805d07a20b6c0b88051017a10ac01e8a4b19121084701866304961ae42ac84e504b902f601a803905c60204151890f079224443bc805108ce2a7c02e83d102e2013c2d384e50d72198c70584210326321c2828057014208940954081809e01741e881710f32157c2818bd9046d013e027805d806a1f3c2aa8154809f02f410c841b00ba013c04081550842054c1e882db02e204c4074817f065a090c0c58b070d01062e144825308160eec07ccabd02f103a633980f8817b086420d805d009e020401a8155084206cc0a983d102ce08cc05e877703d605c407c40bd8102086420d8035066a059c0748a6f174a0f4404082190836054c01a805d036610840aa804f066a059c1198353052607e432a82db0c2202f436b84f909f618640c585c6817b07842fe87d30c22059c0fc839f0d36070c33880bd07820e54164423386a605ec0fc8655066205fc11984eb0e861d1414f85c908521502119c17f03f208cc2a4854b09d61d14288829f0b9209142e380bd0b69091628d82450d2a1a4c4158610848b2f6c2368d2284671d0c0bf421980ba1c9c3978678809f0f440a9805d009e1cbc098404f82a6020402e83d105b604c4394804f065904c60b881310cf108361a3839f0b8a1aec57189c10b8e197c3258d571b22))) (q (ReplayFast.packedGroup 6 0x54c7b1420b93621fdc4784201936226220fec8e507b6232a0fbc0fd07b6306a0f9c1f303ee1a8401541f783e62c0c54541f388aa327c01589ba83a717fc55480e0838716cc4e541af8226059a0ced10702a9061601c82e9170d05d631691db1c2609dc29f412b8362285208ac3a7128625ec4c081151239002e39383a70015048e0498ff48143349c499407d8c5a1f12027c3c905b6009417882351555002e393800a801b2404481890909ee2aca005c04f0abe002c6708da30a0601f44d982dd083a002405081d3108209bc0068193033a0612006c04f001601f4066855f0a0626cc20e8da305ba002467080a103a60b5416d8841079606e4124800d0366048c63b832f03e60a82091c1e501e6466a03ec00b19c2157c281804f1b460af40068e0d00fa285c6438bcb01ee169c394856b0056160c12b872d025611847f081750e9a06bc093811103ce04840aa81790066078c8838acd02460c6403241af81fa06bc0fe803915c906be2ff8b8510f506564808531118d04ae0ec857904020b54168851f025501f60058ce1009e368c006855f0a06024c39681951c1210b400481c3036603f40f983e701a6014c03e845513fe06bc56d41f393ee01f20cac00d19c21cb404981950387079c0aa810f029a05e41798295069a3fd20cac353001a06cc7b180fd81fa0c0484340eb862e0d02054c1b3135a1244388400b8abe013c005832b001a285c6708503036610b439680eb02f20a840f38155021e0a541a681f30152028401e831715d606540e141f382aa024c0a682f31fe903ae394800b0656285c006872d01d610440f9400b8016048439681e702f20e740b38a6b09b905862e7816082d321ec77d8cb90a561b74480400b83ee013c2af872d0016321c67082cd0a06028405485d3087a09647528185043a21041ee8169172d002e0068381001602120fbc55f001a140c212872906a606cc13381c99ec629048f5413985ea03f2081d09d120503c661c8504815f0e04388404f8e4e013a03ec0e11ec5013e05780f1066a157c006807d191206cc3948265096a1cb408182a1031a013c10541038abe01f410680ae80fb02bc006807d03ce06340908155020603d41b3812722aa07ea081c07d021e00340aa81e719c21cb40498179069a11f203ec0af00fa285c25a407d815e285c394833500fa03ae0e484dc80fb00340d980af004a157c6708a8706ee01f438840af82721ca40068025041e03c42af872d176e003408185030a0a0cd40fb843d095e3f042b58243015e03ac291420f9222107c4ae41038e520cd40068103122225744b586dd0745040e08184dc83ef00940d9819b86a63d8a078c19b066a00340fb81e7031a0cfc090820f02ce1ca4078420f82aa0a4c59d814c83ef066c2af81f70e5208360068c89066a00940f9872d176e03c60788b651f8107de0cd8a17001a06cc0fad1dd1e621854248419b866a00340cd833f024207d4670872903ed082e08781e3006608320fac00d0585066e2af81f50336140c0068ce1008207145e58ee71c1a389c2d385250056160c400820b0bfe21ec89b91ce8417009479886dd1d8224020feca29122107de7e080f1048615ac3f6419b801a00940cd41f5801a06cc1a98f3083370e04042ca75093e1c52006c727074e0032033c18d0a860482006c00d19e2159c6d4800d00ce0e1c1c28aea80cf0034678856719c2140c3a780f6801b1ca439386ff19c202b400681f5113a01642af823903361cb40338da31c1200240e9821d0309019e0428067001a285c2af81f3007202cc5db8fc0820707dc081893e83eb003450b808500ce1cb426e8039039207ca006c55f0e521c9c00640a78bfe11bc8f3830b00ee029c4aa400d83ea1cb4006920f00ce021467080ad1b46140c0b980f70e9a2f2c2d3856b0056082c0fe81f2841743cc64384d90a4e01a40eb812c83fb00e418785cd18d21d6a0fac00d241e0e0403380850e2a17fc1a981f510f507260e48947022624fa0e4c1c912ca36ac49641c994d6044c7e3400d801a36a41c08067010a07f427482030e9a07220fec00d1b520e04033808506a61c520fbc56d01e1040e4b28115123100360068067010a36a4281842502060d4c19089db0e2a1b6c46a853112a5040e2818ce1015a321c7528a4f1b9a10f40d382c105662f140fe8ee70a4e040a0e4c0ad1a9e3732006c067010a00342558943100a24f2033c72900cd057e055924680cf157c6d4815f03ce07241c2838715d6079c0af81c903c601040fb810f06ea33c40f38ce107120ab41db87270242070c03381fa83ef33c41ba8675087a14e428441c98392043c3938121068e07da102ced103f507de01981e319c202b4281842504e62d9c0fd820503ee3ff20e4c72702420d1c01990f3142e07ec0e3c35f02f5062e393812082bf1c9c09cc1210e52078c0c681e7066e04561d08d36817f065c0e140a78bfe48cc2404091919e0c0449e405580aa21e4284843101a6217c0488f9d0229021e5de8a430c660b1a042c6ff014e157c158808700aa015c16d815f010a086c5758041014e35247528041022e071c10581cd1ac5029e042815f05b6483c1598729030e101c10d81a5014e0c0444588d4814f222c4a14087810a057c16d8cf1241e0ad415980ad00b2068410d40858e4e0e9c0af81e7014e0b6c0c580b10392) (q (ReplayFast.packedGroup 6 0xdc006803d066634a201bc001006e003401e860300720ccc02480a30b0a1cbc290859d2599028e00087930c0625a48f8895b0dda14bc46e82e50f75012600083c9009223da044c001052a1ccc49c404980020d84397898c807b000419980e108723d8a01bc001001a1c5a00fcde502b900660008036801b000400680190f0a25fa00cc00100320e640064019801a1e14000801f079200343bb8333007a0ce421f89f50032256c8f8853112d223740b883f280330004319828f0092006201ec001131a007c1e4836111ed007e0008331001900660518968801b00044d680190666003434e813f1ec61c442ff835303a6124457b85f503e200f4227801e801b00044d6801907920ccc09f8f6306a60a3c064800c8033000400c80891329006609480e30252018c09f8ba9008a0d4c00c8039015203240758114825300041998129033505864968d5f12310576015852082530004199813f0c6604a40ae847f12c215b405480eb2049057609f863308fe032209fc0010666021a09ed021127903ee1d08042819300041998f63015217fc1a98049865205b4525803d009248f406480fb001104ce6f8815c826300044878ba9120d01160008044824b2b24356410385b600946a582a680c7000403140a7804a12a4153408786a23d8a042c2950a15017e1b181911921006627689ba801b00044a192c712fd002e10683a880030064000800b0e5200340fd81e30e4e04842af8da90e5a05340bc80a7031a0b7c1d582eb220a049c092854e8017000400681fb02aa043c1b082088003017c000872706550006006818b0002017c00681670e52285c0f1817b1ad6002c0c684dd09ee15b409e8071829a0e044e8400b801a049c31684d700150006006818b001a1ca403882bd021e000409385b101c2017c0b381e109ba15b4396817903c600cc093868d162e192c3b28449042e08541d7806506dd01c6006818b001a0004093872903c6017c0b3800d0d0a0212000c00b02620c440438071001a05ec1a981030e5a05e439381210366043c02f8167029a0e04394803303c60e7c1a384dd09ee15b42e284450c962cbc213800080e31ca40384131801a1c9c090805f02ce1ca41a3808589ba15b4396813280bf0214098805f010a002c3938335013205d202fc08502621c9c02f833482631c9c197411b82d60f0c209408582060064394800d021e06cc01981e30236157c2818425010a278208dc0e1001a049c3938121068e043c00587990abe3384038813113fa22742208237175a11e208ccc5d02f10036393800c81b721ec7b140bd9f5615c203fcfab13d1012e62e84a7027e0a641d5807e801b0064006855f0e52140c2128314801b003400cc00b0f32157c50b850309a210f411a400d8096003405381b2801b1ca4025800b0f32157c26e800d017a05c418980db103616bc2698fab09fa01bc00c40bd86a2029c5d180a1a0b20902006c00d0096029c2af800b0f3201c405080bd19c2368c0988e091bca002205ec00d009601c405080a709ba123c3bf80bd044a440c08440bd8efe0702050c00b00be12a41c040718abe002c3cc80bc8097002c02586db03661ca42af919f12f601c4946404b8096038401c872d023202843bf811b02c200946ea820f11f6076c47041618efe157c6d48afa8233012c0708103004a2e8a025c00d00961b6c0d9855f035236a4248404b8e52046402580390e5a06a4012877f02c2046c8fe41a98abe36a4092404b89ba1cb402541198e52040c01284dd0e5a012c0428ba28207215400540c18efe2cdc4e18955026a06a2050c77f014101ce194807280971dfc25b856d12ca012c49640858bfe11fc1a9404b8efe1a1c116400d80161e642af8085142e00341558ea5149e41ea006c00b010a1e640608a17009613743948103192a478c0068c2512d626243fa826312b900368f1877f15760032081c00b010a04f43cc80c1142e1374394887b020624444ae88df11f21b742df41038efe1f2c36e8102810b012c00587290f32157c0428ce11b46017c05381b3026222747048a25046e19f47d58009049a379420682db023104c628182ab179616942d7858302e2079423c40a799c2157c005928d0d3202b4583922480bf368c670855f00161ca41218fab0012076402f87fb014e22744fb8237175a0f9a053c00b04863eac6d1800903b21fec02f8ce10f320aac1f382d8810b1ca42af80a7036602140708b77026230944c086570fe504c607087ca810b029c025800b010a12a409888f903da3092098c35103550216053855f00161ca43cc80850386244453282fb11be02f605e81310ead070e1a980a7035706cc3e5408586a60214053c04b09ba002c39487990abe4a3434c8655030e09441ff80a703562ddc1228c2503862602122c77f15e6258488189788357002c184869910a203cc0a881aa846b293c11b4233848626ec3f64161807224ec3bf830e824b157c005928d160e140c059802708b618fa042c1b30e25012e0058799024a285c0608025010a1dfc488804b12b902160128084827b002c2a2816120e10306060800a824b04940d980250e221dfc09e8980824b002c3cc837f10a2387c1a88c0b0e2a1dfc092422d98be1462115c0331a72078a113c30b199508964818e05014908660fd83df15d1083e499811b12110836315847e82a7) (ReplayFast.packedGroup 6 0x70c3dc40c193c6140c0ac81cb03323f2c21e81c0802b005416d8025017b0014044c2430179005610a80d9002a001400681d3041a050a00ac0d901820014006821503a6005407a80ec802b001400681d30112001400681d30c5a04241068f630c42090c00a8a8f1256027439b89570cb237bc0028243077634ec02f82710011042600681d301ea464c48b40d9842a0362076d19312b90366002800d03a603d4121819301d2036c14283290c5a073c10340d79796169a037c17101ea090c0c9809d10ee0eec0748053043e01bc1a4800f0022023c404400b87da002a060c005001a0fb410a81d3011303d406d407985f6074c08483a3119d00f60a580d6802b0a4c00a400583a600140c8816d018208540448017007a04a427b807903522e3439781aa80f3001403c80a903220a9c0608215007a04a40b681d303d2062c297921280f3001401e812902da074c03c8025006e0f1c06c4079800a00f409480c102da18240c881d3062201940b8818b05f61fc201ec0c1042a00140b6872f046a01e40d4803d220a02a201ec00502da01e401280c1042a00dc0c8803d03161dac06cc367027d01e600280c1042a16140c88777078a43ac3ba818b05f600dc515852109be20046448079195d0306002816d0322074c06080d9031503360c28520818300140c881d301820a9c10540c1800a05b40e980cd01da0304094813502470e8c09f40ed800a0334094832902e200dc01280ed0f262a6455b8289058d03b60b680c90c1200e40e9815d07ca3c2c2878ab0819b00140b681d30d1e030601289b0800b1e1400240798ac20f9a032c2150eee09941e2873315322adc20782890716162c032403d80f216146fe84b906ce2f12002c2cd05b600940028909054e0bec46b8171007a26243c9872f078a2a6439982a9156e0a242c58dd300cb0494091403d800a0b340128909054e0bec46b868f03a6030400282cd004a242415382fb11ae00e40708979007a019434782c312c5019634782bd07c6038c19e866312c63efc35d8a6f05823f046c88577076900f6002897912122af44994005807a027c48880051216019491880e280cb00f404f82490c120b3401281d31e1601940508af9019a21dc5188fab189901961ed8367032900f630482cd004a074c15382fb00ca03b40a0803d0e6625ac27b8147037226020a3c6090b62198c0a3403d8e6600f20a0c2cd01da019415380050282440c39b896482830b3400f802481db0b3417d82a70c1200940e980ed028205f41ec81b991be25ac09a8a4112b905f6076860907b224ec5e7898082830a9c34782fb0c120f6446f40ed80ca0b3417d82f9054e182401282bd00720f8c0e9868d01da06e47858d9d220605042b98109125a04d41d6894f0bc21f6c0fe846b02f907f611f82830d8106e63468609057a00e40fe8d9d075a05042b585730a4211040be40ed88d21d6417d82f9004a0af446a826101d901961488017059a0bec1538609004a074c032893b11be06e44b58a4105aa2f3c18d41b989da06e2032c2cd05f2182401282bd0072074c002868d059e0b7417085770aea3c2c28785e90bc6279c12f806485c31a3432e42dd81c62592076c68d0c1200e4076825903b636741d682bf14de143c0bec5e90bc601960be8064859f0bec01284ed0372038c46c423d8cce1aec11e874481830b3c06042d586ce2572168c1710652424c0c942cf883204d424742cd83a6082c01b82cb83a63d8c164c36723c50b1e2c59200858715b4160c7371e1d0afe2bb83af0ebd0ac68f18f62855f416417b8154855b09b421942a386b2152c3a341f783ee0092130c025054e1a3c09c4185889a11447d58d5a827b04f4200818504c10a7e2898b43062e2e445de428f94d604a2130c9351255096e2b68b1a831f0f346ac4145853e05fa0a1c1950e2103c614a83ab1382050c13082be806700dc0aa810f02fe00cc41181e680670854019407182ce13dc2b68070803f007c1dc828f08ae356a02fc0f1069100ce1f1803702420554087817f028a059c151803303c6017c1a38ae314de1aec2bb8d910bc21f6c1b08282828b0f8c01b812102aa043c0bf81f9054600cc0f1805f041e0d1c5718d370d762f6c2b584c7028a096c35989bb0bc205ec3ed865b0506146c0c7836519210a8e01b810f0e6e04840aa80f902fd0a7e01989bc853b05544ea817e851f3fdc6f29152850f0d740bf4001800213d20c4c001031109fe00083bc829f00040a7427b8002411a13bc001146d09be0008e3484d300042ce426780024612132c0010731098e000911c84bb00047244259800248da12bc0012081095600084cc84a30004264424d800210fa125c00122c109260008e02848b000489442378002130a11ac001085d08b60008338844b0004832421780020cca10ac0010661083e000832c841300047c841ff80023cca0f8c001064d07b6000832483cb00047e941db80023c0a0e9c0010545070e0008ed48383000433f41b3800207fa0d5c001131906a6000892482ff00040bf419b8002252a0c8c001121d062e00088dc82db00044c3415d8002265209fc00112b504a60008968824700041c8411580020e3a064c00112fd02a600088f68147000449c403780020ccc006803712fe34a44bc40498246141a01ecd4111bd00de000800d066600f430193030002)))) (q (q (ReplayFast.packedGroup 6 0x32007c32f010608540058025000a074c347800e80370014093800b004a0b6c10783c50e5e078c00d82af03f6229c00e817b022e01046b5924502ce07342c28da31ecd00760058025000a083c00d82af03f61cbc0f1812701c2007413689cf0362223a00ec5850199006e002817f0016009410781270e5e078c3428793078a043c33180e105b605c40f491b100ca2f7a007cd410541002e002817f02aa002c399817906aa1cbc1ea81d30e960014005800f0e6605e402580f5005e074c0aa817f06aa007413e872f010a0f542a38287054a024c2848435097a006a00ec00b000a05fc0aa873302f20d5439783d503a61d2c0058017000a003c02580f5005e059c27b817b02fe0554399817906aa1cbc1ea81d30a8e152c2a4807f029a0e0414b829d00c207ec312803b167a024c284842516fe11d422186b7003a07ba00dc3c50716076400d4061992a029c0c6404b800a0554005800f0e5e02140f1801703a6043c1cf836103f600540b384f70096017e1e28db0809709f436b40158b9600ba007c00b001e09b41a183c50e5e43ac00a80498f2616143ba8a2b0a42137c40086ad195e09ac6b383e6802b00140bf8155001e09b4005873302f20d541a183c50b0a1cbc0f186cf021e0d84024852103f610746ad400f80161ccc0058005024e0054007816702aa05fc0e9817906aa012c0f18b3d1ad6024c657817a80971cbc005400f800a003c2ff860b1c3a05ea00ac005024e043c07080050016074c0aa850b0b62005c14a8433001f161439785212086078a005c01506560cd4197804b00c20ee4005824305221cdc6d1809d0012076416c805f1c4615742b0821f09420d2440e800f011d018600a832f06560cd4025800b042a00140bf806107aa0d72030c2431b4600240ec8fab189e20fc64f82d901a6147c13c8233050a3a8a025c015065e0cd4002812102aa05fc0878663009605e46af81fb06a20402025c10f157a05fa00ac04b000a048400a8167042a0184052406f9c46278a030c0050242060c0304015800a0054030804b011a01e410a8121000a05fc121806f0e6e02741dd83d503c601c415e8ae30ad608cc29085231d46116c636930d04460d22038c24307760274002817f03a606346d1800903b20b646f7805f8a0a321c02f82291fe50056030804b011a01e410a80050242357c0c6801502ce03d40528347018601c200ac0050242085403c808d00c21cdc0f18ae30ad602bc6af8243002a08cc04e852307763a8c63684630a5102be3168683257a17d457b91cf08ba3ab401583bb02d6043409940618096023403c8215000a04840e982a102f201840b3856d014a2c6c34191db0319018631683ed031a270445984a68097001403c808d0242012c1a38291042a001409081d3054205e44e08c950319012e39b8005015e059c0468079042a04840e982a102f2078415f8ce714de018429d87d70f923254025818c815f023403c8215000a04840aa81d30a1a1cdc150817907da03c40c6408d800a0854088803280f301e4041c00502ce020c0908127042a440c14840838242049c346820f042a074c150817903c20d9c4e0817b0c16111c4dc82bf19ce29bc0414079800a049c10a81d3001a01e40fd83df0e6e02bc0dd808c815f00140bf8215041e003404e8079015e1cdc0f181d3031a368c1dc80bd025a41341dc809d0a06017c21e882f0bb2091c0e040bd995e32247048c391c464c4400440af800a049c03c83df03f6003410a81d31a8206340dd8737011901e600680050242049c10a815502fe074c00f818d05260a4439b81e30ec216e45a485370dad005604e8bf705a10036002820f0242049c346821503a60a840bc8367138206343ad875d0d1e0c442b583950a42217c22b84350fda141a002c005002a0de40818079002a001400681d301ea04fc017862123e204a203cc78500f1029e05d8b9d161e110409540a18b0a26ec0174079800a00340e980f500f2036a03fc7931036278c643858b03aa006a03cc01503a6001400680f5005e1e4c1b5858b015e48040f5852880e7464c4a7402f8f2616141218521256a00240b29090802b00140e98215002a064401782db004a029c05e813f074604a2017c005001a00bc00a812903a6001410a80f5024500be00a81d3000a0854006820d0053464c09f4015842a00140e9801500e600a4488896b014e0e8c4ae402980e6009400a821500f2240c06c800503a600a407a83e88053090431180ed120e02840b88815000a009416d802911fa296c730816f018a075c7339061086e125c8fc4029800a0b6c012802f0cc629bc53581d310b61d142a48028805f138403f802f09e20ff206cc0051206325422f80d901db097448040d98952001203cc073004a005410a80050072029c1538d5f00f205c406c80ed0212038c2b6875f072a36c2084c35304ba07fc93140ed800a0af40b08abd12c101ce039821503a603b406d407380e6005410a81d3015e03b600280f5001903061f4890280e7001400a800d00e608540e980c112ba0e8c4b540c1800a0054006817100e6036410a81d301da0424002800d0182151c711851d0a51030606080c38186278c711866f0a51042601c9193122e253c12d892a81db0014006807309c201f44f140d98c5a357c0e891db092a2d0c6928c37231a1074627800904ee) (q (ReplayFast.packedGroup 6 0x214016802f001900de2a58036805b02141a9802c81270014593806b1bca01b434f80570932194c0c0822f1f3e01ca047c005061205443c68a330ae2034c34f92bc811b0014915801b04860c746d4850300822f2c69d8009039e396a042c00d01ea0212043c2bb10190216002808505761b64047808d0fd6021a046c085011a0aec36c81f4811f003404282bb0db211548508b10811b021415d86d9001a021c03bc0050c6601da042c00d01ea1e1436c808701071af4002407580ae01b2030c0d114f1013e1bd8aea8057001422a89bb13ee3824441802b0b0e48ac5758ffb093a1a8403a402d842a2032013c0051c46057c02c401980ee0012006c027005a05b4030813f0032062c0068609009e05b413d813f025214bc00b84f701062e740d44083800a005c27b90b31569018601680190316009c094852f001a05b430480a300c208b438a4061831614bc0b68609007201840d482990e26085c1b3911b01510186002816d16161cbc030404f845a2d5a013c02d001a05b430480390e5e16140b685210882095a00cc02d02da182403f822d004e04a400c8177027d0066002807f045a01543f58018804f003402780050b0a02ac51589ab1b521484751841d0aba031c01387eb1c8a04b48f4404f801a00b403f822d009e001402a87eb042e07b203fcaf1000901f60028a2b01aa140c9158bcb029d01ee6d4800480f3233416b88d480e7001418581a2805b1e140164031800a1e4c01885f300e3015c575402d8db200b4158406f800a01943c9858514560aac95a8cbf1c4e069c1bd82b8805b00b4987880c80cb0014055831f02e203fc3f58876805b03840164061836209a412a405580f60012029c7050009013e05b800480971304002404987021c4a01bc3590e95003601b800d02da08dc0ae400d80961b6401b83a7001a207c164820a806f00dc0b6821502ba028c0248c5d035101260068049008e0002024c005006e05b43048215001a0bb4270813f1b522d5c0c54029825a00a201bc6d9006e01244c44047800a0c2460680470be5012e10a86d90401012610a89b0808f10f402b866d15d6010e0028dcd0bba06940964025800a10f421a85d3004900de006881f006717fc70e91e280630014184805306fa420c8799174805300141848c0d1b2a17cc46084e3190d00960348f7c803b08e4002401b800a06840cb8e2303bd003e002830b1b463794036802b0012157402a852109de115c81f8034801b0854070804480170a6c002c005001a177c005817f02aa079c00d802504220bcc0fd814d231e007402781210062003a00ec00b000a055400d821103f6009400681e705e605340bf8179003a354c007401d80160554002801b042207ec012800d03ce0bcc0a6918f02ce08b4090832b073a041c59f401b8016006c09087330016001411681f10016006c397812080370014005822d0036044400e401b8036170c0058759000a079c0aa817f001a177c11681d3031a0cfc021401d83a6001400580290eb2006c018801d065608b439b82a08063002c3ac832b001a18b42898683006205e40e88b4317220b64058829f02ce03d414883811a4500c6002800b0af500a60058005045a04443ac800b000a079c0aa817f001a177c11681d300520cdc0c680330b8603ea014c00b003600a40fd801d0196002c002819d03cd00a600680050eb206cc8ed8e1302ea49440ad8c4e803b002c0bf8005068e00c200dc00b02fe00140f3800f02a9002e0068005045a074c00d800b004a306c07e80eb231e0302005c01b001a04c4077800a8037006c0028139006e003411681d301ea00a200dc01d0036001409c8037001a03d4024822d03a601cc3888f6302d20e0409e85ff00fa06c44f18a15231a21b4711401b80360076399804b000a04e401b800d01ea08b44ae86211019006e025800d000a04e401b80f50092007401c8061003617fc43d862106d6245c4958047072e0714020835b051901864ae8a05124d012e0028139006e003407a8049003a170c2ef822d03a6006c31080fb122d01260028139006e003407a8049045a074c00d85ff10f61f148ed8b4309be3d74388916500de0e02005c005001501260028139006e003411681d301ea01247b1887b0c42384c0df895c8093001409c8037001a03d400d887b23b6384c3419048803b001409c8037001a006c31080f51279006e00281390015003e411810e801b00340bf80050676003c11681d30e5e09fa006c00f001a027a007c00f0242049c346800503ce0554197822d167e05e439b8144801f001411681d3001a09241fc800f03ee306c48183670391003e006800507f2002a006c005045a074c09c820b000a04e401b822d0595002e11681d31ec50016002800b004a0034007805f03f607a4157400f801a002c01280050036003c1578c9503f5006e0028121001a002c012815502fe043c00782af03f6357c07c400f801e0cac10a800b004a003416d800503a603740b8801b054203140b78e6114b6399c0eb90610862125c8ce401b800a003c0b3832b042a0484006800b004a0af41f181e11abe0c1c0bc87dd14de339c15f85e0801f002c012800d05b60222006c00502aa074c093800d002e1cbc0f180850b720ab40058025001a1cbc1e2801b21d60122006c32f01060014005800f055e07ec012801f065e) (ReplayFast.packedGroup 6 0x15443d4015802a1b64009822d017e054a046c0e123c60554046405f80be053a002c22700090206040800482b743cc002405d80ba001206fc0df000905661db800482ab1bd4002415190e200120a7cccb0009052e3da8004828f47bc00241458be600120a1cda1000905061f78004827f2c2c002413d8f7e001209dcf13000904e62468004826b0ffc0024133a41e0012098c5b7000904be536800480d301a4002412b9f3e0012045c08b0009049653480048247485c00240d181a20012036c06d0009045e9388004822b429c002404d9c8a0012005c00b0099043683b8004821741ac00241099e7e0012083cfad0009040e7be800482033d1400240ff9d06001207ecaa7000903ee1e7800481f3292400240f19b320012077cd95000903b6606800481d7212c00240e98cf6001206ecb410009036e55a800481b30c2400240ad815a0012069c2b90009033615a800481970adc00240c386e2001205ac373000902c61b4800481570dec0024091834e001203cc19f000901d60d2800480c70c7400240618616001202fc3230009016e00280ab1356064c21e903a805b00142708da8802b00140558f9f241e093c7514013800a3cfc006c005001a0b6c00a802d0436025c0668012809f20e40024013802a08b4027801306a6076a027c00d002a00b402d8013012214c403c88ca802700140068015005a025c10d82db00b6085c009804f034608e42a3835680b700b400a800d03360c040c5404f800a22640da88a71d220fac169402d800a02fc00680d3002b0014009800d05b6005403f8c0b078a00b43c9870c805b00140098015001a01fc60583c501460b6c016846f0f26022c209840d0f0a04bc1bd8dbd01620e02016c00500260054006807f18160f1416d87930116104c206812f009d0056002805f0026003400a805b0982018405383670c121b643c2806f14f90056002805f001a030c05383e10f0a185400a806d00ae0ffc03140158026005410b805f001a03840618061014e00b41f0878500ea02d400680a70dce36f203ac00500261e4c2c2922b00ea32fa05ac013002e00341778299016a2342058c585197d017e0028013001a0b6c02f8c0d00da02c41f78042816300140368057001a0b6c606801301962ad4058805f002e036406d818b02da04a429784f719fa2bac13d40db800a036400980cb001a0b6c6068785000a017c070806d00ae2bac03140d98026003c00b40cb87ee004e002800d0026032c10d80d393463e7c907826f00f5032e002800d002602fc04b82db019603360d290a707de43cc1128393015a010403485d10229032e002800d002602fc04b8215042e00841e78aa700ee3b1c4078353010a29f2010c02104c60c0413340c7800a3e7c907826f0a0502363048bc280270014009800d05b602346058c0d02160014009800d011a302c05186d9007e00e410a82db06a2031404481371eda01a453e801d800a303400e8aeb0aba0dec78a844f10fe167c2d08414818b028c8b4830308e10236009800d05b6023443b80c1965a0012046c0051c3e38c41bd802680d719a43a182a30a92146a009c00500d6030410a800d05b6016c061821707c218540098a7d006b00140468e2306f63f6a009c005001a01ac06180a70182016c1f08663042e085416d80050e861d142a3834b003a4254009803480d7001406083cf078601ac37e8227042a003416d82430186303403680930346383c02b855d1fe62bac2b48fad06a6061c6de8250805b00b400640c18182003416d80c3016e00140d282b7015a01d475240c3871a0012060c005018243cc11d837d06ce010a060c005001a02fc16d8c0d00da015c2ae8aeb022e010425283b6817f1fac00240b784960bbc1334043887a2c1c02140a783520bbc0c540a381520c0c0c540218042253204ec19b05fe02a204cc00509c200742818505086e3ca2031c6d914f9018646b82ef123d00e647c830311bd00b646582ef1225003601c800d005a028c0308063002e0264094822d07c6029c09f852b013a01240d48299015e02a405b818b017600ec07280e7023a02f404dcc2d0276026a05ec4f7099502de053813f0a56019404e40afa5ae0012024c05f0091029e03f818b0a5e03d404ec217049a1c4a04cc00d00c60184050822c80c70854030c02d00c204a4031813f0a561eb2030c061013200b40068063027e188404e871480b3001490b8b2700b1027600280d1031228ac12180e9032610d406381a7043a376a04cc02d001a057403180610132079404e828f02ba001409f862100721d7c69b89e50ad606ac3418b570e2a062c1218189015603a47518521087a19bc1108e18813b057401c8d3701c606aa04cc00500c200b4031813f001a089c0548005104a1c14068408f811e02640794085800a0c2c0e88aa7231e2b7c02080bf01a5018e00680f500c3018c016c09d057600b202cc005044e485c5a084c1048a12fc020805900ba094c101402d805a021436c800d01b600142608060814b48ac002409f89ce141204ec005005a021436c800d25ae21ec03280d10e25026e29d87cd01350126002879300910256002843d047610d4056806900b2067c25882b3080a100c6664087800a47bc23b4065812a0012016c085005a0d4c043404986120f14585828b162900b604283530db200b40328048805b))) (q (q (ReplayFast.packedGroup 6 0x2400c80150246341c06e80050c5a012c21a80d100ce35fc25180cf0c9e008a00cc0150012048c68380ad013d005639b8009000e05e40718217024200541328019031a0eac02081e700c600c401a82e68063001c004863301c604841328a6b08fe059a00cc00900ee03f407d81d100c2055c24d8c4f00323b1c1ee80851eba031c7084019801201dc0478092802b003400480070caa198c091810e8013001c00a8031007207ec1b3830d000e0024093803103c6005401c81fb06ce05ec3058019068616142a84039800e078c00c848b031900c63978009800e002400c8343045a049c090833f147d00660068007003205ec093804307aa078c342852d001a001c00a80530062049c00c817b0c1600240f3807d00be368c052855d012205cc3f483f303f61da403080ff114e00e2021c72f00630034003812702421a3400481e7045a00c40bc873707aa08640038015006201e40bc4031800e049c090868d065e00242bd401b800e079c11692868033001c00c80150012079c1168127028207ec1ef82810e5e08aa00cc007024e048434680150012079c116836703f634f4003800d08760f540a38134802b001c004810f041e142c003800d001f0b5c0f34009800e049c00a804303c6003c0048019000e05ec037852c8033001c0c681e30d0a16e41b381fb07be346a004c007001e010c0f18015024e03641e2813f003205ec3c98009025a03bc0ee82750eea161429640098f2603641e2808b0236036c6f286d3022a229c00484db1fe6137c6194019802a00c4007c0150e66001c00d8015002e003c0b384f704da085c093804303c616e400c401b800e0054007826d01c2010c09f81b106dd003e00380e1024e010c0f18015001e07ec00d87930b0a0aac2908cbf088202ac02283430bce0632022c79301b20f14045840c8037001c00781fb01c2049c02181e30d0a16e400d8d1b0319006e00a80db01aa042c762400f802a005c03180830f261ccc2c28517001e0aac00d92b51c52032a021c72f002b001c0938121042a083c021817b0c1600540c6804503c6011c0748c4903f5011e003818d0d2e05e2022c007041e010c0938015008a04b409c805e808b001c0c68121042a03a408c4015800e083c06c8015008e0004027805e80530364076812e802b001c093804302f6182c09080e303c601140fd8015000e038c0f1804302f6049c2968007041e010c0148045800e038c0f18121042a083c07481790a66056c055805e8087001c0938121041e01540c6804303c60d9c0224043800e049c02a8121042a1cdc0214055800e083c06c80ed00e20512023c007008e083a022c1fb07be3122021c00702320632020cdad001900ce0348007021e085c05c8508804322bc02281bc803f059c13e8b7880330b7c36b401598920632009c00703f100360bf8007800e00341268623003202a2006c01f0026001c00680f510f5004e0068351000d003601086d9003e004c0068215002a0344074800523b900660068075003e048c06e84bf0202004c07a804100b900560038353042a1b640098015003207d400f80070bfe11fa00cc007003e17fc00c4015800e00541a9401f803e00cc003401f81c2001a00ac00d022e018c0768aea800f0034399804300260054053801f000e034410a8714802b010c00f80070026034400280a3002a0e9c38a4015800e007c00a800d00220a42003c04302ba05b4036819b000e10240d4400780da06cc02180130316066c1d3801f001a005402a807900e6004c006805f00ae030c04880d3000e04b407b8276800f017c061809101a6368c02780571c12128479a8557000d01e6030810d00bd01ce72a812880db010c00f800d01d205740368015041101b6036801e8087085440682db003e004c00680550086053c605821b002a0042021c80d05b6007c009800d00e6086c04b80750282045407880ad008501ce406801f00260034074806d1815004605780b101b20ee407c81430276013c52d8e7700f229cc7f9823108160d240a4801080db003406c80f9009e3a9202fc0a51d49013e02b809101e100e60528131009e0244752401f803e0324009818b0072066c180811e80730034399801f0026085c10a80390192003439b813d211206aa01cc0a901461fda00fc00d0e66085410b8013003e017c01c8afb0026003405880d902760ee452d88af0379017e00f8055042e004c0068039008a2bea01cc01f042e004c01c4045816203e406c813b0772296c0c788af069202042ad401f803e085c009805f00da07d402f821700260034031811701da0112036c013001a018407e80fb00e60f347078069020e033405a801a80bf007c10b8013001a017c79880b100c6052c03680cd00d210c422d84230966056202fc01f001a016e0308dc5031e090c00440558522003201cc21b1ec5007e010801f042a203400980c50071007e0108055003e004c1d3826704b214bc6de4055801a1ccc00a8b77001a04f40c38055042e016c3bc845280b7003403180ed022e007c10b8013008b2bac53e401f803e0086399800c803f003400f83a700c604f4076801a803f085c009801f00423d8a00fc013001a007c05b804480ab21ac00ac7370019004e00a8013049a0234311805f0151004e009805b0019004e10b8015002608b405f809d1ec5005600a80bf06a2) (ReplayFast.packedGroup 5 0x79c024827d031a02ec01282eb198e144400781b70589009605e8004801f001427b800e8043001c006801b02f2007401281e700421d82012c01916aa0032010c0010012001c006800b02ce05e40328049029a03440c68cc70041008e04d80e68043006c0068013000a15242a5868b0d1213dc288800f801e178200ec0090002005c017800d000e006400e8b6103cd00760048001002e002c2a3807b005e1614515807d190e140c0a8803d01ad005e00480f50015004639980008017001c006801b021e2d3c2a381110015003e2b789d0801700540038019073e043c10b87f2800b005c000c015000e00040908347042a14f400a801b000e00240028001066a04841a3801100ca003c10a81130eba2b8c0b383950ad6017c290852308b631b4092930c800b0054003800102420d1c10a853d07c600741a9800700360054009800d000a043c10b801102420d1c10a8b4f1e82152c2a4823d001500760068009000e006c0028179000204840088109021e08545a78547016606ba008c291001f001c00d8001031a048410a8050800b001c00d8001031a048410a8c5e800300540048007003200040f3801d000a07ec0908347042a03d40e34001802a0024007801d0022000200ec0150012001c006801d03ce008c07d8395000204841a38021065645aa011c015000e006c0878121068e0854102402180b6002200ec001001e002406c8a5b077202c46af8109004204ea007c29100030054000800f002a0024003800d003200140fd8121068e03d40bd8625003a1fa40f3401d81b203b40a2805700bd003e0068007021e05e40078015000e002400d8019073e04841a3821501b200740b3832b013205ec1a98a6f09c200b409b865b1a6e12b43e086490066105c249401d80120364044401b802a001c0f14019802a003400383d4802b1cdc397800d000e05e400a81fb0036063400c8d9f03cd0066004801901ea017c02b8091028e19bc08185010129006e006800702f2007409081e7073a0d3c00a81fb0032014c00d814c803b005400e88770012036400c80c10052022409b8025010d007600480f500331cbc39b800d000e05e4087800f000e038c09082650032059c537800702ce04845358007001a004c0bc8121021e198c10b806b09590066003800d0012005400c80f3021e198c1a8821704ca023c1fd824301be1d0c2a38503084a2f2c2e48d3b030e058a00cc00d000e05e4087800f000e038c0bc812104ca00640c683ab05ce002400a89bb13ee01fc2c3803f016604d4713804d00550066004801503e603640768019026e00fc075801d00d100660958133049e009a00ac72f000e)) (q (ReplayFast.packedGroup 4 0x140058007001e00240008002801f00240028001004a0042006c007001a00ec007400b800e003417580128013001c00880bb00250006005800901a20002003c00b000e0532008c01b000e059a007c00f000e05ea006c00d000e07ea005c00100ca002a007c00901ea0002006c001001602bc0044001842e0002002c6c50001000e00880030042004a000c00b001e00040038009001a005c00280190022000c009801501ea05ec037816700ca0e0413e814d0176009405781fb00760bac01b8022802b00540078007002200141cf801f0037002400080a100150046008800f000e0b7a00bc011000e05e2009c00f000e0632007c00b00120124000400380061e24006400b845a000e000800b0e66000a005c0150012001c00b817b0016189402c81fa8007001c00c801b02f200740b3800f0d8e000c01381e7005209cc00d800d00320d3c344868b0c2200ac3a48005001a004c0d6402b80360064109864c80530034002834f020a0e6c8874027802a00040038009002e002c02c81fb0d961b140bd83e3009201940c6814d01a202ec01d82eb004a008607280e7023a026a007c01b001a1d840028015003200340008009000e008400b81790016152c2a4805903f61fa40f380650092053406882df001200640008007001a004c00e81670fd2) (ReplayFast.packedGroup 0 0x1a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479041 : (runProg 6 (evenMask 217) (s2479041,get4 s2479041 0) p2479041).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h56 h105 h106 h108 h112 h120 h122 h123 h125 h173
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3462 u208 208)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u171 := (R Z3718 u208 208)
  have good : Claims4 f s2479041 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,Z992,Z1629,(R u56 Z2648 56)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3975,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u56 Z1181 56),Z1841,(R Z2805 u120 120)⟩,⟨⟨Z580,Z4051,Z580,Z580⟩,Z1394,(R u106 Z2161 106),Z3059⟩,⟨⟨(R u65 Z824 65),Z4152,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1522,(R u112 Z2412 112),Z3271⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3913,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1034,(R u65 Z1679 65),(R u56 Z2664 56)⟩,⟨⟨(R u106 Z451 106),Z3991,(R u106 Z451 106),(R u106 Z451 106)⟩,(R Z1290 u154 154),(R Z1902 u69 69),Z2845⟩,⟨⟨(R u6 Z651 6),Z4072,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1414,(R (R (R Z2217 u105 105) u108 108) u123 123),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨Z882,Z1541,(R u112 Z2476 112),Z3318⟩⟩,⟨⟨⟨Z189,Z3935,Z189,Z189⟩,(R u70 Z1086 70),Z1746,(R Z2696 u120 120)⟩,⟨⟨Z500,Z4013,Z500,Z500⟩,(R Z1344 u155 155),(R u70 Z1951 70),(R (R u56 Z2884 56) u184 184)⟩,⟨⟨(R u7 Z703 7),Z4093,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1451 u61 61) u157 157),(R u125 Z2312 125),Z3177⟩,⟨Z919,Z1565,(R u57 Z2506 57),Z3413⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3953,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1129 7),Z1795,Z2762⟩,⟨⟨Z537,Z4032,Z537,Z537⟩,Z1378,(R u71 Z2004 71),(R u57 Z2953 57)⟩,⟨⟨Z745,Z4125,Z745,Z745⟩,Z1497,(R u112 (R u106 Z2368 106) 112),(R (R Z3235 u61 61) u191 191)⟩,⟨Z951,Z1586,Z2607,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3900,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1000,Z1633,(R u56 Z2652 56)⟩,⟨⟨(R u1 Z379 1),Z3979,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1200,(R Z1851 u108 108),(R u56 Z2809 56)⟩,⟨⟨(R Z602 u5 5),Z4057,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1402,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3067⟩,⟨⟨Z847,Z4157,Z847,Z847⟩,Z1528,(R u112 Z2416 112),(R u56 Z3279 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3919,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1041,Z1705,Z2675⟩,⟨⟨(R u106 Z460 106),Z3997,(R u106 Z460 106),(R u106 Z460 106)⟩,(R Z1294 u154 154),(R u6 Z1918 6),(R Z2853 u120 120)⟩,⟨⟨(R u70 Z667 70),Z4077,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1418,(R (R Z2222 u105 105) u123 123),(R u125 (R u121 Z3136 121) 125)⟩,⟨Z892,Z1546,(R u112 (R Z2484 u108 108) 112),Z3324⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3941,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1095 70),Z1763,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z506,Z4017,Z506,Z506⟩,(R Z1348 u155 155),(R u7 Z1973 7),(R u57 Z2917 57)⟩,⟨⟨(R u71 Z714 71),Z4099,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1475 u89 89),Z2337,(R (R Z3182 u61 61) u190 190)⟩,⟨Z926,Z1570,(R Z2564 u178 178),Z3446⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3959,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1144 71),Z1800,Z2771⟩,⟨⟨(R Z553 u140 140),Z4036,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1382,(R u56 Z2023 56),(R u57 Z3001 57)⟩,⟨⟨(R u112 Z772 112),Z4130,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1508,(R u106 Z2374 106),(R u125 Z3241 125)⟩,⟨(R Z974 u148 148),(R Z1609 u160 160),(R Z2619 u179 179),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3905,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1004,Z1637,Z2656⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3983,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1215 u120 120),Z1869,(R u56 Z2813 56)⟩,⟨⟨(R Z627 u69 69),Z4062,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1406,Z2177,(R Z3075 u188 188)⟩,⟨⟨Z863,Z4165,Z863,Z863⟩,Z1532,Z2425,Z3297⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3925,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1053 u69 69),(R u106 Z1724 106),Z2682⟩,⟨⟨Z474,Z4003,Z474,Z474⟩,Z1312,(R u70 Z1938 70),(R Z2857 u120 120)⟩,⟨⟨(R u70 Z674 70),Z4083,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1422,Z2243,(R u125 (R u121 Z3143 121) 125)⟩,⟨Z898,Z1552,(R u57 Z2490 57),Z3373⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3945,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1102 70),Z1777,(R u125 Z2735 125)⟩,⟨⟨Z513,Z4022,Z513,Z513⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z1991 71),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z723 71),Z4104,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1486,(R u112 Z2357 112),(R u125 Z3192 125)⟩,⟨Z933,Z1575,Z2580,Z3498⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3965,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1152 71),(R Z1823 u164 164),Z2787⟩,⟨⟨Z559,Z4042,Z559,Z559⟩,Z1386,(R u112 Z2042 112),(R u57 Z3011 57)⟩,⟨⟨(R u112 Z784 112),Z4135,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1512,Z2396,(R u125 Z3253 125)⟩,⟨Z978,Z1617,Z2630,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3909,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1025 u5 5),(R u1 Z1647 1),(R u56 Z2660 56)⟩,⟨⟨Z433,Z3987,Z433,Z433⟩,(R u57 Z1229 57),Z1881,Z2823⟩,⟨⟨(R u6 Z641 6),Z4067,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1410,(R Z2194 u171 171),Z3096⟩,⟨Z875,Z1536,(R u112 Z2465 112),(R u112 Z3306 112)⟩⟩,⟨⟨⟨Z141,Z3929,Z141,Z141⟩,(R u6 Z1065 6),Z1731,Z2689⟩,⟨⟨Z481,Z4009,Z481,Z481⟩,(R (R Z1320 u89 89) u122 122),(R u70 Z1946 70),(R (R u56 Z2880 56) u184 184)⟩,⟨⟨Z686,Z4088,Z686,Z686⟩,Z1426,Z2278,(R u125 (R u121 Z3150 121) 125)⟩,⟨Z905,Z1561,(R u57 Z2499 57),Z3385⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3949,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1116 7),Z1784,(R u56 Z2755 56)⟩,⟨⟨Z522,Z4027,Z522,Z522⟩,(R (R Z1374 u89 89) u123 123),(R u71 Z1999 71),(R u57 Z2947 57)⟩,⟨⟨(R u71 Z730 71),Z4110,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1491,(R u106 Z2361 106),Z3211⟩,⟨Z942,Z1582,(R (R Z2589 u113 113) u122 122),Z3524⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3969,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1158,Z1828,(R Z2800 u120 120)⟩,⟨⟨(R Z576 u108 108),Z4047,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1390,(R u57 Z2078 57),(R u57 Z3015 57)⟩,⟨⟨(R u1 Z804 1),Z4147,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1517,(R Z2404 u48 48),Z3265⟩,⟨Z982,Z1625,(R (R Z2644 u113 113) u123 123),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3895,(R u1 Z6 1),(R u1 Z6 1)⟩,Z995,Z1630,Z2649⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3976,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1184,(R Z1847 u108 108),Z2806⟩,⟨⟨Z590,Z4053,Z590,Z590⟩,Z1395,(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z3063⟩,⟨⟨(R u65 Z830 65),Z4153,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1523,(R u112 Z2413 112),(R u56 Z3273 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3914,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1035,(R (R Z1687 u105 105) u113 113),(R u56 Z2665 56)⟩,⟨⟨(R u106 Z454 106),Z3992,(R u106 Z454 106),(R u106 Z454 106)⟩,(R Z1291 u154 154),Z1905,Z2847⟩,⟨⟨(R u6 Z653 6),Z4074,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1415,(R (R (R Z2219 u105 105) u108 108) u123 123),(R (R Z3103 u108 108) u123 123)⟩,⟨Z884,Z1543,(R u112 Z2477 112),Z3319⟩⟩,⟨⟨⟨Z190,Z3936,Z190,Z190⟩,(R u70 Z1089 70),Z1748,(R Z2698 u120 120)⟩,⟨⟨Z501,Z4014,Z501,Z501⟩,(R Z1345 u155 155),Z1952,(R (R u56 Z2885 56) u184 184)⟩,⟨⟨(R u7 Z704 7),Z4095,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1453 u61 61) u157 157),(R u125 Z2316 125),(R (R Z3179 u61 61) u190 190)⟩,⟨Z921,Z1566,Z2541,Z3422⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3954,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1130 7),Z1796,(R u56 Z2764 56)⟩,⟨⟨(R Z550 u140 140),Z4033,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1379,Z2005,(R u57 Z2955 57)⟩,⟨⟨Z751,Z4126,Z751,Z751⟩,Z1499,(R u112 Z2369 112),(R Z3236 u191 191)⟩,⟨Z952,Z1587,(R Z2615 u179 179),Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3901,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1001,Z1634,(R u56 Z2653 56)⟩,⟨⟨(R u65 Z396 65),Z3980,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1212 u120 120),Z1852,(R u56 Z2810 56)⟩,⟨⟨Z607,Z4058,Z607,Z607⟩,Z1403,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3070⟩,⟨⟨Z854,Z4159,Z854,Z854⟩,Z1529,(R u112 Z2418 112),(R u56 Z3282 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3920,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1043,(R Z1718 u42 42),Z2676⟩,⟨⟨(R u106 Z463 106),Z3998,(R u106 Z463 106),(R u106 Z463 106)⟩,(R Z1295 u154 154),(R u6 Z1923 6),(R Z2854 u120 120)⟩,⟨⟨(R u70 Z668 70),Z4078,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1419,Z2231,(R u125 (R u121 Z3137 121) 125)⟩,⟨Z894,Z1547,(R u112 Z2485 112),Z3325⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3942,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u70 Z1097 70),Z1773,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z507,Z4018,Z507,Z507⟩,Z1354,(R u7 Z1976 7),(R u57 Z2918 57)⟩,⟨⟨(R u71 Z717 71),Z4100,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1481,Z2339,(R (R Z3183 u61 61) u190 190)⟩,⟨Z928,Z1571,(R Z2565 u178 178),Z3469⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3960,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1146 71),Z1804,Z2784⟩,⟨⟨Z554,Z4038,Z554,Z554⟩,Z1383,(R Z2033 u48 48),(R u57 Z3002 57)⟩,⟨⟨(R u112 Z775 112),Z4131,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1509,Z2382,Z3247⟩,⟨(R Z975 u148 148),(R Z1610 u160 160),(R Z2620 u179 179),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3906,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1013,Z1638,Z2657⟩,⟨⟨Z421,Z3984,Z421,Z421⟩,(R u57 Z1220 57),(R Z1874 u5 5),(R u56 Z2814 56)⟩,⟨⟨(R Z628 u69 69),Z4063,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1407,Z2180,(R Z3076 u188 188)⟩,⟨⟨Z868,Z4166,Z868,Z868⟩,Z1533,Z2427,(R u112 Z3300 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3926,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1054 u69 69),Z1725,Z2683⟩,⟨⟨Z477,Z4004,Z477,Z477⟩,(R (R Z1317 u89 89) u122 122),(R u70 Z1940 70),(R u56 Z2868 56)⟩,⟨⟨(R u70 Z676 70),Z4084,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1423,(R (R Z2249 u42 42) u48 48),(R u125 (R u121 Z3144 121) 125)⟩,⟨Z900,Z1553,(R u57 Z2493 57),Z3376⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3946,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1103 70),Z1778,(R Z2749 u113 113)⟩,⟨⟨Z516,Z4023,Z516,Z516⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z1993 71),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z726 71),Z4106,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1487,(R u112 Z2358 112),Z3199⟩,⟨Z935,Z1578,Z2583,Z3501⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3966,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1153 71),(R Z1824 u164 164),Z2788⟩,⟨⟨Z565,Z4043,Z565,Z565⟩,Z1387,(R u112 Z2048 112),(R u57 Z3012 57)⟩,⟨⟨Z786,Z4137,Z786,Z786⟩,Z1513,Z2398,Z3257⟩,⟨Z979,Z1619,Z2639,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3910,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1027 u5 5),(R u1 Z1653 1),Z2661⟩,⟨⟨(R Z446 u42 42),Z3988,(R Z446 u42 42),(R Z446 u42 42)⟩,Z1269,Z1890,Z2824⟩,⟨⟨(R u6 Z642 6),Z4068,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1411,(R Z2195 u171 171),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨Z876,Z1537,(R u112 Z2469 112),(R u112 Z3309 112)⟩⟩,⟨⟨⟨Z161,Z3930,Z161,Z161⟩,(R u6 Z1069 6),(R u106 Z1733 106),Z2693⟩,⟨⟨Z484,Z4010,Z484,Z484⟩,(R Z1321 u122 122),(R u70 Z1947 70),(R (R u56 Z2881 56) u184 184)⟩,⟨⟨(R u7 Z691 7),Z4089,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1427,Z2280,(R u125 Z3155 125)⟩,⟨Z907,Z1562,(R u57 Z2502 57),Z3386⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3950,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1118 7),Z1786,(R u56 Z2756 56)⟩,⟨⟨Z526,Z4029,Z526,Z526⟩,Z1375,(R u71 Z2000 71),(R u57 Z2948 57)⟩,⟨⟨(R u71 Z732 71),Z4111,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1492,(R u106 Z2362 106),(R (R Z3232 u61 61) u191 191)⟩,⟨Z945,Z1583,(R (R Z2591 u113 113) u122 122),Z3545⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3970,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1163,Z1831,(R Z2801 u120 120)⟩,⟨⟨(R Z577 u108 108),Z4048,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1391,(R u57 Z2080 57),Z3052⟩,⟨⟨(R u1 Z806 1),Z4148,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1518,(R u112 Z2409 112),(R u56 Z3266 56)⟩,⟨Z985,Z1626,(R Z2645 u123 123),Z3843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3896,(R u1 Z7 1),(R u1 Z7 1)⟩,Z998,Z1631,Z2650⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3977,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1191,(R Z1849 u108 108),(R u56 Z2807 56)⟩,⟨⟨Z596,Z4054,Z596,Z596⟩,Z1399,(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z3064⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4155,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1525,(R u112 Z2414 112),(R u56 Z3275 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3915,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1037,Z1693,(R u56 Z2666 56)⟩,⟨⟨(R u106 Z457 106),Z3995,(R u106 Z457 106),(R u106 Z457 106)⟩,(R Z1292 u154 154),(R u6 Z1912 6),Z2849⟩,⟨⟨(R u70 Z661 70),Z4075,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1416,(R (R (R Z2220 u105 105) u108 108) u123 123),(R (R Z3104 u108 108) u122 122)⟩,⟨Z886,Z1544,(R u112 (R Z2482 u108 108) 112),Z3320⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3937,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1091 70),Z1751,(R Z2699 u120 120)⟩,⟨⟨Z503,Z4015,Z503,Z503⟩,(R Z1346 u155 155),Z1958,(R u57 Z2914 57)⟩,⟨⟨(R u7 Z706 7),Z4096,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1454 u61 61) u157 157),(R Z2324 u105 105),(R (R Z3180 u61 61) u190 190)⟩,⟨Z924,Z1567,(R Z2562 u178 178),Z3425⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3955,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1139 71),Z1798,(R u56 Z2767 56)⟩,⟨⟨(R Z551 u140 140),Z4034,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1380,Z2011,(R Z2972 u42 42)⟩,⟨⟨(R Z763 u48 48),Z4127,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1500,(R u112 Z2371 112),(R (R Z3237 u61 61) u191 191)⟩,⟨(R Z972 u148 148),Z1589,(R Z2616 u179 179),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3902,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1002,Z1635,(R u56 Z2654 56)⟩,⟨⟨(R u65 Z399 65),Z3981,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1213 u120 120),Z1860,(R u56 Z2811 56)⟩,⟨⟨Z618,Z4060,Z618,Z618⟩,Z1404,Z2170,(R Z3073 u188 188)⟩,⟨⟨Z856,Z4160,Z856,Z856⟩,Z1530,Z2419,(R u112 Z3293 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3921,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1048,(R u106 Z1721 106),Z2677⟩,⟨⟨(R u106 Z466 106),Z4001,(R u106 Z466 106),(R u106 Z466 106)⟩,Z1307,(R u6 Z1925 6),(R Z2855 u120 120)⟩,⟨⟨(R u70 Z670 70),Z4080,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1420,Z2232,(R u125 (R u121 Z3138 121) 125)⟩,⟨Z896,Z1549,(R u112 (R Z2486 u108 108) 112),Z3328⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3943,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1099 70),Z1774,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z510,Z4019,Z510,Z510⟩,Z1356,(R u7 Z1978 7),(R u57 Z2920 57)⟩,⟨⟨(R u71 Z720 71),Z4101,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1482,(R (R Z2351 u42 42) u48 48),(R u125 Z3186 125)⟩,⟨Z929,Z1572,(R Z2567 u178 178),Z3472⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3961,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1148 71),Z1810,Z2785⟩,⟨⟨Z555,Z4039,Z555,Z555⟩,Z1384,Z2038,(R u57 Z3003 57)⟩,⟨⟨Z777,Z4133,Z777,Z777⟩,Z1510,Z2394,(R u125 Z3251 125)⟩,⟨(R Z976 u148 148),(R Z1612 u160 160),Z2626,Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3907,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1019,Z1639,(R u56 Z2658 56)⟩,⟨⟨Z422,Z3985,Z422,Z422⟩,(R u57 Z1223 57),(R Z1875 u5 5),(R u56 Z2815 56)⟩,⟨⟨(R Z630 u69 69),Z4064,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1408,(R Z2191 u171 171),(R Z3077 u188 188)⟩,⟨⟨Z872,Z4167,Z872,Z872⟩,Z1534,Z2434,(R u112 Z3302 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3927,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1056 u69 69),(R u106 Z1727 106),Z2687⟩,⟨⟨Z478,Z4005,Z478,Z478⟩,(R (R Z1318 u89 89) u122 122),(R u70 Z1941 70),(R u56 Z2874 56)⟩,⟨⟨(R u70 Z677 70),Z4085,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1424,Z2276,(R u125 (R u121 Z3148 121) 125)⟩,⟨Z902,Z1555,(R u57 Z2496 57),Z3382⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3947,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1105,Z1780,Z2753⟩,⟨⟨Z519,Z4025,Z519,Z519⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z1994 71),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z727 71),Z4107,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1488,(R u112 Z2359 112),Z3200⟩,⟨Z937,Z1579,Z2586,Z3503⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3967,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1155 71),(R Z1825 u164 164),Z2796⟩,⟨⟨Z574,Z4045,Z574,Z574⟩,Z1388,(R Z2060 u120 120),(R u57 Z3013 57)⟩,⟨⟨Z792,Z4138,Z792,Z792⟩,Z1514,Z2399,(R Z3262 u123 123)⟩,⟨Z980,Z1620,(R (R Z2641 u113 113) u123 123),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3911,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1031,(R u65 Z1670 65),Z2662⟩,⟨⟨Z448,Z3989,Z448,Z448⟩,Z1271,(R Z1900 u69 69),Z2843⟩,⟨⟨(R u6 Z644 6),Z4070,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1412,(R Z2196 u171 171),(R (R Z3100 u122 122) u123 123)⟩,⟨Z878,Z1538,(R u112 Z2471 112),(R Z3312 u120 120)⟩⟩,⟨⟨⟨Z187,Z3933,Z187,Z187⟩,(R u6 Z1071 6),(R u106 Z1736 106),(R Z2694 u120 120)⟩,⟨⟨Z490,Z4011,Z490,Z490⟩,Z1322,(R u70 Z1949 70),(R (R u56 Z2882 56) u184 184)⟩,⟨⟨(R u7 Z694 7),Z4090,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1428,Z2285,Z3158⟩,⟨Z913,Z1563,(R u57 Z2503 57),Z3388⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3951,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1124 7),Z1789,Z2758⟩,⟨⟨Z527,Z4030,Z527,Z527⟩,Z1376,(R u71 Z2002 71),(R u57 Z2950 57)⟩,⟨⟨Z735,Z4112,Z735,Z735⟩,Z1494,(R u112 (R u106 Z2366 106) 112),(R (R Z3233 u61 61) u191 191)⟩,⟨Z947,Z1584,(R (R Z2592 u113 113) u122 122),Z3581⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3973,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u56 Z1170 56),Z1837,(R Z2802 u120 120)⟩,⟨⟨(R Z578 u108 108),Z4049,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1392,(R u57 Z2081 57),Z3057⟩,⟨⟨(R u1 Z808 1),Z4150,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1519,(R u112 Z2410 112),Z3268⟩,⟨Z986,Z1627,(R (R Z2646 u113 113) u123 123),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3899,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z999,Z1632,Z2651⟩,⟨⟨Z368,Z3978,Z368,Z368⟩,Z1194,(R Z1850 u108 108),(R u56 Z2808 56)⟩,⟨⟨Z599,Z4056,Z599,Z599⟩,Z1400,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3065⟩,⟨⟨Z845,Z4156,Z845,Z845⟩,Z1526,(R u112 Z2415 112),Z3277⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3916,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1039,Z1696,Z2667⟩,⟨⟨Z459,Z3996,Z459,Z459⟩,(R Z1293 u154 154),(R u6 Z1914 6),Z2850⟩,⟨⟨(R u70 Z664 70),Z4076,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1417,(R (R Z2221 u108 108) u123 123),(R u125 (R u121 Z3132 121) 125)⟩,⟨Z889,Z1545,(R u112 (R Z2483 u108 108) 112),Z3322⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3938,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1093 70),Z1754,Z2700⟩,⟨⟨Z504,Z4016,Z504,Z504⟩,(R Z1347 u155 155),(R u7 Z1967 7),(R u57 Z2916 57)⟩,⟨⟨(R Z709 u143 143),Z4097,(R Z709 u143 143),(R Z709 u143 143)⟩,(R u125 Z1470 125),Z2329,(R (R Z3181 u61 61) u190 190)⟩,⟨Z925,Z1569,(R Z2563 u178 178),Z3427⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3956,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1142 71),Z1799,(R u56 Z2768 56)⟩,⟨⟨(R Z552 u140 140),Z4035,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1381,(R u56 Z2017 56),(R u57 Z3000 57)⟩,⟨⟨Z771,Z4129,Z771,Z771⟩,Z1502,(R u106 Z2372 106),(R u125 Z3240 125)⟩,⟨(R Z973 u148 148),Z1601,(R Z2618 u179 179),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3904,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1003,Z1636,Z2655⟩,⟨⟨(R u65 Z405 65),Z3982,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1214 u120 120),Z1866,(R u56 Z2812 56)⟩,⟨⟨Z619,Z4061,Z619,Z619⟩,Z1405,Z2175,(R Z3074 u188 188)⟩,⟨⟨Z860,Z4161,Z860,Z860⟩,Z1531,Z2421,(R u112 Z3296 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3922,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1051 u69 69),Z1722,Z2681⟩,⟨⟨Z468,Z4002,Z468,Z468⟩,Z1309,(R u70 Z1935 70),(R Z2856 u120 120)⟩,⟨⟨(R u70 Z673 70),Z4081,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1421,Z2233,(R u125 (R u121 Z3142 121) 125)⟩,⟨Z897,Z1550,(R u112 (R Z2487 u108 108) 112),Z3372⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3944,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1100 70),Z1775,(R u125 Z2728 125)⟩,⟨⟨Z512,Z4020,Z512,Z512⟩,Z1365,(R u71 Z1988 71),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z721 71),Z4103,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1485,(R u112 (R u106 Z2356 106) 112),(R u125 Z3188 125)⟩,⟨Z931,Z1573,Z2579,Z3488⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3962,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1150 71),(R Z1821 u164 164),Z2786⟩,⟨⟨Z556,Z4041,Z556,Z556⟩,Z1385,(R u112 Z2039 112),(R u57 Z3010 57)⟩,⟨⟨(R u112 Z781 112),Z4134,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1511,Z2395,(R u125 Z3252 125)⟩,⟨(R Z977 u148 148),(R Z1613 u160 160),Z2627,Z3689⟩⟩⟩,⟨⟨⟨⟨Z35,Z3908,Z35,Z35⟩,Z1022,Z1640,(R u56 Z2659 56)⟩,⟨⟨Z424,Z3986,Z424,Z424⟩,(R u57 Z1226 57),Z1879,Z2817⟩,⟨⟨Z633,Z4065,Z633,Z633⟩,Z1409,(R Z2193 u171 171),(R Z3078 u188 188)⟩,⟨Z873,Z1535,(R u112 Z2464 112),Z3303⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3928,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1057,(R u106 Z1730 106),Z2688⟩,⟨⟨Z480,Z4006,Z480,Z480⟩,(R (R Z1319 u89 89) u122 122),(R u70 Z1944 70),(R u56 Z2879 56)⟩,⟨⟨(R u70 Z679 70),Z4087,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1425,Z2277,(R u125 (R u121 Z3149 121) 125)⟩,⟨Z903,Z1559,(R u57 Z2497 57),Z3384⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3948,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1110,Z1783,(R u56 Z2754 56)⟩,⟨⟨Z521,Z4026,Z521,Z521⟩,(R Z1373 u123 123),(R u71 Z1997 71),(R (R (R u57 Z2929 57) u61 61) u185 185)⟩,⟨⟨(R u71 Z729 71),Z4108,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1490,(R u106 Z2360 106),(R Z3210 u122 122)⟩,⟨Z939,Z1581,(R (R Z2588 u113 113) u122 122),Z3505⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3968,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1156 71),Z1826,Z2797⟩,⟨⟨(R Z575 u108 108),Z4046,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1389,(R u57 Z2076 57),(R u57 Z3014 57)⟩,⟨⟨(R u1 Z795 1),Z4139,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1516,Z2401,Z3264⟩,⟨Z981,Z1623,(R (R Z2642 u113 113) u123 123),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3912,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1032,(R u65 Z1673 65),Z2663⟩,⟨⟨Z450,Z3990,Z450,Z450⟩,Z1280,(R Z1901 u69 69),Z2844⟩,⟨⟨(R u6 Z650 6),Z4071,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1413,Z2214,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨Z880,Z1540,(R u112 Z2475 112),Z3317⟩⟩,⟨⟨⟨Z188,Z3934,Z188,Z188⟩,(R u6 Z1073 6),Z1742,(R Z2695 u120 120)⟩,⟨⟨Z495,Z4012,Z495,Z495⟩,Z1339,(R u70 Z1950 70),(R (R u56 Z2883 56) u184 184)⟩,⟨⟨(R u7 Z697 7),Z4092,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1450 u61 61) u157 157),Z2291,Z3171⟩,⟨Z916,Z1564,(R u57 Z2505 57),Z3390⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3952,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1127 7),Z1794,Z2760⟩,⟨⟨Z528,Z4031,Z528,Z528⟩,Z1377,(R u71 Z2003 71),(R u57 Z2951 57)⟩,⟨⟨Z739,Z4123,Z739,Z739⟩,Z1496,(R u112 (R u106 Z2367 106) 112),(R (R Z3234 u61 61) u191 191)⟩,⟨Z950,Z1585,Z2594,Z3602⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3974,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u56 Z1178 56),Z1838,(R Z2803 u120 120)⟩,⟨⟨(R Z579 u108 108),Z4050,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1393,(R u57 Z2083 57),Z3058⟩,⟨⟨(R u65 Z821 65),Z4151,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1520,(R u112 Z2411 112),(R u56 Z3269 56)⟩,⟨Z990,Z1628,Z2647,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479041 ok2479041)
