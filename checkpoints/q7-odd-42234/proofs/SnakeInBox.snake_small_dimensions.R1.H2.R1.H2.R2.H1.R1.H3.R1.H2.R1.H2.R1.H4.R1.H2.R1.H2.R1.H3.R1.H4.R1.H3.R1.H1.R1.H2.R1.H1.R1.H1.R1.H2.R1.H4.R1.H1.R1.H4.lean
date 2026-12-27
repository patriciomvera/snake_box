import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 132507057823949) (lf 155653) (lf 155653)) (node (lf 270361) (lf 3440973) (lf 270361) (lf 270361)) (node (lf 103916399648939) (lf 16913301604) (lf 103916399648939) (lf 103916399648939)) (lf 48934106488855)) (node (node (lf 1433745) (lf 16175177961) (lf 1433745) (lf 1433745)) (node (lf 12416508041) (lf 3441009) (lf 12416508041) (lf 12416508041)) (lf 4094107681) (lf 6241820749)) (node (node (lf 30238247673875) (lf 3416479) (lf 30238247673875) (lf 30238247673875)) (node (lf 1433647) (lf 12080021511) (lf 1433647) (lf 1433647)) (lf 15638143175) (lf 6913024035)) (node (node (lf 10404369013426501148690) (lf 3244331) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 103915996995749) (lf 16644243480) (lf 103915996995749) (lf 103915996995749)) (lf 1695823) (lf 15638257893))) (node (node (node (lf 1089541) (lf 62129856897103) (lf 1089541) (lf 1089541)) (node (lf 15235063971) (lf 3473751) (lf 15235063971) (lf 15235063971)) (node (lf 4094124061) (lf 17047715966) (lf 4094124061) (lf 4094124061)) (lf 1777753)) (node (node (lf 1450129) (lf 1851570) (lf 1450129) (lf 1450129)) (node (lf 32438747504683) (lf 3359103) (lf 32438747504683) (lf 32438747504683)) (lf 13624713411) (lf 6376087639)) (node (node (lf 118208171548823) (lf 3326221) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819226795) (lf 15704342535) (lf 12819226795) (lf 12819226795)) (lf 1663051) (lf 55531981545509)) (node (node (lf 4093878299) (lf 3391797) (lf 4093878299) (lf 4093878299)) (node (lf 11437260579666835947542) (lf 116560447045686) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 13893198023) (lf 2040041))) (node (node (node (lf 1368199) (lf 132507192058031) (lf 1368199) (lf 1368199)) (node (lf 15369281699) (lf 3473761) (lf 15369281699) (lf 15369281699)) (lf 4228341815) (lf 1117012018962530456)) (node (node (lf 12013723795) (lf 16980484285) (lf 12013723795) (lf 12013723795)) (node (lf 129205167038635) (lf 10201636888) (lf 129205167038635) (lf 129205167038635)) (lf 117111747289283) (lf 140202699612375)) (node (node (lf 48932092846103) (lf 3211543) (lf 48932092846103) (lf 48932092846103)) (node (lf 3959857203) (lf 12482723857) (lf 3959857203) (lf 3959857203)) (lf 129207314784459) (lf 1062977070778040516)) (node (node (lf 14832607389) (lf 3506491) (lf 14832607389) (lf 14832607389)) (node (lf 1515577) (lf 131953878499386) (lf 1515577) (lf 1515577)) (lf 6107603027) (lf 130307900334283))) (node (node (node (lf 1417361) (lf 62129856946225) (lf 1417361) (lf 1417361)) (node (lf 11745419427) (lf 3211625) (lf 11745419427) (lf 11745419427)) (lf 140200551866551) (lf 104576584825607806998102042)) (node (node (lf 99516071190675) (lf 17114800369) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315267629) (lf 15436128358) (lf 7315267629) (lf 7315267629)) (lf 14430036163) (lf 6241853521)) (node (node (lf 7969822190145161576596) (lf 3522845) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12550824099) (lf 2031633) (lf 12550824099) (lf 12550824099)) (lf 7315529805) (lf 131407143526599)) (node (node (lf 12819112095) (lf 3490115) (lf 12819112095) (lf 12819112095)) (node (lf 1116994424628740248) (lf 128657222615126) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 102762974726248130400632900) (lf 59930565189709)))) (node (node (node (node (lf 548899) (lf 139104127590605) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 3244369) (lf 1335331) (lf 1335331)) (node (lf 105015911276699) (lf 16644882534) (lf 105015911276699) (lf 105015911276699)) (lf 12617996333166656897046)) (node (node (lf 1695879) (lf 1007733) (lf 1695879) (lf 1695879)) (node (lf 12416491657) (lf 3359091) (lf 12416491657) (lf 12416491657)) (lf 1441185969645944864) (lf 139103053766869)) (node (node (lf 47832447000599) (lf 3547567) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449485359) (lf 12482723847) (lf 7449485359) (lf 7449485359)) (lf 15638077637) (lf 15772459235)) (node (node (lf 120407060603027) (lf 3440941) (lf 120407060603027) (lf 120407060603027)) (node (lf 103915996881045) (lf 102266661453876) (lf 103915996881045) (lf 103915996881045)) (lf 7449747535) (lf 16712016103))) (node (node (node (lf 565253) (lf 69826438324327) (lf 565253) (lf 565253)) (node (lf 12013887651) (lf 3359067) (lf 12013887651) (lf 12013887651)) (lf 11658617006051033448476) (lf 5973385241)) (node (node (lf 1812111379) (lf 16712016089) (lf 1812111379) (lf 1812111379)) (node (lf 58827831877675) (lf 3473791) (lf 58827831877675) (lf 58827831877675)) (lf 15235375299) (lf 6376054863)) (node (node (lf 118209782145171) (lf 3260687) (lf 118209782145171) (lf 118209782145171)) (node (lf 16040583343) (lf 2031623) (lf 16040583343) (lf 16040583343)) (lf 58829979623499) (lf 107598678076773038304280612)) (node (node (lf 4093878293) (lf 3522869) (lf 4093878293) (lf 4093878293)) (node (lf 101717107957927) (lf 126456051843126) (lf 101717107957927) (lf 101717107957927)) (lf 16040714439) (lf 67627280850987))) (node (node (node (lf 1253513) (lf 140203773485263) (lf 1253513) (lf 1253513)) (node (lf 12148121765) (lf 3375461) (lf 12148121765) (lf 12148121765)) (lf 4228309039) (lf 51133398278171)) (node (node (lf 29138736029715) (lf 1720444884832075870) (lf 29138736029715) (lf 29138736029715)) (node (lf 129205167022243) (lf 12214902838) (lf 129205167022243) (lf 129205167022243)) (lf 15369609413) (lf 140202699579599)) (node (node (lf 84628054252196339615170568) (lf 3408153) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3691405347) (lf 14362001425) (lf 3691405347) (lf 3691405347)) (lf 129207314768067) (lf 1062977070777794724)) (node (node (lf 2214846487) (lf 3309887) (lf 2214846487) (lf 2214846487)) (node (lf 3825639449) (lf 117661971955796) (lf 3825639449) (lf 3825639449)) (lf 5839151171) (lf 131407411962027))) (node (node (node (lf 1679493) (lf 62129722695761) (lf 1679493) (lf 1679493)) (node (lf 15503581351) (lf 3391851) (lf 15503581351) (lf 15503581351)) (lf 140200551833759) (lf 122610245001371)) (node (node (lf 117110136283283) (lf 17047716080) (lf 117110136283283) (lf 117110136283283)) (node (lf 90673421238059478307651620) (lf 16107217008) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 15503909063) (lf 1585318752055656528)) (node (node (lf 1269787) (lf 3522851) (lf 1269787) (lf 1269787)) (node (lf 31339638579237) (lf 17046683665) (lf 31339638579237) (lf 31339638579237)) (lf 100344827939109294114947140) (lf 1071984270166999206)) (node (node (lf 14966579355) (lf 3293509) (lf 14966579355) (lf 14966579355)) (node (lf 67624059232283) (lf 139652339056726) (lf 67624059232283) (lf 67624059232283)) (lf 102762974726246480931749908) (lf 13429720636300764741676)))) (node (node (node (node (lf 1597573) (lf 9298226494919463764140) (lf 1597573) (lf 1597573)) (node (lf 3422871587) (lf 3391829) (lf 3422871587) (lf 3422871587)) (node (lf 855787295844221098) (lf 16644915306) (lf 855787295844221098) (lf 855787295844221098)) (lf 122610110881991)) (node (node (lf 927837191354318982) (lf 1007715) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15637880969) (lf 3506547) (lf 15637880969) (lf 15637880969)) (lf 4765294659) (lf 139103053717709)) (node (node (lf 47832447049751) (lf 3227913) (lf 47832447049751) (lf 47832447049751)) (node (lf 7449468967) (lf 14362001415) (lf 7449468967) (lf 7449468967)) (lf 15637979273) (lf 15504007363)) (node (node (lf 120409073901723) (lf 3522863) (lf 120409073901723) (lf 120409073901723)) (node (lf 846776247694688404) (lf 125356405981236) (lf 846776247694688404) (lf 846776247694688404)) (lf 6375989319) (lf 16175145189))) (node (node (node (lf 1613957) (lf 69826438324271) (lf 1613957) (lf 1613957)) (node (lf 29140078338083) (lf 3539291) (lf 29140078338083) (lf 29140078338083)) (lf 139100906021037) (lf 119311441764505)) (node (node (lf 5570224147) (lf 8523833451) (lf 5570224147) (lf 5570224147)) (node (lf 10994520702001000833058) (lf 1105925) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55530505150531) (lf 8523603999)) (node (node (lf 7896026202252887867526) (lf 3424531) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7583703085) (lf 17046683655) (lf 7583703085) (lf 7583703085)) (lf 58829979607107) (lf 107598678076773038304034852)) (node (node (lf 10805813403) (lf 3473719) (lf 10805813403) (lf 10805813403)) (node (lf 101717107859607) (lf 16912924726) (lf 101717107859607) (lf 101717107859607)) (lf 7583965263) (lf 109412288176133265261609034))) (node (node (node (lf 237573) (lf 9372026984762366017742) (lf 237573) (lf 237573)) (node (lf 8412526040113556504708) (lf 3506533) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8523341855) (lf 52232909840411)) (node (node (lf 46732801122323) (lf 1720444884026638398) (lf 46732801122323) (lf 46732801122323)) (node (lf 1053944578930204834) (lf 14228168788) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1630279) (lf 1144036915530088606)) (node (node (lf 101715094462613) (lf 3522841) (lf 101715094462613) (lf 101715094462613)) (node (lf 92484965266054652776169490) (lf 15301640209) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1053962173263995074) (lf 57731273252903)) (node (node (lf 4228112411) (lf 3440961) (lf 4228112411) (lf 4228112411)) (node (lf 136901614297269) (lf 128657088397396) (lf 136901614297269) (lf 136901614297269)) (lf 1744981) (lf 1071986469458690218))) (node (node (node (lf 918828892453732484) (lf 13577312605488510992464) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 127005875298467) (lf 3539307) (lf 127005875298467) (lf 127005875298467)) (lf 1144019321196232862) (lf 120960977551514)) (node (node (lf 117110136348821) (lf 3187075) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906218155) (lf 2064517) (lf 15906218155) (lf 15906218155)) (lf 127008023109831) (lf 1585317652275527712)) (node (node (lf 50029725442067) (lf 3326245) (lf 50029725442067) (lf 50029725442067)) (node (lf 29140480991253) (lf 102264782405656) (lf 29140480991253) (lf 29140480991253)) (lf 15906480331) (lf 1908841)) (node (node (lf 8191210140627843104918) (lf 3227975) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 94905178124558541550665770) (lf 131956025983066) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 119311307415701) (lf 132507057873101)))) (node (node (node (node (lf 1335443) (lf 69826572574827) (lf 1335443) (lf 1335443)) (node (lf 87650737709102135901454371) (lf 3539285) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 855786745484361882) (lf 16913399920) (lf 855786745484361882) (lf 855786745484361882)) (lf 122060287959190)) (node (node (lf 401425) (lf 811059) (lf 401425) (lf 401425)) (node (lf 1044936279761125512) (lf 3187075) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 6644359235) (lf 1135028616763703452)) (node (node (lf 87421443301523) (lf 3195149) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879702695) (lf 15301640199) (lf 11879702695) (lf 11879702695)) (lf 1044949476048404616) (lf 8634112179769926238370)) (node (node (lf 981886983818403986) (lf 3309873) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 30239992635415) (lf 16644472884) (lf 30239992635415) (lf 30239992635415)) (lf 14027448523) (lf 1908965))) (node (node (node (lf 319495) (lf 132507192090855) (lf 319495) (lf 319495)) (node (lf 10773132750418740527108) (lf 3318163) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 851282596235411612) (lf 16711885013)) (node (node (lf 10134659219) (lf 8255266875) (lf 10134659219) (lf 10134659219)) (node (lf 102816082665643) (lf 1187845) (lf 102816082665643) (lf 102816082665643)) (lf 11953940561512599404548) (lf 69825364451359)) (node (node (lf 18143619768341) (lf 3227925) (lf 18143619768341) (lf 18143619768341)) (node (lf 16174686381) (lf 12080021521) (lf 16174686381) (lf 16174686381)) (lf 120410416455883) (lf 125909316706469)) (node (node (lf 10805813397) (lf 3359035) (lf 10805813397) (lf 10805813397)) (node (lf 855785096552530070) (lf 119859250413626) (lf 855785096552530070) (lf 855785096552530070)) (lf 132505178595533) (lf 109412288167125515646877738))) (node (node (node (lf 630813) (lf 9372026984762097385646) (lf 630813) (lf 630813)) (node (lf 56628540137507) (lf 3424615) (lf 56628540137507) (lf 56628540137507)) (lf 69823216672799) (lf 104575551798932480008470554)) (node (node (lf 46732801187861) (lf 17114587327) (lf 46732801187861) (lf 46732801187861)) (node (lf 3020251173) (lf 14630821978) (lf 3020251173) (lf 3020251173)) (lf 56630687948871) (lf 6376103969)) (node (node (lf 119307280490633) (lf 3277083) (lf 119307280490633) (lf 119307280490633)) (node (lf 12148170899) (lf 15704342545) (lf 12148170899) (lf 12148170899)) (lf 5167996997) (lf 108202919607636519910162470)) (node (node (lf 6375858207) (lf 3547567) (lf 6375858207) (lf 6375858207)) (node (lf 12416622745) (lf 139652204838996) (lf 12416622745) (lf 12416622745)) (lf 51132995624981) (lf 1941613))) (node (node (node (lf 385055) (lf 13577312604388730732592) (lf 385055) (lf 385055)) (node (lf 12416508069) (lf 3285391) (lf 12416508069) (lf 12416508069)) (lf 4228325425) (lf 6241869901)) (node (node (lf 7822230220957683957892) (lf 3260675) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12684992677) (lf 1105937) (lf 12684992677) (lf 12684992677)) (lf 15637995717) (lf 6778806339)) (node (node (lf 50031738707987) (lf 3260711) (lf 50031738707987) (lf 50031738707987)) (node (lf 93091568007182266614972436) (lf 125354526933016) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 14832738501) (lf 197919610052708)) (node (node (lf 270367) (lf 3244363) (lf 270367) (lf 270367)) (node (lf 94905178124557991190806554) (lf 126459138850916) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 118761551593620) (lf 130307900350637))))) (node (node (node (node (node (lf 286725) (lf 132507057823917) (lf 286725) (lf 286725)) (node (lf 88521290514576) (lf 3490127) (lf 88521290514576) (lf 88521290514576)) (node (lf 103916399648923) (lf 139653278580836) (lf 103916399648923) (lf 103916399648923)) (lf 52232641372183)) (node (node (lf 1695889) (lf 16175177937) (lf 1695889) (lf 1695889)) (node (lf 15637880999) (lf 3457393) (lf 15637880999) (lf 15637880999)) (lf 4094042145) (lf 6241820701)) (node (node (lf 47830433718291) (lf 3449251) (lf 47830433718291) (lf 47830433718291)) (node (lf 3288719403) (lf 12080701492) (lf 3288719403) (lf 3288719403)) (lf 14564253833) (lf 7181459523)) (node (node (lf 102815008792731) (lf 3260715) (lf 102815008792731) (lf 102815008792731)) (node (lf 103915996995733) (lf 16912678936) (lf 103915996995733) (lf 103915996995733)) (lf 5436465227) (lf 136905372803303))) (node (node (node (lf 73733) (lf 62129856897071) (lf 73733) (lf 73733)) (node (lf 11476983971) (lf 3490135) (lf 11476983971) (lf 11476983971)) (lf 33539064504349) (lf 5973401685)) (node (node (lf 1712273) (lf 7852564565) (lf 1712273) (lf 1712273)) (node (lf 58827026571307) (lf 3383707) (lf 58827026571307) (lf 58827026571307)) (lf 15235326147) (lf 6376087631)) (node (node (lf 118209782161559) (lf 3162383) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040452267) (lf 15704580202) (lf 16040452267) (lf 16040452267)) (lf 50033081294923) (lf 59930430971941)) (node (node (lf 6241361947) (lf 3424565) (lf 6241361947) (lf 6241361947)) (node (lf 11437233557518980268054) (lf 117659958689846) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14966972619) (lf 1925227))) (node (node (node (lf 1630343) (lf 140203773485287) (lf 1630343) (lf 1630343)) (node (lf 99517413499043) (lf 3490145) (lf 99517413499043) (lf 99517413499043)) (lf 4228341807) (lf 1794139)) (node (node (lf 12013756563) (lf 16980353213) (lf 12013756563) (lf 12013756563)) (node (lf 102816082649251) (lf 12080021509) (lf 102816082649251) (lf 102816082649251)) (lf 125907840311491) (lf 122610245099679)) (node (node (lf 84626873552489231146975240) (lf 3227927) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3557187619) (lf 12483436602) (lf 3557187619) (lf 3557187619)) (lf 120410416439491) (lf 1062977070778040484)) (node (node (lf 8117414157133615939732) (lf 3522875) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 3825655861) (lf 16644522042) (lf 3825655861) (lf 3825655861)) (lf 5704933443) (lf 130307900334251))) (node (node (node (lf 1679505) (lf 62129856913489) (lf 1679505) (lf 1679505)) (node (lf 12282290339) (lf 3309929) (lf 12282290339) (lf 12282290339)) (lf 140200551866543) (lf 122610379350219)) (node (node (lf 117108257235091) (lf 16980582641) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094009381) (lf 15704342533) (lf 4094009381) (lf 4094009381)) (lf 15503777987) (lf 6241853473)) (node (node (lf 7969822186296669536392) (lf 3408159) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12550824083) (lf 2031761) (lf 12550824083) (lf 12550824083)) (lf 6241755205) (lf 127008828350631)) (node (node (lf 14966595743) (lf 3178821) (lf 14966595743) (lf 14966595743)) (node (lf 1531963) (lf 131955757547606) (lf 1531963) (lf 1531963)) (lf 102762089264516544363790356) (lf 59930565189677)))) (node (node (node (node (lf 9518817198302440767492) (lf 139104127590573) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 2617548835) (lf 3293521) (lf 2617548835) (lf 2617548835)) (node (lf 105015911211163) (lf 16913317990) (lf 105015911211163) (lf 105015911211163)) (lf 12617969311018801217558)) (node (node (lf 1433759) (lf 958563) (lf 1433759) (lf 1433759)) (node (lf 15637880997) (lf 3391859) (lf 15637880997) (lf 15637880997)) (lf 1441185969377509408) (lf 121510733455517)) (node (node (lf 30238650327059) (lf 3383707) (lf 30238650327059) (lf 30238650327059)) (node (lf 3154468903) (lf 12483354682) (lf 3154468903) (lf 3154468903)) (lf 14027366537) (lf 15369789635)) (node (node (lf 120409073885339) (lf 3522861) (lf 120409073885339) (lf 120409073885339)) (node (lf 846777897163571364) (lf 116560312827956) (lf 846777897163571364) (lf 846777897163571364)) (lf 5302214727) (lf 16712016103))) (node (node (node (lf 1122437) (lf 61030076833871) (lf 1122437) (lf 1122437)) (node (lf 15235113123) (lf 3391835) (lf 15235113123) (lf 15235113123)) (lf 103916399665325) (lf 1549287205854937112)) (node (node (lf 3422724115) (lf 16712016057) (lf 3422724115) (lf 3422724115)) (node (lf 58827026554915) (lf 3506559) (lf 58827026554915) (lf 58827026554915)) (lf 1017924579749298371) (lf 8523604055)) (node (node (lf 118209782210711) (lf 3293455) (lf 118209782210711) (lf 118209782210711)) (node (lf 8781505959783715651750) (lf 2031751) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 50033081278531) (lf 107598382910851810972958756)) (node (node (lf 6241361941) (lf 3359031) (lf 6241361941) (lf 6241361941)) (node (lf 101717107957911) (lf 128655075131446) (lf 101717107957911) (lf 101717107957911)) (lf 16040845519) (lf 59930564976683))) (node (node (node (lf 237585) (lf 140203773485231) (lf 237585) (lf 237585)) (node (lf 15369347237) (lf 3391845) (lf 15369347237) (lf 15369347237)) (lf 4228309023) (lf 67626206978123)) (node (node (lf 46730922074131) (lf 1720444884832075838) (lf 46730922074131) (lf 46730922074131)) (node (lf 837765199746654370) (lf 12482723845) (lf 837765199746654370) (lf 837765199746654370)) (lf 15369674949) (lf 140202699579551)) (node (node (lf 84628054252200188107210760) (lf 3424537) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 3691405331) (lf 14362484822) (lf 3691405331) (lf 3691405331)) (lf 981897982156300482) (lf 1892455)) (node (node (lf 4228128799) (lf 3350935) (lf 4228128799) (lf 4228128799)) (node (lf 1405154423445291032) (lf 119860995244116) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 5839151123) (lf 131407411765419))) (node (node (node (lf 1417373) (lf 62129722695729) (lf 1417373) (lf 1417373)) (node (lf 15503646887) (lf 3441003) (lf 15503646887) (lf 15503646887)) (lf 860289795624386718) (lf 122060556427466)) (node (node (lf 99516339658901) (lf 17047683312) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879686315) (lf 2031621) (lf 11879686315) (lf 11879686315)) (lf 118211393151171) (lf 1585318752055656480)) (node (node (lf 32437673631771) (lf 3178789) (lf 32437673631771) (lf 32437673631771)) (node (lf 31339638579221) (lf 17046839422) (lf 31339638579221) (lf 31339638579221)) (lf 14027432139) (lf 1044962122311188646)) (node (node (lf 12819095703) (lf 3342661) (lf 12819095703) (lf 12819095703)) (node (lf 34638576115739) (lf 125358956118106) (lf 34638576115739) (lf 34638576115739)) (lf 102762974726248130400518164) (lf 13429734148748914294828)))) (node (node (node (node (lf 1204359) (lf 9298240007367613317292) (lf 1204359) (lf 1204359)) (node (lf 6644097059) (lf 3424597) (lf 6644097059) (lf 6644097059)) (node (lf 855787295844221082) (lf 16913350762) (lf 855787295844221082) (lf 855787295844221082)) (lf 122610110881943)) (node (node (lf 1187857) (lf 1007699) (lf 1187857) (lf 1187857)) (node (lf 828759099600830600) (lf 3539315) (lf 828759099600830600) (lf 828759099600830600)) (lf 5033730115) (lf 139103053717661)) (node (node (lf 84022336846697872777953286) (lf 3293449) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7449600047) (lf 14362402902) (lf 7449600047) (lf 7449600047)) (lf 14564335753) (lf 15504007331)) (node (node (lf 120409073868947) (lf 3178801) (lf 120409073868947) (lf 120409073868947)) (node (lf 846777897163456660) (lf 126455917625396) (lf 846777897163456660) (lf 846777897163456660)) (lf 7449731143) (lf 16175145189))) (node (node (node (lf 1105927) (lf 69826438291535) (lf 1105927) (lf 1105927)) (node (lf 55528357404707) (lf 3178845) (lf 55528357404707) (lf 55528357404707)) (lf 139100906021021) (lf 16711885015)) (node (node (lf 3422773267) (lf 8523833435) (lf 3422773267) (lf 3422773267)) (node (lf 10994736874783114616866) (lf 1089543) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55531042021443) (lf 52232909938767)) (node (node (lf 7896026205551489900678) (lf 3522835) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11216124826914795126800) (lf 17046757502) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 12175256455500821782594) (lf 128108474425541)) (node (node (lf 10537361557) (lf 3506487) (lf 10537361557) (lf 10537361557)) (node (lf 105015642841239) (lf 139650191573046) (lf 105015642841239) (lf 105015642841239)) (lf 7583965261) (lf 109412288176133265261609002))) (node (node (node (lf 368645) (lf 9372026984762366017710) (lf 368645) (lf 368645)) (node (lf 1368103) (lf 3539301) (lf 1368103) (lf 1368103)) (lf 69823216705591) (lf 67626341195803)) (node (node (lf 29139004497941) (lf 14093884496544365527102) (lf 29139004497941) (lf 29139004497941)) (node (lf 1053944579064422562) (lf 14362001413) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 47834057990211) (lf 1144036915530023070)) (node (node (lf 101715094462601) (lf 3162395) (lf 101715094462601) (lf 101715094462601)) (node (lf 12282405043) (lf 15302008932) (lf 12282405043) (lf 12282405043)) (lf 1053962173398212802) (lf 61029808365607)) (node (node (lf 6375596059) (lf 3473729) (lf 6375596059) (lf 6375596059)) (node (lf 12416639129) (lf 131955623329876) (lf 12416639129) (lf 12416639129)) (lf 48933972369477) (lf 1071986469458493610))) (node (node (node (lf 253969) (lf 13577312605488510992432) (lf 253969) (lf 253969)) (node (lf 127005875364007) (lf 3178861) (lf 127005875364007) (lf 127005875364007)) (lf 1144019320927797406) (lf 122060489179290)) (node (node (lf 6641530511650192507012) (lf 3195139) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879686309) (lf 17046683653) (lf 11879686309) (lf 11879686309)) (lf 8486466157489704943750) (lf 1859683)) (node (node (lf 50031738724379) (lf 3162407) (lf 50031738724379) (lf 50031738724379)) (node (lf 93089501971846011145191444) (lf 116558433779736) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 14027432133) (lf 62129454243941)) (node (node (lf 1318945) (lf 3342663) (lf 1318945) (lf 1318945)) (node (lf 94905178124558541550665754) (lf 16644784218) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 121510330671253) (lf 132507057873069)))) (node (node (node (node (lf 1597587) (lf 62129856929871) (lf 1597587) (lf 1597587)) (node (lf 11208532131) (lf 3359063) (lf 11208532131) (lf 11208532131)) (node (lf 1548349) (lf 139654083887216) (lf 1548349) (lf 1548349)) (lf 118761685827734)) (node (node (lf 663569) (lf 679987) (lf 663569) (lf 663569)) (node (lf 1044936280432230536) (lf 3219847) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 6644392003) (lf 1135028616763637916)) (node (node (lf 100615582834835) (lf 3244301) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819243183) (lf 15301927012) (lf 12819243183) (lf 12819243183)) (lf 1044953874094915720) (lf 1876069)) (node (node (lf 1286173) (lf 3227955) (lf 1286173) (lf 1286173)) (node (lf 34638307581975) (lf 16912908340) (lf 34638307581975) (lf 34638307581975)) (lf 14027448519) (lf 16712081641))) (node (node (node (lf 581639) (lf 132507192090831) (lf 581639) (lf 581639)) (node (lf 10773348923200854310916) (lf 3375457) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1135011022429847708) (lf 14564368537)) (node (node (lf 10403094675) (lf 8255135803) (lf 10403094675) (lf 10403094675)) (node (lf 129204361732267) (lf 1089553) (lf 129204361732267) (lf 129204361732267)) (lf 13758931139) (lf 69825364418639)) (node (node (lf 31337759301653) (lf 3277077) (lf 31337759301653) (lf 31337759301653)) (node (lf 1080961229026328720) (lf 12080783412) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 129206509478091) (lf 130307766132933)) (node (node (lf 14832378013) (lf 3391803) (lf 14832378013) (lf 14832378013)) (node (lf 828762948696850582) (lf 125356808634426) (lf 828762948696850582) (lf 828762948696850582)) (lf 16174948557) (lf 109412288176132714901618730))) (node (node (node (lf 630829) (lf 9372022478413690945710) (lf 630829) (lf 630829)) (node (lf 56628540203047) (lf 3457383) (lf 56628540203047) (lf 56628540203047)) (lf 96114251522628260181950494) (lf 104576584825608357357961242)) (node (node (lf 83417800140907063963435012) (lf 140203706269886) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7315234859) (lf 15301640197) (lf 7315234859) (lf 7315234859)) (lf 12027664488512300269574) (lf 6376071249)) (node (node (lf 119309428007061) (lf 3391773) (lf 119309428007061) (lf 119309428007061)) (node (lf 12550856883) (lf 15704662122) (lf 12550856883) (lf 12550856883)) (lf 7315497035) (lf 13208337187768711561254)) (node (node (lf 86441664369572614550798358) (lf 3391811) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16711622837) (lf 119861129461846) (lf 16711622837) (lf 16711622837)) (lf 51133264076821) (lf 62129722712165))) (node (node (node (lf 647215) (lf 16175194349) (lf 647215) (lf 647215)) (node (lf 11208532105) (lf 3342703) (lf 11208532105) (lf 11208532105)) (lf 4228325409) (lf 6241869853)) (node (node (lf 7822230220957885309060) (lf 3293443) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 15906218149) (lf 1187975) (lf 15906218149) (lf 15906218149)) (lf 13356277897) (lf 6778806307)) (node (node (lf 10404224882845128286226) (lf 3309863) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 93091568025196665124454420) (lf 126454038577176) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 15906480325) (lf 132506789404901)) (node (node (lf 2214830105) (lf 3260747) (lf 2214830105) (lf 2214830105)) (node (lf 105016045559987) (lf 128658162139236) (lf 105016045559987) (lf 105016045559987)) (lf 120960574849172) (lf 139104127639757))))) (node (node (node (node (node (lf 286739) (lf 139104396091597) (lf 286739) (lf 286739)) (node (lf 88521290481808) (lf 3178833) (lf 88521290481808) (lf 88521290481808)) (node (lf 103916399583387) (lf 128658296356966) (lf 103916399583387) (lf 103916399583387)) (lf 12617996333166656897094)) (node (node (lf 1302663) (lf 16175145137) (lf 1302663) (lf 1302663)) (node (lf 12416589989) (lf 3482023) (lf 12416589989) (lf 12416589989)) (lf 1441185969646010416) (lf 12839352759550854397980)) (node (node (lf 30238650343447) (lf 3482023) (lf 30238650343447) (lf 30238650343447)) (node (lf 3288719399) (lf 12214255623) (lf 3288719399) (lf 3288719399)) (lf 15637995657) (lf 7181459491)) (node (node (lf 120407194837147) (lf 3309867) (lf 120407194837147) (lf 120407194837147)) (node (lf 99517816152213) (lf 139648178307096) (lf 99517816152213) (lf 99517816152213)) (lf 5436465223) (lf 16175145191))) (node (node (node (lf 172037) (lf 69826572574799) (lf 172037) (lf 172037)) (node (lf 12013854883) (lf 3539287) (lf 12013854883) (lf 12013854883)) (lf 4094074925) (lf 48934106603545)) (node (node (lf 1204243) (lf 7852564533) (lf 1204243) (lf 1204243)) (node (lf 32438613270563) (lf 3408255) (lf 32438613270563) (lf 32438613270563)) (lf 13624729795) (lf 8523604059)) (node (node (lf 100615985488019) (lf 3211535) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819226791) (lf 16107044871) (lf 12819226791) (lf 12819226791)) (lf 50032947060803) (lf 59930162274341)) (node (node (lf 2214830101) (lf 3473717) (lf 2214830101) (lf 2214830101)) (node (lf 11437260579666835849238) (lf 119858981978166) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 16040714443) (lf 61030211084363))) (node (node (node (lf 1122313) (lf 131407411994831) (lf 1122313) (lf 1122313)) (node (lf 125905692565667) (lf 3514795) (lf 125905692565667) (lf 125905692565667)) (lf 4228341791) (lf 52233044189259)) (node (node (lf 801725406134829203) (lf 139104060407996) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 129204361715875) (lf 12080685108) (lf 129204361715875) (lf 129204361715875)) (lf 125908377182403) (lf 140202699612367)) (node (node (lf 84628054144109948558278664) (lf 3277079) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 3557187603) (lf 14227767313) (lf 3557187603) (lf 3557187603)) (lf 129206509461699) (lf 1044961022799544484)) (node (node (lf 1302559) (lf 3178813) (lf 1302559) (lf 1302559)) (node (lf 31339772813337) (lf 16912957498) (lf 31339772813337) (lf 31339772813337)) (lf 5704933395) (lf 130307900137643))) (node (node (node (lf 1286277) (lf 62129856913457) (lf 1286277) (lf 1286277)) (node (lf 15503515811) (lf 3342697) (lf 15503515811) (lf 15503515811)) (lf 140200551866527) (lf 122610379350171)) (node (node (lf 99516339626131) (lf 139654890193136) (lf 99516339626131) (lf 99516339626131)) (node (lf 7315234853) (lf 15704563818) (lf 7315234853) (lf 7315234853)) (lf 14430101703) (lf 6241787937)) (node (node (lf 7969822190145161576584) (lf 3522847) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 6863008549520194945170) (lf 2064401) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 7315497029) (lf 131407143297191)) (node (node (lf 10671579287) (lf 3195205) (lf 10671579287) (lf 10671579287)) (node (lf 34638710399003) (lf 16644751446) (lf 34638710399003) (lf 34638710399003)) (lf 102762974726248130400632852) (lf 62129722662989)))) (node (node (node (node (lf 1204357) (lf 8855504637150434525356) (lf 1204357) (lf 1204357)) (node (lf 2885984291) (lf 3342673) (lf 2885984291) (lf 2885984291)) (node (lf 102816351084699) (lf 139653412798566) (lf 102816351084699) (lf 102816351084699)) (lf 12617996333166656798742)) (node (node (lf 1695903) (lf 958547) (lf 1695903) (lf 1695903)) (node (lf 12416589961) (lf 3424627) (lf 12416589961) (lf 12416589961)) (lf 1441184869865881632) (lf 139103053766861)) (node (node (lf 47830836371475) (lf 3178761) (lf 47830836371475) (lf 47830836371475)) (node (lf 7449468971) (lf 14227767303) (lf 7449468971) (lf 7449468971)) (lf 15638143173) (lf 15369789603)) (node (node (lf 102815008776339) (lf 3408175) (lf 102815008776339) (lf 102815008776339)) (node (lf 846777897163571348) (lf 117659824472116) (lf 846777897163571348) (lf 846777897163571348)) (lf 6375989323) (lf 1908967))) (node (node (node (lf 1220741) (lf 61030076833839) (lf 1220741) (lf 1220741)) (node (lf 8338730055520019054755) (lf 3440987) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 103916399665309) (lf 14564384981)) (node (node (lf 1812127763) (lf 16711884985) (lf 1812127763) (lf 1812127763)) (node (lf 58827831894059) (lf 3539327) (lf 58827831894059) (lf 58827831894059)) (lf 1613893) (lf 6376054815)) (node (node (lf 6715326495144419672198) (lf 3326223) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1450033) (lf 2064391) (lf 1450033) (lf 1450033)) (lf 58829174300739) (lf 107598678058756990325784612)) (node (node (lf 6241624093) (lf 3408183) (lf 6241624093) (lf 6241624093)) (node (lf 105015777091751) (lf 131953610063926) (lf 105015777091751) (lf 105015777091751)) (lf 8781650092566125297862) (lf 61030076801099))) (node (node (node (lf 368657) (lf 140203773452495) (lf 368657) (lf 368657)) (node (lf 15369412773) (lf 3424613) (lf 15369412773) (lf 15369412773)) (lf 8523341879) (lf 51133398212635)) (node (node (lf 29139004465171) (lf 1720444884831944766) (lf 29139004465171) (lf 29139004465171)) (node (lf 1053937981860438178) (lf 12483338298) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125908377247941) (lf 1144036915530088654)) (node (node (lf 84628054252200188107194376) (lf 3473689) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 3959840803) (lf 14630469649) (lf 3959840803) (lf 3959840803)) (lf 1053955576194228418) (lf 57731273482311)) (node (node (lf 6375612447) (lf 3375425) (lf 6375612447) (lf 6375612447)) (node (lf 12416639157) (lf 125358553464916) (lf 12416639157) (lf 12416639157)) (lf 6107586627) (lf 129207851638955))) (node (node (node (lf 1679517) (lf 62129722499121) (lf 1679517) (lf 1679517)) (node (lf 100617059360931) (lf 3457387) (lf 100617059360931) (lf 100617059360931)) (lf 1144019321196298414) (lf 122060556427418)) (node (node (lf 117108525703317) (lf 16913465584) (lf 117108525703317) (lf 117108525703317)) (node (lf 11611234469) (lf 2031749) (lf 11611234469) (lf 11611234469)) (lf 127007486173379) (lf 1585318752055590944)) (node (node (lf 50029859676187) (lf 3227941) (lf 50029859676187) (lf 50029859676187)) (node (lf 33538661834789) (lf 98966247473176) (lf 33538661834789) (lf 33538661834789)) (lf 13758980293) (lf 1071984270166769830)) (node (node (lf 14966579351) (lf 3162439) (lf 14966579351) (lf 14966579351)) (node (lf 67624193450011) (lf 126458467762266) (lf 67624193450011) (lf 67624193450011)) (lf 121510599237829) (lf 132507057873125)))) (node (node (node (node (lf 1335431) (lf 1957999) (lf 1335431) (lf 1335431)) (node (lf 3422904355) (lf 3473749) (lf 3422904355) (lf 3422904355)) (node (lf 855787295844155546) (lf 139653681234026) (lf 855787295844155546) (lf 855787295844155546)) (lf 122609976533143)) (node (node (lf 139273) (lf 1007667) (lf 139273) (lf 139273)) (node (lf 1044936280432230564) (lf 3252619) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 6644342851) (lf 1135028616763703500)) (node (node (lf 84023517438318590189256710) (lf 3326217) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 91277957943850287122169894) (lf 14630469639) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1044953874766020804) (lf 15772442819)) (node (node (lf 837756402579759250) (lf 3211569) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1499191) (lf 128654940913716) (lf 1499191) (lf 1499191)) (lf 7449862223) (lf 16712016101))) (node (node (node (lf 73735) (lf 69826438291503) (lf 73735) (lf 73735)) (node (lf 55528894275619) (lf 3277149) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971885) (lf 14564384921)) (node (node (lf 5570256915) (lf 8523833403) (lf 5570256915) (lf 5570256915)) (node (lf 10994736881380318609451) (lf 1106053) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 55531042086981) (lf 69825364451415)) (node (node (lf 7896026205551422750854) (lf 3178773) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11879702701) (lf 10200743953) (lf 11879702701) (lf 11879702701)) (lf 12175328513094859710530) (lf 130307497681093)) (node (node (lf 12684861595) (lf 3522871) (lf 12684861595) (lf 12684861595)) (node (lf 105015642742935) (lf 116560715481146) (lf 105015642742935) (lf 105015642742935)) (lf 12396716465226540220432) (lf 109411845445267746617638954))) (node (node (node (lf 630789) (lf 8855513644349823500462) (lf 630789) (lf 630789)) (node (lf 30239724199971) (lf 3359079) (lf 30239724199971) (lf 30239724199971)) (lf 69823216705583) (lf 50033349713947)) (node (node (lf 46731190542357) (lf 17114718431) (lf 46731190542357) (lf 46731190542357)) (node (lf 1417261) (lf 14362386518) (lf 1417261) (lf 1417261)) (lf 56630151012419) (lf 1144036915261587614)) (node (node (lf 119307280507017) (lf 3195163) (lf 119307280507017) (lf 119307280507017)) (node (lf 12550840499) (lf 15435874321) (lf 12550840499) (lf 12550840499)) (lf 1679437) (lf 13208364209916567371846)) (node (node (lf 4228112407) (lf 3506497) (lf 4228112407) (lf 4228112407)) (node (lf 16711622839) (lf 16644735060) (lf 16711622839) (lf 16711622839)) (lf 48933972369429) (lf 1062978719843958954))) (node (node (node (lf 385041) (lf 13577312605488510795824) (lf 385041) (lf 385041)) (node (lf 8486322024707295297670) (lf 3309933) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 4228358193) (lf 1810525)) (node (node (lf 7822122132367603810436) (lf 3219847) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12685025453) (lf 17046741118) (lf 12685025453) (lf 12685025453)) (lf 14027382981) (lf 6913040483)) (node (node (lf 50029859659795) (lf 3211559) (lf 50029859659795) (lf 50029859659795)) (node (lf 93091568025198314593337380) (lf 117657945423896) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 14832771277) (lf 197919140266084)) (node (node (lf 2214846489) (lf 3162443) (lf 2214846489) (lf 2214846489)) (node (lf 94905178124558541550600218) (lf 16913219674) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 120960776315076) (lf 139104127639781)))) (node (node (node (node (lf 1597603) (lf 62129856929839) (lf 1597603) (lf 1597603)) (node (lf 11476967587) (lf 3408215) (lf 11476967587) (lf 11476967587)) (node (lf 4094124085) (lf 2064632) (lf 4094124085) (lf 4094124085)) (lf 999917878962077846)) (node (node (lf 1187977) (lf 13651140117477859147826) (lf 1187977) (lf 1187977)) (node (lf 1044936280432214152) (lf 3277179) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 97322144410151951708749891) (lf 1135028616360984732)) (node (node (lf 118207768879251) (lf 3260685) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040468655) (lf 15435874311) (lf 16040468655) (lf 16040468655)) (lf 1044953874766020744) (lf 59930162520133)) (node (node (lf 2214830107) (lf 3277107) (lf 2214830107) (lf 2214830107)) (node (lf 93694038668630720082395158) (lf 139650057355316) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 14966989007) (lf 16712081641))) (node (node (node (lf 1122439) (lf 132507192090799) (lf 1122439) (lf 1122439)) (node (lf 11611185315) (lf 3408225) (lf 11611185315) (lf 11611185315)) (lf 1135011022027194524) (lf 136903762026649)) (node (node (lf 12013707411) (lf 13946306040904549089338) (lf 12013707411) (lf 12013707411)) (node (lf 102815948431523) (lf 1187973) (lf 102815948431523) (lf 102815948431523)) (lf 14295802051) (lf 69825364418591)) (node (node (lf 48929945346069) (lf 3326229) (lf 48929945346069) (lf 48929945346069)) (node (lf 1466419) (lf 12214255633) (lf 1466419) (lf 1466419)) (lf 120410282221763) (lf 128108474179749)) (node (node (lf 12684861589) (lf 3440955) (lf 12684861589) (lf 12684861589)) (node (lf 855785096552431766) (lf 126456320278586) (lf 855785096552431766) (lf 855785096552431766)) (lf 1080978823360118928) (lf 131407546245323))) (node (node (node (lf 9887797121271134814212) (lf 1974385) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10846928735012479320070) (lf 3506535) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 105015911309487) (lf 104576584825608357357895706)) (node (node (lf 83418980732527781374738436) (lf 17114833145) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288703013) (lf 15301910628) (lf 3288703013) (lf 3288703013)) (lf 12027736546106338197510) (lf 6376071201)) (node (node (lf 6789122479188201341064) (lf 3440925) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12282388643) (lf 16107044881) (lf 12282388643) (lf 12282388643)) (lf 5436448837) (lf 13208364209366475784230)) (node (node (lf 10805829787) (lf 3424579) (lf 10805829787) (lf 10805829787)) (node (lf 136901614280857) (lf 125358687682646) (lf 136901614280857) (lf 136901614280857)) (lf 51132995510293) (lf 62129722712141))) (node (node (node (lf 9961593105864873607174) (lf 16175194345) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15637733541) (lf 3375473) (lf 15637733541) (lf 15637733541)) (lf 4228259873) (lf 51133398294605)) (node (node (lf 1237015) (lf 3326211) (lf 1237015) (lf 1237015)) (node (lf 15906349229) (lf 10200743943) (lf 15906349229) (lf 15906349229)) (lf 15638077639) (lf 7181492323)) (node (node (lf 10404368998033204142098) (lf 3162411) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 93091568025198314593222676) (lf 128653061865496) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 15906611405) (lf 136904835916005)) (node (node (lf 2214830105) (lf 3342667) (lf 2214830105) (lf 2214830105)) (node (lf 105016045559979) (lf 131956697071716) (lf 105016045559979) (lf 105016045559979)) (lf 990910679573102740) (lf 139104127639725))))) (node (node (node (node (node (lf 548883) (lf 139104396091565) (lf 548883) (lf 548883)) (node (lf 88521156264080) (lf 3211601) (lf 88521156264080) (lf 88521156264080)) (node (lf 105015911276715) (lf 131956831289446) (lf 105015911276715) (lf 105015911276715)) (lf 103366625961301253300994070)) (node (node (lf 1433735) (lf 8892402629997261095088) (lf 1433735) (lf 1433735)) (node (lf 11879620745) (lf 3539313) (lf 11879620745) (lf 11879620745)) (lf 1441185969646010400) (lf 121510733455565)) (node (node (lf 47830836387863) (lf 3514795) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228259887) (lf 12214919222) (lf 4228259887) (lf 4228259887)) (lf 14564335813) (lf 15504023779)) (node (node (lf 102814874558611) (lf 3391789) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916265447573) (lf 100067638165556) (lf 103916265447573) (lf 103916265447573)) (lf 6376005711) (lf 16175145191))) (node (node (node (lf 303109) (lf 69826572574767) (lf 303109) (lf 303109)) (node (lf 15235080355) (lf 3227993) (lf 15235080355) (lf 15235080355)) (lf 4094074909) (lf 5973401625)) (node (node (lf 1543675923) (lf 7852433461) (lf 1543675923) (lf 1543675923)) (node (lf 58826892337187) (lf 3441023) (lf 58826892337187) (lf 58826892337187)) (lf 15235342531) (lf 6376087583)) (node (node (lf 118208171532435) (lf 3244303) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040452263) (lf 16107233392) (lf 16040452263) (lf 16040452263)) (lf 58829040083011) (lf 107598678076773038304280644)) (node (node (lf 6241394717) (lf 3506485) (lf 6241394717) (lf 6241394717)) (node (lf 11437260579116744491030) (lf 125356540198966) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14966972615) (lf 61030211084331))) (node (node (node (lf 1188959098322862084) (lf 131407411994799) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 125906229436579) (lf 3539297) (lf 125906229436579) (lf 125906229436579)) (lf 8523341883) (lf 51133398278219)) (node (node (lf 1220629) (lf 2089087) (lf 1220629) (lf 1220629)) (node (lf 129205167055019) (lf 12214255621) (lf 129205167055019) (lf 129205167055019)) (lf 14295867589) (lf 140202699612319)) (node (node (lf 84628054252200188107210772) (lf 3375385) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3959873587) (lf 14228267092) (lf 3959873587) (lf 3959873587)) (lf 129207314800843) (lf 1062975421309026468)) (node (node (lf 2214846491) (lf 3277117) (lf 2214846491) (lf 2214846491)) (node (lf 3825655833) (lf 139650460008506) (lf 3825655833) (lf 3825655833)) (lf 6107619411) (lf 131407411962059))) (node (node (node (lf 1417349) (lf 62129856716849) (lf 1417349) (lf 1417349)) (node (lf 12282355879) (lf 3359083) (lf 12282355879) (lf 12282355879)) (lf 140200551833775) (lf 121510733373595)) (node (node (lf 117108525670547) (lf 17047716088) (lf 117108525670547) (lf 117108525670547)) (node (lf 7315365933) (lf 16107044869) (lf 7315365933) (lf 7315365933)) (lf 15503843527) (lf 5973352481)) (node (node (lf 7969822190145161560200) (lf 3391779) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1482805) (lf 2064529) (lf 1482805) (lf 1482805)) (lf 7315628109) (lf 1071984270166999238)) (node (node (lf 12819095707) (lf 3227973) (lf 12819095707) (lf 12819095707)) (node (lf 33539064422427) (lf 16913186902) (lf 33539064422427) (lf 33539064422427)) (lf 102762974708232082422267924) (lf 62129722662957)))) (node (node (node (node (lf 1335429) (lf 9298240007368015970476) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 3375445) (lf 2886000675) (lf 2886000675)) (node (lf 7010609527555859234970) (lf 131957099724906) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 12617996332616565440534)) (node (node (lf 1695919) (lf 958515) (lf 1695919) (lf 1695919)) (node (lf 15637881009) (lf 3473779) (lf 15637881009) (lf 15637881009)) (lf 1597507) (lf 139103053766813)) (node (node (lf 47832446984211) (lf 3211529) (lf 47832446984211) (lf 47832446984211)) (node (lf 4228243495) (lf 14228185172) (lf 4228243495) (lf 4228243495)) (lf 14564237449) (lf 15772475619)) (node (node (lf 120407194820755) (lf 3457327) (lf 120407194820755) (lf 120407194820755)) (node (lf 828761849185206420) (lf 119858847760436) (lf 828761849185206420) (lf 828761849185206420)) (lf 7449731147) (lf 136905372803301))) (node (node (node (lf 1351813) (lf 69826438324303) (lf 1351813) (lf 1351813)) (node (lf 1351717) (lf 3490139) (lf 1351717) (lf 1351717)) (lf 139100906021045) (lf 136903762043093)) (node (node (lf 3422740499) (lf 136904768684216) (lf 3422740499) (lf 3422740499)) (node (lf 58827831861283) (lf 57349) (lf 58827831861283) (lf 58827831861283)) (lf 46734412128323) (lf 8523604047)) (node (node (lf 7895918115861830975622) (lf 3391763) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7583703087) (lf 2064519) (lf 7583703087) (lf 7583703087)) (lf 58829979639883) (lf 107598678076771388835266596)) (node (node (lf 85837127663781805736280084) (lf 3424567) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105015777091735) (lf 16644489270) (lf 105015777091735) (lf 105015777091735)) (lf 1712209) (lf 61030076604459))) (node (node (node (lf 630801) (lf 140203773452463) (lf 630801) (lf 630801)) (node (lf 125906229502117) (lf 3457381) (lf 125906229502117) (lf 125906229502117)) (lf 8523341871) (lf 52232909905947)) (node (node (lf 46731190509587) (lf 14093884496544365527102) (lf 46731190509587) (lf 46731190509587)) (node (lf 1053944579064430763) (lf 14227767301) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 8412670172895966150788) (lf 1004422578034032798)) (node (node (lf 84122774184073) (lf 3490073) (lf 84122774184073) (lf 84122774184073)) (node (lf 3959840787) (lf 14630920282) (lf 3959840787) (lf 3959840787)) (lf 1053962173398221003) (lf 57731273482279)) (node (node (lf 2080595991) (lf 3408193) (lf 2080595991) (lf 2080595991)) (node (lf 101717107974297) (lf 126458065109076) (lf 101717107974297) (lf 101717107974297)) (lf 6107586579) (lf 1071986469458690250))) (node (node (node (lf 1679533) (lf 62129454063665) (lf 1679533) (lf 1679533)) (node (lf 127005338427555) (lf 3506539) (lf 127005338427555) (lf 127005338427555)) (lf 1144019321196298398) (lf 999920078253801626)) (node (node (lf 117110136316053) (lf 3162371) (lf 117110136316053) (lf 117110136316053)) (node (lf 12684992683) (lf 2064389) (lf 12684992683) (lf 12684992683)) (lf 127008023044291) (lf 1585318751787155488)) (node (node (lf 32437539397651) (lf 3309861) (lf 32437539397651) (lf 32437539397651)) (node (lf 33538661834773) (lf 100065759117336) (lf 33538661834773) (lf 33538661834773)) (lf 14832738507) (lf 1071983720075411622)) (node (node (lf 14966841503) (lf 3211591) (lf 14966841503) (lf 14966841503)) (node (lf 94902964506261946789871642) (lf 128657491050586) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 121510599237781) (lf 139104396091627)))) (node (node (node (node (lf 1597575) (lf 62129856929895) (lf 1597575) (lf 1597575)) (node (lf 6644129827) (lf 3490133) (lf 6644129827) (lf 6644129827)) (node (lf 846779546229620890) (lf 16644964464) (lf 846779546229620890) (lf 846779546229620890)) (lf 122060287959238)) (node (node (lf 270353) (lf 811091) (lf 270353) (lf 270353)) (node (lf 1044931881714614408) (lf 3449251) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 5033746499) (lf 995415378645057692)) (node (node (lf 84023517546408279781031942) (lf 3178765) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11879702699) (lf 14630838362) (lf 11879702699) (lf 11879702699)) (lf 972891882010476680) (lf 15772442787)) (node (node (lf 981871590655615122) (lf 3244337) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 31339772698647) (lf 131953475846196) (lf 31339772698647) (lf 31339772698647)) (lf 100949364644900102929465414) (lf 16712016101))) (node (node (node (lf 188423) (lf 110621361574202983892762670) (lf 188423) (lf 188423)) (node (lf 55528894341157) (lf 3342685) (lf 55528894341157) (lf 55528894341157)) (lf 139100905971869) (lf 136903762043033)) (node (node (lf 82814444134824463330082835) (lf 8255266907) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 96218878664867) (lf 139269) (lf 96218878664867) (lf 96218878664867)) (lf 11953868503918561476612) (lf 52232909938719)) (node (node (lf 1253401) (lf 3195157) (lf 1253401) (lf 1253401)) (node (lf 16174686383) (lf 10201735192) (lf 16174686383) (lf 16174686383)) (lf 12175328519692063703115) (lf 130307497681061)) (node (node (lf 14832345243) (lf 3211577) (lf 14832345243) (lf 14832345243)) (node (lf 855785096552530086) (lf 117660227125306) (lf 855785096552530086) (lf 855785096552530086)) (lf 14027448525) (lf 109412288176133265261412394))) (node (node (node (lf 368669) (lf 9372026984762365821102) (lf 368669) (lf 368669)) (node (lf 56628003266595) (lf 3408231) (lf 56628003266595) (lf 56628003266595)) (lf 69823216705567) (lf 104576584825608357357961290)) (node (node (lf 46732801155093) (lf 17114718399) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288703019) (lf 14630469637) (lf 3288703019) (lf 3288703019)) (lf 56630687883331) (lf 6376104017)) (node (node (lf 101715094446217) (lf 3244315) (lf 101715094446217) (lf 101715094446217)) (node (lf 12148170915) (lf 15436226662) (lf 12148170915) (lf 12148170915)) (lf 5436448843) (lf 13208364209916567371814)) (node (node (lf 6375596055) (lf 3522881) (lf 6375596055) (lf 6375596055)) (node (lf 136901614297241) (lf 16913170516) (lf 136901614297241) (lf 136901614297241)) (lf 51132995625029) (lf 1071985919098699946))) (node (node (node (lf 647185) (lf 13577312605488242360368) (lf 647185) (lf 647185)) (node (lf 11879637157) (lf 3342701) (lf 11879637157) (lf 11879637157)) (lf 4228358177) (lf 6241869909)) (node (node (lf 7822230218758660702340) (lf 3227907) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 15906250925) (lf 1187847) (lf 15906250925) (lf 15906250925)) (lf 14564253893) (lf 7181475939)) (node (node (lf 50031738740763) (lf 3227943) (lf 50031738740763) (lf 50031738740763)) (node (lf 93091568025198314593337364) (lf 119856968712216) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 15906513101) (lf 197919610052710)) (node (node (lf 2214846489) (lf 3195211) (lf 2214846489) (lf 2214846489)) (node (lf 94905178115550791936065562) (lf 139652607492186) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 120960776315028) (lf 130307900350669)))) (node (node (node (node (lf 873787397950718084) (lf 69826572574823) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12013838499) (lf 3424599) (lf 12013838499) (lf 12013838499)) (node (lf 4094124077) (lf 17047683198) (lf 4094124077) (lf 4094124077)) (lf 122060220711062)) (node (node (lf 1319057) (lf 1859763) (lf 1319057) (lf 1319057)) (node (lf 1400875) (lf 3416479) (lf 1400875) (lf 1400875)) (lf 13356277955) (lf 1826911)) (node (node (lf 100615985504407) (lf 3293453) (lf 100615985504407) (lf 100615985504407)) (node (lf 11745452199) (lf 15436144742) (lf 11745452199) (lf 11745452199)) (lf 1044953874766004360) (lf 59930162520101)) (node (node (lf 1946378261) (lf 3375413) (lf 1946378261) (lf 1946378261)) (node (lf 11437260579666835947558) (lf 102266795671606) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 16040730831) (lf 1974505))) (node (node (node (lf 1237127) (lf 132507192058063) (lf 1237127) (lf 1237127)) (node (lf 12148056227) (lf 3440993) (lf 12148056227) (lf 12148056227)) (lf 1564735) (lf 16711884953)) (node (node (lf 10403111059) (lf 16980484317) (lf 10403111059) (lf 10403111059)) (node (lf 129204227498147) (lf 10200743941) (lf 129204227498147) (lf 129204227498147)) (lf 15369543875) (lf 122610245099727)) (node (node (lf 31338296188951) (lf 3162391) (lf 31338296188951) (lf 31338296188951)) (node (lf 3691421747) (lf 12215001142) (lf 3691421747) (lf 3691421747)) (lf 129206375243971) (lf 130307497435301)) (node (node (lf 14832345237) (lf 3473723) (lf 14832345237) (lf 14832345237)) (node (lf 855784546461073558) (lf 128655343566906) (lf 855784546461073558) (lf 855784546461073558)) (lf 5839167571) (lf 131407546245291))) (node (node (node (lf 1286289) (lf 62129856946257) (lf 1286289) (lf 1286289)) (node (lf 10847144907794593103878) (lf 3539303) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 105015911309471) (lf 104576584816600607743361050)) (node (node (lf 83418980840616371454885892) (lf 17114833137) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4094042157) (lf 15435874309) (lf 4094042157) (lf 4094042157)) (lf 13893165251) (lf 6376005665)) (node (node (lf 7969714099905612644488) (lf 3490077) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12282388627) (lf 16107315312) (lf 12282388627) (lf 12282388627)) (lf 6241787981) (lf 128108608643271)) (node (node (lf 10805829783) (lf 3457347) (lf 10805829783) (lf 10805829783)) (node (lf 16711622809) (lf 126458199326806) (lf 16711622809) (lf 16711622809)) (lf 64327672045589) (lf 62129722712109))) (node (node (node (lf 1302673) (lf 16175194289) (lf 1302673) (lf 1302673)) (node (lf 12416589991) (lf 3408241) (lf 12416589991) (lf 12416589991)) (lf 4094107697) (lf 51133398294557)) (node (node (lf 17044108140563) (lf 3350935) (lf 17044108140563) (lf 17044108140563)) (node (lf 8707709976289488486564) (lf 10201653272) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14027382921) (lf 6913024067)) (node (node (lf 10404369013426501156891) (lf 3195179) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 101716973740197) (lf 131951596797976) (lf 101716973740197) (lf 101716973740197)) (lf 8707854109071898132676) (lf 15638257893)) (node (node (lf 270365) (lf 3391821) (lf 270365) (lf 270365)) (node (lf 105016045559963) (lf 16644866148) (lf 105016045559963) (lf 105016045559963)) (lf 1761367) (lf 139104396091621))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32f268ac4cb0e810f964028d24873708041cd862702122b1c07e8d15087e33f4561843f02d20f2468e841b07ca2b2c6a8c35b0825345669b80fd039e08041cd8109158e189c68a4d4f903e353637a87549a971bd43ad47319a022b3a395c72b11161cc268acd1507922b0c6528cfd1a8609ac56f825315860d4c1e08053156e000c5578aa1154a2a9c48589011206273451d89bb14b201546a5848915de238c57386ab065e207c37785b110de01f43ab892511321bf447a83f112fe0aca6a5c41b07162bbc12688e315b62b9c6a4c6f5103e1dcc3ab40559542242c51d89cd00aa014455b8001155e2b2c0bd8cb912a625542c088f111ea2714502892500fa3524244832f0d5616d43774d4980a601442144d15804a008c0a689471296242c4818aa113a234526a3c26b0ed135161ad84610825350e35588cc9a2b122c69b8051156e000455788cd11961aec35a83091a2935062728caa9a7f13a43b34d3d919234ee6618a3a9a3b009c0128023029a0dcc65bcd2f12910e6e6798aeb00a2073c0008aaf07360e5408b894111ea25540be817b15a6080407e8d1d196d34e619280909a63284c3788903147d32de65b83c9158634c469bcaf31a6b23745774d31805200946888acf0d4a19dc46685e318bf317c5504cb7804a008c0a689491296240448189a1147e32dc5618ca519fa0c941f18aef11ba2bcc23881ef0d4a326c3758677159d347602881cf00022abc1cd8395022e250447a895502f6080407e814115d62b4c31083e31a3234c45618cb7083a268c68e84869a6734bc4e74d31994a33f4192847103de18622c4c589119134be54f89a09a5b0de45614d2b8c4233a2525ca9f149534964038070929f29144a74d118c5e33821cdc0fd1a220e6c6928cf399e634a668c8af29a4b2b1c56983c715d634945774d2790521d72692cd0f11c62bcc5738629159e32ac64d84d109d21a7c56f88cd103e2a9c48189af14b20e7c44c875c9a47131c2fa4d1f9356346e55189cc87372b4c6888ac7040203f41cd8d1b15a605a468f8aee9a432a644a94d1f958e0f1c55880211a1e2bcc5758629159e32ac64d84e10d3e07bc466846f08e62a8462b83211216105c4e6841b090d347654b89d09a3705a45758d1915e618841e38ab1004218a45678cab1936138434f88cd15421e844858cc9139a2b0c243841d08362b2c62b84129a33343c5774d11958e0f1c1008025004634440a64d1783de11ca2f5c8cd0b2a232a2f1c5e3111a17aa688c94b120627444a3890b1542073c5778d0f15e61134465848b0612344268ac07d02fa2494689ca9b12a934460288ab700022abc46688cb0b2a01f449288f512aa1a940be4d0f91ba2baa65dc051000232ea686c5490ce1342e30285931191342621784129a0f0f541ad83b89a0b104c2178aee9a070e243a34d018052009467fc5bf0bcd33f61a983d1077133ee35f85470ce533e626085f499ef202c0384cf589c2186a679c1cf00a200045578447089a05ec08b895515362502678c4ef0c3d33be383877d0ecd33b6661899e995b00a40128cac99d71df44574ce989d2186a673c027004a0cfc1bc839f19cb310c4cf4ce38f42332a670c7a11991337e34f861899bb1b0c30f4cdb8a9219ca66cc4e3187526a648489a899af0d4c1e683ba920f241c50b4cd58bce293e5278a851429334e1bc8cd1942e333e52289a6999b2a7c5084ccb8c6622ba664c3db115d331e48289a4998b093414a4cc395462a82660cab1004209341c5889f06b20d5c3a284bf003d32fe360861e997b1bd4396497786be0d7400f437d952a25da1b9c373111e0df265dc17b117605f24dcc90b137132e655c8ab108be11740484cb78682009c012841d06e532d62748caa9967136430285950ea932c650f8a97154d32be274876a93e32a544f846b38b8e1acc26c8604995b17042f34cab8c5a186a654c77f0ed5329e2e08ace994b0d4c1e883ba994713a4319861a9307256453c89829943267c52acaa314a9327e37a8728993b312407485f6993718bc30c4c99867e2a84553890b1206267c4e689af06ee121c09c83a0992f0c0c1584c958926156429984b913ea2a644f14c938e8a1d0c2bd880300e1321e2d48c869923213c2d48090991f0b243eb4c8d8dee1f6c3d94c8b84ca32263c5876a94cf2a8c5334c8786520242642c713003d320e37b87ba990315c417880708807100c3364c7f8572105263ec713114131ee38688a098f304440878c7298ef0e7c3ab8c759362296e5428a5a98e7096412d8c35986a002a638c0c70bc931be23286cb11b531b62098c6b83de19b2634c1930cd924164828a4e98cf04241d04c6598be286a631c6210c2e3092630c70f1141317e4858a0e988b002c11b8c4498bb19c462dc68d00e131662198c4098af0d841b1801e98ab1f443eb82fd0ae201c2629c6350c353146492891980ba23d448c4c4f902e1d5a626c8ef0015312e38a85490fa9312638a8717003d311e0058c4580ba23bc54c891698872a8c4d54c418ffa1fec0384c3f8a8e30f6362866a9877227c6164c3988a6232a61bc4e90c2d137e26f8543095530d603e88f315362492619c92500f930c625184a10f9d30be1e98164985b09ac3b54c2b81de17e2614c24d0e89309e5ff8c090ee6305a612cbd50c462f92611c02d017606cc0ca807f00e1) (q (ReplayFast.packedGroup 6 0x4dc38d862101060204031806100be2af45b188e316be203440c88c5040219d42f780fb01ea006400d835901760b342a684170ce62d0c34f86eb1a76233a6efc8e316c537762a686729bab37545b14ddb91c62d7a6ecc7191141275e5568487121324244eb4dd78a9a19c26eac1370142027402f8abd115a22a431c829d071203ea6e9c8290ea937461a383a09b9f028404e8dcd87aa0a726e5c8290ead37262e488f09b8f04246e2c4410741370e25685fa9b831f644624dbf8b8617146234dbd86ae0d6400f4dbb8dee1f8425a87269b730e840a589ab93562a8c4a34db791720d1c44e4db589a214626d9c8c1082136c60fd80d3028d23ce54d88f29b5f07fc628cc5100f9204640888869b5b0b8c16e848c9b5704241d14da9867e0e826d1c22f1b4622b45b14da78f761ecc2ad85329b4b07e4225848a9b47028404e829d11522d8a6d0c3db0539367e069837699ff035c67f4d9d883a121a6cdc2530ead36663c68766922f245c02e4d918d3e1a946c84d978c4218cc31f8b4b166e36562df8d9381ae17926c8c66b169d335666a8726989b18142f384d1095a1462478c8f11899363e06b83769b1b0aa4157865b0cae05cc0bc85310a52311a467c447119d27d654c89f49b1712842b684ce9b131bd437b8c09107230426c3c0c102593616135829a9b0721046c0c26f0ed135a62788d689aff15e42674d7d97ba1dcc5ef4d7b8e0e1d126bccbe90c5e2f626bbc6730cd6187c05f868f0329316e3478c5a9aeb139c3b34d73897e1d126b8c5f30a3d35be4598d2a9adb139430d4d6b84c60eea6b4c83f0ecd359e129876e9acb1a843754d6389a21dba6b0c4531a85357e38787669abb094c1dd4d5b91821d0a6acc63f115d355e31b88ae9aab18f41ef8d349a6f1f6443a4d358f2a22ba698caeb00022afc31f805500020f7c55f4d2d8d5634ae22688cc9a5332c43024d1d952e287a68ccc650c0934465518a1a9983317c4644cb987ba22ba62eca551491268631b805480030004575492d849a1e4c3a149018e12228247fc24d0e631e4c38487ed0e8516262c3858880a301f447f892c8003000407e805102122b1c39888951112009c012802318ba2b0c1e48379134224044a4892498bb2ae4558802119fa0d4c1e88aef11ba2bcc45a88b311622b2c56b8ae3085e32e42a3838d07162284624819301ca092462e4a1191a2122c43386ee8e6303f40288109158e2844000813f1a22346467e8ca504a60f041358adf087e22a4398888b15de238c46e8ae715e6207c3558d4315422a9c48589030c72273451d8a59159e1bbc3ab88a310de2b6c244841b19811cc621f8aef11ba2bcc6a18aa1121618e450787309a333384688c3c91585343e1f488c89423000407e805102122842682c5c70d42196a679c8a5197928465638a11115a08040118025029a251c4858aa119e633f41dc8ac306b6347420e8aca99e710fc6a18d36942308045084ce7913e1f42508c023004a05344a5890313a2251c4858aa1158e28445618d1d083a2bbc56588dd06b62bcc35588cd197710fc47a4a1199fa32941a983d1087e22bc243841b04fa0e2a028c00101fa2b4c0288a11078e2b1c558802107922b0c69a8cfd06a62bcc45a88b311622b2c56b8ae3114232e462486bf0a8e2abe0c986729423225444988890052009c0128023040205344a48901134228441bc85e715863444567405195a603f40288633155d327669885e2956f284454f8a3c955f2ae455883c707922b1c5618cfd194a099c30d86190b4e07bc04840519a6e014421f80fd088e11345658d07158d271641988c880a32b4c3198d3715a6000407e805092ab0f444574051804a008c100814d00a2251a492c201029900063138aeb01fa2b4c00081410c422ae455880211a322bcc45a88b3116224945658ad715c610fc2268ac70c3618641ad85a70d8622841df809118920c7c4a9c193083124966958adf112a22243108ab1004e009401088b5116622c45658aef15ae2b8c4718ae70c36186440f862909c21a7c4688acf18ae2a8434488a1121632744cf8d2c8003000457543e999862922000c00107d22b1a47ac3d507710fb6192847087d318841cdc3d500ab1e84457405192162a8466f88cc80032b4c0a0800101fa01442268d2880a334a46928ac3067e188401380250c522b3c64d869f119a2a84552890b1202267c5158379111a22945778adb099617d433a86890cb62b5a000c0fd039e08041cd800102122b1c1f68aeb1976254c47889c500a20f245618ca519fa09ac56f8d37087e22d402a8aef11c62b9c40f86ab11a1014644a888900a601440138025004605344a4894b1202240c4d089d106f22b0c67e843f07d10fb63138001924a073c1cd8cbb12aa23d44a08aaf0002045c4a988f1138a2254444820102d2009c0128023078e053455b8949087e0fb44808acb13420de46828ac2956f0094011814d112a009c4448025129224044d083791296240c4e8805300a20fa624383e908512496575839b01fa073c1008cbb12a623c44c9895511ea24945698941155e000408b81411a4a2b0c6798895004e22240128379134224044e7899f12162a846958adf156e2abc673825b00fa096c0298ab709160ccc4108aef1a1e2bcc6a9c6af11a134963108ce09a0b0d54682439b87362baa65ec029004e) (ReplayFast.packedGroup 6 0x1d042df8623095a17845078aa31542384440a884316d61aac46484bf116a2d0c62b88a09c231c3c7314e018c72399a4daca971425233e3c488cf16b626d45b34c2386b622824dac3af1ae2028c04e8689168e16fc31188dd11c62dac5af881911621aac4648aa7152e287c30284d10a39233e1d78d711216308c44f89b50e0e2d4c4678b670d122d1c4518c4d1ae21a245a3809f013a230c456815d1c022cda611cc2316cd293654b8a4c9847238c1d78d710d122d1c45485bf0c422d6c040808316be23745b588570d56206445887671192134469449b58106018c642870f1d1d0ebe5a58b630c662d8c5b388dd157a2bec5a5890b16c635c430c89b502522d9c30b8e75114231245ad8689168e390459b86291c222dac07e88c311c62d7c1008c23087e0ebc1c68e0116760f247468147154e252e54b894a9ceb39ec73a8976984701fc02f8abd15f6020c031889f1d063a5c2088194936b2dac4858d7116962d8c5b3861709a21864344809f013a020403f806100be2af457d8063167e11cc22688c3117e238c5af89b5115e1dc461188a10de61d7c7448e8516ae3a445544c238182361c0b380f906aa0d5c611801f1ceb129433949b596be2dac59f80fd0102018455e8afb01060f0473a83a1136a27645568e891c4e2d5c42c881f1cc6232c4588b5a9ceb2cfc19f834716762d0c1ee8e749d2f3a5c4504e998f9a19ca74bcc49094e377274ac62d186d3a0e0408061157a2bec7414e9393b226d2731c8a10f9e1f442a482291cc53a4652d87549d1f006c05f8ddc9d1b3a14745c8b111953a2644f8abd15f63a1446588b511622d0c5ad8c49032619cc743c7cd08313a1640f881916ae1c3c5ad4e83845631241664e8180fe017c73fc0c3032939f6433848a92ef2af457d89769cf701fc02f835b06be065273cc353114139de55e8afb1b7a228273ac07f15f604b46c38e73817e104a6b8c05f00c61a5c6b88b629cdb18143aa8e6994b62882729c0a3013a2bec041851d0a3e12f42794e4386ca2282714ce6b13a535c65b38e6916a6394c5a7890b118623744718b6b16be22cc3528d71169639b430b84d11c5238c63b98d4f1c2e23326b8cb67169e23745b586a511c62d7c72980a3013e02742e38e43154e2a5c50f8e3109a2183c30280fd0c4e2cdc0b2815f115635c2721cb4f0d4a22cc6a18d2d1192111c59f8b4306b6390a738ce17119139be3c488ae9ccf1e547334e699cd22d8a736c43f00fe017c2268447167e2d0c1ad8413032e02fc30c4e698f2a39a2735ca85150539a6729805f00c61a5c733c4cb0146027428f4e6586aa2282731cc57059539861ac88a0999f1c1c12687810e89285e50b8ccf06ed397e22388ca9cbb04241e38df9089a38341d04e5b8742310c5074e598dee1ca272bc3a118f20e7a493c92700f939563bd87409ca7017c03186970c722d8a728cd3b0dd5290e5228a429c9f006c0c98ddc9207240c06389a306ed39362a48c4b081a19ca725c2011bf2378c3754e3f88021f526f1cd111475242e5b38de31216020c03f86890d9d378e6f18e3f16cd39264388e4795422a8c53e4e4586aa104a721cdf5103e2d6c6308b569c83027c04e812307ae059271fc90b010601fc34486d29c7b205c37e87549c770cfc1ba4e3982d2196a702c0c71c09378e02f80630d82378c34d4e3781d20e42707c201166d381625685f89bbf382c450490b80c6017c702890b0d821a5a485ce0f1216377c5af4e358f9210626a8c8c911a222d421f844d1686354459f490b80c6017c34b86651c0a19d44858b3f1c662d8a6fac8b11be938ce319839a9c570f54457490b96d62d1c34f890b16c62dac45a8b4311622d6c449889111122d1c04f809d0c66389c5ab881f1c5618a459b8e310c2a0f7c0b24e31814602747164e2f8fb21c9a715ce2716ae18cc051809d1c5638b63d0851c9c572bec55e84d10c2a138462b88a118921c240628b53018e1dcc2f2875514aa283a485cb63121638a65ab8e2781460274710c4e90f1218cc28e490b9216338c5b1490b903e2324550890b1476388459d8b6307ba2cdc712c6291c4708043754e218782207c4648aa11216267c050809d114e0cfc5b187a11c3a094c1ef8297166e08bc70fc0d706f138762268d2b1c370e7c70ccaa7135f2a5c4d74e17954e296654b8a589c2b2aac48385e09c27048c0b24e1180be2af4091812901e9383e031805f0d3938365118a451365382e00c801b0e31382650e8a9f1515381e051809d01062bec0318abd09e6133c28c4c8595f62af43888c849c0b2d8c041807f00c6017c36a88dd0d39346668c8de69c07134428b4e01818e035c1c68b3a9bff229c6ca4df9821218226d1cdf906ed343e5b58b5b1162368c3558d0f1bd537f62df85e0989b22a46264dfb814202741ea8d849bf334444cf4c4d989a37de46e8b66989b18e45a3862116b62dac45886ab189a37b45af8df590322322626c5bf014602745508aa71216240c5078a1f189937ce344866a9a1f1bdc3ed88191a1e1ca26f8c3e90e5137be1ea83ba9bdb238c5b34deb9bb62d9a467c8cf166e18fc5b14de988362312467c8cf16cd379e2df85e49bcb07dc37748cf919e378e46e8b629bc309c43b74dd5814602743b88518919f375438d806300c2017c4678ddf101a23142f78696919f2d6c5b588b11baa))) (q (q (ReplayFast.packedGroup 6 0x15a24c3ca9f130d257e54f895e84332a7c10c41af953e06ba05bca9f016d276e54f8a2a93772a7c4dd498d954626324eccaa31451258e4ec896285d32764174495b93b2256a0edc9d903b524c64ec89309243276449049c393b2270a4a8c9d912a1165e522859692cf29144b3492f948a24ba4ceca45145d266e5228a22893b2a1424e4315950a0c5245eca9d11792276549889c93232a4444e498f951a22724c6ca891139262e547889c8b2f280c2cb456993fe15a24c4ca010ad112764ef849c930f276c24e496993ba12724b3c9e109390d464ce835092cb266c1a84315931e0c524b1c991062925864c6831485d3262c174495f930e0ba24aec98905d108664b3821892b725a410c41db92ca076a499c96303b506be4ad81ae926325840d7492f92be06ba495c95d035d02de49780b6925324c405b4921926602da03ec92b00f92476494807c80bb248402e491b9236017247ec91d00b9002e47e800a91f723ec00548f991f2002a47bc8f70015323e38b8c8e9e3f223c78f4d8d9172363264cc3c51931284e4518a129ceb1bd473a4c79806e31e2639c03918e5377e0618dde91df009c4774db1879236c26b0c8b51ac1349e37e8d269d67010c7594eb986ba3ae276dc3df1db534261aa8d089b071c4c6c14dbb914636ea648c0431921045601b81148667026419940dd804a037206fc02501bd30e645a8c388473009c11c423b804e08ea08bc037022d044e01b811284bf00e412f425d8072097226dc03b09b5137601d84dc897300a425c4c958052325225bc029096d322e3898c8a8b6b026c2da40478046011a06dc02501b53c8e3ca8cca9dc30bb47704f1d81423c72720c6371c8137ee3c58dfa9aff00c46bf4d87807e361a279c04309e516f605185bc81e700b407940f7805a03da07ac02d01e903e601680f8840b027c1024207813e081a64bc2d7192d321e0218c86825b00fc096412f807e04ba099c03f026504c601f8130826b00fc09a40fb805a03ea19dc0a10675080e04f820284eb010413a44cf8062133a128c02f04a13b8e0168ee29cf715b473d4d8b8062362a790c23f04920b32477c6f50dfe1c04005823b11de2a644b54f1f91320d2411c87289e3b0bac19d4f1b86b63af278cc2010792121a78bc1c10d3a3c56037843c9e27151c3354f118a8e1c3c42287ce9e1f151c2d64f0d9a761bba536ca8514d93c2e02481668f8b1f1433849a3952e268a534ca9f14d13c2626487489e0f07a42094f058fe21fcc0384f0385821042491c92300f93c0617882cc9dff0c4c188839e9dfb1ac4466491f80ba28e448f4efb8d6a171c3024ef9912e1c9a77bc32d05392a0e5418a8514813bd619f8109078a0e8c706860c9de71bd45e648f391e6002a4f4ca3913d13bc633a866a99cf339c20849e7952a279a777c307060a0e7a776c2c708213bae06383769dd3226c6fc4ee7940e279654d89e49dcb1f6c5e84ee3817606cc07c4ee1843a094276fc04902b93b7672388729db7012431f81649db319d43754ed782122dca76ac25305293b4e6588df89da30bb42084ecf902a236a766c2590e021d5a765c82911913b2616484109ce70d8c7394ec789c2185a762c6c111b53b0e14f84189d83171c5e54ebf89921d0262ac419082206d462a49ed953227b275ec26b076d3aee1a3845307e53ae613883be9d6f01b4035880c9a37139c3b5446f83d607bc64d446d88de022c2364a1b878e08046fc84871a36286a75ac6bd11993ace22f8c869d631a4c348807085170a2c144851e9d5f1aa437785850c093ab6036806f08713aae0f784709d53188c6fe4ea7871e0e2c0de80f49d4b00c43a24ea3868e3a86220839e95172a2c44e4c778dfa31da74fc2410e8534e60208d389d3b00b401885f89d371e3c3a44e9785ea10e2748ccb706ed3a361a0833f173d3a2645388a517993a0e31785f69d032cac0484e43803600747214e098dea1bdc6024db79b6e38246fc49239532248a73dc4a10a9939de31c8bf29ceb1d5462e87269c1f00b40de83e49b7b227470486049ae300b401885fa98af01f4089892914f22512550c34106e9284e2f08a4f0e59233e23083be875f37b45af88cf16ae2a8450983af1ae22d9c3448b53168e315c6a8c8dd16d5315e3b986f50b7e188c051809d0d56207c7368c4989a238b2550ca13075e233c2ff80a3013a2bec0418dbc94272d9c46e8a12943f1f9c3944a138cea0ebc4678b671ae21a245a38ded1c1e16fc311808101062dac42c86ab118622fc4548c49154e2a8462b8a97154612b45098a1f1476178c31f86090dd604e459b4c49919e2d5c6f68b5f103e35c41d786ab157a2bec4648d51116a199c5a187cf03263122707cb5f0c462d5c5ad881711ba2dac45886ab11922a845518a3b0dd618fc7074e67867e319a731c0a3013a380a708c7730e4d36f63ca851f0a3a12fc2794d9786b60efa62bc0a3013a2a9c54b8a1f1b6a1812467cd7116ce1a2462b8789119e1c3c1d7890b0cea22846cb85490ce63a0445f8e4c9b2f2d4c5a388a30c462af403184cf12ee2cfc6de8b3b0b7e028c04e851f0a3218fc6cb84d1166e283c0848aa31436182a6decabd15f636f262bcc570f12233c387805f00c638045a3869d114e1fd459d8741097e39da62bc8cf0f121c3c6b883af0102018455e8afb0cea2d9c34487f5168e) (ReplayFast.packedGroup 6 0x7643548c32a09f00545224f879f0e0372826ca430dd5412e05385cb0c1141264148c08a08f00940118001029141162658748a087048c0b15041899617d281fc5cb015a182281ec0d906f540ee1a08fe106ee03440be50398b8a03442f24d0b94b6262a35dc6bb1a1540de2c98604a06b1aec69489c49ff71abc7fd5029924640a461950338e1e1dba818c6f7172940be5cb881f172540b65ca8819172d40ae3c28d3ea053245c80088f2a04f277c61950258df61be447950238d563fa2810cfc91b26407e2e185c511e540763198618a0371c243a15019924630cc49388f7122e3f24800501784460b2a80ac8f7039e255c0be5013935a2a941d088cd01fa337a808c41d1fdd403e2df8be8a01b11045d9500b942e379a804c35d06be28e2803c12319d318d4674500584e213c47ee5003924630cc48b8fc9096a178a800c5c3095e17827b5c3a11dfe3dac08a4fff82463ff631a86189ff716243744ff981a2179a7fbcb3f166e39045a5498382fa260c1594ff597fa20645fd4ff38c66147a7f8c5c30e06263a7f7c0d71e323fb669983769fd71c5c15f87d09fd316fc3044fe7883a3f960fc84869fc716fc4c74fe18682108c7efc0d906ed3f7600b801300813f6e3d9855b0f753f66383877b0e853f5e3f285b310e13f562d18e7a9fa73f2c1f94fd18d123f3e31c85f69f9b20e43b34fcb93862ab27e4c6830d0224627e3c95114bd334e06b8cd31b253f162e185c511e1364e3148d929f871a7c07e8c9a9f83173c47b4fbf96aa2c746284e05949634bc3968e0506f13ef63188fbb824618627dcc5cd13b93ede11787489f6b048c1dc4fb393da278a7d8c5cf0b9a05dc61a4faf804a009c1bc4f838c4616fc5538aab136a34747c1898e9f5b290c3744fab982e20646084fa9937a28b47d3cd8d07e13e9647c89449f4732c44644fa19a863c647cfc909155924e649c89569f3b114c1d04f9b8dfa20a44ee8f99954a23227cbcdf917593e563ef89169f27131425544578fbe246222ac45708aa31427c8c89f07713e3e06e88f912753e3607e83b89f1705e46234f8991e625040894f879272246a7c2c09b012e1bba5a7cb4f002e004c00a8a029f07290c3028f6d0dd13e0625c800b13d53db624c85850bca1784068855d1ed93dfe1a089dc9efb34042df86770cae162c7b14f7b93b2299c6c687b29ef33d540bd4f778c0a18247b881cf13ba05ec1a18f7591ee255a7b9c1c9015a06740bd4f718dea1bec7b24f6f916a22ec5fb4f6d8972278c4f688f10e0213727b5c943124d3da66a78f6793ba2a927b1c6fb0df21bd401d8de701a23d8a7b2c03b0b163d8e26e800b13e53d8634084b50bc13d7e47b89f89ebb1bd44ee4f5b971e1a845c64f5997961a845e44f57936a28b27aacd1318653d4e61989df0a693d462e386089e9f22d44598bb89e9b22d478e4f499e923d2e35286ab17b53d265f486a117ed3d1e1a3839e9e8b0aec3e94f438d921b2c00b4f418b3a169c28e4c558592315279fc5b30b623142283c5070a1a221a79ec1090c193cee137876e9e730b2478287d09e6f3c143e74f35811e168c799c7d7152e0b2a798c043007e186a797c1ed02653cb610086ec9e57169c2794dcb8dfa372a78ecf1d1e53111c4664f27902e1ec2792c1e903293c7e041807f0da93c766958b9e9dc31bdc3934ea5805e3a926a7c45311992cce2d58859165f022c36a4b2b805e00b41c74b278e2e1b461ab88a08d9b1b4404686cc9647022404286d4963f21f444087ce96371c544504b1783da04ba589c4bd0a2d2c3e0f6813496171c443b34b0786ae2c0e450822107152bfe00e82290a961f5a54ec5f9037e17d2485c90b0d0e2a7257dc12907712be625084c115452bc63b485010edd2b965f2862717012b661b2803f00820ef255ec06d03292ad6017802d07252ac602180410edd2a8e3e78a9710252a7e5b683d7170d2a76331868b152e01c254dc6391cdd2a662a484aa952f1f3c17887d6952b347c2424a93867e3c7a548c7731a9d007e574801e95172b545454a8995a22a22542cac9150929e65788a78948b2bb45224a3995ea28e2517cae5145d28ae5628a2a94532b045144a2795c2289a511cadd1445282e5668a0a94072b645014091957a0242500cabd140127fe55d89fe807b00ac01e4033956600ca4e5c02113952a3e0178ee0951b0c5c78e4047812a00d40234091956a024200bc0170121005600a80908027004c048401f964e007a545cb13003d2a26587801e950b2c1c00f4a79965e007a522cb2b003d28e6599801e945f2c8c00f4a2b9606007a514caff003d289e58f801e94472c6c00f4a0b9616007a501cb17003d280657d801e93ff2be400f4087810e007a042c085003d010e021801e8083010400f403d807a007a019c033003d272e558801e8113022400f403f807e007a02ec9cb00b9002e4e5800a92e3272c4b849159396245249ec9cb127901f651c807c91f728e447d49fb9472282a489ca391225247653c891c91fb29e447e48f994f223e24fbca7913f525e653c897892cb2a544b248f7952a23da4f0ca95144d25b654a896c92872a544a14939952a24e2488ca951221277e54d89f692ff2a6c4bf4937953624da4beca9912f925ce54c8972927f2a6449f498f952e263a4b4ca9712d124a654b892893bb2a7c5454569953e)) (q (ReplayFast.packedGroup 6 0x104a4e3c8fd138d45de3c08d7aa2eb1bd46de4ce5874233941bb5173892614ca8b8c9f109b945be0888608a2db310c1d140698022003c0068069148945ae2d080909fcf10fc34f88da9aa711147f3455f904a354a0d3c55d0abe37f20d2d16b090e069c0d28de6a2d706b40d48de6a2d31f646f45167865e3bfc4395165858e1f428b1c44d073d397e45a8e5ea2bb20e4815471d999a277438e85e0a2af07bc0f48414a2ab3f144b58238a2a703f4651514991c629e2821c065005a00ac0b381630242080a752c6f90df623c2034c0690c660034007801114f2238c3d0915c80cf019c015802f05320a7418c833a9b4700b401590429ae3229c2df862501ae368c6fc4ab58c4a3972034cad5113e0194018802d00560044007800d005e35c433a8a792292457c03485f9117e230c5688747156a2b7451588a322b62b04566c16702c6077c1014069a2be2b548a88af5001a003c0088a791ae219d403280690c722b4434b88e3159a2b848a48675113e0044007800d214e1e245148ea515ba230c4518ab522b628aa566c011001e00345688621229218fc51491530f2a2b7445186f522aa455c45a8acca2c31fbc3e7515f801a003c0088a7911c622b4455915d806200ac034909d8a36427428f515b8c4608046ca9159956e1baa8abc5bf067a0044007800d13ba264450e89071bf23654542835315894556008800f001a0d541ad8a2b18ca2b228a9c89f1d4a2b7437a88a30c4616fc0328031005600440078069001a007c40f87731cda134428c85af0b7a1664374808d0b3a28fc33989b5032a36541aa8ac4a2a300340078011229f237453c514d8f121da274ec6391d394526355903b91ba2bd26b8c011001e00346b88a7899a333442f04f7d896a12cc6234c658c4616fc6fc8c651b2535c681d88dd15ea35c45688ad50022003c00691491456229c7be51499ae22b443118ac90b7e1aac19e8e5d15820194016802b0022003c006835507ba2b347a68aa7155634745218fe901fa05740f9914d0dd619dc5014f7d91ba2bd456a8d7115a2188c81d8ac90b7e1aac19e8e5d15820194008800f001a3df4501914d22922c3c09a81e50cd9453610181dd228619b27bec6ab0c4616fc5598021116619dc6968f83154e2a944da8d1d131e276c7be8604a0772b5446e8af50d5635c45688623067a2acc016802b0022003c010800d06a60d6c5158acd114e22d420e84471a8641741ea8aa7154a2aac5608d1d1376290c7f483f107e603f481d815d0cee07cc375514b8b4619c28a4c02d005618fc0af514783ce11aa8a2c62f1d39450e0f182029cb31aac7a647f9846e39623fbc7f90fee01c28a0c0ef071944fe3058e690eb544f626b84d9186944ee21a843700e144e6749889ca26f22944538c0309962f62873c5bf0c4a439a89ac18b0ce1285e2df862501ae285c2f35133893e13ca898c41305de1062897c30b041e0ac2780ce45082e0c84780512d849a1d0a895c3a1222a112c491512991320dd2893c3d1194a0edc05c845f025d44962308410a247156425b50f5a1ea1c9a890c6fb0686263a622c23518893f363878fcca23f1bec1a189dca23b0f441db41d9807624640ec511b86ee33442f251198d92213446d511783ca04b20ecc59103b230ca88ac3a1061e0e8a889c26b07aa0a62888c0c9068a0dda887c799221b012428d4c4f8dfa313a799c89f1e65442e00a8017007d442641c8768a20f00b401885fca20b133472a51038b82196a880c0b901e543fe10682d9056543864a88a248bb716fc06885db21c143f66909052a1f7241c4c850f9865e12126c7c3c91b1d43de1f48df4a1eb24144c550f38136026443b4cf7901233da878ca91179d43be01d80370c1543b637e89dca07b0d04211903ca1d71bdc3ed8726a0cb1c1c83250e98cfa1782873c0d70bcd43963c188aea1c734744da8fe90272379a870c1130c11437e33a8de8a1bb0d3c1f950db8402122a86cc7e710e541662239058a17b18e485e49119222246a86bc6890be943564848a46a1a7132c2fd50d18b66159443850cf8e0623da866c1ff03561baa865c62d0be943260538114a18f1a242fb50c593460dda861c63f1a6943062b68670a17f1e543a150bd899617e285dc5c90c0942e63b888aea16f347430750b581363cfa82ec3c920b942ce0b181650372080a81dcd1d134610741a086230b7e181481f8fe9131e12640e7821711e623dc4a0895702260f0c81d50b181fa3fa2857c5bf0c0942b63c48d3ea1570f5c85350a993de136a853c63f1cdd42963e790a3917e19aa61bc633186d42864ec8a3aa13f19d4462509d8b3616f284dcf250ce1426631c9040a12f3a0c837866ca12b41d433550938fda1d02848c68301b2379a847c4ef148942363798756a11716cc374508986be2282843c77b0e0e1ffc3a150798cf641e2842cc110dee2ffa841caad12124206223907f883a3c6283ec35d20f71c5c450507982e6196a83bd06f0ce141d60f48670a0e71bbc2af86eaa0e314843e7506f836602ec079506d836617ea835c3f320d326ec4e750678c5a185a832c77f1a7d418e33b8bf2a0c31fd4462505f8fea1d1a6cfc3410846367a82ec34120213ca645a8f28a0b718846128fbb17013e761a38f9ca0b3080424350579676004c00b8015145541560dd8166a0a7073c056817ca0a3) (ReplayFast.packedGroup 6 0x3456c4089801a0222020c00d00813cc60068f30808700340214ab1801a2ac2758c00d1d613c160068f049d4f003475343e5801a0f9262dc00d18b532060068c80992700346494071801a01c2620c00d188131660068c58a2fb2bdc0498ab92043035c100801115aa0534810890f008d451640a87b09b4707040db84149953227c6544883910618e45224883801a368c8a285f50af6010c01e88830a3a1e845224883801a368c04488830b7945ae45986b51191457e2b8854ca2a318ec0795145917e368e6d18a449f8f18ec0af4e2d801a3f1a6d1c00d228a1a440448da30b7a010c01e86391c5945164628a45001a021401f86390bee06f41c182031db603ca883c56d0a953f7e17a833a9f8f18bc7984fa7836a065274ec9bb13b63e9a6d1c8e31489357617682ca95db2bb45224c4587b60e32576c00d00821fbc3fe8087007a0cec1ed8aec965716f428b4af58b7e3972576c7a105352b0635e845111a12aee35586e8839b12d42598c448123182c2c886088043041c30481cd028d004611a834306f1003e0848146801b0044007800d148a2aec01080910022003c00686290c462b0454583d715d92ba6387884722c92b860f2812e95bb1ad46fa4021a2be008256ac425046e0dca568c5c70d42181255dc011001e00345448e9d1fbd274e08389d2956705dc22281da93a71adc7f4455f89ca187a034d1a90ead019e09583be805b171c01640218022003c0068021148901962d7851880630cb4242402f81fa3572016c6b50c1100ae1008146804300848a88af480430084560863f00ca00b40158acc804300bc56a86ab1b462b442df8011001e003453c88e3003e2cac5158ae915ba228c03380d70402456c341855f0dde00840a390e120450086008800d001e16bc3558b2b145602440338ae915ba01a4018802b01fa041c1dc83bb087e094c01089d11a3a29643028d4909a22b843c485188043080455980211e32122c212832f2169157e6d18ad1005e2b54355800f001a00445958a2b15d22b74451915b0d06080406b8a7911c6007c048806700d22aec5598021147e28ec52389b51296330c484814701fa041c1dc843f1e32122c2af8425065e400a017c011001e003453c88e3003e2cac51580911b462b440338ae915ba01a45768a2901ae08044e98a3f129629640a380fd0776094c6a4802f15c1274e008800d001e2bb451482011b462b445958a2b01ae29e4471801f006200ac7e389d30dde16bc31987a10a3d274e0348091001a003c0088a791b462b4433b8a03114219d45768a2904022cac51580d711c6019c34f866d0cd6441c4a689d3028e420407e8a0b0772187c0c8845d22d5441e008800d001e007c52d863315d22b74008800f001a22bc30b84d10ebe2a445134fc780ce2ba456e803100560044007800d0dd61bc434f85af0c66147c28b86190f12134407e8a27028e3f1c5484da38022003c0068fdf22920044007800d1fbe462c57a8da31452451456a82010d5623a48be8a0323721bac33a8639220d46e62e3809100d228fc51d8d1d198618248db80fd087e0ee28dbc8b30d6a2332889c5c70d4218226d1c065005a00ac31e8acc95db024431b8da280cf2bb41e087a12226019a595c0691655444e008800f001a4522017c091005600bc3c59112a36b16fc30551b38cd646c62d587cea35f212436288daa3570c6c19d518790fa236a574c031005e2bb48c391ab15d21ffc74d51ab90ba46ac033915fa2be2bb28d6c485121228628d5c79515d946a612983bea34f205c43951a592ea09728d0c30f2341468e108820b06e946861828484a0bf1c2482f519f869617144ee45878de2161c2da51938de2410e436848c958b10bc1c841df8c4a37e2048c011001e00345228091158a01a4016802f07b60e3a048d19301222b0482181df07be2bb28cec4630821466e212837523330b74242519792b6109415a519581a224828c9c091158218fc57651918c6217e28c6c42506ed410e048918d001a003c0088a4501222b041ef9042a31b2b04008800f001a46328c7c2c70831462e8c59186a31b18dc522518b91ba2bb28c4c32908e540ee163846308313f7e008800f001a29126cec33f0786112c08883a09b2b229c2138fde99bf0f0c2208d9c9593206474541df805a00ac006816302ce077c09a40918022003c00680911489076625988f681230044007800d14f20034008800f03b22a2c3198ac907860034008800f03b22a2c8a28ad1114e365419f8fef084e109446e8af511c6007c31480d7040240ec07e8105020202448c48cdf0dd546264538ac9067e0f0c55d8ab3004228fc51d8a47136a268c4d78cc312120de41cf855f0916082c197902881232aec5598011001e008400686771f92280c30d86190b4e1a7c361809106023cfc61986ef1a76157a6cacd95159140ee0068011001e0764545914515a218a406b820115920cfc1e18147128e310c1d08d95889a40ea0eccac9067e0044007800d0c4e0764544917d1406171c3508e5d2075076656481090c4e080419f83c31576008445380d70b7e051c4a48947199a34bc6218d111b2a0ddc1d091151fd2182c3408683084a07628c3c011001e003453c5185905e248a8c1c0a902f5460618f82cca2ff116408283a0a2fb00c4016917b8d1217ea8bcc6a51166233432d843f02d2)))) (q (q (q (ReplayFast.packedGroup 6 0x20403f805f01060d6c1af83531686415c079844720ba3a0c5a34e538dea1d5a59dcb3b088e2d0c91580929677408c5ab86f516c63cf45a586ab11a22a9c4da894b1346347452c875704a6394c45188a5168e2cec731c63919c1394e463808300fe1b545a58e63168e18e43d08e529cc71aac1d780930e36020403f80830ba23cfc31180fd1cc6329431f9057166e0f248be4f3d96c6408c5ab86f501260e542ff8ff71e7a2a9c5568a5912121d5c129920f2457018c611520f918e020403f8b4308e2420459d911d86a64472811c0931bf62d8a79fc62320453cf60318e5f18462d0a6edc7e7122d35be5538d1d1fd12bde40f8dda84370a7414d821b04a12ae63528d6e81272d8c6f58b631e7a483c0498b3707be18dc67081668127483c79e8b47167e113457b8093157218a410083c724561abc358923713a228fc243848b05be0cbc6198fc90de23cfc2139234a46f2cfc1e39236a47302fc33652379346252c4da8629114645f491ac7a10c66332459d522b878e0804314844d01262ae491a8aa715562ab452689af148624248dd86ef090e122c2d985b105be21b4915886f123645fc4b68a92a46b11340318d2b11a222d440a881f16862d5c3c5876911421d9c132836309de2802508c44d144a34744848a3f154e2842907cf3d168e2cfc5a586ab0b7e188c9078b371cba37e444a92339a3a2a9c696520f87be18fc9074f3d875e2cfc226806301460274040807f00be020c31c8ce10f42415c28e88af07860cfc26883df166e3cf45a58e8301e602f44504f3d8d56189c6338e0d1e7948c619f837695f3131457c522f90b21f420eac8cd03aa18220b3c09f013a017c0b38165017203e2916c3dd214d48ae57b80931572462e197918aa45303f467e5227994a11ca912c1070d7a182281bc595206d1aee6888cc30d75488e1238390a44308bc64f521f889a319a742c5490cd530b63c08c2c9c0f330c62188cd112a319a031c06316c537b682186ee9bd30e3c05c8ea683ef07dc3754dd590c212226c8c4a709e5343e1708484989b11345b54283877e0a0c1dc4c498fb639d2408c193082d1d8650385b480c7018c5a987070f2a028c04e870b0106312431984f30a321ce405088ad0539018e62486390ec231345af871b1892028c04e8063243a18cc3cd8de88ec3343c62486390ee21c6c62480a3013a018c90e87610c6637a23b0c771189a2d7c38d870f10221d846ea481181460284030806311c62042626c71b1892028c050809d00c636443b8877316ae1c3c713863f0c722d2c59b8b47243a228c28c8c4d0ec6035c14d83db167536466c88b669bd3381c25385189b2336445a58d0f16ae1c6c62483af0146027403188a911ba2dac3558e85154e296454884d10c72487428c4d0f9b222d2c624870f0c722d1c4518df71a1d36463198c48990b106c1b94c49875e028c050809d00c237a45a385f7243e31243898c850f1203a428e82510ec60a5a624c3af243e2d4c6f68b5f014602745ab8df716d636447428aa714b23124548521f875e37a484c8b469bd337a46f5521b840239426f4c0630ba237a490e8b53075e486c6fb8b6aa437364490d8a5b15523a1290ec4a3099d486e051809d0a3e145c3af84d115222d5a742ce851bea23245ad88b524362d0a6c8c08100fe020c031869f0d562d2c30b86190d4a36442538b4f0a9a19b438b80bf1401486e38b87151402227c040807f0106232446888b3087e2d3c0c98e870ce137a66f488a719c22cea6f4cde916cd48660c98670a42f09d414b4de98f2a22bc46e8b6b07821c3438383af01420274040807f01060f541ed83df167e09d482b8b37089a0cfc14b8fef0e6e37a290ac9dd135a319a909c5c71ece46da908c0c11141483e04f809d00fe48321a8c8f906a148360b38165017204d2731c08100fe020c5a385bf0c0a398c2568d8b0bc219dc3358b4ea41703bc2fb52098a3a44cc28f520789e6129c25287cea40b10bc1aa8410a4071f6c3d85201803603d28ffd06907e147f616487d4a3e70e3c1c581bd23e547ee1aa838b23f310ac2168070a3ef0d5c38691f5871e0e2c3a18745037a15ec8f9c2fd00e129ee0288a7aa3e30d841b18a84a3df118c42588daa3db1e2c66451eb8316070a6ffc6251bfd47a688191e7933a2aaa8f2c70d0e8d478e31785f4a3c315f40e080709f8317347e051df93b6228c4598657220623342c781d10152067c189891d124e30cc4ac88f7204a05ec1a689dc9ef3198432b81d103463de28eec88b11121f7429487b0a3b729344d191290e59476615687baa3af09a43b451d589c61daa7bdc8b71ef5474e59f80150026005c54251d19d2a32d40f6812ca39f270c53851cd978a3a845d851cb8052009c39551c98ed21d9c27182710085471e8cf834911ed1c7e38f91289acf114c61c839f102a359a8a5d14b0cd9471631188a701b246ec8e1cab71bcd27de29a89f712b1470659b8015002e004c5145175867e22948ba51bf867e0f0c1cf51bd8b661a0455d51bb83fe1a0c37551b9837a03ca894c88b2251462e1988c50a177124485d513b88361232006c00d2275442e006910a99ef003467b47f7801a1fda802c00d20093f760068fdc9e73003479c4c55801a3152043c00d010d2c8e0068b229e6f003479b490b801a242a042c00d010900fe006803e95b3) (ReplayFast.packedGroup 6 0x394a59dc81f1676352294dc44d11a14a6644a8893252f1aac72e5295984222cc5fa52938faa1f3c19182caa5230cc486c528f80be0054009801714154a2e3e7928b0fa54a3649b8940a5171c5c19082caa51306fc1c6528780be132c82087410e8a2a742be82fb00e14a162d084a50a954a0e00e85450599248648c88f3019e05bc4904caf8f1a32ba940c129077d49fe42788daa32f07948cb527d83de49da93dc77b0ed149e63bf8768a4ef079c33652758316105a939c4e50c2d49c66598e56a2cf0abc7af4a93922e246c491896d1526459a937c0490c81460e32f865703a6460a936c2531ca549ae0938084a4d307ac0625267831e3ae4042504d84024132932c29f0f65498e1328298a4bf09cc3b4524593ba2a94469524197120d1c5c3522b8ade153290fc6230d421ba26e2c3c31b89480e0f5846aa3fb19cc33581b70329471e035869ca32f02fc0ca517580be004c885515b8dea384289ed1270ce619ac0db85750d39449e2cc856b0b7944966c586730cd606dc2bc869ca24712cc72b512183e63b6a88fc8b71a17342c71e51178c5208048ac8d4ea20b099c1db402b81ae0f2401550e3840608140dc804902c541e60de843ca0bb0f0c19f86230b7e1dcc37a9175113a262c4ee903909b2135c4d48a5b143a1104224844b1fd2249c03e810f18f223dc4c28e53046a205c8cb8374a0b737e45c150398b7e188c6de889d09b2135c819ce931cad405e1e18623067e042406b820118ce26ac0a34fe180be005400b801314f13f7628d851d0ae6133a7dfc31b05353e6e0f58c869f27012414e4f7780920a6a7b8c32700c53db6095861880c7017c0314f65a1de3d926b3c3471acd3d8e44b8f629d77174475d4e67878e487a6b8c33f1ae12bee1e28e668ff31f8c3fc485386be2bea428c05f036601c234cc851011e214a34ac69500da1a627b2d03f1eed3d8e4458f6c9e9b222c7b14e05914a381279dc899238d176e06b85da8e3b228c38e4a1b8c4e286a0e6c02703993cd6453915a9e3f00ec89e4ef98c4a438a669c8a719a53aee314905a9c8322c47cd4e2791463be250bc8a7142d387e1ad912698cb229c6324d71878a35c2700c8a720b92be62518af895ff227c57f4df795be3efa6e9c3e31e99373e37b92029b27229c70f49d38c4a274a6bac8a52241357640091048ff322943fc4d51914a447a6a7c8a71b2534e645d9078989b125c7b24b6b89363dc25b3c5ab1e692d8e37e8dd296bf20a47454011914a00425adc8a720712d4e4538fe096971c4c79d4b47916a353a5a1c8b51d752cfe38b91fc966f210c8194ae18926448a513c35b224928463858f9294030c7c80b4977843a35721d7c0bf222d059e28d859b0a3d028e02f80150026005c513409d9aea020a049c0bf15c1020e02f8013002e0054558408184d6302203fc05f1a71018e00a8fdc80c32f5c6108f3f17cd017e0498b531aa2020c040807f2482415c04e805f07922d8c92f8b3680bf0274041808100fe490482b809316a6018c5b183af1c02497c5a38b37114e37dc5b5805f16963904450405f80be024c5a98b631c022d1c041808100fe490482b809d24be2cdc06b80a3133e059c1b9405f8bfe024c5a98b6716c6238c5af8083010201fc92090571c022d1c453809d24be2cdc1d7806100be330c46e8b6b1e3e1aac929915b16b619dc8308b4f0872100c4804167813a020c040807f2482415c20e922b1685028e117809316a6018c3a2809d097e25dc450409d96c649040498b531c0202740b38b368143051c04fc951143102760498b53167e498c5b388e316be38045a38083010201fc9209057078602745088b4a813b018c0498b53167e027c117874316ce020c040807f2482415c7008b47114e028404e8e271b9e23744608297248a088c5b584730822113482e8b42813f498c0498b5316ce020c040807f2482415c7008b47114e0cfc1e180630146027404f89d1189a2cdc06b82011c3e337c4d38b43129e051c0848b4b0c66228428f836306c212fc5004c4d81262d4c700924102cf18fc1ef8166813f020c040807f2482415c0498b531c022d1c453833f0786027c04e89a3135e0de470f80c7166e18fc0af80fd11ba31341d0526381262d4c7008b470c4618a45a58b3724c30f7c791525f81262d4c92ec3d72185496e44888c8a48349045b1525988a63d1a6a8c79516c528466a8810904021aac5088f3ea4af00641238ea69c770f0c71d525586c222826d7c1f91b5d32e631b8cb8a4a71aac6fa525186b611841db524f9962350a926c35302460f3c1dd524b803203ca924c6350a3d491e26285faa48b024c5a980a1013a09041128296a487113464c8d2aa483024c5a98797014202746d049c58d5e271291fc0ef247b0f641c74da1849a368291dce830172326a91bc44d237d024e0498b6b1bef37dc5b15235894a3cca4e3c42f118910a64e38428a42f18ec2fb520f85921f428bec0ef07213be66668a4b1df1408e13183b69ba311046e84307890e123418383329b9f028404e80810f42373c90b4ef99df217827fbc33f074529ee37d820b0e5120de53d88369bf7267c1ba4b57803603ca59dce1711a12bde45683b88127024c59d8b631bf62d5c57b8b669e7b0b84173848c9bd7159c2b086f085bf0b7c1994b3b96c6024c6fd8b3b16ae1dcc6f54e419c82)) (q (ReplayFast.packedGroup 6 0x39c460553c38a1a17da9d6c76f044a2282167d39b011e02349e1870d0e7a4eb429c8547217e14342888019087e3074462800d08d60d74167822d076a0eb49ec93d717a94f660b18165037203e29ebcbc317024f567008b98a7a71bf43ab53d1977a2e4c83f8b7aa79f2f045cb8e0116fd4f365e985bf17c54f2e5e886fd179d4f265e98b9719fe2dfa9d6d39b011a023c9d68470a78f2edc2df8bb4a74f06d49d353c58a1a13e430b53ada7861cf4386939b011a00649d68195036a231485f8c1ca7874e6c047808d003a00642678d8b00da065423893ad8d8a19ba9cdd39b0f364eb29e0c8b1182541268248c10a77f1cb45ff539b8f424e6a9dec3db16054eee1ed838aa77330843558be6a76f1aac5ee53b58d562f7a9d9cc1b0d562f8a1f4cc1918422f9c6098c0117ae1f6c451872707d2494a704ce0917f61bf45fc53b197b2188c5f453af8d562f929d6d3a922954eae1f48726a7374e6c47553a987fe4e9e4628c1ca74b0e2c1c883d901e94e8e4e38c1ca7371b149cd93a18f4230729cfcd8b0cd54e769ce86230c4e2dca9cecbc90c522dd29cdd39b0a724ba29cdc66f07fe23129ccc9ad175e2e0457d8be4a72f10cc038539598e60e7a9c9c013209d4e462be87ce9e6f01c42a08f36a71f0d543e887f11e0a49d68fc9274a71b0c94239538b83ca02fc09a53898d163a0a9c3c7911a294e161b18418a67b005499e4d0b8dfa342a562c355158933564518cd4a707452c73d8670a70320ec41e9174a4c708fc931537f869e26329bec84311b54dee450835706b2010a9bcc89f071d4dde5338946a6eb18c490553738c62464407785f70af23ac400689c984920e4a22dc9c908b546460779190a4f31c1c93c4f8b82e63e2a989c4e926254dc66c58518a6df3a5465a86cb0d9245d2975c70725d54db607688c103854dae383877f250d4da60f4835b08323c1c17782cca68f1b2c364936704e64d1c44f835d269a1dba9a3c273077e4d1c30a8b4aa6cf0d7c009827325014d961ae808492bb268c4ae5361a6c210629b1c6771a9d4d8618f83bea6bf031c1bb8cb7028d49ce3169272a6bb099c1df535b88ce11a400b53598bf22a74079535784ce0ef266cc78d19b14d3e1e9934ea6ab1e3496a5349a6761b2c9a44f43802e13ac7a153539c022dea9a8c469024a0efa96ac84d25a94d3e234811f07794d362778042a69704ac9875349a6761b24009534780ce0efc940930f262a4d0c01f406788d2019a3afc4f11d66117422f875ea68b3dc43b54c2d8e0e30b29a1c4ef0edd4d0665a933f82524c528acd1590bc94cf6009801714714cee094861ea673211c4229174a66f20fc4209174a66b25b448d47658d9604ac3b2861ea667035485a53318a924a4a997d26508214cb61a983cd1d794cae27784f10026010a994c01700260054545532786a60f34442475fa5a6020c3af861ea64b09cc802861e9b8319d46e0532392464c864868046a63f06fc07a531d85360a64179833aa637212446d531986a60f348825317899a17d298ac7130e2200fa989c78d0ed94c461398467076d4c3e426884f22e93d0e7a1861ea61b118446d4d3d9a7a1bb2985c225043e0a5a984c35906ae28e2983c7d30f9e08ac165518590624612982c42f138e0e3407583e4910b09ac1dd4881910a220417f53039d06478c0de857b00e14c06336866b0316150403852ff890a34cc1ba52fd8c5e185a781c4311e054bee3d086391c554be65f28b8117e62f0c5d784410d42286a97bc8b9116e2ee2167c2ef059d4bd6233927ea5e709043a24e71905239c46e552f1a0b23e7c55c42c5858a0052977c9bd07e14bb620b81e7032d4bae3bf809ca5d32314973c43325cb10c403852e38a523142687c2e71a1d46661719198953f18ec2fa84c70bee21448f084bd145603b409b8169171206640ca8f25011a022c3358e7b0e2e310415f88c50fa2106c40a8b9911c6237442c8b9d1536397c54f92e1954a4b7e4dd8b42a5bb065c03881e708620af420852db907620f400951e181c6485a02fc05f23c147ce02f91f2a3f7017c8fd51f780be47da006c05f0019442e02f910a99ef017c67b47f780be1fda802c05f20093ce602f8f3898ab017c62a4f3780be3cda00ac05f0029004e02f8012802f017c00b4f4380be3d0a758c05f1d613ace02f8eb29e0b017c7824e0f80be383a1f2c05f07c9316e02f8c5a9923017c6484c8180be3202649c05f1925321e02f8c8680e3017c0384c4180be310262cc05f18b14b662e185c518e54b5e3c2883f25ab139c3b652d380be018c0098017002a010c3b64e1387a6384a968c32f061a21d2967c05f0d161a1c03852cd837617da0b5c91b02d6249a965c2f904a14b261e98fb4a58f0f2488852c58e261c4452252c38e161c3452252c185f60e42827c05f002e413a740c05f0d8a1b1c74052bf80be4afc36586c900254afe02f86cb0d9200547a18a44a57b017c758880ea57715ec2be85faa3eb017c12691f4a573113460d52b7889a0e8295ace3d18ea0e828fcc05f23f14ace0e0843aa5630bf417d8392a55f017c62087d0a55b185c30f863502594aae02f807118b614f43354f9b80be0eec3b58f9b0ed14aa62d292a78ce632fc33592a5836e465a951c619254302e4096529f88c6104419188da9e0f07bc7834f3b912a3cea94ec8d11c2e) (ReplayFast.packedGroup 6 0x521638b82c50fa1520e38b82bf0fa951f60c2818f28fa01c2a40c66b28e219c2a3fc66d2516214405d947d9fd60212a3dcd8b157a1f4c338831f232e0efa920ce8d248151e65f094651a8551de2298ba0a8eb3e7c82c5473a706431ca38c1e927b951be26b8604a8bb19aca2e8d8aa8db385c469510b8026442c03183bea8d72e043148bd4a8d3111c5dd5467888e2f12a32c447177d518e46f8c1ca8c31a246bf545f80260652a2ec66b251651360468e7aa86b50d440f8819180950d66038829181d2abe5578088859f1e84a2684bf059d4f26190831b05fd2d9e9e48be2859f2d9ca269435059e50bca2e5435894612843ea93a71862102c33981ef28695176167850d0f3e513424f8675095a1dc4475945328b73094875cbd527ee23945ff8c1121d6305aa2cc2c10fa9515e23993e783de4f9aa2ac36306c23cc2a19c89f0e2e50ca9c0d1752702151c3e9544d859e50bca264f0f8d8a212478754538d82185a860c355218151469d382c10fa21f542a38858a89f07ac8ba544d859e1e646bf544b857a2912a24d3eb1841511e4508b2706b20212a0ac01b0a925052a22cbd9173a445c5c2544397ae16fc5f3544186ae0d64798543f87220e2c1e780f4a87b2f545e18c1117ca30245cc85bf1bfa1bf41a090faa87706fc0e08390a8730f34a014b678f322d9a116c22d010d50de1e79402a86b16ac00b5433818a0212a18c79b11d150be3448c1ca85b465c339542b8de61dbc7044b6796ce0b3c34493a0a853377c0ca541587d219ca9f3c08d03ce39ec3394b67859e15e46c584f91afe487400d850d07d22d9c339539b811e11c25b3c8d903de11c40f7808f0daa11b445083b30c352396528890717aa37f45f243e9836e079c0ca42cf87d22d9c4728733059e4316830843108660ff4038856d0fa90b3e1f488e50e664e9c5b382cf218a07bca1084bf14f143165b383e9059e3a146348a78a18347e41c848e596ce2394462843108660ffc860807091cb4f9c93e8b6728522394a1082cf273523969f38b6707d20b3c194846306424e9c8629415113e064c2a084170a1a17dc073807108621e843cf88e4a85349f45b383e9059e3a14634866d010e02241ff88c51fc14f9e9f38b66a82b1f4c2058670a18b0ca4618808696cf0fa45b38733274e43140f79414a18b0fa45b38733274e0b3c742879524ee2914789cf1300252d9e1f482cf16ce49f4862928b282b2364238539b897a29e2945d39b0cd9431616783e916ce49f419493a71862227c043850d0bee4f74336869f11b21e842fb80b901d2031c1928c1d118a106c23683bb07822ffc5e18c1f17323ca44528341218a2a9a5b3cd8b27be4ea455e866b16ce16ac90e806f25152af66c58abd0ce14ea61948f4525150fa61f493a9282a2314a13c4310866132403854259c2e2d7aa11cc69280e19aaa10c0130b464862a0fd219148938de1ac8e36a83b2f5c4538b9aa837187c30b8637075d506642b8082a05b40b45ce540b977a207c5e053a9a8160fa439993a908da11c40478e7b282a231433881b521120652a0bcbc317320d041f9541587d21e5460e5413973650467008b82a81f0d4c6f483baa81b411c55f53a991b24ea2a05c08d1cf64f7a9ffc341083a0fca9f8c08f08d54ea61f48733059e2284336866b0186501a716c24927750fa61f493a9059e4e0c0c994070cd60ffc462840924fa38b49ff93f108e5502641488d2a7ff118c9ff4e2d88c2307445084a31c5a2c8aa03ce7b09420222a02c3f320d24162a01c353071d500660088a517354ff605f812ea7c7304c4148c0aa7870f641c653a987d24e0c0f3939ba7ba4f0a1f4d3e31b164e6c9fe93e31b164f7c167940127520fa4239539f8026007a1f4d401183a4e7c6c593df095a1dc4a0180170d7e0fa2a01c7890e32308aa00cd8b27be4ffe61e8fe0a7fb4f8c6c582cf0ce2064c20493f1a7e2021a9fdc3c3175d4fc625188a0a7c7362c9ef93f108e2362c9ef8c3d27c62af600b8013157a133a1f4cc0118261bdc1f453f99f4e23129f8c08b1b1619c49d0866b11b2143404784f927e14fde4518bfea7eb4fd445a88b1177d4fd65e388b918294fc636a861b232e06d446253dd81764f729f7cbc51172304a9d4c79b1839426e9f78c00859f0b3c93e801527e24ea49fb909aa7531c3439e93f4a1374fc4167909b24fa0054231938307fe231473d866b0d3e062c1b0831b064210fc25693a918fa4fe470493e50ee21e746008c21182630645cd88cd0fb622949d553f9898e01c4121c24305fd4ea69f893a927054fc6167927d27e200529f6d3ed18014fc69f893f78e2e4e9a9f8c08b213600649c193dd2785426e167909b27e21c3439e93f327ea00540c881ef0cde39ec16487d10efe1e4442c53f586c20c94161822ca7e7118c2328014a7e3426c9f3cd8b0f424f9a9f7c72727db304c3ed8c18a7cf30749cdc8c507fe19c284dc01d00324e6c39984cf1b1601b484d866aa7370b3c9f38795273639ec9d3801503de4e9c93b8014a7d722d45e253e9919a232c9d9881f27694e9e19483210fa14e6e9cd93a70ce14f9e00e84cf1b1601b49cd53e5a78230829f1c8d90cdd4f8660088a317ad4e6e9cd93df83de079c337539b8032065433842cfa7360b3c286808d0032452c2fb93dd836606529edc70d06ba22829ebcc211826))) (q (q (ReplayFast.packedGroup 6 0x237c875427da9921e646c5822d0af2133c87b93a10ce61a3c00d850d243a13e433a84ad0ee209f430b8195184a023416994d321d50b4ea6487991b1608b42bc84cf21ee4e84339801b0d1e09f40ca808b09f2143430b8c5b243a19d458f8c2529b6133c00e84ad0ee2382416988e50a120034440822f277d14269fa8c25287909f6a6487991b1608b42bc84cf21ee4e843398c5b0a12487427c82cf086251640c8879f0d3216b400b833504f9540e223900ca9931e84a6454fba1820d5417694faa45f516416086670a8e53f4898922f082953fe021803f0c3946c633994fd22620d8ca0350f78f420b12744ce891716228c5c842c5a36253fc36082c50f3e53242568771097e1a7ca6d90f6aa030c8c18f876ea9ff08b4a648c250f3e46c433a84ad0ee243ac25f82c498ff10c463f54e386a650fa8d8c2c5094608b433191b12946005c3638b1f11d5536e9fb8bd4a99350bc11642c5845a0b3c162857929c6133ca64836329b5538e33292cf29fa538c89854fd86c20af420c53f98b56215a116c7a1045912ee37b8c12845b08b4250801b09763074338909527f136ae5d08dab16e552eea5d88c8897708b425d94fca1ef307c6088bff182e1f6c87b52e5918a130497254fd845a1284338818b183a4b9446254fba3f2104287bcc1117fe305c87b8ee0a9f32334a758df5257153de2268baea9eb34ac5d3427d857209f417f54eb9a562eaa8d9d0952366528c00b422d8f4208b29ebc25327ca4f5aa70c22b1141507e20687d48e7b486453c422da9c20b3c162873d045a507c59f86691da1507ea75941f1d0f227c3348e86a9d747bc2b692e729d6239aa70c73d058a0b3ca708ec986c23b22a70c22d058a0b3ca70522f86c61004043922ea9d7413c52254e1a83e19a4a718412a3df19c420287d49da30d84768504f8d8e0d8c0c9903b284108b639e94e1058a0b3c634866b0cda4c04a75854705821e7ca7a82c1032231a420182f9209e08b438b8a78a09f06448f7904ea9eb536c208473d8f3e1cf2a77c2610655539e2df8e408e7b1cf44754d71a86a232239ec2c52956062c0c894e706c2006439e82cf0a1a144427c945329de1a7c36280150586104420d8c1d086201c410184c701f2442c9c58b9902be2f545d78d7117c953be1b094ef29e719ac336856d031601c2a78c44d175553be15e841108623072a73c2c528463f54a0f54e1858a0b3ca708f1115d2539c1b082c9002a53b60c88418a9d70b1498094e988622312a73d4e1058a1c3c52294e586c62282a71c3631489538616293830326537c5224edd9bea206476e54df8e264952a6ec36129b1536e1b08a4484fb09f419554d9810e02240429418a9af433c49352b9a5722eb29d1c44d1751028608480a09da30b2420c473d858a0b3c1aa873d274615e42f992cf23f23b44860473d858a0b3c9d185791afe47e43ca8e4503261cf29d1c7a12745535659f808929a71f3ca518858a7474e8c162473d8e7a0d5426491f921821044722944b10a12cbe0478b2ea9a302147f054cf9c320e9aa66d481270639eca65c08d27b9532639988a0a98f11045d442c58f420b12a62c5bf0c46284aa61c39107160f7407a54c18ce2425473f46018b7e18042f0516da2da283aa5fc3b702a20efaa5dc8cd29765192a5ec06322ea0ef2a5dc829296d52e605f803ea01b40345e354b7888e2ef2a5ac1ed03ca19ba807d00f17b152ce72f8bc4a96306c473f54af81da17da8d9c547236546c62a391b0a95b0d4c1e6838a845b1f447b8822d10b152ae33686710d8a39ea162c799058952a65ef8df916f5529e43b82e110e152965f28bd50c4a2e02a3fc0130312526c038547b9f5e2b0aa2ec44107e550a61a38dbca66b4cd411c53fd88822e825a5c347175d2a7e0418b4b15610b163cf88eb183a518416290951b16143486380c7011a39ec2a088c50836144400684f9038a0b3c3b886c727fa514c336947f03ba07940c7906f102a1f1c0428a9f02ca228410483c107a60cf45758b6117862ffc6048be5175e229437a8377134a267c52d8c430eae1d546e2933984b60b2e0878f1e858b50a460e94610f3e0b3c162850d0a2213e416588c5098e431c945841b001a031c9ee81bd11d610e48a586c111aa0bbca4292af113e2af4141924117862ffc5cc8baf148a22949fd91e108820ddc6979398957b02e401f42cba8c2133c6c5806d0cd619c4a408e7f232e1a7c16586c50d822af4425947b118a106c101815f17862f945ea8baf170216fc2208a1a858b50a460e9461059e3c44162928b0a1a13e499c93fd0da950a660e946128ba1e342869473099e362c03694290ce135c66b88b80a9471f3c19187d49e4b3c9440f8bad168e2f02792cbbd168e2ea2165cd7f099e362c036806f0ce242548cb8f250032186c59986d50fa6023c16554a190963d12a4fcbe717ae2e6c67f8b82a93b022c42c549b90960aec3e85499831e02129b2c35f26c94ff69be870f1e221b1c46a8b370fa20c7c04153398e1e3c4430b8cb50d8645d499c87d10ede0aec50042c58e1e3c446bf84cf1b1601bc3ea9095058a4a4a885d10b04ce0edc1df83d327f9525e46d94910cd55256124838aa9274fec5cc54918b4a39eaa47c4471ba622d47e583f4a91b2ffc4528b98a91711345cf53afa75e307aa44cfcb07e1521e30d80b91e61) (ReplayFast.packedGroup 6 0x6543395605902e373ab01d0610cda0be40da8070ac031504335552daa5a17d2af5d4470f8e57aa4c1d5112c02049c8ba41c7890a121c18181c7130558069d0803f2a2157fe2688a98a85b227c3e3942d050557f65d08b871a9e2dbaafdcb910dea2e4a903d5f711b630fc233846900fe45d466b4641ab66316c34688bf118609241168feb2bf602342de9207153202141ac8391071603841488640abf7092446d95f9a79211aa9e2d3c5274254447628b27240600fc1ac80bf114219b433987c118b6230c12493c8abef316c46195f5849252b2af9c6890cda4a2c742866b030a1504620947cabe30f3c09755ef8b5216942558088abdb02340458854abd719cca419498a55316a495455e9817e3a3c339856f0cd9414637f870111e63c7c8288604a8ff5214a3f80869e4f1bf479355e78a8e2a5aaf2c8710a4213442d785ac9547151c55155e389ae31e2af0c66d03ca5442ae5d3cd2b962eb29c8c5412721577e42a88da9bbb5444a29919709c23772945d28b2ba9380e0248e02abbb15f433555db97ae2f9c6ff8b9aabb31194aa98084a8bf1c2487b41b183ba06c4a2f443b836a10eaaebc56f0ce5575633693dd0bf5574e38493a70fa225dc3a3558d8a8e5632ae8d4632b65448e60486f517ca2f542df8bc3068e304445c89dd14ae28744d68b6116522baca1e8cb32245573e3568c72ab9b3c1487b5509887e5422abfc8b92afd572e1a389dcab93005400b8a22ab8f20549864e5b8cca396aae1cbb117ce570c5c155c58d8207aca8855c38402003aae0c46318aa021a8d9c7150a9246ca74cc1931d3220429dfc06b277d56fe62183a4ab7b047401f46418c82145aaddc6c10c6a53fc08e9510ab7303b490b430594b639ac4118e53060a21caadbc9731246367412e55b581a20732ad9c79f11d556c6a4085faab5f275c5af55ada58e1a0c0e655ab8c520f245258ccd1a5e389c64f8d4f16b6073444d8d94ab531bd464f81cd0e4d245648a89eaab4f41bc2fb55a58cda544405f8fa6ab470b0440852218fb622c46b88e711dba2a9c129832d149a488414955a1863e088c13a4f99916a3dfc7cc559f832602227bfc8b51efd567622790b4ab3729a4646559985f20bd414955978a824b9aacac7fd151a0cd495787d50b4a21623e2c18b0f8a49d2ac9c8c5278603ac6205591887e4812ac7c24900e1563654b954aab174ac4967544192da08e2763cec72881562631d920aa6ff3f149bf88f0ab0f1fc459f51c78ce606fc8e3558586c2105aac1c72d198e38eaac0c321082555fe1a0898caafb1484337526594ce4992abdc2b9082155e62df8ba0aaef0a7c3dd5575803203d2ab9ce0b29c955c68978da69d9722c4765556f98b6198c332956d88620b04a2c889f082d55ae10080daa0470d7481155699e522e22ab3c3710bcd55962f185e101b236faaacc7f32ab1558e215824906aa0e2aab0c0890a994cc600e87152661557e11e82bf05fd557641e8014967f150459f5269837e01c28f8c36323e249a4009555b831619ca93ac35524ea01c2aacc42b06720b04aabc24905fd54be4648ced2a5d5536503954caaab064c1b191f119f6106436182c70025315638b836118a9554e1b191f09bcb017448c8a0d1bc9554641984d90ea9379661985b51bc9553e22f845d2725553661985b503f21bb2aa5d2cf2601090e15f8242a7431c542a493a0aa930d548fc953caa8f025c04c848aaa8b16143aa55438b7615fa9cbd53d1e064e5aaa0c00d118954fe50285b4aa7b104c208818b2a752a6638a8a98aa770b040385539807600e43ad553798b64c02717c5410afd09f63b884ad1c5e09f27f2c91908523f9461955359f9207fc37855338b1a45caa98c427090d54be34485fb118a031c642552d8bf618ec837552b81fa0eeaa94c12909c2010aa93c0e90bf55496a92824f18b64182a92c2f90fea1c24123800d0a824a4aa91cc5b1189548672f8b88aa3f0d1c9ff8dc5039e02b4639551d94da2aa2a8dc63b1855546608d803eaa2f18846128c2b15c954560758392aa271bfc3aa55118c3e140430c53bf81e24efaa87c1890cd954366899052aa171cec13e4ca199420ddaa84c169282d541e46688c92572207c9d154f7a9ee307aa82d2cf0cd950fe03591310856064ca1f54f58a9a4862a10d42118d1285e50b8c3ca9a710242a18672a45f1c2417c9451245e4182a64c45f08ba0052408c3631021516e4e3824f18b54efe96785fa85df0d540c982ef18d14e8627084aaa43b19b4335818b0a7a01c28f8c19318d244c42098673259e07048e3c56f0d39137e26f8088a30f0d6c8f85165907a459287bc54710761f3a284d33b0a11396e89892ce942f150c04448818a86005a288c06f238d1426167861e85df19cc2b791f905d7391420b832105990b3e385870d007d08b613e878904fa43dc1168675059e12b43b882ef26fa461c60e868905d64f14a2d44cf802e064433942ef84fa1e1447542eb8efe09f2169d3b729e909f63d094c90f32362c1168579099e43dc9d0867318b61a3c00e801b0a22143490e84f90cea12b43b8827d28a630941699197032a022c0ee88df21d6312c17782eb05da228419e94db0a1252b413a829307820f645ea8baf17ca2e045e184411d52042472d450981f2057c5ea8b9917ca2e045e1841d0792285a169c77128b2)) (q (ReplayFast.packedGroup 6 0x8b4424884b164e260ca8b8be5272620546048b6116522bac3b88c5b2bee0924af58baf04ea123c54c8c4b088213442828a8d0eaa39b41498a5f0d520f04819471d8fb208b460e83b32b66212c424939318122ffc37a95d11786305c5cc88a5068249dc852871d1d0a19b493e816903ca54b41418bd5175e58a4220942d937a4ffa38ec3b32b66212c4249393183a2e6493b8c092ba2305c8528be5178610741a08bff114a1f6411687e70f46205437a87710c8619d434493f117aa30945d793fb2c5216fc38e8441201626f44e88a5727fe0fc432080d91d9a071a852cbe517862e6420e834117fe22943ec822d0fca1f9c42588492726071440a86f516c22ca4575877111264294742866d0cd649f40c781e50a4229141048283175e4fec220952d17aa19048d68f1f0eaa295c6978e3b16a61c9448d898711ed46b6197825b090a394c52a89cc85074d9414150a597ca2f0c5cc841d06822ffc45287d9045a1f943f387a30dea2d845948aeb0ee2190c33a868917aa30949f88baf27f61104320962b214a1c9419791ad1bf94fc63448bd50d1e19d45cc884b10924e4c40a877108d250b4450835f26ca03e42a48a990ce613442808505232e06c43aa815f14ae2e049e2cccd1bfd49de5e195e12a220484344812b17022f545d791238882380224ec8b9068222744c589c314da4ffc79381692af911fe06c95b4876756ccae88bc30ee2305c24e8c1d07d22ffc60887db1812205c45c8b6116522bac1d9866d0cd605a42908f2714d629c453489af14b2270c53f887110e616c49f8960d17ca2ebc71e834709ae0fcc23f8e56876756cc32187712ba2305c5e1849d183a2ffc60887db1812205c45c86f50cea1a2462d83b329b62f5416a843506ce0924a568baf2c1e3bae1a38be5184a43acb1485bf096a29ac540898d1a163c9c6468871149216148b982af193e27f44b8823887d310fc46d43b397fe2e6445295b30ee22f0c24e8c1d0cea1a24346868f07663bac5d793fb08820fa46eecc2522450fa6ae28ddc87671dc4ae88c171786127460e868917aa1a3c1a08bff114a30443ed8c09102e22e437a95b32c0e0fa41d98be52c5216fc5358a811a16579479343b39d8a544474783b311410fa662d88171c161c6446d83e90456088445f88c30ce60bfc290832d1e4e33964398a6714f9190608780d119c91276ad986410cd6150460e866d187e3a1493b947d188223040c48a45093a06cc938c357047e0e4224ed5b30c8230fc60e866d188206149c983010fb22f0cae88eeb175e11041a3866b0a4205a474295f317aa536c3d18c0917fe1bd460b8b6116522bac3b8864317324fec20e8e01170253145f28c25278a16fc20e8441068e536c37a90fd24e23354ac180d1046e1272938c5bf0dea12cc2ee8377134a49c44cf50fda9b6402c06890fca8fb51f4a3f9392a98b1bd43b895c52a2256eca4280fd232e1f641d0819b135a292c6978727193e56d41bb5277978656ccae88c1d1dd62ebc22083470a8214840b48e852be62f54a6d87a318122ffc37a8c1716c22ca457587710c861c5c3e088db24ee29144629541272602940c4841b2b4a10e45cc93fb06022f9461282d5093a4f16b1492ff937a0fca24ec5bf08820d1ca6d86f5093a43f43418681122e56a45248a55188634446598d9d124543f6a6d900b2c5603640e688e591ca56a224ec5bf08820d1ca6d86f50fca4294341891b122e25f487e9583046a43fc47b83ef09ae12744df50fd8bba12cc0e6837711ee4bfc4d2825910c2296c72950a588820d1ca6d86f5201658ac06c81cd122e43f44be90fe9dd75824b0593928c83307462d87fd1fd60b5434786752b6657cc5ea94db18122ffc37a8bc32ba2305c5b08b2915d61dc43218eeb214a579c957949b0a920a7c9c98a452c1257140528baf0c822f94612834708822e649fd85bf083a402c06c90fd039a531287ec41d08820d1ca6d88e51bfa1c9c50787e5188626e448b8dc521fa0fba775cc1d18b61ff47f5868f0d1a19d4ad995f317aa536c6048bff0dea57445e18c1716c22ca457587710e2a236c52288c3087e02949038baf0c820d1c5cc93fb083a38045c095bb17ca30942df8eeb20160364ad48a4911ca26340e6962a9dd72f5438a8feb087e2f0c5cc8e01170256ec5f285bf184a4fec5d783470dea2d845948aeb1dd6417438e898d0d5226b45078e57096637f2320d5b32be64f143204eeb912a2ebc21f87151fd62f545e18b6116522bac3b88b9927f610747008b812b762f94612962b045e1c949e495f91bfa480ca3e8a19286626a4775562b912a224c37a94c59c7653144d2899f096649c652d8c431a2249c2903cbc3240e5824b058b992726080c7008547170219cc1e9811b27ba3b7ab14cfe317c9589e40582450e8d589662d88bf049e1d1ab11cbb5171200ac5b856218b4a1532681c5fb277e33dc68188c4ac3f33dc462874705f210e2b0ec06d0a99586e1008b7cac330934a1c5617a5523772b0acbd3172e00ac5bf5613aa22465c05f806d255a13842a6561197ba2f8c6e78bdf102e2f8ab02cbcd2c0a2f3ab07cc5b1d8a571445f95f8a7e319b4a8895c5232e56949f8560dac12377c7d3819527e33adc4624e8f811a4fc26eed5111bba18d4747812cac17119c46d55c5ab8a3b12b04c46911b5581e046801b0a86) (ReplayFast.packedGroup 6 0x2ad472b8b830782430a7afd0152bfe0a0c4708bd717ce188c5e28f5f1762590c6d0c441040204241e38dc7136626bc4a789d10296122c022832d1b41590e92b8b82a02b2f5c5f385bf18162cb45778bc52bfe1c6c321941d17360d04b218c2127724faca338f29154e2a947c18d1d131e26ec34180610dfe1c049ff80ad2029590e5e28b9b283a2f5c5f38b65165a2bbc14188e11832583c45796452c853d56805848501a23d52b22c41d068216fc311820101ae0f247008d8f20161114221899f134e34bc6888a43139e3abc2468c3306623f227aac17d065e3d52b21c63f17055906a5189770fa94a26944866cac7f2f245ec8b8b16e6111cb1ed08125673e7c6a1525787ba430a7afc3d106a6430c92b843b1ebe4acab1ad0b50de158ce74788daa56719b433985110ade1a74959880f037e0e3444f8359280e1d02b0bc3df2185371e1a383c71b8d584e26885af0a2957fe5eb95ff2c1e0f6c5cd560f978a58cc700844107aa2ec2affcc0117ae584c5e2963527c20a0c45786210c7e2e0caff96172c76583c5d8563b878e11041a3820116ca2bbc5f385bf18ce58e608489ad136626bc666894f13a23d840a58487034a011c20f8910abff2f145cd841d068230046058c190ee61bd45eb93e10506380406b8201079210fc220837711b62ec44d289a71a5e205452d894f139e00ac0a6848d01fa011419683b9077a227c985835f04a6099c89295ef15b21d64aff8854ac1f0d4cb07843b251319cc288856f25664a2434e563786e21792b1ac8e12c253f8e7f18aa6ac27584c5e28bd71842519c1ed8b9b1c0258ce1ef8b82ac6318cc1d78618ac5f0d1c4ee89ad1ccd584eb17961305062f145eb8c2128ce2e6c7008d57170558be605961327c22f145eb8c0118422f9c9dc8b9b0dea58b62df962b9e523dfc55256139816584cb0bc2831995584e9f08643178a2bbc5968b6517ae30046108be72772519c37a93eb0c4616fc7948aa7154a2aac4da8d1d131e26ec5218f6100c218141a3834d069e46ec07e84d709b22ec467e8ca511f223dc1928959123611c4829841f038a0fd41508926ac1f0d4c336843b914258349bc838d049210eab06c0bb036603d2b04c3df115d57e619e889b18e331c41c655f39e3e1812af5d5e5173550466109467282157965f393b92bc33cd45c155db976e2ed4ae8cb712b931aac79a4af597060d1c57a55c5976e2f247008b74ab772e443ed8b94a79f4f3c5e955a597a64ae49e7559997762e446018bcd16f255f62238e00aa3f43ec2f055119c5e5502a62cbd11e7e2f82a4ec6330c2d48a621f9228952b2a548df54998882547a0e3c235038d4b7e0b492dea0a3110c828547f89ca13842a68504a8fb0c9413a54779832207c61053f197fa207c60153a1811a52729cfcbc517ae30845c18b9b254b519c700528babb62e0a93bc57d10251b4638686d085071e8414151ad86ae2c1c45082272b312cae0218089165543f6a1a88171829429600a939e9ebf1c2473c4eeb994a33f4129843f284a313a75dc35724ad377600995c89a1708bc063940296a7266c4c84a99a8ee2ed2549cbe910522f824c1cbd110522f62490cbc5068e2ec238ec3470dea16fc4c5889d21ea296c25a84b30eaa1d5c76684d904b631e44908c328a0b19ac952867285071e64141449d84960bfa23cc7db11721bd41a0849d2afe342c22184451492283c26c8f1f18661fe41d9cfc916b50a0eae882830ee2305c5e18bff18221f6c45c83b32bda205460486f516522bac282866d0cd64a2c0b493dd0a421694a6d8bd51e4e21545358a7114d20c0452689a3138629fc64f887310e208bc16e8479173250e45d79613068e58a223cd3ff088a11e45a990b48a0b56ccae882830c861dc460b8bc3183a2ffc60887db11720eccaf6881518121bd433a868918b61a3434794db17aa0b542828367049210d4a568baf2c2e3baa282c7712ba22f0c1418c1d0d12536c347868d0cea56cc1d995ed102a2ffc5cc8505175e585c9fd84411bb914161a086430ee2574460b8c1d0d122f54a6d867517fe30443ed88b918121bd45948aeb1d7614145f2962921d616fc53584b3096a342c4c88f27191a13644839173055e2d6c7af450596c22ca43b8951101fa048c5c095ab129200aa141cc1d076656cc4258849272630245ff86f52ba22f0c1418b2720661a2462d88bf2bee536c5ea95eb045a14145d785492742312c1a384410ce658a414f8169137a0fe2141c71d183a0eccad9884b10924e4c0e28c0917fe1bd4ae88bc3182e2d845948aeb0ee22e64452834124ee2f94141868918b6260c5ea8c2505aa1ff42df9629045a264444e89dd131a43d454093f1133626a47498a57149212d45d793fb16a632cc5494283973210741a088a5109621249c981c5102a1bd45b08b2915d61dc4742866d0cd649f4819818503ca15043de8209050601c41168baf27f60b54a968441235a2f543208f1f1cea1d5425984b514ae23dc6978b531235260e5f28bc3173210741a08bff0dea2d845948aeb0ee219d43448c5b17aa30943fe822d27e22ebc9fd844121f91c7660e83b32b66212c4249393102a30245ff86f52ba22f0c3b887d9045a1c74593898317ca40cc3448c5b2bee1414a6d8bd52bd62ebc2df8a99068e27742688a570ea940ce74294990cd9141644a88932b66))))) (q (q (q (ReplayFast.packedGroup 6 0x596c379908907aa19b433588a106ba501c3a0961f09be20240c2854d025e220413383bd087e4fa4556890927a21bf483f8b94acb750d47cc93f5088e4fa45528aad12122a9cb2d93d0acc3229c7bf565b94d226ec2df8d1d244a4fd4b2d888f114e2e54336866b02d214841f991691e4d596e5348d1d136a16fc9fa898f1efe34041a6834f16722e5433586ab0a421814b2d87ba9f3316fc5bd8b6d16fa1aac45386fd1f3159767f196511daa0914b2a965f20bb0f44336960d049a500a7f1d6552ca23f8cb308bc69fc7594476a824527ea5954a81905d27d22ab44848fe32b8a599c20d824d07b659727f1d6512caa395c76a824505063f8c12683db2cba59964608f09001959761c9960d0cd93f8e9fa950320ba4fa455389af2cc616fc55689091a3a50d492093d12bfe229c7f190150dfa2bec5d555ff96da2e1c0848f3e9f2f4e749e68be316fe4ecc7cb505da73a2fa45ec8c0d15e62cc45c28c15201e306c5d982010dfa0d1c2efcdc7078e26b44d989af13ba253c4cd8a4313a2003c6fc84870916177c06a86ad083e0cbcb1a4ed5848a417476a866d0cd65834b1883d106a6500c450823f09521c6276ad05d048a3b541e883530cda19ac450960d09521c64110838e9dab395c9ce965120ba382412293f52caa0a0caff94352cc2397cb2e8aa7154a01bc4d795412cc60bec17b95cb1daa2e9c5bc8dc717b93b5672f8aa714b22aa4b328bdf1a920f6c76a56659a3a16fcb3255cb97fa228cae55661a73a2edc9e38bc116e22e7c5df86ab1da6494ab2ed6552ca24fd470495ff286a4e74a818e5f154e2aa455689af1a3a2424b2e841b2cc2598cb3385bf2cd25996b3293b52cd752a45d45669974e2de49db8a1aaccb39ac3b990f32cc9599e5d18b75078e4162b32ca59152200ec3b988a3149a32f468e85bf09b2135c4c78347069a0d3c5b78bab11e648943ed83051865598e5e48b731b8e2e82b30d3cd17c62dfc9d98a1b17595976b2a8e57048a23146db866aabff300c5f48bd9178e2e148078bb311460d1c89c8dc6a0bb091472b96552bfe19b4335905d00d6465c80e55ffaca2395c7448e09048a4fd4b2a965f286a3f8c1ea866d0cd6377c82e806b232e06540f383b9067a57fc944cbbd176e4f1c94455ffacbe51fcb1f505d9b6e23140da84389fc7597c92096532c7e540c7f14db78ae22032122c283048a389c6db4e2d9146379a713c3dd1ab136de1228e57117e230c62d82831b6e093c3a1889f277536de1228e572caa59441418db71c1718cc6644db79186316c34786751b6e382c7139653067a38b2713d435273a417471395d09c170f441a988a1071a382c07a4e27a7ea540c72f8aa7154a26bc52c8a692bc62f7c5698b49162235f45f08ba316ea2f747298a910fb6373c1a383c704b20e84082810104b6389c2c584931869578e72f8aab14862a9c52c8d1d0b7e1aac79f8abb1f0a1bac3028d310b620804aedcb7b16de2de43b995e31ca557469ce8bc916e62f44355921b24a541765bf93b32436397a6dbd39d1c12316c16a93f518062fa45ec8c0d178e2bcc5988b69170a30548078c1b21fa1dcc3ed8db72bee2eca6dbc8a30e3a1ab46db4245a0ba574492e95d120ba395c45f8c5b0cea5954b2882832bb657fc12295298c661864a948616abb74fd49ce965f286a5974aed939d2cbe5974b1f88a70682092c3a186f328fd597e5ec8bc7173a229c91055d1a0ba0a0cae8965787ae3562ae8d65120ba19d4b2a828307aa22bc31086332cae2ed45db8bc72ba22e22b2bce8927ea58fc91094352cae59765c68b6d2a421aac90d56579d123824b08c34128ff111c7f1ce5f1fc6571294bc447279d48865f48af316622da45c28b9d2c8a306a82ece5718b60b54b2a965105064a5cb0b83df1aae3a249fa947f0b1a2b2c5a08bbd176a2c245dd8bb717122f045cf86ab20b91636a1a83df1d12382492093f51cbe2a9c4c78049286a397c55689091d12382455295cb14d22a9c52c96570b7e2f7c5698b491afa2f845c68ba317ba584472992210786354c2c692d8acaf2f3c5e48bd1179a1dcc3559220a8ff3a24704924127ea300c5f48bd9181a2f1c5798b3116d230545ce900d1766306c87e87730fb60f0c81c86ad0e394a5eb288e57117e316c33a93f52caa0a0ca3f9297049657fe3a1870b0c66186430b84e52bfd4a5e920939d2ca6540cb1f95c50b7e092c3a186f32cae229c5b68b87252e2e72a3fce570d1a19d4b2893f52caa382474496572cba1864a3f8616acbb5944b2a93f51c123a243199656acb70ab478f5659970a38045ce5657a4824e74b29963f2a0657142df89dd131a2a9450793e90bca2e1406b8b9cacab238c72b5653976a2edc9e38bc716e22e7c3558ab4aca3237472b55c5ab8a2e32b27d07f1a3e2bea808cba1170e40445b7564d9a4205f276bced71791395e72b83db2c9957feaff8504ac9b395cb07cbd72c1e2e6ab25c2012b5d57feaf48e7b0a9a0b3cb254e579cae3c8caff4ef79dee1222b25c5710e81592612694ac9b93172c6e451f7848e47dab23c5790e81405680a8b7ca5132efc80ac6ab1c813d7e1e183c716d9395eaff8bc518162f5c5f386230b7e3d7c61093b928ce3ca455389af1a3a181426b84d9202a395c5d85015a02a57fc1e8835324ba10ec9444e578b7e2d945968aef068e) (q (ReplayFast.packedGroup 6 0x3ce2903c3e32a0545ce3869626a20f1564a9950d1811e4a0a828c55922e535763838d5ca0370774a58500b8942441a02fc2fd00bd3b4e48c89171866424447848e5a1a212e223cd003124e08cc47b42458fea406a07cced3048a054c61282830c862bac5948b6118122f545f28b991cae305c2df88a706821074b228b8108f203e40d888e511221bcc37a86ff0e022ffc3fa87430e8208bc2568375133e269c69789b91a22241c4e785e71aa6034447c895902fa4144a0b41b1914e0364341900a81f32e645ea83c127f60124a1e80f906be046c1dc83bb087e11a4233807f1e262124347920681f3291438a8e850a921a3c62d86730a0a310407c9607293606c476f543da046098c233931ca7a707e436f95f2a6a71ab4890c1f90dd54246411896984ae1d5a472c7a3083a0d045ea88a717ca190c29b87090fea1d0c3a0822f095a13241ba89a7120e3aa433a96028a6f305c20e834117aa229c5f285bf18122d845948aeb184e2ffc29b80d106ee26944cf89a71a5e241452d8d11120e273c65985e71aa625a464f87e711ca400a4b4c2370e4a0c148014537883a229c2df8537134a267c4d38d2f120a296c6888907139e56a46598f611aa61f9c48b892311cb208c8d087568a6f10741a088a70b7e0ddc5508237046a56d429b87e50d02239229bc41d122e24644fa88f109ae25a44e88d530a6e29743ad87552342259e4108c328a6f266c4b386050d5214da4b4c4d71a3a29644b48cb30a6d11e60a98bd51732229c5f285bf1812309460886fd2afe283c890909108f1448632181531cae2e641a08bd5114e304445c8c090dfa58a453589bd083a305c61293532242092c62d88c5087206d43364479914e16fc60486fd2afe283c5248c1716c22ca45758c2717fe42fc0028b5b0cea11e29a9c7d919ee3c9c34785210cd544860a98bd51732229c1418749095a50f433a866d2a12525a85fc8a7182e30245b08b29184e2ffc3ed95a89da7054c7698bc29f33113c41a88d09da7054c12288df0c86395e6128aeb165230245ea8be51732307c9d785bf114e0d0420e88b5088e3ca45538aa5155634744c789bb14863cfc37f8701282e46ec829903f1ee9389e416825b27a533fe3558eca87571fb4a2f4245983a054e1418cff1c160a0c72b9655048a33fc31986190c2e22bc28284e1224e0eac6c58ff307aa054c1d7828d051619b462d88c3117e557c17f94ff0f9a48421d5c7090fea42fc45080c10756087c1b24cff850633fc71382831cae091467f905d1f325944b2a939d22424d4c9da8bbd176e4f1c5b88b9f103e1aac769929aa76b4e7445a95031b7e4fa45e78bdf276a2ea455385bf1a3a52a29a9ce57048a0f441a995f70cda19acb068541001a0e326dfc81f116a4e7472f9503154e2aa455689af14b239ac484966326a62b4c5a48b11174635f45ee9667068e3b347eb88a30dea107c2108dbf131d4d4e40f8e5f155a24245558a43154e2aa4af18d1d0b7e43bc52c89af103e22d43558f3f237a1a0c7c286051a62136426b95db0402371c9128103174e228c37a8773131e0d3478f88f7065e0c1448d82e7091144869ce8bc115ce2c946038bd3279a2f8c5bf93b317fa22d437a82011e52228c5538aab136a34744c78a431ec218141a6834f0dde3abc26b88f30ec133fe7cc96511cae0914b2a828322421634642c7090fea1d043a1822f095a3f8c64288b528fe58fc817881f088e4d4a642d39d176a2edc9e38b7117121aac06b83c9114e33fc88b8a190cea26a46429060a8ff1fd438487410e8608bc25f84ad116a58fca3f908911420d74515957d145151fe45a963f273a397ca818aa72b8a26d44d18d1d2bfe229c67f8b6f083a38ea890c2830b1a3a247cc96512caa0a0cacc8fe3224251fc5de8adf163a2d545e78bdf172659145bd547f9fc656649ce8e890dea1dcc40f83d528fe2b2c5a08bb516122edc9e38b7117121aac10080d70792445c73686750d06134426c866b224e362c28c8045029a25244a68947199a34bc52d8cc315aa352456088d1061e400aa3fc81f0dea22d4b1f9407171a5484355844728fe2a9c59d833d1a3a094ca958f3ea80f22d4b085121a482594c45a95032c7e4fa4ae28aa7155a16fc4c789090dea4f427f1d29717813e661418e57048a3e6482e8e271fc5417638487f52a4a1d0a7f1d651170a395c1228f992caa403c9d88bd917d2300c7e58353114257dc33591271b161f04a884fcb914608045b48af3178e40345d98dc7078e58e27ccd6512caa0a0cb2f858d87be3562122c283048a16346abc3df1aad163612282832cae163276ac4471cbe3f2c9ff458d8506091471396552ca2190c9208ed50b1a2ed45c488a72511163612296510c86595476a96170b193d564d7924117162e846e28cdf01fa448276ad24127ea2fa45ec8c0d178e2bcc5988b69182a4ec48078c1b201a2ecc5ce86fd0786229c20e90392afe227435486ad141e27344e181a519be0fcc36c8f54848b091476a8f990cda58c480e80bf059e22841d58f229f333b54122965505064e747f1965d20ba3e645da8bb7278e2f045b88bbf17121aac9298201114e035c1e48aa7155626d44a58d1d148633fc0a686050dde12b402284d100c93e66b2e8f99088e57127ccd6551cae597494b965127ea58fca1a8fe3273a3b5412282831f32) (ReplayFast.packedGroup 6 0x2e6c7f093b588ce4c62998c93501b5493e3d083d5115e2364a5e863f04ce0ef41db835f025d395e5cd8bb117ce188c3d08ce11cae18fc9f08da11705395e5f386230f42338431f8b831b4258ec6004af582a623844718b2f1d562e6c57a8cfd01fa2f9c610946700c222d49274af58d3e501c9ce8be718422bd45d84a97868e2d4c6fc453782a61a7c07c8b8b2c062cbc5ec8f29154e2f5c4718eab0a6e2f3454b83d106a6497467e824d1bd12a5e4d792572cc514de5978eab17a62f64223869f167614dc129911c8a6f2f645e9871b0597501c9da42c59b9e36ec29940f98596302416286fd18221bd45ff86f3184a2f0c1a08bd517ca16fc4538b2916c22bac07c869f06ce190c72b841d0d8a1b1c740884b060230743fa948529364cc452280a521122ebc9fd84412c1e27344cf919b11de38ea162c2cb184a2f545f285bf114e2f0c6048b6115d603e434f83670c86395c20e86c50d8e3a0460e83010a6e2a5c45c8c1110961c243fa948529364cc452280a521122ebc220960f133e38ec1178245058a1d1ab07cc431a2236748df86052c0f096478f4a9785962f0c07c864306ce395c60e88df182e3a0434f8bd517ca30245e18a97184a16fc1a088a71322266c7f480fd16c22bac594952b170223649abc3d326ad2a5e1a088a716522d845758baf27f6110481c453785962f545b08be517862bac59480f90c860d9c72b8c1d11be305ca958b810d3e47147408301184a2ffc61396071172304429b884b07824fec233804904ce408c1de83b70236227c5228549152e1f5c12883170525581e5e1841d06822f942df88a718122ca45b08aeb06ce58a44c8898d1b7a26f4483899b149213647f4955f186611140e79416ab8306240e154118fda304a861c6f5180140566c78b849d1b363c5bc42cb81f21a7c3218e8d1122225c44c82cb163a2f3c56f8bdf177a188c80a841d11ba3034a5b8f29238a2a9c5528d1d13763cfc30283f307e2126481f9053042e3dd280ac2cb18152cce7068afa8597430c37e86f5112e224434f83672b822ccc5db8bc717762efc31195e317820b2c3ca925d190a2f12599d0c3165e1bf437a86f328222ccc80a8bdd17c22f9c3cb95f98fea0914910c9770fa1405686183671116504444888972b821bd444c869f2bf2501c1b3939d244256647f18f290f2e2a9c55589b51a3a290c6428d0121de3e14a959014abf30d9c44895c1280e581aa08d0c31122238c1b395c1280e5042ae0cbb5280e58fa861c8dd11c2580c5e296070dea0d9cb0790c318013a3607c8e8d17be2f3c2df88a7177a1a7c94b962b18194a5e46e8c0a9f4f377c7d34f55970a37e45d94f338026005cafc4e8d81f257047aa8f332512501a165c81f16822b2c7468b9f089a0f0c94d8aa7135e34746ce839f0742181412d825905954a2646e8bc49e672ed434f88a7178a4f1c5b891170cea23745999297178e2cbc1ea9625251e11c42d190230ce2024c1dc833d1e664a22b12c1ef03da42541dc833d26ca152494452979d1a594a7aac0f92b823d54b129297280f18fc02487a11e821b540f681e31db54a5e453836724424a5c40f9406ac4b589cb12562d91ba2f9ab13c36711ba583c31f8054ac4b03e4ae08f5511ba581ab08c3c916dd581e5778b6517ce3064596952b17053d5634f83672c062f6445a8f292c7e2a9c55689091eaa18fc1eb8054ac0723745eb55f9802a2a227c7c3c31c760ddc11a8f8eabe7205c5e855c1ab82578e4718bc4ab8303e4adc869f11c2238c4538be72c5a3082adcc8e317ad56d65ad9502ab5315dc2de5583a16a1bbaabfc5c909ae36f2abeca6d131525b64538917123623c44b680d104760deaab6c44527fd559645380d90d061792aafc8a71ec254b448c8fc92a6703642f2552d8fce08dc64f40f982a62f0c1b380f8a043229c810471d91461c728efc5c123bd54ae4539644a8bb22e4a2e5521916a58ba320c8a70c814fa646393e89fdf229c7f750c58fea43120ccc0190331484e45992129a07589468154b186c652c2a39c68928e54d1e2339346a6d307bc9b44e71916239c2a88c7fd2ad950ce38a9432a1cf229c873537387b24dca8cac345232943f642e90fca6a30d7c9a8530380be4c0a940c35f25014e561d08111021e4e527b2c8a51ec940861e490209fcb551c7f251df804a477a6f2cf851bc94f4e04b93d29f07229c7c14fa9916e3ea2a84c8a72ac951761a3945caa072294ad447c58f8a01c2a7cc8c729f147c60c991f0a23f1bf488f4fef87923fba7b1c03b1ec553ee44795f8952b0f0c54a549f914a560a595c03d16554b76a0e949e83334b740cc54dd86ae31f281ac4d9206906c631181b09dab22d476a54cd8d1254b2182c773060945560139154a963227ca6e42eb86aa0baaa39d47321ad4d1e4279346a75b1c4c9d64ab58b7e2ad29b4c08b26d14c161aa93049e77223c79d51c58d0647128edc8a523b546f631191bc9e030d5478050918e0242426c7c8a71b1d3d864518f60a92f01bca7d547f8be65332015c6290055487e33b921ea54f1b0495352998c4e4a626e2c33f1b8946562e291949cb30f8c72c503d914e40f2a2fc68b2b7150f642595c0a1fb1d2c87e504fa09e31a2a0ad4151d094ef61ab93bca6070bf498152bd8b824d8a6f0c7131bc14a0e2be92bca00b09cc8024f398e2e))) (q (q (ReplayFast.packedGroup 6 0x1cdc45045df849a52b400688c1190a0a0c7844479982e1e645e18baf08820d1c5f285bf16522bac82e8c11117211e45c082010bbd11e612683d923ee0124162c29d05320c6413a4233859603e45cc8bd51786309460e88df17ca2ffc613823311723044162869f0d521ab4141847917862ebc2208c170b7e30245948b6115d61c741e083d9170208046e38109161e26b44d889b3135e032c06a8ccd14b6266c4e88f610c16122c26b83311da51c765d78bc315b2031c5878b8101d63104024871d18b6230c124838b053a0a641ab833504e92c3e10083c71b8e26ac00742c58596307411980f917322f0c45c8c11058a321423cc2cb01f22e641e68478858b0b2c5ea8bff17ca03e45cc8bc3184a307446f82331172304461394db0b7e2ebca4d8b81058a1b143638e8111aa395c58780e101d63104a4291b314892c3e02483d9161e564c21b800d2286150476f938b0ce12c3e1ac8357161e29140ae8549203619c272bc66318b622fca5042c597862f542df949b17020f646048283178616fca4d8b81182e2ca45b08aeb15b2012406380eb18820b1433a871d9cae2312162c5bf0bca283c6668a551a2228f47f48605196646ec9a986e9021e134426b85af0b663b4c28c87e7095a3352119c2cb01f22e645ea8c25183a237c61394db17fe305c5f282330d3e0a0c38e83cd05962f545f280f91732309446f8c1717fe536c613869f05061c745e182c508f357dc7c442c597ca1ab4354869f184e536c5ff8c1717aa304416287db1812205c5f286ad0d522ca45b08aeb0d061b5c4388a8114fe29344da8a592c5229a47088729189e0d3c64684b30bba0c2c23c42c59822309ca6d8bff182e2f945ea85bf18122ca45b0864321d612cc1628a151316379ca7d80c7086e10d4a0192ab047e1c648448a44858b1f6c40b890514da0c1481382c48e3b1ab434f85bf178630245948b6115d62ebc1a38441132222744c589071d2624245368dc717020f6438e8c1115b2031c07585e5188219d436c88c508360e240248ef695b32b641ac8357148a3a1462d88c313912b661c688c31e1d1c7640b87db191a0aa438e4233859603e45cc8bd51786309460e88df184e536c5ff8c1718122ca45b08aeb17ca08cc5d78ad9190b236498c8e8095b3190c07c82cb18122f0c6128b9917aa307446f8c2717ca2bac5b08b29182e2ffca6d8233175e2b641e68baf06a6536c5ea8c851de219d47c4c3531e1e3e249ee866c9f1340cc23490229e1f395c1c64ef197860d341a78b2915d62f5477894fb001a230cb004ef18b7e283c6668d11147a3fa430293530dd6135c1008f889caf58040064c858b7e26446de899b148613447f480fd07760ee4192846900c63c3c2cc85af1de21ba256ccb9917aa2f945758b611652305c5ff94db04662ebc1a985bf1822205c3ed8e6d09b2135c1e68ad9069e0d3447888f7126a27e464286830d02245c299833119ca373a642d4db21d641446e78a6b14de26d45218de7237655ac3754ad98b7e26444c5899b14b63fa40178c4e846716fc1a38991131655fc6de89071336290c4828a5b09b23d847f491bb0222043c63c8ed31ca61f9c4118c9f04663c7a29bc7092125126691488cc8597054c34f80f90c860b2c44b8c85163a2f3c56f8b5517be2ef45c986230a6e301c94b8b2f181a3aac7948aa7154a2aac68e89bb14863cfc30291bd237603f424c8cfd1752043c56c8dbf8df63a9447b891712ae107c8298b42990b0b2c07c86f50dfa32145c48bbb177e1e5482e8bc4990b0b2c37e86f51122054c34f80f91cae58945978eab190a23a46df879520ba4f2c5f08c1529762a9c68e8f3f01fa33f4ae54dbf965e3aac34f8bcd17ba2ff46018f29154e347479f80fd19fa36fa642c153173a2e6cafd8b950f2a501c6425625a96623740a9869f17ce1bcc8618bd71cf2225c3118bb12936590aa59c8dd1735395e57a88e31cad50461a991f49caf1bd4600878f0dfa1bcca08912c95eb238c5cd42cb82a61a7c07c82cb179e2f7c5de8b930b7e14dc94b8b2f181a3aac45a8f29154e2a9468e8f3f01fa33f45d4834713ba228c56cd5cb17f114de4718c0a8597054c34f80f905962edc5c48bb50a6e578c5e09289165e2f1c755881f223a33f412980fd1e7e288468e8a5b154e35243ab88c929662eec3b8905d27e914de5db8bb50c464f1c0a9869f173e578c5e09289178e207c22688d1154e34746fc940716e10b2e0a980f90a6e2bd472b8b2f1d560b2c56c8b8d19fa589c4744ad995ea395c0a98b2f1d56589456c8cfd01fa16fc34f86230c1234745538f291842589e0f68b2f22ea168ca0395f7012619c256ccb2f1d560f5481185bf0d3e2e7422395690c462a9c5558d1d1486501c3d08f3f0c0a2db407e84d104020ef41dc86ef04a6227c1af85af16762b64acc84bf0a3209ec3a25625972e306c67e88b5088e350c07e8fcb954e347479f42cb81f214dc57a8e5702a63f2c5c68be917c6572c1654fcb81f2054c29b8af51cae58947e595cb87b6054c5978795049a47dc13a82951fbe0cec1c582f7113e44b27e5c0f902a614dc57a8e570d3e572c6dfc6230b7e501c6df8b851f96300aae5cc1b116a541cae58aa4ac4b16fc34f8b9d24822e1c3118e5d280e2db272bc8dd1cad52f65bc8ba7293737e47068dc69caf054c36386c51cae) (ReplayFast.packedGroup 6 0x1bd42df87730c4644fc5798b69170a035c1e482012bb61aa43569193104630cc491890d008e05344a493c594963334aaf51938d5208041e486f50b7e1dcc311913f1fae4f043f393c50d06109c8c953c58d5a1aa410083c901ae188c48b89191246243c197804710ee053436b93c512914f061e4877310e221cc36b832f2781576e5c285bf288a19d462e80fd02122eccaecc35b07aa573458d83b9064a098c02095cf88be508262ec623005643847f44ae3954e2a0437a85bf0ee6188c89f90fd21e631743559253238a2b8c5604c5d8ee62a0487e90f31fae29ac37a85bf0c4644fc5798c150fb63172adbc6f50b7e1dcc311913f1d1203e45268d1d197a409cadb86ab1e7e207c07e85bf1a3a188c37a877314b232cc89f87551ca6094cae695cf1f0a2a0c87955cf94b2188c99c95daab9b0d6c6f755b796d24ce45c24de5840241cc6f24c0f8bba542c64293b3238a188c6038c1b2b6e274451f8aa719fe303c2ee950b2766301c60d8f99164a2b9c93b80f92b9a2344419902716fe080478c9073084a3792ae6c7a1087e4ae41ad83d5115e3c0c9cb83b9076e18fc62d8541296a04bcae5c267284156de3118b5d164a2b9c99c95518f4216345bf4c858bba542c93b8e8901f22f245e78bcd17b22f4c40f86ab0ee61bd45868b45159e1e846428bd12ab62a9c4a589af14b22a44aa88d4909ae094caae8ba106b60f5445783b70776188431f845d01fa2dcc98e83c9040201140a5555d867e11341e19394aab74a6c4688ba1087e0d6c1ea8f03272e2c6c1dc902318b6150490c803e990b207c35587730dea1f6c9298e711dba2a9c554832f149a26bc52c8e6b0e4e29ec642550b91ba49daa64c44b21690286100862326a642d406a80a11bcd50f608486230b7e29344a58d1d14b21c9c00781df0122394c25980cb2b9d4f0610080d72b561bac4a4802b029a075c9915339936a252c4d19020a5570cbc439513f807600dc01c913ea4ef2e6c2ee88e90bba3a2407c83e30c862f9c6058bd715de2cb45b28c01183216fc31186f50ee63c2460993ed24ee205c5358a811fae3176439887106620cbc2d88cd50d5a4714736891f00ba135c4c289fd0a661ed4158912f000a1d5c62e950299ab16c440b87730dea188c2df8c33216a25fc4ef80d9238a559466a9107141e1ed452a912f189d3c267848f691fc24a462329228a4ef29644d1894b136a29346008c0b18321dcc37a862316ca2cb45778c13213638f4256902109a21e845c1863f22193da67b48363032640ea914c1911da2424e04586c71f125762813c63f20371e84b044f898a92133a7b4c84b058e50f438a8f0f8a921f5a784c6c5235e151c4248c3d0ce6144493b840b0fa532163b986f50eaa1d5c64284d92b6e278a642c7730dea1d547eb84d7096d2b0637a86230b7e1dcc73684d9147e2a0455391bd1f322b044919291122d2ad628892768bbb238c5cd85dd011e02344708e8901f230846058bd718022ad444a93c10a8e20ec6478c850cea5084338808903161c54ae64c85a7722d945968aef18422f9c42e8f091e1e2ec255acbd717ce4ee48e285bf18161bd43118b65165a2bbc6108581011e023407c8643156a0d6c78486750d02508459193e3182623247208aa7154a0d0c1a28d1d14d23212591c54710762c6c64780888bbb2e6c07c88e10bba1b540f481ed03de341c34f885d1d122f9c6108c0b17ae2bbc5968b6518021bd455a8bb1112a4f047878ed10cea42542a48b231def0d8c783913120f203122eecb9b11c23a2407c8be71842302c5eb8c012772177444a93c11ed22ec41ad8f09163619d46348a792992315477b8ed09ed3188c2df8b65165a2bbc42e844d1e1e19d46348e8514f208247ae8aa711a2205479c806b26013d761e189af1a3a36748df83a126721812787c3c3089a188c2df8f0f147e2a9c37493531f3223444198923140a16d40d38a0f1886583c00393949e1f16fc4da89af1a3a2d6c6ce91bf0c0a096cb0345dd97ae2f9c9dc91c518161bd461080f9156a0d6c784867518d217745538cff18263bc458d8a788bbb19d46348bd70d020d6c37a8be70c4616fc5b28b2d15de26d44d18d1d1aea263c0308605068a03f426b88f1122e0b5490e8a7929920ee41e083d715aa177496e4f09abca0f5c6ac4ef783225572778c8cd119210fc40a8c549ab31e6c6ac4e5788fe0dd2642c60509ae23dc4fc891b0a661f8c3d84ad98a8e556cae64ab597ce302c5eb8bb115de2cb45b293b9089a0f0c19f90388e6f022c0c8866d0ce615bc78b85110d3a105c0df91f10bbe153400e82cc8bbf15241648084859722d46104233916a0d1c7b440f9859603e45cc8bc3181208ccad985df0dea1bf45ff8c1120ba30722efcb9917ca307cad993af18122f542df88b5184a40d42238f29154a2a9c4d78d1d0c0a135c2ef8f3f1556290c8dd8aad121226d43218c1d0e6e23ac3ff95f7049a5994462473789ae26ec5ea85bf16522d845758bff29b63d844ee834f069a23c447b891712ae107c82983f505ae0a8424481f91e3d177e22388b517aa16fc6048b6115d62ebc1a38ab5272a2e041e0804908f22ffca6d8f5c88f309348fb82c484670b2c07c8b99181208cc37986f50dfa2ffc6088c1d0fea549482e950b0e8d08ce1658c2501f22e645ea8c1d11be08cc2ef84788e3b)) (q (ReplayFast.packedGroup 6 0xf2406b86230b7e1c6c6e68915097205344f5894912e234bc5158d9b06b60f5461186f30eae094cae683b7059e1174ae74d9ba1de2ecc59e86ab244a3e640284b6791c64b1c6108cff182528ae1e4833f1d9a363c6c98425047528a65c28b830d564a6c51448f58c46237451588f5144928ae46e862314562b0e50c88f592a223d2515c8dd0c4628ac52e894f11e928ae46e88e10b7e188c877871b1b9a2b0c5c183c90402439c60c88f516ca2ec475788e5128e0cfc08489e3188644aa4f4cdff21ce040c71443a59a3a23bc2df85dd01f227a442e8b67074a2e7431186ab1e7e181407e84d10f2a366caff835b07aa573461183b911d2099c131870b08be423451543a58bba585c1d24d9b87be012431f8edb221e147487184c9011a16f21d2c8ef0c4627a46cd8b6710ba296468e894b136a177438d80f911d20e9451480d7079208046ff802b21ce053434080fd122a135c24a90bb0eba1aac9eb4a29970a2dbc79f835b07aa308c07e83b90e161c3422e845f14524236a1081930d1e03ec06243a58b7e347431190ef067e0f0c8468b69074a2e12846cd1d135e1aac8b187510c09373626b95129b3717744778b6701f2409c3118a59129626d438d8d9b01ae0f241008af59bfe439c0a6868115ea245602389150971366e4da88a70c46340452c8d1d135e16fc5c28b350d563cfc30280fd09b2135caae8b6f1b36308a5b3cb6729650e9610086231a3a26bc4a585bf1ebe04240ef860b0122052c3568751008e0e944868449124536ae990814a96cf03e42ee88dd11de188c4a5961711eb2e0c06b83c90056570c07e835b08c223d257ac4d7092a1d52561c3d524a2308c129908c93d32bd45618dab0bba23bc4538d1d135e26d42df86231a02373431188a71a3a26d438d928b11c62dfc5b393b313d237fa945c6231a3a26d49dc928b25ba27a685d86810ef212e44f48a62a7af2ecc93bc2532b99373693b8d1d135e3732963c78f0a6d38a63408f809b5736ac57acaf5172d36ae56185dd11de36ac4538d1d135e26d42df86231a0238a493bc8e316ba306c9d9860509b2135c92e955d175938a64da88a70c46340468e89af0b7e37365b28c212772181492e84d909ae55745d84dab9586177407c8dcd11c636aa6e6d39d14b234744a58f972c2a308c07e8d9b8de6366a6d5d39d0f2e34744da8c1900c24ee45c192dd01fa04242568bb10a6e4f5cae64ac391ba2a0e4708c1891df03e45e78ac311de2a9c6d58a8315852b8e355929a95072b8c5418bd691df2b0c4778bcf1b57207c571d60317b123be561960317ae23bc82180f917b22a0c55689091556290c3558b8b161a2b3c560902716e52b061e482010dde21bc246848b084a109c228959c95071aac929955b17a123be2ee80f9179e2b0cb018bd917ae1aac52c8d1d1716409c5b9939d11de222c44687570c1237e412980fd158123be5b9820107924e743558a591346252c586871b0c862a0c5718dab1b9a109c6d880d3258e03f40848373174223bc6cdcd9b2b9937365a28acf123e017453a8a370fd21a143d195d09b571f748398e2917a12b8e3ef8f3d17a236ac4e64a8396e608041e4939d0f2a268c4a58a83084e36c40698c8502120dcc0a6832d174208bc0228dcc95071aac5a28acf0c862dcc1008a8315c6109402e8a370d0a1bacae88e29947636ae661955a95c71aac5b9820115060f24642833115c52a0e2d99073150621c2571c6ab168a2b3c38d864300ba2b8c51b835b0d0a2404ae84c8590e638a42464ae3968a2b3c47e893b123e25bc68e89af13462e8419f83c31c760ddc11d904b04b2037409b8daa958756e45e94ac1ab9a2e822eec0f90bba542c5718b3916022b0c5c98b8d17162e44afd8b97173a1dcc2df8623205e1aac7368c85147e46ec5604c8589ae13645618b391a3a296479f8d4901fa094c63c95cd170d2b8e2ee950b24ee03e46428ae318062fe49db93f117fa2f74a9a8aa724a64a6c4688bfb174e10fc1ad83d51e064e5c8118b1b07720edc62d8541144652d4ae5553597ba471431185bf16a22c6456d8bf9135e347479f86050f4203f426c84d72aba2e9c1ad83d5115e0ee431f843f16f223441e482011e6a489455686812316242424551938d0607f60fe86ea981f28fc5408877065e303c35886af186654d48c54c0f954e2a0451f91930ddd2b8e2ee8ae32a1632146079276a7833c0c9cb8c5b1fbb150459f8fdc981f303c821d0272739303e5f48e89181e2a9cadb86af150228fc4e88be317be207c5888b492bb207fc34184270de2409c5ba83c920864f02aeccbe90d5e1ac45f18bdf0ee6207c7eb8b1116922b4c8c5887710e61b7c3f390b5204e113c5ba83c9091556de5f18bdf17d2207c07c90271d96232494d88d116ea2f844498ba3087e445c1ad83d5272e408c33a8b1b0a823f7690c8a8a981f1e842c68b1116922b4c5ba939d26712b8e642950b181e2b8c7ee555f83f21bba8c9c8d108fa21da7eecc0d0d5603e47ee8aa724a630148138b7b1e6a3174084867501fa57645d44fdd8f421aac3118b55163a2b7c2df8d1d26723cfc3028b7b01fa134402483df0c7e3f7400d93d8997b34045278cbc95c71bd464285bf181e1dcc311913f2a163a2407c83e30c8656dc4e88a3f15022b8c81391930d56207c8e28f85158234c462e8abea327) (ReplayFast.packedGroup 6 0x28a661180f892271c24611473d81f200842ee8355122628a43c78a871516298c39e870d15ea064c57191311006093c288842b24fa4f24a104af58e1a1c2c53c4ae386aa0bbc0c98f2f05d60e1c062473d86aa2b8c39e801d048e324c036943b085a062c93a8e45058611cc046854d27bd1cf6571873d15852b8e035824f19252b0e8fc807103160baa531c0211452298c07c473d90021cf2545d25700411cf63a0856d0e792a1e07c83d114c709348fd880109923a6a514c0f900421774474473d898615e439e4913804203e4487c355120123be3cb83db23e917761aa842f11ba176c2ee88ef117e1a343478c5b28b6530c8fd8193102222ac68482b928ae1d22477c42f138e33dc404880b031649d46848f01058631ac23945dd8bb610bc1aa83d10f2e47dc1c5945b19ee062c78045db8e121fd4a2d83ab8e8e08b43a14021804258b40108be700422fa42ee8bc9171a229c5ef8b1116922b4c07c83e311c628a41d5844d067e0f0c2ed8be10dfa22c45af8aa7154a2ab44d189af1fe229a48cf89091b2a46fc8cd825b04b223dc4c0891b0db30ac47ed45db8e121fd42ed88c318b60b04a2c94510bbf199c20a45db8fea41848d98fdd25cd0eae01085dd11c62f8c07c8bdf14522fa45c68ba311de176c1d58be10bbe0cbc2278b5f155a242492e8b750792436a2efcbc917461b6435786b116222d244938943121e26d44a58b5b022e00ac2ef490f954e243c5af46d99d962aac52186eb0402177e92e8b7487570d6c38487f516360eac9e0945118b5176e5d188ef11c62f8c5f48bdf17922c445a48ad301f219d4340868307562f8445885db0bbe1ac435786d70db2462c4898c33089e2d7c5548aad1cd6242443a91690911244e33a869f18d21b6436b89b50dfa229c5888b4915a6190c4ef8fc905aa10943ef921d10ea2a2c53f8a87041229a4484901f1e4e12344c7910706d6179a2efcad316922c445e485db14b2252c5d185df11df49749ce45df9d962ab44848aab14862c44569925d16ea2b040158dcb01fa49da2edc6830d022a045538ecb16be1ac435786d7089e30cc8c58fc90fbe21d21d5c35b0e121fd458d90612112565ca6a40218bba23bc0108b93252e0eaa10bc6a90d5a249c02889fd20a21edc3d88217219d0eae07c8c0d0756302c40a88e3286a1c243fa87cf0fa2150416089128757302c60688e3180e0eac35591c5114e188c5aa8b1d15be16fc571844d067e0f0c5538aa915562ab44da89a3135e34747358a43121236748df83a10c0a46f48cd810f1236176c12a832f11ee1b942488ea88bb72d5456f891b0c0a2c746fb90b509a63abc37488f70dca120c8d143ab8d564714453862316aa2c7456f85bf0e362ea41ad8901180a22c49298aa715522aac55689b51a3a39ac52189091e7e46f407e8a630bb6462c1d58301089e177c7548b5b1f0642ec541c3431f01177e1ad86750dca0f042ef83bb0772117c611870b28420102372c675090a122c20d86e51a6e23122efc3c11ad5176e08385de8757188c2df8605114e2d5458e89270bb627c41d58ea894c73abc10085dfa4ba2dea2edc6230b7e18144538b55163a249c4a189f10bb6179c1d5d0bb09b9008607c85dd004228a447783ab1506205440b85de9457043c30545df9736304c38485df14562ec251cc425216928ae5159617170528ae08490171fce31722efc35b08c2422458d8c5514f10eae477862301f217740108a29102a23bc2df8b9b28ee30849dc93e30e121fb41d591650f9e1f447f085df06c6308c39b8bb1280e0cfc72e8b829453238c46e8a2b183628a4a1a4a2b91ba238c87e8a298fea1c2446e8795048a1d0425f84c9245e244e9739522921f10fcb0b83d51456099c1ad83b92046308c0498901059e4e143bcd1310599082e462841b1bd9008601094b304150e96224832f0915082e01083a5154e177407c8b9d0d5633fc4688b95089a1c246118b868043082c47783a5147e27442ee80f90042585c46e87790c062e0a3bcc8dd0c462b0c48788dd0e361de434f8dff176219d423083d524a2308c63490230e160102487c8dd17051de64878b828043082c1d28aa7147e274447785dd01f2409c514860304020f2406b86230b7e1c6c51c8a0f143234444a890ef1d5e00ac010814d01fa0254023890d1226248c5318779065e122c21f844f1a0e2eca301c2010792035c31185bf0212003c62e894718863444301860a947337fc33a871b121e1a7c3558c6917660d6c6118c7b0e1628e2487cdff0d02439c2df86232aca229c68082010792035c62e8f85006e040c57a814d122a243c73490ba95eb25244a38d2f1a2242ec25c8f8113d60d0c8c6805c921f011c48a890d121e002426b86ff12e624643ae842523420972301c7510c063fda0bfc95902fd082e07c85dd11de0e9451f8a81154e585c1054a2b86b60eda4b8d18b10ed23d661093b92535082e31185bf11ea28a406b83c9040225c45078a1914aa34444a889a91b9a43bc823802b029a040c023890d11e21c041a187570416364a4b8ca2904020f2406b86230e3625c45108a2514b6254457a4a29970a1aac67f88d116fa11343848c2316dd25c631188a71a0216fc38d8a2901ae0f241008dff21ce19d434084ad16ce3abc4b88a5d129e053404a8047122a243c85d8fc90dae529c9d949718402)))) (q (q (q (ReplayFast.packedGroup 6 0x1c34798819316ce1afc3618013113e04740628f230f2a055c67d92191cf6449c7f94cbd804228a4561870b0e1a3cc40c98b670d7e1b0c009869f113e17743cb8d3507820f541ef8cfb2432457c65e4cfb98b6230c15c8810997b064c90c88c51cf6106c219874901f608bc06280fd197a2e745d98b85114e38ec65bccb7005532f60a48aa7129632f4676833f17262e545b6844d2c9533b65c3802b16dd32f667d8cbc8293052467693a299f726bc95b4ced82923b2ca784cbd970e2eac5d48b6f1d9633b46c94b678c2e1864af485a10ce52b0e01085dd0c662b0a591c741118a130c9734af58d1e316c67b8ae384961d0a561c79711420d8c1b08c231a6a3cc41ef80f715261b0c102812d0c36127c3a08cf7118222fc8f54a938c2e186425283af0ce52a2e18e829a950f0d8c094845d08be018c1dd4a2991d200844d08a29113e1c5438b86331e62064c54388111d32104c16386c308e52a1e46192e70a824862514c8a10c661fc24d0c35b18460f5458d871712ca214c0c9812908be33ec03f83ba92cb00fc02083ba921f0f7c4d047f186c20d8c79885490fe2310445f91348fe346ccab78e4c8bbf177ca2c459389861d021a8ce1b11950bbe87d8d4e858b317c6f342879ade3b2a050c55d1f010086050962d014200845f34119849a4eea010c0a117be04645f086fd15262fa45e480f900420d54471842f0bba2f8c5ee8d7d0fb6228c1438ba3089a4eec5af822f1be10a1e3ed842f11621bf41aa83d11dd60e2c07e822f0e5229245338287191a10fc14f92048233028401080f902322f9a0ecc22f0e5d05564da898f0bc20d2c1a481d8823328a473287150f89028605088e311c22f5c05088e31816008405088e302320b1417793e101f20f8c3218e091802055431193e50b7e2bbc61093b9165a304c5d88d2d27c640d47208aa7154a26d468e8a691ec218143d884d70a663cec4fc41558c4630040aa862327ca16fc5778c2127722d945968c131a5a39043f187e1154e2a945558d1d148618148dd84d71e76246a162c0a111c6302c32180f907c6008417781190142238c9f0839511c21e74664862102aa38241b393e50b7e2bbc61093b9165a304c9f18e4119fe2a9c5528d1d14d23cfc30287b3015e135c10a835082ab3004704836727ca16fc5778c2127722d9460993e3206a232472087e30fc22a9c5528aab1a3a29a45218f3f0c0a46ec05784d71236245c4b289f5042a369a050c155004203e41ed8593058a4ef405084612045164eb018154858b00841ed811901f205541aa82c501424eec1c6824915860bac0368191271658341018eda8143008408c82ef1c12055446e93e127da106c60085931832302c670863f014216e640b8c128143188c2df8773227e32f45b28bb117060f1c1008c85287a0cbc1988a3f01421bc22c9c5bf181630646098773102e3384310863f197a44fc2c9459d869623da2c9c7730d062d945d88b83078e0804642943d065e0cc44e88a81090e532443842c581f20d542309319058a0b34176943e858b03e42308cfd06aa1064813809282ab23a40aa80f9145200820aac15511d10a1e6888cc3286a3a2ca62415582320bbc543871901f20084217835507b64eec1c6824918b60bac90e94072c190526a1a88d0823303e40108a8b0292238408c414986aa1c5c1648b23271e20ec00a8191082e561c8fc411980422a2c47180f906aa556457a819302322cbc16386730a8249d208cc0f900420d541778a8b11c62a1c2ce8af503260f6c3ce88af0c421c549f0885d02324b6c239801328425524aa984130cea35fc02f85550b721a7c795888717ae16fc0a482c526f205540638de70b26283c6888f551fd248940888b6e82930a1c28c411981f200841aa82ef1516238c543859d15ea064c1ed879d115e1884aac93e110ba02340e28119121e2d9c16291fb018e16ec28780450aaa1fc42a08e2f0ce619d434f859317b22e8476b8b73089a0f1c70389470291164e2df8d071a32379c01d8593141e33346888a3d1eaa3e14b358835124628142da8aba8b3b1c5447180f906aa2b8c2ce845d2631167669b92db07b61c541aa80132842151c2ce93bb26f2017c55e87d307fa33f22cecd370026064c2a386730b3a4b6c3ce83db0e2a0d546cd8811071a1f0c55e888704ee32926cdcd370026064c2a386730b3a508496d879d06aa0e2402f80c52702221c1fe8277223934de22f812519f934662df8d189a0f379c5078cc311e931ae0c9847300265084209805f21ed243e0c98355011a04645b3838910223c1c4874b678326031479791f08233038408c80c4964720f4163938e91eb23d45d84af596362b8e591808729a12a2e17780f9151623747844a8b81f2008454387150e2e23a43e2c355085e1f14ad18f030082021c042803f244d28a621793bc921f064c1aa93012aa619cc1fe854124d20e320aac0e102aa03123e2cc5b138e1fec3e2473d90023afa177c73d01f200844878a8714521e5438680f90042177457a819306aa4eec1ed842b05de1b1436388d90026106418b831f052928a6543870d145203e4010873d121e177457a824f01f20d540c982ef05d61b1c1c480c524ae04ca543c0f91cca0082531c06d00d6203a514c0f900421cf4487835507a211849288cfd14521c2c38682cf157a064ca4b91810831) (ReplayFast.packedGroup 6 0x2f445f094f117562e5480b8b7ca5bb47ac0108789234619aa96dc08f011a2204335528b97220cfc5d34ae9aaa63f745748017002a010c94551eba3d623a294bc76b0ece0c9c42b528ba68a2a7a93bc81917a149d6226835084df1da4137822329da4b4a8f5d19900421e2c8f587110e261c3c917868d28c249a62de8e4f008600f428c522f98d219aca118043007a489e8938518a3d700843c591eb1142177ca5884e3244e1dac13484ce8bbf1a349738c5b0d1e310416085dea3d700843c5840323d520ce5d18bb3170e2cf45828ac717562dbc4199252a45722bc281829aa3d72284335866d23d652c2201c8a12a6e100c3fe88c4a4530f5478d522798b61294333876718fe215a726cc411c9947ae2528191238f1dac7b88766a333466447451a38b4a16843b3519980421df4383918d95ea4634336818b19ee1d047ba9422a31b1fd483094270e8146067af9610a2d319cc0c9840921ee22828b2c5a51eea19cc0c990f72bdd3dde3d083df1eed41ee6d4917520f536a61ea8da8a2bf168428a513f8dfa1eca7b3c33f1ecd384637a8a4f1c21441e385870d010d44162df81dea1f7254c04350f78e161c3404450ef9d3e137c25f808892a70d8c4a950cf853e0caa128c2fb04a1423663482c305724874043507b86b60f54ae6807f0771411e7f387410ae201c2810d57917453fcea1a88ca9fcf1d1417d87409fbb054c0c895531da202120a9c08b011a3e22010c021016a1b040a9863328a6186427288dd11c23f748ba84632aa638cc487812c9fbb02346378465245257b24c1c983179d203e2be880e9c17010c01f861e8bbb0cdc133829a816b02d42ee80210f3a382a2eec5dd016a00847f3879d1fb93f9e47180b49fbb355c9cf4f758e1a495274cd581082d379630c8617023a138416792551e6133d690d88cc98d71c2c3868a888bbb177405a89a191c63082419d339154d177641985dd004202d43ce86331992355c1cd88af2ae6238c5aa83c127ca1a7c35f86c315260d8400a826111420cdc1108297008a2f5c6058b8310de18a47ba48338bba008405a879d0c6633246ab89a119da238c4194a939e6204b467a483390ba2f5c6058aef17062e6c6008bb116ca2cb4314833f089a4ce47f78a3f154e106c212842715261a7c7cc88d110663792549c619152653fc093955506c63a64635832110213cee6058b831762304c10083c7089a56ba717c41b293d33b61b0907a8bbb02d44718c21004202d43ce8d5711c617743198ce11e4633b49f28b550d3e1afc3618e2f10de4e8c4664e2f87821e7471780451e763dd6553894b17ae2e0c5cd820101ae053279dcbd70c522e0a717caa7176211345eb89af13462e0c5cd8fe1067e46fc19b8d9304a6386e117829696ab185c30c8a9309ca2d52676c633258e240425f9454950f08045c1486f9d9653aa2eec35b07aa308c6d4870b0e1a25940c9812910a6031422f8a8728421afc8e345d58c520804377886f091515ce28e851b0ae616f205ace2f0bba054c34f80210c661e84670890f2b4a2a647928aa7155a252c4d78a59121202d4acc85d5078222ba05ac5dd1c5e00843198ce1121e2a643d081530d861afc34f8f23078202d447445d5a482175470d8a9109a2186c07e92b719d92a665e3900d2cb22f6205acf25155a24245558a43154a26ec55395a50c863cec9fa85d5016a386a2eaca9916e62e2c83f8bb4816b268c92080b50c522dc45b68b7d114e107472085d506ed02d64d7894b2482503405a88a716022e245b69057170e3f748dd8201060245fc20f9582816b02d48c98f85129650344d79241040241cc37785b11eea111c840901109162c048bf918a9eeb080437785b120e6464c7c2894b281a29644d789a324822c245c48bbf173e588c6c98ac11fe21bf4226917f0202466476940b5929650344d7924116e22db457e8b6f16fa111c20e8b431e8e37148dd8ff11c82414c05a82591ee93cee384824515ea08bc830841b1fcd3c967928f3a9fcf49045538aad134624247ee8375114e2a6478c8b729fbb2e2482c8b6c9e77374ca4588d09e672dcc1e38ba09e1329a43ed8c8d1146327c154915513b93a6e5b38b8a9cd3329403f8cfc9cbb018c98e4e2f9c66008270dd4b716f62e4c7008bbc9c0f0b3420a4d07837e03ea5aac3af15cf19cc915866c945318a499c45dd91d228a401085dd2ae618cc51485dd0042341c1cd8e070d3e1b0c096861b09a238245738c0d17b2300c5798b3116d2306c5c290fd0ee633843aa8b9d14ae29746668d2f129e38a2573c149154e2aac55689b51296268c52c8a4312121e846648ae7179e2f345488bd295cf50d47048e1b16aa1d74548803916ba2b9c5cb8e2916fd2d5656f8b1d16aa2dec5c98e298c52408270dcbf915b62c645fe8b9116f21d543148ac09c0f186454983af025a19cc336808d245537c63ec88c1265d36a61ad845d220935f6a128b629a0f243c0104cfb918a15fc9734cbdab762e5a5b3c3c31b512b0e5d38bab0fb62eb22eeca2900421774561889f0e161c346f88f311a0e32f40c98bcf17b22f444c18b6711621a7c4648aad1212064c5b386bf0d863ccc5c58b731afa2e8467d844d24323c642a6841b101223126f8c6330041366e12587489afb064c1ea812910a6031422e845f01f61a3ca104d6f8dde34ec7654d078e16)) (q (ReplayFast.packedGroup 6 0x10c02080871e0a1db43878856862f008413883170d8e11949be88dd29be064423286c701161de41aa866d15b21444703431784e223840108789062d13b639b8b90862f09c427686c5004209bc66d801b06c6064c0098e99109e118c7b4895311ba0c5c18f8f1721f71db4686c3db245509be3898361002a4fcc427826e99b709c427686c500421a7446a92d28d3b213c04384e3161513b613880210b4e1a743c484ec8d3b008413885a70032064c63480130ce6151c29c88dd0d39169e231927e89db0084276871304e20054426809c89db09c401084ed0e221c3c3838043007a02249178d7f0a3215d42de44ed9e0a133c643927f002d133e42684ed0ecd09c6010827111ea1c44389870f099e06440f78e64899f343466d88e300421e0c47a82710b4e1afc267801308ba4d9a2d3c6d50b4e16ac8cc4d0d99b6238c010878311ea1c3c3898711113e09c426781931a1a023c4208b2f1d323c5c87d876d00fe3cda87dc6150c2203141c388ae9e2f20cc78b94f499b700843c48cda9def26bc5b34d0d88e61de266dc02104e2336c2d38d0c99b7008447a870f0e261c4444f827119b6023c2d5808903261de48cc847299b73bdc03f8cdb0ed93bde77b92d30eda021c79bc31f12a53bde9fc832321f53996045808506c61de26ebcd830029343627486d491eb09c40108d0d0f06238c78a88f5003a0d846c18015032207bc7838ed11bad2ba666e8ae89baf399478b88331bad23d601082711a1a1e0c78a88e31cca23d441c8fcd087a3cdc0c591eb1dee138c7825269889a2ec28f8cba3204218128f5cc8723d64b4a47ac0211a1a1e0c73288e304e247c404581911dee3c1447a84a5212a144478b82cd22ad23d601082711a1a47c4361936911c61e0c73287670ed620541298c2111ea2a9c4d78bb124ab48dc5cd51f18f063c5464391f11e0a004c7fa8952a3e31e0c78a801b24d13c562d385ab0ecd343601094df00424954a728f1504e249dc0c881ef010a34343c491f09a1b177c6865277804209c4a728e4d24d1495601094df00421e2492a52698daa4d348e352559e2a09c401091f124aa1b548e38c872aaa4d3292ad1f10042399413881911dee49547824ef783da07bc77b52558d86152484a867517ae501caf551f19e2a09c4010929723e2022c5978ff5190e254c9a651f180423c541389419032207bc27194b10ef31de420c51eb908e0b1c3eb89530a92010a7fac31f06461da278ac2710042169c2d58e8d8f161d9a727cb9117ba2e9c57d8b789ab32fa45ce8bb315f62e123f9d27717a51cde5e6928b1d1910f616087f30fa10b4e7fa8c0284e3008413888e305a61c4c38784cf032631a418c86730a22023c29c843c8633064c7278c6885a70084138878305a6360c18c808d1ab10c6601082710f060b4c1b088e306321cdc6434cdd89762f5a56ccf170cd920ce0368f148977188c5f342d3804209c43c182d3107e468c3b3867309da567a169c27111c60c640108783190e07ac22f819110664f9421f8e650e6e4f9c339866d067a0d8c33a8085094a1d9c66e881517ae2b64610941d11962f9c1698aa70b7e12ec4c74ad98f0621ec3a0483391c600843c18ad9004220cc643469d8a2210f634e82cd03822042138c43d04e2008438987110112064c33985a10b4a023c046831908e61e248ccc26b0ed9447663e8020a02f1bdc40c84de84e30c6488e8021087a023c046847304e2405a8b6c5a50b42378215ec2bd082d447618c843d29ca2284a6980889c9f575c727443d887a23a239bce650e6d39363c48020906706444194c87a38e01fc643876890670084732866d0ce63c5c2b785490d3a3c140df83631d3247c221ec0210f12008421e87070e1e1c4c38888330d1a35fc934443d86320084a6f843c99b70ca442b44df9162137a645c81911621f6c37b84df8f625474745443da9ca1e2c78288a119b6102434786731c9a129494b43198042137c3c188e32aa610f46458d6929be0c6221ec4df11c6554c0108783099e10f4046808f1ab320fc04e4ae9a7722f9c5d892330c09133e388871314f110f6471955300421e0c18c83611b0600540c891310826106410e8223087a0704336443d887a447426783dd0262081c0f844cf9ab23a9a18cc8e32aa600843c18ae91e0a336c8b684a5099e19cc420818b0ed21a7418c857d0aea221a782c04100861daa66dc66b0cda06448e384a500852ba6aa98ae910723c14558818b19b545b6471851100421e0c3b5876710823dc416681911cca3c5c20a50178f12346a419c0210e221c4c387878b245d137e010919909be20cc80b9553156a449464591eb1e22495428894d9269a12ac2b7869d1b46540416650178042137c419901709e2527280bc68d202e1c3c7278c8aa02f1a342ef88a11c9e0d849a6878b252d20ce634866d1066322e38887131c1520ce4508c2306c24d34a0d44df804247ac26f889f0e221c4c04481932aa631a48988c5a89bf47ac8cc802109ce20ccaa98c8b224a137a419d2dd0cea00848f5808f011a1e2404e8845102a346c12991a309ce466434782032452322c450867327160cf41b183551db6137c744939d095a20cc5ec8be917662e146fe8f5f021245b2419d01711620b4c41992759ebe49d2419d39d174220cc5d642d3979a2f749db8adb16322e447c182d2a02f) (ReplayFast.packedGroup 6 0x2ebc1e3800f1292251c5348d11227e224c6fc4af1818e213c9628af1114209cc1aa8baf161e2f0a748c0df285e3a447ea84c7097a12b406f8bff173222946088c170fb61bdc3608be516522bac32194d117860d0445c9473184e302439390f5102e39d45248a4b0b96172426c8a6714fe3c9c89f8fd722ce14caa39c0df1d2212f42638fd529a2307406f8e81109e30445e188b928fe4e0c0b48b9928e6485c27b850d17021db420e906904e611045d754d18d8e1b1490c8a4527e64b9c60e4e9181be50bc06f8bff173222946088c170fb61bdc7488c1d01be30445e188b906821a7ca39917b0c4218ec06394811702148420e83c904020ddc4d289a71a5e29b452189cf0f621bbc433848c9d23037c60e80df1d02118c5ff8b99114a1b045f290d722f65334310863b018e19c463f8b811b6e0f2410088c5083646e44a9836301720c7c1df8baf067e3a4400752cd8cca4b3ca7e92cca0a3162c8284f178bea17ec31d906f1e2d3606a2d8d80a583550400692c0a993129479545638ac6157437454c58f1a09a434e87130ed152d660986f7180152c627184aaa93f1bcc450549d9d5a2312a3bc06d098e4542a30c8a128b71c443898086a2a317d48a885faa8af1e3414a4925924a2dbaa2ac1e711b54a469489392a8a7063c33951ad9092151c64791aca8431a243fe94e8a72f1bfcabf4e8791360fca202c8d511b21a243638f69284233b4545888311424e5c74387fb0fa619c420288c4a0d32e64a0b90691e315146344866b0cda062c640930d08c24814a48906f22f550fe67b8071118a0be43a14c81880a320446254278d8a062c0de86711d322a2c2a653f386c2005416193f3082147d61ec91f4a6af119c9ab515f8d82023c278932f2676457a448c8910f69506606f868911d9501e38391a31cf61d045319046a7f31a2491753f1811a4d9a9f3c7110e2602129efcbe71b8e2ec239dc73b04594f5e9f78a691832304c6e78c00a793037ca31538b8d8a1b1c04152f581d24e02966c4632716021a917c0df183945b642693929f130d84441490b8e0e13147ba890b1141133e38884ce92170d8c78243ad83224e4a1d4c26924f1037e06f83a90d823a521d4c63901be1e2446e8a9b1f120eb4387884318c21d9c3b484e309ce0ea41128041017a398406085f90bee13ec485937d087e01fc0f0815f252d0eb67c480df15361e249e4916d109a4cbc96a83ad11b545b69e480df0c721e2446e88e11f122a6c91784bd28fe2b9c9e3916d031e004c7df884f25ea49fc03f876d09f6057c73192cca2db18e43c48a9b245e51fc25e8ae7278e39ec9eb91fd0e2631f48b6822503ba0d5c3b584fb02be4b729e4c0df0f1223744708f8915361b1436388d525a648bc25e93c9010e1c4c63e82250ed14f2631c8789153648bca3f85f70cca4bec31c87892792227c062901b1e5d4f268eb92d2a45f18e42fa85f90d0e16f428f83db07aa055c96e4f898c72037c3c488e11536537c7c493c90b4e4f7c046884d09ce4b5404e930d1616227c917808920360a040c981330a3617cc06253df86324f5e9eb84bd007a010c2b953d78bea1a1c59585bd09c614529e4cf8901be537c31c87890d8a1b1c46c88d525a61a741b181931cb64e0c2fa53c78a0a1534573806d232d3e2606f8c6110861c3c6768f6906c646b45588a8b1f114f06134876ca51f474c99491c1161e4a3a9c7c1ff090d4e2e1b18e5aa7030d54860842b05da105a9b3c8db03ce2b9c339934d894a2c2a997c84d2c654b3621f9296a41b1c4445051af9f7e48328b6c35d18f9457e8fe888122da558206fd2fb01bd44ce899857296ab024c1df4a8b8d8a1b1c00b40df91ba037c545915f0d8218bc80d8b54a2bf237406f8a8b11c218e48af863917ce30646058c13102e1bf45d88b6515de4fb4ab98c010ee6398c80d8b9b280246049ac8b83095a189c84d8e751492294426b84d914aa310c4a78e531b3a570c0648c7295173da46768a8b235a3f828afc79509964a1c99786c521ee064c339912722bd37266e48916a35b1b1442485472b1a19cc38a959ea127004c00b803c9f7f080c0dc92cc9517023484940df81be0a0c545863d2c112a2e06f828311c22374545862f19364bf445780fd09a22d541e08da1178a302c60c8bb1170630041a3844104021dcc1d089b1135e296c4e88d4b19be122c1298b9b065a34326d0c709250d2a2e06f828311c223745e28bb117062f9c2208201078e189c6e38109252e26cc6d0894f029601147df8a8a9cbb541496795a69bbf006c00e836516352a2e46d828307b62a2c04595ed263a2c9c13a4a8b91b60a0c54591af0b4a19cc6ef91fc951739747b88a8a9f7f0a0c1ed8fbf0116079c98e9505235a09d27dfce8f08d601fc7df40df81be4d1631e901a98570aec19a832a946f18f490580ef07ba562c31e83dd185608b445740df91ba1a7c36085d10c862f145d88b8317ce110410086271b8e4a5ca4d8b0f13660d9c2e58a430dd641cc866868501be24f451b532f8c72426426592870d0e3644990c5bd0a294b765e28bb108824a5e5e28bb117062e6cb278be6a4ef0f6cab1522b96f22e9c5dd8b0f17b947ae2fd948101e612a4b0e4f17a3721052703c84723ad2a8e4228aa299b709ac1ea8f9b1d792b668d184a5238d077e5db8bb5278e2e7c0ef8b708e6f))) (q (q (ReplayFast.packedGroup 6 0xa142638195075a101460e80190d1240cc1f4440581be0a140ca84c7097a010460e86892a8200346208aed01e249c21d6c195050a131c02080df0d8e0eb447683e981d21a24aa0800d23c20814ae08c40875b037c7408041050a12f40ca8b27010d065606f8c1d075a065400c804101be1a243369033209e478405d8f13218e212c316960b07d10eb606f8c1d00821b140ca86c700263da436080df0d1247841f480df0d82010414281950d8a1b1c009884b075a132c613868923c22b947b4869f098e12b41af908915d62ca45b08c1717322f0c5ff8c0917ca2e041e4841d04022294233884b06ca442c13380fd0ce230ac3e680710656066c196848d13a227545268d1d23b6290ca968609046a41cc6e443e997322f0c5f28b81175e1104b2743ad8e1e318405e90c709ee14343b34195808210140ca91ad0759065606f8c1d01be0a1420284f9098e12f402086890cda06540c88185010a0794141807118821c5c83e88c505ea0be4450822507d20f8414a43e9850618ec30c80492265065620286890cd619b414284f9098e12f426584ad0082037c0ca806b28be06d472e88c50fb21ef43168ca9182e2e645ff8c0907d22294595419580e250840ca44f9897a0104a0c937d0e1e210c61f927d190e13e454f440581be307406f86c100820a1425e8a630d8e1b142028ab11952235425e84cb095a3202654d07d1489320660b8b9917862ffc6048a45175e2294a4284410fb22cae9cc8a4b22b52ac602084bd14c61b1c36286c10c76517c620822d11aa44cca42803c94c71b1c362870f10862a7c9c58ab109f23602441cb8327be2f12280cc0b21861d52142d3f905090eb6046854723f90a161428041187e3a143368501277e549c44183ad2baa2c9c04243ad81be0eb2441c08b1ed20652280c2850a010f163cc92f286cb119c9ae4285a45e1b1c36286c10082037c34490d722f6188431d8405290215242a08285277e3104aa04285818e0a145e18baf17ca2c3c5c04285a0fa0a1445087c70f8223140de91b908722364009826718550a1605e88828083037c020828514c60d9426584c7165630721b2c0df050a01041b2942f07890d9653180df19020d4c45092c506ca1a24a934c8194c6037c0208e952a2e2f94a8d8b81050a2f0c5d78c1d22f6031c5874b2ba8fe1a24336866b289a39fa1e2c66d078a5752531c0df183a037c1428bc3182222e45cc8a6328fe0104344866d0cd6485c0b49491170210741f4906895e31dfc3838fe694c7037ca178a62951716842528ae694c70104280c0df0cda533460e43c5abda5152142c0df050a0f1426593bf0a023072440c24723c914063448cf7138d0f16142804101be0f1460e84c723f212b406f8c1117fe305c3ed8355293e1a244e3866b2b12508ca7982f105f647cca488e7b170251449608411078249cc2d08baf018e10fc5f28ae5275a003c6138949128e292c6218727111e319a1e2c0df050a010460e80df2a362e046088bff182e1f6c1aa86890cda10bc4e390cb22f651443359527058606442b88db705e22f94a8b80c7175e1484440962127260f1c0078411148a16844a48947087e4eb45348c4318ce302444a8f2685a3118cabd42c3a11a4672142c04101be0a14265942f05850a1602080df050a3072161c66d18d2062c8a8428581be2ffc5cc88a51822305c3ed86f716c22bac344866d299a19ac6349477031612b425e94231cf6524464092e71f12160493985a1261a10445f293ad175e4fec21f8c2718120cfc3938817149239d462184d72729010606f8af1050a50bc26586c101be545c020428581be0b0c578942f01be132c36285fb29020a1400d854d05a23072142c4cb0bf6037c820863b1702031c3108bc30d822f9474086c523d6298c46c88d5161e22845d7826705090b0e06f86c115e2132c1619517151601060208c1c801f08041e3800e8587037c740846315e2132c1618e5b06c6140468193588587037c5cc8e8108c6305c6088af1099641042fd8e910c4218ec063906f053e0c7c5c086710a420b0c1b180b9162e3a64604841b102e037c3608be50d3e0f2410083bf175e003c4a4894b14d2274451f8ded0f6d0b0e820863b099617ec83786710a42037c5c08e8108c63a4418f82c3053e031c3108b990d822f9460b8c1122a251dc52291b9284e12946a28ca9175e30241e286fd102e0d9446287d904021ed49bb800e9517199434392cf06aa4e0497a842b1d3217bc36386c51516005459545018cc64b3c2658463220e4b347f385011421340e265863b0bf2038c8838799250d2c5e38388a080831b04820863b0996549c58b93bf0bf6031c36386c51a0633dc46c889f0e1a1c2c88389c700820efc9474a638996410431d915123d6298c448c7991a290d9606f88ec85a32024a4e4285899617ec820863b20de19c444f80bd2c3e51dc58b806b0a9a00741b282d1077a0cac14782850e891ede44887b69d23254c78b4af181be50bc5788fd5098e12f474880df0d8e4e0ca68947f183a39feaa08eb7101a39fc9604af181be50bc748951b01be2e0436095171d022f94a9385f50bf6031c578916701be2f0c3608be51d02236498c8b0f175d459e06f8c11182e302440b85fb018e1b04a8d9527162e2e045ff87db183a0d5406f8e8108c61b045f2869f240a0a7c18f83bf0402) (ReplayFast.packedGroup 6 0x2f545b08b290116023c7b485a708c60c641618c111812236c5cc86fd1ee20c8c453831d06b6289c1df841b01fa048c6118b81258600ac5ff8c2712921f6c5258d2f2b563b84ad68728863b01045ea80df05862e640ab8f6917ca023c18c88df01162ebc9fd833f063a28544a689a51b2a12747ba8a8f148912762d38baf00822f544538c1718123da46088817011e0c645b08b2915d6022c5ff8c270fb638a454792ad17022b9c04384d10c6a05a49f98e3d1cea186420d8a5f01fa38ec8ca81cc863b037c2d3815708c6236c18e832318123da45f2808f0632237c52d8aed1eea2914558843110161272643c70724f5320604793c704da021a63fc00d2a82555c62d4c3f84920e42615c6350a060a6c14b83e10492316caa04b2b9b16449c4ea926f0a291f063e090a28d83212c46d83210d824e9a591c33321b52bb62318ec5102a023c06f8f690632169c0458e09184e1d5426892ac9563316c90e4a8f89c24ab2546cc93049601c2153c6ad22dd055e60e88df0bfe055c02082a701f123b668088ed1865298e1a983b72be20efa153c2a702ae01042ff8c250602037c3218f6908c630441618b990ff22a34191846312a6441c36247f99812305c40b8b6116522bac1f185bf184e2ffc3ed87f90d5a1aa461993c514fe3f5c43888730662462c66a9565120e29ba3fccc2718121bf460b881707c616fc73687f914c50b0e1aa842f05851fe66668c272aca1fe2546c46311b52756893937085870b0c1688c5a8d8b1e648c641578082023c2ff884f01be49fc192808b0b4e09bc93c94db054e16fc2338321087e237c612830102ae1ab43548aeb16522d845e18c17175e2ffc619834713aa029481286c5182257a457388b927ba06244c689dd0406283c4e689ad1ec223b46e383c11dbe2e024eac84f298923b60d288ec87df107c24282d707dd23b6aa3918b1232107c2424669883e2462137c01b0e2219a43b74157854e17fc06f927f08ce0c9442785a70082309493c94db17862ebc0ab84d1166e3044a1588b904dd055e93f8467175e169c5e18347109e0c9493c8bff0082536c2df86c702ae3042363c8b90dee36f2362c70f0fa21b0695788bf2a1d19a625291fc81bf1b1436380df1fc22374334469d8efa1c1c8e3466981be3a02300c03718ad037e02086c101be3da407c80df02af1c3c3c68e0681bf037c4708156854f01045ea4157a8c6037a08dc8dd1831037e020869f01be0c5c30086c10d8a1b1c0108157245a046cb019289109e531454f88dd06b21344a4f939d27c24fbc5f385bf28522ec20abc2a702ae580a300c0410042213c3be870723ad0a9e46e8c1282af410c744928911721a7c927884f04d2453481392410de62a7c2688157088257142df8dbc82af23745d8411b87a20d4c98840df8d82010406f811b01f2118c0ab8285184d055e08d86c1008203e423180df02ae0a161aa88a1050a4b0a0abc69f181201043608c2517ca2f542df8c171822205c37e8e6d09a203e42318a631496536c5ff87db22b61ca460e84ad045e055a142c1931a1223b20abc46306aa1b14020842f1a1227545629573071623140c580f502b6055cad485168237037c08d86c70d8a0a1208dc0410d82037c08d8bc318222ffc37b8bd527ee2f9445c884f184a1a7c13793b5175d09be2df834704dd0a16383877f238e138c9bd411b88c60d544768d090326518206fc0410d82309406f8c11173203e408d8c09184e1dc4360804101f2118c5ea8be517321a7c60e89d5050a01245c0860318ba2ebc07e835b06c90a16360804101f23dd43628285097e1c2c59195a919ee14640c594c90ce10a16360804101f23cac5228193243252ac913411b88c60f8c60b8c09102e1bf40208bd50d3e1b045f291c50b7e2d845948aeb0602190c73684d109ae298c6668a690ff21c6c60e88d5054e31743048b81144228947358a5b1d26313c12982850c022ebc334869d1142046c883460189ae13642df88a7078644ac12c8d9d13c63c7c4728ff8854f229c38d8ccd102e16fc37e8e6d09ae13645b08b2915d60c0407e869d175e0cfc63c8111021e313c78f8c3314ba297c52c89e514863a4c54088e5151a18041538fc894c7205c2df86fd1cda135c26c8b6115d6287452b8fe9189e03f41298c791b2e2eba3fccc1717fe1f6c6048817114e2d845758a4b14d242fc3fc8dbb000a017448f89fd130a0ac4531469d86b61a744504a8d89b233348e28d9d021e3c7c619821904623f2448c81a70dd11a768838f37077d0a1644a834506860a1447887dd1f2919a64ea889f230e12fc25585210cd214f497392e9082a1f6414f87b4850b21cc3d9832d219d037e02086c1184a1a7c42780df18222e645e18bd511720d0414283a917fd0a165f285bf114e213c37b826f9b7a134454f40df80821b04612869f08c623b44ea826f1822305c5ff87db00822f545cc8b6116522bac231884f0f1a5314134819306c6254c90c8e99053e2a3454785210836037c14283c117024ce410089d1147e29ac377848d10ce1eda137c6c70d8a1dfc137869d06c62c5a54fc78d2781298e3db90511dc1275662d866518fd1436a20898089f301247e3440584d64b521f4ca8b0ce50eb631d910c850b09a4024829684db119c136835d077d06561e980490bb9037e14a8a8f065501069e4804101be)) (q (ReplayFast.packedGroup 6 0x115c0d240a18b02217402080f918122f946128a4b199a29a40508b9906aa10bc1428a21144a347452d8951121228fc0bf83b3984e0934562838b018e0f640078b8082ff0f8c0208bd516522bac0bf8e270d5a07e422591bb151d0a165cc842f06aa21740208bd50b7e3024153817f184e0934562838b018e0f645c0960d0212003c684860b128e10fc3a895be82ff2e6440b83e30dfa01045ea8b6116522bac3218285136239ac52d8b2b189e389c6e6892700a201f461989e713fa26147e4912f1b4e22240bf88e51bf90a165cc842f06aa205c37e804117aa0a14444888f27ee0ecc6338b810f5309341ec838a87670d545b08b290c8610fc22492051a1237c4028829f0326271c4fe8da718b6123ca254285973221741f1804117aa2d845948aeb02fe2ffc142843f0766066c3418cf71bce271c0638c5b049e2b121d9c817034a0d2c1a48aed14be29644848a811656069c80c87dd065e10a424241a5902e4e541cf80070012373412d901914b22a04595417f885e0d5440b86fd16c22ca457587db0e5208bc562838b018e0f646f38b810d060804a1e8a81034d0286666858110ba010407c8c0917ca2f545b08b2915d630940ab80df0c86229c0bf8771184e180c5c086df009210fc0508a251d2636740d240a18ee61dc42df8ccd2aca0cfc4538d2f10ba0a9c0d289b1136626bc52189d12336028412d82590ea228ac80c40a1914e34bc8cd8a5b1cd616fc37e89dd199a205c3ae84d707660cbc18a86e50f524b441558b5b014237f21d9c5bf199a55944538a691a5e205c37e8c33216a24647e487dd16b637f437888751e3e325424187b5041a0dd20d2c5bf199a559419f88a71a5e46fc9ca825304b60964003901905aa109419d8e1b06e905fe66685811812205c5f2804117aa2d845948aeb184a05fc5108a251cd6296c7498b2b1c7a389c7668d9d1e3e0ecc619417f97ca01045ea85bf199a3094ab288a70b02302440b80f907c62d845948aeb01be190c153817f0e361e6436f843f034a26c47358a5b1656069c71390b50fba25c20d2c33f114e34bc6668817272a373452f8a5912122a040d2417f867e229c525885d0b7e30245b08aeb17fe42fca968dbb021e034447e817f016d31fe42a826f27251f0626c87c096570cc43ef8872951f41cc24583311fc91b7e46d85a50cde19d46fe84ad22c919be634866f21ee2a3a0d2c1a521e634042df82a7067e46fc0d3919b0fba24648c5805d186621dc24586e513d6095436f950921762392576cdcd18e6313a22bd0f31a0216fc15384491866069c3ee8456834f43cc680887310e2069c8c54a8fa1de062c67b426f88ca236a10bc25b1ca5053e46f8c17042e09bc5f280df02ae2a3c0a78b98955f3d845278dba821b0434494414fa65a11a40a74a8f978601045ea815716c22ca4575826b0d824e4c9a7952b17012a2e616826b11da4d3c64848ed84d649e20a7d327029e45d2362c03b006e46d4588414f91be010499395f7029e4b6c11f923901111b061359354829f0d4c993826b287252b41e68de9029e3f7c149421784de037c0ab932f042e4e4c36086c48123248c478810f01211b06383878115ea44b4360866c8d8b1c1c3c08af50cda061467b949d287d1b060c28cf6842f237c60b804129b609bc06f932f11be1d2c61281570c862bac5948b6127262f545f28c11175e2ffc5e181c50b7e0d1c37b87db088222e444e8991131e3a4c483899b14d6371c7b08b810d8a0f0436080490f1a205498e87b30f62094c15682af0a420e9c0879095189a19d485782171bf91b161a385bf1172263c53589911336241c44e89091d2611041d086c5021e1ecc3d882ad055e313447687c18d5242ba362c347088216fc77f903711d91b063c693f084df055c13784650d82235c97546c184de11940ab916d11be09bc232815701be01043c692d3099e139c1918b2b155d14168c5848a86471c4c1328d1a8637003c5b9426f81be09bc38386c484df037c46d88df0082055c8b681910ce62a2c3c68b2a82af055c06f826f00820b0e61b802084df01040ab8021109e037c93f8325062e237418d8467087e1e243b687891eee343494b4157983a0b0c5e180df02ae2f940208bd50116023c137960b08ce212c7b8928123fa32042528cbf01fa048c5c0931917320d0420e8cb71b1d09be0ab8be504de212c76283230e121fd49d3432382ae2f94137884b1d8a0c8418d80df05862f0c5d7844100822f5404583231aee185c95685410c6a1b045c087c11c0231fc5cc432381be237c0ab8be505862f0c5d78347088209bc191828300822f54547861901fa14148938d8b0a3e01140248b81040218a41e38db8951f0b0c06f815717ca2f0c5d7844104de0c8c141884b1d8a5054190831b064a01045ea8635170238045cc8b27148a1b043e087d30a8230aa191c84b1d8a0c942748b3684df0b0c5e18baf0882037c46f815717ca01045ea808b011e0c8c1378283063a4f1c5738cbf0c3213dc31a8b811c022e649bd92c3031233dc24ec24d0e910c8e5e18c1111722ebc2208347182e01045ea8b290116023c5ff86f704de30246138817063a4f1c65f861909a218d471e8b8114ae297c1e38e0114963a4c1cf82591e110c7600d8a8e84df022c047927f109e13a41928cbf04de4f1a161c0df11be305c0ab8be50082) (ReplayFast.packedGroup 6 0x238406f804104de44f4892834b0506023418b802107c22b9c0c7808518fa0d5c81392dc87c320543c488e109c61c4425585150a4218fc9eb89ad11050d2e050828301be023402080210f164d9a141c2830142010418b802102ae235c2358789080a4b4a141c0a100820c5c010815701be236c470884d1922004c00a90930f1227548fe426f91ba02860508c1c81f324e406d40a184de028407c82830a8e1394953428381f209bc050815701be4e4c1a5812b010611a465f861905063b1420183e10e1213dc3a043e188d23b1440a812b197e134460488df178601045ea94db17fe309c37a864109c22e049b2873b00ce0ee45cc82530782107406b834119421d621a5d393178601045ea8baf069632fc953812103d615245c08ec50e76448c5cc434b97862ebc1a58283272601045ea844107c241745cc86411c022e021f0cbaf178611049c9804117aa0f8432084e117021cec9ea43e19786237c5d7834b184e13445ff8c090dea0104a6d844105064e4c0e28c1717aa2d845758ec503d649f4a0a86190cea316c34688bf1186188431a8feb0a062e045228275263a0f1c1008c2b07c20cb4179835909160e444e880c7136a26bc52c85e51e8e1d5441092d886974e4c9be81eb09d232fa07cc26f178601045ea80a102ae037c07c88df25523b1421f896512e20a0c2728cbf2692048c5c08e010a4e2e6218cc9bb27fd03e6050815701be4e4c07c8ec511be215418c812b0eca32fc75c9351211d0c6606f80a102ae4e4c07c8ec511be215460b8815182209bc18c8bff09d232fc9538121075e39ec3368af118b50c665d781c5178622e40208bd516522bac32084e9170232fc9538629078e080407e83af0a4219b46e7867518b629ac5378a7105aa252c5218909028e1bc41d2933284df02840ab80df06323074230930d00822f545b08b2904de237c6088c1708ae21342d285a9181219ac3398cbf0cea316c07e812306962e04b0694db17fe309ca4b87db173200acad5894888af0d6c986939308ae150e3b28066863330745d7804117aa02840ab80df04de237c3e38f750632254c65f80fd11ca14e42a185a525ce558455e8ec51022064c08e843f059a2e049c08b9916ce26ac01548e592a60234339819325590c667ba80df02ae237c1379393063231fc0c88a450ce62ac473d8af08f8f09bc6088bff182e1f6c4f38cbf142e23949c980fd175e01045ea91190f8e10fc5c083af25420f1c339866d0a72316c9c08b99067e00ac4a38c430741285e07e804117aa1194637819102422054339866d1a122e0429088c317321054015829f129229a43db49e784de279c2728c7e93cf13c427793931363064457348039006221a4c3c7070ef61d9a4b8c08d09e2457c29c8d7686974c341ad85a5069525969548e8f1d89254e2d485a122d23b12472d57325591fe674d8ba08f8f13c43dec6350c2d1ed69fe86028e77511c59387c728a6382a320c1211ff9177ea6393d088071ef485141b1979e35345e640f983d6079c1f48cbe81430104050840301f2210c38781b10a8e579c3eb8a0109ce1dba0d8c0a10806037c02080f9184a055c60e870f01064df49c981e7282a10fc4218bc300822f5433985210bbe511c4518b99175e0d1c3878be50b7e4fec20e81b10e7619043da45df8bbe2ffa3dac41d1a5e0dd41bb8ccd0e1e2d845948aeb1ec219bc11b823508fe19d448b903311e23a941328d63130d1cee1a389ad1d421b7e129878d0ed119be6668d2f1cae1782305c0c71dbd085e41182168c072e2c83f8b7281074df4421870f08d2020a2efc7f52ba61cecafc44038142055c06f804104de4a444248547191e30f433985110316064c0388603148909be2ef939302a61194201826e8c071c549c845df9092180a201c1911da2100c04287c912a5100e2ef84028c07151c61e9537117e0b043e940919236245c47b8091021e4452050c0a118390a160709618829f11a49ad801312c902860a7815701be010405080f911be4c341ad8c7f0b4a0a141a58c26850b01040ab80a1029e03e406f930d11be57b42308285173231fc2d2881506b62f5461286430696305c2308c0918222f945b08b2915d62ffc3fc87db065e0c144398a15129a26945408e2914b22e0462783d304a64942293c3cd2bee285c11f8263295a3f7c14a4457a61a237c42a43b3849a5994a56434b9142115c3394285885e4814684818b0326298ca71822302ff0bb416640a18142237c60b40a1829e010407c8baf02ae037c42e8c7f01420f049fd83c717322e041aa842f278603841c58249047e316c50b40a181be055c0a7804101f2217463f858117ca2f542df8c09175e30445b08b2915d630940508949135a273c50e8a5714fe0a9c0bf8b9906aa10bc1d9842f06aa205c71e8e271d9a37341428f1f033602941a593a5272a3c84ac8417f982230240208bd50b7e0a9c06f815710ba31fc2c08b6116522bac453833f02fe28644da89a91b2a0a143b88c270c062e04024860b087e46fc9ca919b04b642d46198fc912321f7425785271311182e46d85a50b52167c337851918b62bd48d88457832643da142c8171656389c85a8c3310e21f7448c417f914e16fc153858110ba037cab2817f0ee2309c36f843f237e2d9c12d8259021e406419881a5884a12120bfc5bf2aca0cfc45382a7102e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9fe3d091e31d6222fc6cd40c18c5e1e8445783d5078233246ab88dd11c603048f185f921ae4d643488eb1018e41bc00c801b017202f4a438c9b11421344942869f0e32544492087f118062e145ce8bb3178e080420e88a501e73fb466f40c18f42355c3178cc9115e0f5446e83c111c612f426380c11956326c26884e50d3e03cc369846f03d209fc48187f1095a306c6018c0d173a305489b877321fa312213fccab09ca237464d84d101e61b4c0f4846f098e12f413f8903a5ce3204209427f99361a7c65584d10fe2490464d81e9173a2f1c806913704fe1074647943312062742079c69f098e237431790c71a1a1b0c063906f1faa03cc92087f1173a2f1c8069137083a3fb464747f19e4a2a9c5568a59121235e445a92070bbe1fc45c88e31172d35e65e08bbb15222ef23f8cd7921063c92293d2411b7503ce3f892e72a7a3a6423940c18c5e1e8445783d51992355c06090c70d12425c0f692a081831e846ab862f199222bc1ea84bd0782238c6e492fd09f6030403586931d0648ec8dc8abd2542022c19d930b01e5049e72f948b119503ce34988c511421c5c75b40c1898e372497e928509a249cc1d784bd11ba01c4079923b024e03040098d9711863a6423640f3875e03f446e862f1e6203cc2fb88c3117e520c15e8e0927ea36dca1a8d81135e2a9c29381489b2f4bf4268927301fa237400c923b024e030400988bf226222846db86f30e323d3c7a288151b0226bc55385272a0d36069208d97256e2ea45d387731b01372607e88dd0c5e1a7c0f692a1025a1b4c2fb808f118611cc73992411b6e3c945538aad135e24246ddd2b71b732e1c5b79081173d36de5ce8bb3178e40346e28d1f191d365e95c8b9716ce2eb26c5c8b111662fba15ec361057936066c08aa7135e29643aa93a317262d9c5d44d819192149e72f85269af32e145bd8b7916fe2dc49038e309aef52540384d63914a0dda6acce7128ca4a7268dcf9f20fd3436863868920ed342e08486272225340e8e88cb51d2a02e409390c70da63d042d58281262533563f28dda997f093c0384ca9a9362eca650c26b195d09fe3d08639097a22849848b9d226e402419e8bc70996300c25688af11c60f048068c1b083a323c4e889cf149a268c4dd837506ee08bc06390270bee431c3e38eb111861a4c45f8f6f07e20a7c17f827f195e3034aca915b0fb63052647d07f204e2e12640c3631f11268611783728dc310941e4848d0662268460d41fd8cf607f2086c5850dc2347433d8679191a3c9c10782d7092e193448c891b216a27bc47b84db2096043216ecc9f10e629ec16e933498ff418c5ea4c57979a19dc5f54c3d97ea19dc5eb4c2b97222fac2e08677222d2bfe38289dc95f72bec31389ab001d2bb626385fc95cf1c3c3c58cda956b046c60d4ab19a16179a551d1a30a992a660f686ce951f01444f985bf1fd2181462b800709b9298e2bc8696948b28ac60e4a2f89c612fc28c4a2b80e233dc75f4a17913e12aa36acbd717ce2fd433b8d648d9f1b3c02086d493cf305c6048c4f1821275602095b292e325ec4b885e492f717042df8bda92e319dc5fa49658e0e1dfc3a0495381e242f249cc3df07aa0f6c49c8271153124e61ed83d517660f7c1e08bf717b21704472cb9d067e2e145ec8b3115e6080433b92bd0c523084a228cd31432333447186a71352242451e8c1b1b2a0e946d6963491730e6c97d863300422f645f4921f17ed220e44180fd173a2f1c20e8341170a00845ec8a991fde10fc13583bc91072e745e3841d0682220c5ec868921322e745e38341083a220c45c8d7900a922e65ce8c03114a2f1c20e8b85079208041a0862726be2e745e38341083a220c7e88bd891072e1465b90148d5b2ecc5e38b9d0bfe107422087c68d532ecc5c283c7040204245b48b3111c6306c4418bc71b8e526c4d989af0d521ab44a789d102960e949914883885e09c434488c511060f6c17dc355071a47ec07882fb00e1220e138842f0d1223142bd86390be9203e43d88c489a7097c4ba897b11e601f42e486a909a618123e3cb9d1ab22e144d789d11e311d660208bb88e77235446b81f08d3b185c30d86c90d96030401f917510962bfa293c6890d4a2ee20e4c1cb03920e82288c97b04bd139e37b87db275637d222bc04111d5100e1e38b8087c3093c3a14283802e4292137c84b2c15063e3c0912c82af005c0098015145d037e4c089f92ae10286383937a8107106c15783f08083010406f81570142008418b826f031e4df4421870f087e50541418cef0806020c90183e126f6186431b8bd728262f12201c04109ce00821f0c041014200840c7884305060c5c06f937d282a055c235870f0efa1da421f826f204e09940428e61252d0a0e02080a1062e055c06f8021031e4df4421826f11c20a0c8a3870f0f121da43368511156a0d2e50087d085071c3c04185471e225774551418f80820284010818f0efa23843838157050642248e4884d06950a0e02080a10042037c470818f02ae0a0c1a5c34b0e0e1df404e8c910d390d2e02080a1004209bc0c7877d280e1c1c06f866b0ce6144440781852c8e01c2141c041062e4cbc010418f8082028401080df186e0d2c46b80a10506010418b802101be063c04683e108064f1c9338ae688071e243888cda87c333649b2418f8142) (q (ReplayFast.packedGroup 6 0xe3417d80e901e21fec78081970116079c166920485073d042b9427d8d4a3ca20abcee51799028e2b185e080c722dc87640438f021c1c3b5403d98822312019c6770b82334a00fc0132725005e45d817703ea111435b8107063224ca00ac02d0d6a3e8a009c017002a004c8a780150026005c51c801f267a09f4051881f10de1b3c99e8013002a005c51c827d00c6028c99486ab003e0a0c021803d006623243b88773154e15cc6ee8a4d136a347431f89e902ae47046fc91d284fb1e2439b403390de4ca499e86ab0d9e1d2c03188c9154e29340ab8a590065055e43793291472005400b8013008600f444688970b7e171c5448a030c7215cc3ca8a231fc209f486b4063802e005400988b3116222d453c8a0302ae282c010868928424c02019c86f265237343a586ab002a004c00b828313fe272c8ba8063119240d45538aa5136a347430480330eae31e45428ca520ae27a451188a51efe573450549e9a2ea018c65290571472005400b8013008600f43ca925d0ae6470431c8a8900424af45a7403390de4ca451c8283002a005c0098043007a272c019917500c61bd43808ddd0f2a15cc31f863923822a246fc89e9150a329482b486f8c6621ba77bc69f168d21be00b886e9d83042494c92331e7d38563508e4a9157170470a8ab8850722ac14193931473005c00a8013229122ae42e93930c42005400b8013008600f451c88ab0ae528e69c9862100a921be00980151e61204629a86588fe301ac16092ae8db336941d28a390919148e1ed82ca816302c46cd802104e247b49cf40b181621e7447440b181621e0c5c1820117620f1c610844d16ca2bbc5cd87f1067e0f8c474885d0f1e22bc7608c0b0a4626bc92a8b6704b2096c07e8c9b0d3e204460993e327ca3cec43786fd202610942138aad14d224242458333132626544be86d9123120463c78da08a47302c5cd8b83176211344e88aa71e322ae45af841b17ea304c7888810816302c46058e6f07be3b0447440b1816213ee1ef8297a86222ba058cc010dea1d2ca008bb117360cfc1e18c21089a2e0c3c182010fe20f8c784825304b2096c0588f1318264f9479d957316be404c20d9359155a292c77b849f04fa242453c848b06c213ec19688a104420a5a058c33f078630842268b65165a2bbc5fa92951c162ae480989dd191e32644ed80b11f820414212842712ae249c48d817b0cf2148c32e4f1399da300437a874b28022ec45cd833f078611347888811083620cc965848713a229344d189af06ee2d9c06380fd0bf24e2430d827d09f601c417a82969e2311bc3618fdc90233bdc2728ced1fc20b1c4088a929e132ec45cd83c30f061fc45c18c21089a49544d789d1154e3c6455c8b5f08362fd46098ced1dee138453c88112aaa0b1c23784729def185c30d86c30d7e0ebc8ba8d871d313ba62fc85791d053b061e08bb107b62e6c762862f1dd223842fb8c210fe23b0465a8e9501fa1a7c6474ee99dd2228405e91d08fe330845d88b9b067e4fac3f84ee98e221c4c55e8cb51d8b23843c14ec1a52a4f94967870f107210f23c1cbe71706189c3c149219242473230ac61503da471a75fc5c11d4319dc35291169d3703542f24e919166477c4644e8f97ea23745fb4e818f160d4c993933f19b539fe2bc8391287617cc34b4e7397662fa45ec8b85178e1894a4d4e5d87aa34d2415c52f10561ec272bcb4d00822da2718c6ab0d422ecc0208ba49c4f3eb45554e2397522ecc40f86a51166232270dcd0b16f10b2e165863321c919a621086688597238447193b90595382e61086a517e90b2e16588e321ca18cc5f342cba45a238c54d90e50c4223841658e0b0bfe2e0c5d882010dd628fc68e806101fa4c9a705c5ff1c1537c621f8e449b2f34ec55c4783970637c45d8443b8e264f9ca2d808925a50b2e16583d1153648b416583d111c630f418b83530f06255433a843b15d3221433686710c26168c54c42cb8f06332431988e30f063324470831b1c3618f49f08c3d062e2f141658bb11842510c57493b909a2365a70dc8e317621e0c47088e3199218845f38e0b970637c661093b92532376c6954ded99862ae26edcaa7135e34746e4cee91ccd36ee5d08b7317b22ed49788bca9b3730f45c18bb117ae30845fa82010c521a947288ab89b2f3f34a5a82329b072f744518bc8990f19dc725497b8cee39424a9c6ab1a8632c485748f5a01e0104216cd9b12f62f22207d00d240e522a1eec44d17490c6e21682471fb20c6c43d89868637134421682471fb220043f687ff0f0647dc1ee83d107821c1c64983571b06238443d93e5190e094c111906512a61c1c3a284ad25d630849ce8d9711ea43040c18c3d1e92031c207843f119a2a9c55589b51296347452185e323e20c6c6c04d97978a481c6cb8f471761365e4d78aa727723c72216cd970859366e4bd8ec09b2f12fc6674d819c462dd26bcd2071e8d10b63c187071cc23c12207c42d081d027e04f814c8f3b1e7466440f3867e10740794d03a26241e42094c8f9a56113477b8aa69903312419f92b698931a945d247f198422e0c5d88b9b178a1fc484040c18c5e23743d088af1aae0f5468180c08fe3273466189d1135e3c747e192b684ff4904a7c8aa7155a26bc48491631b71030606084cb04fd149ea1a8127154e2ab44d789090a4d) (ReplayFast.packedGroup 6 0x3cec62488b31f3e3e962e08d4f15fa2afc45988a70bfe18cc671839b078257f47b2833f191e2a9c5528e1d131e276c10986570cb6126c0e780ad1f4a04527cfca0f198618cc1cd8f659a563e7a79dcbf7170a17041e488e51c662eca624c69f0d4a2fc45bb8c49186e2fb2624c0d70d4a0f241008629162a2d3456b86b10d5e229c40f8633073631241ee833f1fde109c2128f3b0bca28646668909147a0e94b1a4f3b91264b641a84f1b921e0bea680c2fb121e0c5c5e5869511ba2f644718bd305f619d46808b730792080435288b3159e2d145868f2d0c6616cc2d8839b1742113455c8c8f155a04144848f191e76122a680c317179628ec6618ab91c662e8217dc3170d2a230c46e88e3017219d47a4842d204e4e74a228fdd05f62f2c5e48b731c9608047e68ba085f73d247b882fb1507445c5ba42fb9166229c1f18f1b154e2a9455589b51a3a276c5218dff1a022d6cab28ea90d8a1814881865716fe42ec2b182fb1eca3eb45418e409e3745ac8db843f089a445c7cf8b7f07aa3c6c40f8b7a9fbb4e742168b8b16da2e3c5c68ec104022e1c7e6c6eb06b628f451d89db198645e27e1c4170822079c2394fb9903e45aa7d6c8b30c4647144538aa7154a2aac4da8d1d13b6290c7548b5b217627de8818657237a4d4c374817b0b0627da7cfcba5170e2dbc7cac5c1222d30ae6158b789f1326b450e946f27293e1e5258ccd2b693dc65c7911716ed3da65fb85c128893d162328463003d3d0642589329e77109c8c540e781ce021279bc4c50e893cc616495849e571bfc7dc4f2189960f1278bc4bd0a293c4e30d86150c2d3c463a18741049e13340384f09970a20645be4f0783d6236a782c7070efe3b9678a91c69cd32e145bb801516e92806387884314022cda71bcc030d4a2faa716cc1f17ca00545f94e1f8cee2e92709c4e90c3d02267a788c8810f227c1ab835929b102160428089010e007a6f8c4bd0bf537760c2867099a709ac3c38cd29a6f210441f801e99a71c3c8844c87916a22ec5f4804117b531c636486cb09d22a7c00f4c69976e0d1c5d14b4f879e3ed2542c25306a129e68db8cb1005906a611a88a5000a00441ba81a91f0d10162338469080a007a500ca010fad28e61ec80490f3209348fa91f708f235ec1ac84bf1e09288e0248fbb0246384c0f190e292671b2c364801e91734b3cad848ad91920c4c466486f975a2e9c3b98ba890c711a400f457babe62f4a07acbdd297a2eea05cc42f06aa03d451180b8858b023c23940b990de24cc21f857b0f8a03d400c88e311ba409c1aa842f14f2031cb0680e50172105c74c88ad150a01c462089c70cea15bc2ba88a10de61f24162886308e63c1c80e4863885e409c46e88e301ea1f142bd886f126610fc53c80c701720064b0688ad01ca31044e3867506aa105c54280710ade15d445086f30f920b1439bc3d119c51c76468871d11990b161aa874b1e921b349ce842d14720b1469b8ca51cd2094c2d684d11172181450e8a211a3a33344ed8a5b154e1d743ad88630e6e45e460d48ad86aa10bc20b82eb00d62a122bdc7c511c623748138355085e22842bd88ad0e0e24045bd8c0d179e2fb4a1a82010c5219dc35288b30dd628f451d89db1986440c46881691be115ee2bd835501ea22843e2801911ba409c21780c114f2031cb0680e5082e2a141758c410e1e271c5bd8c0d179e2fe45f68675040218a42e088a30d4a4562544cab70bc92a1603782f10d2e271a53cc355085e31122bdc7c501ea23748138355085e15ec499843f144628e65f48bdb11663d249ce8bc90cee360451d8cc3119922b607a8355085e03a471b838d049e22b475885f68af710bc1aa811911ba1f147a480f5204e0d542178933087e15ec5fb8b851806171c100862714722f6433b88a31c961bac5d98a3f07a226d46384a398c4e03a41c683d1115a2ecc2fb86751c951f1607a801b0032237413889cb18d24864a9387c51fa924ce07a8355085e342405d8c448af73d24052835507c628e42bd83d1071a24cc70f457ba73a10b42bd8b7717963b045d24a3986aa288e0748c449417189c7254933a73a10b41f1857b16ee2f2c5f68ec1174a0ed4993457b916646dc5538aa5155634744ed8a430c0a182407e82fb1dae2f3c9938ba085f746ec33b921f26a6196c32b858502f6125c8b8895681eb238c8138355085e24cc4e382fb0af60f6c1c680f52c1a3adc20b87c3114122e67a48a0b14462f645fb8c03117219dc45191c2944728e45f88bd3144646da51cc81f167623445e68beb14472aac521921e94172f8c5f48b3b17b90b165058f49085a4e741628bb317b22fdc6438b84858b0b141cccbcb17a62e8476b88b3103e0052162c399174a2e9c33b91b711460b121cccec116f22ddc5bf88a316761bd44599213103e0e6400a4a0b96f630345ef8bcf1d822ea238ec8b3103e2fc22bdc57b1266271c40587f5085e0d5417d90272c1a31ec175457b86aa24cc4e3871d15890bee93b8933138e0d54217863905f601c40788c4485f715ec86b82fa940718e486b49e98bea17dc2bd88509267409c1aa842f126649dc7584933926627a24ffc70b114127a607a8c4493971a241384933837e311218cc355085e0c62437c355085e046239bcbcb17d62f6c3118e2c86334bb490242fb86aa10bc1ed93bd292a))) (q (q (ReplayFast.packedGroup 6 0x2384a0e8c3d17b25864a0886a518d63b2c0708aab209a2dca23cc479283a238c8138479283a2e2c5e98ba1078606c45e7857b00422f2c5e88acf168a2c34446888b11122dcc10088dd1eca23947d6929b191e11345da8aa5155a0414ad782fb14d2242420d842723ba122c462918b0fb220aa559c6a51add11e61ed8d35049a1e5c23c850f06961d2444f91f310122f5a1ccccbf071506c60d88bd686971e5c23c8d350a1e1d120d8c39911ba238c5ec8bd30362205440f8bcf0e1e1e2485687690ece13445598e89048a1fd41258f5506952ace5e486ab111a02e49168bb5273a34a479441b191c62f4c46e8bd9159e2d14586888b03621f6462087f503362f3474480b9176a397c5538aa9155a26bc52c8e6b1fc200845e78bcb1a921dcc6f483db1eca094c4398fd719c60cb48c58bc91eee07e4559810716e506c646e8bd903623d1c1388bb51cbe39247d68e889e8f06c43b888dd17b20e644448bcb1eca23247248e890e1209143a08f6920163d5404785a52441392655289db154e26bc4718bd311ba02e47ee8fe1179a1dcc5e741b191c62f4c46e8bd907322b3c5a28b0d111a222c4448e490b6216cc7a380b92a822ed433a8e5f154e2a9455489af14b2276c7358fdd179a3f840108bcf03622f2c7b28d390cb63f340bc8177092e462c86c8ed29fc32ed491683db0596338cb314fcd911a22247e64fdd8732550433a80b9111a22243848795048a4174b208bcb0a423f367b286569e8f23745ec83991d123d547d68bb49c9323745ec83991c923a245c587090f2a09143a084bf1e8e3da47d691a30a9609c45da4fad888e397c55689092c2e180a7b4c7092c823d5697382fb20c13d1e4718bd311ba2f641cc888b111200845e78bcb1eca23245538aa915562ab452c8e6b148624243ab887704a60cb47bb8b7321023cb45da867525ce4182724c0b92a822ed433a8e5f1556290c1ed8ce31792349455d4da19c92397a6c1c78b1aad0e665eb8da100422f2c5e7888907321c245e68e8901722ed47a383d111c60e6c6718bd30c4223747b28d8317b2111c40f8b3b002a094c07e8cd69e8f2f5c1cc87091d1202e45da8da100422f2c5d08f5507b6338c813966287332f5c036806f1e8e3a246d08bcf00420f6c671902711ba238c6c1939d17b239e41cc4f55935e2a9c55c88dd17b13d1e3ca8a2a9b432f5c387806f00da36843be8a2a9b431fec387806d111e222474480b9176a36842b7853f0a7615044628bcb11ba106c7b28bd91e52111c55289bb07e20a7c9578847288e007a6d0c7fb01722ed4387806f00da223c44492932c821f543e7801906ae530c14f88151086106c5ec84472912232a3e3c77d208d177644584de86c70d8c04244ff8bfe1f1a128c26b0f0e3af444281eb1f364cdc389826b0f0e1db496b801f066e1774a2b84ff04a2221a39cc7390bf520f631c8da0907720ec41e801e9bd31dcc410954510e10b1604682c4896323cc25889189b6f0d5420b4d3b868e44e47a34afb8fa216943ea4af38fa21f5c2b8854a92733d9c695490388ba463a441c08d27351aa647a8be9017239cc3548f488dc31e844418bd90c7222bc69d8b9d11062f6497d8bb30c72238c60d80c117d20f7c5c281091b6e1b8486b90c7098e12f4063906f15f610fc48146e184022fa4084862707860cfc5988af317ee3d242e38d0b1c96289468e867b1d26242451f91151b3a1b84ac148838ba224e42e88d3b1bd2008413890a7110537a62e88ce311ea34ec7a48f549a7734ec7318bd89a770f6c6718be9017217442df86231a763d2405a90a705961aa269dc3db19c62fa431185bf0ba2238c60d80b90f4237a40108c0d17ee19dc8138b851ce608041d986eb180628fc4518773136a34ec2f04f558ba23d5401090271ed13dbe31f80490f424f6476d801b21c6023427985729ed32fdc33b85d11ed13d562e890a71bd2511433b8bf704e2220a6f4d0a719c602e473982cb859648b43d08353264e4cb41358de903d6092423891ab065243ea61dcc3b110934ee68e85c111c6237437a8f55183622cc4c7833d1a760f541ed8bad067e2e5a69dcc1b0c8617446718be30c463cfc81380fd1f2e2dfc1dc8201087e1bac69d871c9eab1bd446e85d1152224e46718be9136a17042e88fad0bca12cc25680291a3a190c7aa860509a23f747e68f6f0c7e2f1c05c8f689fbb2cc44c780ab11ee35d41a68b9d01722f1a7aac9b50b8217447d685e5018e2da425a84ad00523474526864319c62fa430284d11f9a18fc7aa8b851ed2500c06a822f143e246a7e6c7a10736146c0248f549f5b4ec449c8ce295231bd425984b5005229642e088b31a92207c548898f2a7223241088aa51552276c5348e6b2206195c87980b30b1623dc4c089f90a6a1f6c76e8c8d1b1a325a16ec7732a5a1f9c16e4f6591ba1a945ec4f1b8d2a52cc5ce4695862e1a543528b8f01722fd234ac3170d2a34061ed8ce28d2b2e3c4598d011476330c6958e33170d0bee18b86750d2a02e446e88c305f62e2c5c78b9d0b8222cc3528d01147a28ec4ed8cc31a562e1c1ad91789a03409c624ce2516d90bee68082fb062e1a5446e88e3017219d478d8f3b18923eb465dcb771ee218a410088930dd628fc51d894b198600ac7b288cd01fa0d6c65d4fad862e19d434a80b911c60bec6808f1b11ba) (ReplayFast.packedGroup 6 0x298c6be89630e91298e67b889f0e8e298c4624a6f823204344538b99183a536c1f089632cc90396086811929b630744538b9907c210dc07292c311420434453811917320f8460e843701ca0d5c04294db258635cc4b1c1190f32536a2f1c3d92a29167e42e88ea8af7267453743e1821a04644538b99049a536a169c7710939046608688a302323a249f080b905a6008462b88dd180638dc1f08505a04e2de21f0c8a30c52178a169c10d114604649f082d311ba300a169c10d0232228c744922d05a61c3c73c8b79174e3b046808bdc85a7046408688a31d124f8405c888d0af6300c169922d16f218a41ed8ce305964edc07a42d382320434451849910ba15ec1698e8927c202e45dd8bfb1806397c5528a691eaa276c5538a59155a51a45a88b1915b622344448bf900422fac71b8c5723ba141469c8d8d0cb6245c298852f07c244fc0bb8f8b124621ac12b89628af704642bd42c3911e22241f983f1207e05f44ab895911ee0a9447e414f9c4e3ca208cc119194204344538119029e0b0c9308b6c858731fc08688a702322e740a7859f0d3e1a941618b8e98ff18a4086459f821a229c08c814f0932217463f8b8f00421c1c791859f050232ba63fc10d0cee046408688a7173a053c24c885d111208043758a3b1986232440a9065205d25ee5c68f5b0d5601045ce46259f96494a0a7c10d114e04645c68c7f16da1894a0e849910ba222446e8b9d04023b043558b87029e00848178b8f12f6232263fc119283a043445388dd173a0a7408688a7171a00845c7849910ba40bc1ef88890c46005407e8f6e853b0f7c853414f8e0e1e5c4468cdb185a0d6c2688d292ad104663ca811907b609348138d351e463aec5f38621204e2e0c1ed849910ba223444488e90402010436a8bf5187a28fc51e86a11a3a276c72586052226195c5d884d101fa14841a994ad19fa0d947ef88d711b2053c14e85130b5931ae0759054823304641ed8f2285070a0c30b459f8c661e5471084e920ca167c2b946c5a3ce196a354c4c30e8d141644688890cee1a94a5d91e70cad04663cb83b324ae1aa446380b909322174086888f111a22249ce8c6b081e1aac6a18aa715562ab468e8a4312121b1479f8605237a46ec7c28d3109a20464383877d19de1dac0d88253064e0cec63f8e1d16de48941008eaf0a0931fe3be83c119d60934667850f053904663ca83db049a59941a5889f023131ae5d180b9176e1aa4229849916ea4e74463885d021a2224635802127d23d245ed8aab0cee290c6c04c6b81722edc22987070efa31ac5f087f5048a41743a096412346402a635c3c70402223c444881915920d4455682531212122c19683db19891cce1a98cda8d5331ac46e93b124ae1aa224cc4991832305c3998cf518fe2fc267ac69f0082008461b93b298ff1a9446e8c1a8e67043424c87331832229c5cb8c1701722f044518bfd11ba306c63f8f29154e34741ed87071e4639e47cb4c7f8932043460b88a7172e30643998b7f0c5223740108bf10cee2dfc05c8bc118361e3e90d8f288e67126408688a7172e305c451925717f9126608688a309322ffc47193e08bc72224a348cf48933178c60e88e10932507460e831b0042495c6cd4499a83a307418d802117ea1e3c444895524ba188431988e117062f9c9dc8c2104021b5451f8a3b1a3a330c24c802c8bc7178c08688a711c62e62398c7071ca9178e12687ff021a3f647b484ad11c6302446f8c1f18fe53dc39988c50cea1cc46088b5f154e26d43c98743113e4b0c1c880c701c251ac2f14733821a1ffc7b488df11c631fca7b8c1f1fb2302420d842f001a230c5e18555098615b46ac87331d3b0d5c1ac80849ab32ca45758b611146223c4448245182220a45af8aa513760fcc1f88169055e0aa43388d5917e531fe3c883b28e671ffc7b488e311be307c7ec8c0916522bac5b0888f111a22244ea8733163e2fcc63f8d7d18221a9420d842f1d962f0c55284471d393da63ff87910e913d5644588890fbe0aa43d943e1a3ba222c3aa888d1112196c32b8d8d02ee05e42c5853107c13d1e0758e49879e0e326bece7f118935660b98f8b00ba14c453b87eb0bb932fe020869687c31ecc3ef8ed281cb0d6407283908363202c1f0410d97aa04340d88bd3197e507418d93e0997f2f540d888e317a5328646e941c836306c45ec960317a906c60868bd50f162f5c65f8aa7135e2f54463810d0362356474441b197aa04346be81b117a2206444788890e0e360c3198caf194233241299275174135f66be8cbf154e26bc68e8e8917921aac5ea810d111e22348138b73273a399c3028ba11b4313446164d7d97ae32fc55389af17aa231c0868d5981723f8265fcbd503622f4440c8e5f1bea2ed418b88e58d4a2f2a2bdc8dd27c104360868bd488f316ac367410d88f24f844718479179e2f345e987730362055c2bd93e11d1202e45da802117962f445678b45161a223c446888911ba3d945ec8f291ab23b742238da1154e2a941978d7d13b629a4646810d1b1911e60d88bcf11ca15ec5e984791cba18841ea802117962f444448bd711ba3d945ec8df515562ab4521890918d632fc73882531e462f2400a8fad01fa57345da4cbf97162b3c5868ac124ba2dca635c7970765239623c8e5d0c420f543cb802117962f3c0d88bd111c6)) (q (ReplayFast.packedGroup 6 0x4d41389599017e1a340628bbf16822ed45b88acb16122e24314933901862a9c9298bb6818b021c813804111c604d413880bf0d1a080c22380c32b320394b1f95c50b7e09fc5528aad13ba242437b8a6f20fe2df2061c0210f16089461b84e90c6635fc35f9320817f3f8c60d40b58e0e2bd2043d02711c604d4010874b008209c4101843b0036029405a80c31cc2021c37981df081e0f6c8f686210dc2338c4e580bf02d202ec27f841b188902fe1018041026a09c44718021087602d4061801b010e077c20786e107b6338c73086f3139609fc55389af23da188405f8671018a148406383ed245513fe13f8aa513762a9c4d784ff0a4e2d0c1f98ac3174e2b1c5d5834d189a405a293cbb516e22e7c7608bb689ff13fc5da8953176d13fe5a1966312a62e8a1f6c40f1fc213fc3ed852684ff2b24a3c40bf826a238c010843b0186010400d808703be02fc3368f2f0c2647b20efc04104e20f440ef80bf0f162ba466441df808233f4652927d07d9030e21d813500420104138827f0ce219ac06180bf11421ab40ef47b587aa39ba356c0410f12328c42b8eab15ee38aa0efc6f30d3e238c09a8021008209c41018ca3081e49040728aa32b8a53e45538aad1a3a263c48481df0b7e1ed213fc041026a09c405a95990876006c47180210a421f1cb10854d0b46168433680bf0c3e1e2c3b6826b081e09fc9e795c5083623143ec86ad09ff405c2938bd084ff238c09a8021008209c4101840f2b8a13fc3c5876d04a61aac18f827e8f8f15c4a4e40b5887604d4010804104e21c1c8448e611142030c338866d016a3f5403687c6954723d473949cb81ca306c5e08be316fe2eb49e69520887704d4010843b13962a4c09a80210efa36e484a866b1e2a1b3a4e5c8e30876272c75b88c5036a19c2549c7110e260212501c06d1d6e55024e5c43b026a008402082712982272c9068084939710ec020813504e2530488e485780822cbc335452797c22df47608baa8877238c02081350042215c21d853d010a149c46282711d5a021c63e4857826a3932293c8e3026a008402085710f1210ee293934d08762a8a3e2c4ef1615149e2d288572c42022ca2d8ad8871306f417c8389087104d609a8a0328fe3f4209ac639218e1f1434481350be90a2602086e084070a2402093f5062e18e4144804127ca4fd44e580b9062e17d48638135a706062c0c9819120de080c0608edb073604d2144c52711ba0a224d5c6ef1bc637e2144c2891825175620b8e990599149e6c58c15116e2fda18fcf5f23022e1a144c8b717e909d65c18bb117362f5c8918bc484832124425801e84471e5c6ab8223044b007400d8ce30c6613841ea86170c3607b454942239c66149c6dc87971c6e231c6718279044a11b4192947d06c21c341118d5b1f8508962938ce304f238cc3cb82750e1a088c11282411b661d0a13ac52719c60a043cb8e331aae238c319828309ca03046dc802104ea0214144808b063e4e1436996308a4f38cc4d58288848336e46808b850f2e355c12082450a4d0a266dc8d01170a030447180210f2e355c67186330a4e1c243fa82450e820a24b2084c9250a0a0a293c8e30182237420793cf1c6e00847a78ce3078218cc92080e50a4e2e547f980fd154e2aac55686190c36296452189090d3e13449e88e4116c6175467a4b858f2e355c0608f331b7200845c588dd198926ae06088e31b7200843cb8d5701ca0bec05c8e270e1a1c2404288dd170a26ac5e98bcf1e662e2c5678b45161a2dcc5d08bd117962f6419f844d1572326445b8f651c3a2a9420d8425084e323c12d8a69118a04146c787d91e4d2e1609495cc93570304471802101722e5446e8e89170a392c5bb8bf719761a7c1e4901d2a5203f401589ab190132ee5fb8d8b17da2fc440b8b7701ae18a41e48201169a2c5456b8d7119762a9c5548aab155a1a04341894b1cd6290c484814d1582011c59589109c97030401086771c961a947d24b8591ba03040108a0f198639545bb8b8516f63aee3528eca9d132e3c33b8f1a9cab28644a88a0f1986237405c80c1004239545f68bf700562d7c07e95cd07b9395633b88b71c961a947cf4e4b8182237479d4e3791ba1b825cacb7d17de2e542e08677222e1a9446e8c149c4f53947ba80849c432dec5f69363172536ee1328cae9b731c1c27483e119dd363e29792e29ab322941a089909a53110469d4d1b97da17045e74cf596e617045bb4ceb9746171c5d24ccf97d2171c5fb4ca9881e2edc5ba8b8d1746346c6954c03978e32a45c248ab8cee22aa092c40f180604942768cc50b8238045dc4cc5976a10746dd44ed971e17045c54125824a03942768b8f171229bc352823289db49040728cc5083a333c27686f7133e330c4b14ccf81ca263c4e89080998b2ee45df86a50dee24e2650c447177131fe5c791b7171930ae0628084816b02d4338866d0b4615343888e4289db29bc27686f716fa363c5e84c0381ca49048088b9e977736e45d94a97971a3d6ca4d8b6c94df40c45c841259c6e30ac5e6403f824a00fa531d2f7177e22ec5f7496397562ae45f7473d88a6502224cc0e5176a2f245d093cb152d0f86319878909d230dc2d58f1282330d542178ac5082e02ec0d98318821b1e4439e40e58932217408c94db183a04344538b9908ae0f840728cf714de) (ReplayFast.packedGroup 6 0x36e60de841492cf208c4b34db38652513a6d7c5c72429362e4718c009aff2ddc06b8bca998b238c5d84ca9853e105a5e3c70f18452f06723916a8d6f171c35b81070c112efe49992730c82007a1f0c3d907c12ee62288efc8eb7138478b43118eb60c443aa4bb7879e45020b1c0e302c52ed627084bd07591dbe6f08129076a1c443b74b898f0e46625b8c6c30d7e007a57fce191ac12b7606b809e8eb30d2457f411d8c36185c090811d1dc91af627780e883ab1af40ea47338e66079400c4733a97207940cb458d8dd21bac2b08dae8a4f245c66a82370e5511e60628bc285eb1ae422888cc818b2f1417a80c5173e42ac5b88cc5176a11e42938bb90082021c5e3870f18c2077c1a98bb72b922e22293c2f50f12578c5e084790b1a22bc293863311ba1c3c5db8bc719522efc51d8cc315b9163606283d5173d149e6628bb50b82190c17a80c5173e42ac5b88789115e18cc46e8f4905ea1e240628b9f198a2ed423c91170e662e22092c6331c55031617a8789178a16345b88479018a1d645db40c58a4e16345b883c7072a578c66282f50c6613a446e8283178e0f6c1408db9195e1c3c53180c50249149e2c68395198a22bc46e8bc70c66149a662cbc51afe2dc423c80c1176e1d646624a938e1e2a4a6bfc27105e91d6666c87591593171c564412f83d604ba393cb27010911e623c872699eb18f45ab4479a5122f1c463885d08f22ed46bf8b7125f610ec67a8b9e9aff0bd423c8271176911e633a8677178a11e45dc4d798d62557a23cd02700822f1c17a80870e1e077c3c485d10a4e1c3c54984e31d0a1524585907508f1077e3c481de9acb03dc5734c5b8d4a394462d4d5b8f2a3452017cecb154e347452c860d005e349a65dd4112c3247dc5dec70b01090bd694495e305e90a5e1ea829685eb2f1c5e28bbd17720bd497d8cba85eb32ec5cf82f501822dc467acbb719b34a6469686270d56376a5decbbd1976409c5e28b710c4e03045db4bbd978e22cc3528bbd1782207c4648aa71a3a26bc5e28cbb204e2dc40608bb71b92331697d8b9e99772ed40108bb925122f1c7a7902716e232ec33b86a504021bac51d8cc32bc62bd2548c6a50cee17043b98fb9154e26d454885e09977409c5b88629176932a6310863f0c662dc45db82011ac91c9e3938bc48d1718f445742f5804228dc5e2822d8c7a1a2c1ef80870d5a435c8638c41071210e411682f51f2528de51b802098b73d3c3528af494c7316c5314ca584d603dc1df47598eb22f1a2cac5950612248a651ce9d0721320625c8ee70b6931f62288eb483ef1ac40fb4c5b80824fd2511c3d30c6a288a617c34501a20de2393c8e3178112c645290250e521c9c11a84b0982b1c443898abc8f6f1edc3dc881d1036535a04fc09f0bc92fde01b8dbe97b354e47694857804a215a5cec8a51f1d0b7602d82dc8cdf228c3374155914605525cac8c719510b2e97d82ca8d3b010434e45df8bbe2ef2177c8a705dd2e16463950696ff11a47a649538c46254a4d5c62713552d8e37a8de88e7b22c439e40f3878603ca5a7c3951af120ae37e882a8f83188c3e0400f8c4e003a597c18d1cc92c3e314919295ef1dcca9649038c4e2c3a429c3531e8d085e3b982168da30d6c481435f86a62d3a07bccd901d30d7407b408581d202120c3c187010906360c68084825304a404240e381c60212070c0e10109064e0c98084817b02f404240bb8176021207bc35f0109029605280848037006c07b41978036065a098c01b0261006600c8196825b0064096412f803204ba234c0250b7e174407280290bcd0b3e1a984690d961b2403f82ce88d30d4c3688469059f0ee442982cf1cf111a6234807e8da30a141a984e526760934753428586a62d3c091846908ce3d0c368828501091fde27286350c391fb633b912083af1fd40eb8c1c84df023c04586cf04dd0d2e0248c2e83af0d643fa834b107a075c5eb8ac3187a2e6c5f396172bc1075e41e879706960d643fb819b0fea1fb46ab8c3d15de30645968b6517362fd45eb8b830b8218a495e8a19199a25444848a3d150e0f2401591170de218cc1cd81d70d4616cc5d8918b0db12bd64648f2928152ba67108bce95b349a4610483d8f2a20f2565d21102612b263138e1495872f9c3508bf491df1ad42268ba286971c24477835307b609341a54aa38d4a2fb2477c70911dd2a4e844907d01090d663fa87ed06b10276703809c831306240424a8592020d8e1b08362934323143a4841b1341027600f884501390c660df8eb10d1203a417683188d1703b434585f694df03bca1b49cba16e2a9a42bc65b0cae067c2498c468f8f22cc49c46ad8c7a021c34490c701da00f208ec11d2629184e3c484e91a7e1dac40a8a8489ff338c60d836707be0f545bf8bad09fe10ec5e980bf062e3afc5f844ff98364ecc5f181092532323a21dc0c111d10fb64f189eb12fa248c478805d192e1a9c2e78d38826b021c09a43e181de2b321acc04111d10a262268b9c84ff38c45d142718c7a0f7c73741df87c234fa09ac0411841031602080c3810e23a205ac52311d1021e09a808718b6409c05a80c3086a09241ed93bb07260d6498f40b5810e04d4010877d0169030e09a8021008209c43c5828901860cf49208cdb07aa2a4c75e88851c66220c54c95e88187021c813804111c6)))) (q (q (q (ReplayFast.packedGroup 6 0xb24160818d030614fc03840998116023460d8fc2812f2fc44718bf2812b30e413f88c880ef23bc18b812680eb1a843138ef480e72fd45d88b8315922f9a027c35b15cd008e02580231222011a026c04b004600d4628404b96ca2d045b0809700962d340438689009a2cd451b86ad0c7a08b497388c1218e38ac59f80e2809b02545a48b610096025c72b8cd925f62cf2025cb611e2e026c59a809716c2238c5ae8095169201cc03a804d00ee012c0278b411bee22cc35a80990ee618e497d8b51167a1eb40848c8f1671026e04b8b6111c62d741ef863d01362da485c8098813723745b04099812a2d240398075009a01dc025804f168237dc04c809b1781025e5b08e67167202e45a08021169a2d1447180951692025c33b862318b63c5a733cb61168200845a68b4511c602545a4809b06ce399c06b8b3507be3d0c311921f147e34748588f6e9ccf2d845a08021169a02542168b4501ca2d2404d86770c462a2490f409596822d847b283c107b60f7c59c8b3516ca0304010809516992d065b28f1b16c2399c73786211ed22ce405c8b41088e22d47868ce316913c3604b809b1e863c346a14f6996c2399c7bb8b451ed20f248138b349eef2a6c5b04f6996c2399c73786210f163c6c04b809b1eca2d247a185bf0dde28fc5238d1d12123cfc302954701fa13442268c3b16793d966718b609ccf3c6c5b08099012e0f041ed83df07aa2ce459a8b3d089a0cfc24589d1135e399c1d0915316913c6e78d8b6099d313a46744f5b8c5a132c54e4f538e263a027a6cd7d0bf61334262800d194535ce3cc824d0716227c6b98e9c9e8f061c0384f438d421aac72b423984721cb279dc8b111993cbe91a80e895bb3c8c0744095812a025c0728b450b8219dc3148adc9783207c5e04f23897a17d278dcb6911ba2d9278bc8dd16d1176e12289770bb6549278ac4bd0bf13c4e387915c8b0f161c3754f098a920d8a782d4b90c3d3bf637a8bdc986b2ca45758c349dcf039c2fd4edb80822c525b5c4950cae42bc2ac8b6b0b1612e47d984dc9da712f45ab85f89d7f0d8c20b4eb7a8463f543384eb58b621a8c3744ead83fa040c5ec4ea7897a04a2750c89b0cb53a266be80ef0bf51fb635387ec8b23136c2c585910cad3a1637d834d1319124e47e891b12b223dc24991829bbb15043fd868d23dd07060e081bd1bba15246154e8181c617e2739c6891189399617c81bd00e1356e3848d5a9cc30624073938322f539560c986712b2e31b2477c8c911de232a726d295062e5122725c6a517e123be47783dc9c2f3aa431184ad0dd2584c8574a8395062e324bbc709048a1fd4b2087412016132425f808f12ee385a723c4e306c538c63878e789c5717dc2fa80ed18824b92713c0e30bed385e3e887d50b4a152a5e0cbc110ed306e2088ab588be117400f4819989a195a3d6c3db1a6913fe0838103186904d655a84ff026a58b45f445b9880a0f5407b8ebc8b4f023c04586cf0b4d04d655a85b909fe306c09a87ad1032237497d8e15a1562e0c5618bd7187a3cd45cd8d19880a4cb2370c6e118411eb655a84ff0f5a333c2e387f391ba2fd23d6c7f30f5933be1b188a098cb42bc50e8ccd1bf91eb640a85b9156a080c6098aef165a2ec45fa8ac318ca1c6c67784d11c1a039466e8bd7187a181468c8a1d199a276c6fe865b0cae156405485310f5a3e041a48dbc9c1b18e49b54c65956a2b0c2dc8203296a319431c8e0d0c4e406c5c14e0d98022ec4706833f114a27748138a1d20b538367318b9a98cb2fd45d88bd7187a31945cd922d15922e0a632cbb118ca360e8138b82981b0384615468b97ba22945c643d787ae1a2a55ac8190b7220546388c36904b13a43b648198fe613fc61047f389fe38da2dcc7f309fe303446e85b88fe713fc55a478f81fa05a461544ff903255444128bad09fe33645f144ff9b06206460c80871c1a231caa886a51c2a1fcc33b84ff205a02e43c780c49c2b231c21d4d839032554446386290c4e1fcc21d8be2904b50d43da863910492d66841827c904b306c40c8c19010e3834aa887f3104a02e44aa80c50c4219dc352878e904b231c81688191832021c70687f30b823a84aa84819903220946094b2198fa32c491249638e221c4c04248259032231c41289631e124bec4638bab19b210ec5f04963a86a09c4412c0871c1a20944138819286a080c07287f31c2a360c5f090ab0c4619dc35285c116b22c844b18bab29e22a9c5528aab115629e468e89db1486158c85d81111ea6195a6c1d4351b0638560438e0d0fe6170440c9435118e080c784961b0d4a19dc31486eb222e28ec8168cc3017253ac74094789c1b2fc440c8bee9563292c6668ab10e59306e60d87892869306e70a88dd18352cceaa88bf117c62e5c5d68b331a15319e5c78b6d170e342c7068c669837306c3c48c0da1fa303270ac7890b73302c2dc8c1898db31b474c866d0ce2168c00f4c6d832231b2703c8b11032373a6f4c78d1b0937860b4865e9bb73ee470b8d489b9314d432b4d7d9d6210d46be4bbd8e1a2ef26bec6931d6233dc1278d7d0722227c74e84c50e8d35f6758824f0d2633dc2f98dc88e730d5439c8eb10d1222fc1278d7d072237263a3917317791ce61aa89c719ee202407890c10e722282674cce90c6a048478286169b7f2fc4aa892bd172d) (ReplayFast.packedGroup 6 0x2dc402081c10ce612a461184fb8f0618f427d4b7196e20fa497e41538382054c2a48715212a4b3c160945905fa455a72dc45f0ef1377631c8c1c93630584140815e838306440e0866d285e06440e0866d0d1254140208363226226c422f81eb19da30ac2f780e3016107064d8836303de07b472d81c1212926c61b1808d136207bc0c8841929c22cba0e0c191082644c42a08ed1038201c24eac01d01164b3c16690950bf6455c29e92e720f116761dd83b904a6167229cc12326ae4afa29bc82325550eae20d83e3085e4b9c1d58f4311862e644ea8ddd0a72039429b84569bbb230446192e71bba1d0475b84c303253d0e5e183ab044210cc21889d514553c7e0c986708a7308bc0208c1f0de6227c38487070e1608846088c09032622c441486710cda148429c869f11922a9c55289a314d238ec3dd8baf053e553c20c453793aa230446192e7045e010460f84cd1aba45ec3a0853718121c2c1108c111052064c07188b10cda2e0434f83c92a5d0eae46188c107561c24385870d13aa064c75b87489e372c344664f1797ca4ebc350804117e53c56330865d169219ec48d4f0d83fe07e4b2689169dfb3b345a08d4c9c2f290c70b4ef5a58e304a5bfcaa7136a2dfc5864ef38c12188c22687f89db71b845ed8bc9171a4af42268b6716ea03f41ef8f6e834b31440d24ead91f22562752c427271d3a465c685c7171d2ff64718c070dea2ff2740cef3179d399e77e8bde8b3b10fc2ce4d8b91e2245a5fecd8b17f930d649189168b3b51b47294035806a1672025c04b1869395e0258eac892700d4025849289ff00d402584fe8a4f012c293458d806a012c2c64967806a012c4b343ed806a012c1f647b7809600d43db4d8f809600d46c744b1809600d42584595809600d42ca4857806a012c42b42dd80960b72334c04b0cd133560258cd49c5300d40258f868353012c0d442c3806a012c1614df780963e226e6c03500963a4241bc04b006a20da36cc0350db12a3e01a804b151d363601a804b1ef9134e01a804b09a5024601a804b0121333e01a804b203119be02580350cdd069e01a81a68c03012c3004cc580963d724b6c035009625b25cec03517392fde0258bf697b3012c5ec4c79806a3e02607c04b006a303a560c035158128a601a804b145131ce02580352a55055601a815498a300d4025918a988f00d49bf447f809600d423f4c39809600d4a814c33806a012c7144c03809652625f8c03522a92fa601a804b2a992f0602580352a112da601a804b1f152d9601a8ea496c300d4025918482d7012c01a816a96bb012c01a903896a3012c96c4429809610a25a6c03500963de25a5c03500963dea5a4c0351f81073601a804b03992d16025803522552d060258f1e967b00d480f4b39806a3f1259ac04b1f912cc601a9024965b012c01a900288ab012c01a8454965300d40259028964b00d485a4b1d806a012c7b548fb806a23ea005c035001523e601a88f891e700d44794b19809600d47d44b15806a012c7d848f7806a23da478c03511e12c4601a804b1865249e01a804b124d248e02580351245014601a804b00a1247601a804b123901f601a804b00f923f602588fc923f012c48f405d8096017248dc04b123524660258918922f012c48b4b0d806a3e0a584c03500963632582c04b18f12c060258c7295fb33645b64a918c462a42437cbad158e2e9c437804b006a229437a881f11663ee45538aa9149a29644c78d751cd62bdc6e683451fae311a1dbc621184a482c572412f877604bc1db49cb999e300c5f446ad998a2eb2307c98d0c1b2d2c5e145158f3e1452303cc1f178630245ff8baf0dea08ca04ec78d0e1e02721ebc1b714050e8e388871324d5077e3568bc4823b1ccc30d403b87e20fe40d0905280733a7431d80ef1e2900d601a8b28806f1e342748635023900d601b803b03be2c4401a8d1100722c342df86230c0d00e601a8d1103be2c4401b803b00722cc40208b150b8e1a84307403993962c7454d83c1006a3444621878903be2c4401c803700761aac306860f0c4e226c57e83a307ae2c1201ac94703be2c444e58b1d007200dc01d8b19160a00d457e922d16020cfc1e183a3136626bc4cd8aa7167a2cc43558d2d1126183a306c0370076183488986ab161100d601a803704020f1c313814a9633272c58e878916322c041e885b9016a02e41654b19a5f62c344a389cb163a00dc01590ab15f9181e3038f3f0d422c2676d8b3083bf272c58e8b2d16122c54043870f03bd2c2659688dd1662272c58e803711661a943198d011602323c3da8b0493972ca44e58b1100722d0458c8b3d16622c2459a8b251a92297c74992371c662c12584cb0116722cf45988b41163200e440f8d49165a296c05c8aa91cbe2c225a0c9cb1622088c5964b3f859e503a59ec8dd16592b9e822824b1d61272e5968b2911c62c945738b150b8e17fc01b803b11ba2cc47a489cb1f712b9e594804116621aac5738a211a3a296c5538b39007200ec40f925b0eb92b9e0208b310d561d2c0108ae7006e00ec307860d1126226c3138afd07ae2c145988039006e34ac22694ce96732c9459ac8e316592b9e3d08b28946f1c343858e808b3b0d242ce49118cee2f223d6c35304d64cb41e693271f3630541c646ad91762fd2093c46508263b2458d818c8137)) (q (ReplayFast.packedGroup 6 0x21444f93c301ca0034348958882671c3c38980e50e22021444f8645185604cc0f58b2f0baa2f0a322c71301ca1c4404285d5178610bc0c38ac504923ac403892bb118917565c08baf17ca22346e389b313363c5c5728df8870b0dfc38980e50e22021460e838507d318b42fb438581ca1c4c3888085113e1a44758800d187d0dfe60e88a10baa0fa41c2837f1d3a0d5429080e50c8a09247584645801a091c07285fb2a82127c958876700e2203c5018a0111d5175674e852101ca1304a5843e991423a748ea8c1d001a228474e852101ca17541c9864507d22f92322c8a104a60f041a98baf06aa2f0c0728ea3136626bc4cd8aa71cb2307c0208bf31a1600e45c045d591420d4c5d7835517863a7429080e5018e03bc5c085d512062f922eac0e507d313bc25e8a168587131c00640ff81ca0b0c26582c30f3a191467b80e50d261cd407f877125e503fe3ce864511820b0c67b80e50d2639fc3fa880b1f1201045f980ff178639842ea8d4506c62ebc26285fb01da3ddc40240ff9cfe1e7432282c319ee039434987350ffe305c3fa8c1107d22e643b8841d01fe2054432881718121da412988ed175e110454a40ff9cfe0fa45cc879d1f12107416186450fea30440208bf30a5214bc0728cf70d261cd43ff8c1703361f64575877101fe11042228443175e31446c78f550552228453882e901d208bc79b40ff9cfe0fa45cc879d083a0b0c32287f518221f64447888b111203fc3d991cf07e103fe73f82c30f3a19143fa8c111f1201045f9852901ca33dc45c83e917322bac44482a9055e03fc5b4942c9f1339fc161879d0c8a3b963ff88ea9cc303940d99247030d22e66088693091e14c47308bf281ff0b0c3ce864519ee066c73f8aeb12361fd460882af055a0f8c072869310161484447888d1dca23dc45c85fb17e6031c0768d8f16d224a407f8b808e6b0394385870d0e6a3b9a322c2c30f3a1dc40728ae71cfe0fa45cc82c30f3a1dc429080e51f12231420d92e7075613347a18bf30e821d242d7870b0e1a08bc2fd85f5018e038c3108b81079208041b989a714861bbc32286f09f130b0c072879d118a1dc47c485fb07121d227c4c2c31f03132c0724ee585520abc7c043e985861e74290824781ca35f41f482469cff0b0c3ce877101ca18e48208dab917e2b9a57ecb8715fa2e32372cc510dc92a5e54b8b8685871e74161948d0f1f03946d580c10d16039431c839b204e23745d3878f16f136ae07288a50c720e6c81380c111ba2e1c5b6868b0f1f336437042c38f3a1dc40728f891cfe2f941618c1f0082237c5f98c270f1e34645d79589100b2f945c08109078e223c4468f1715ca080468589ab144a160c4a88e93168a36aa3c7c0e50cea1a4400687ad1cb62ebc5648b80876f1a4440284c72a850b0e3ce8f891cfe3b9420d842f001a2f0c2aa83b71702111c5f28aeb111e22344448f1715ca08046a18b21154e2a945558d1d1376290c30283f30dd6125c32681a305850ede07280ef088e1a445f2888f111a22241db85fb1e2e13046a18e9d154e2a9491f8d1d137608fc304878f07e53b967c48e7f17ca3b9472d8be50f3a2e04403c52101ca201c66c8baf06a60f34a4a838d1d6203c42f883e52a8601c2403c0e5100e33645d78353079a525475888c4900f039440383e51d6203c42fb4ee59f121dc461387ad175e396c66c8b809cb703940778e5a9d6f19a45884e7f8f3a3e2475b8c1711be307c3ce87711cfe302407285211c3237ce34f86a51be62fca70ccc1701ca18b465180f107ca386434395409c3303949b98b81182e080446f8aeb111e223444486750d123ac44618bf305aa0924a568baf29ee0f1c8098d2b1976276c5558aad04b6196c52189091c3206842434ca381ca17dc2fc8eb1118612f41248ca29cff03943168e9509d232d40f68ee5182a227c86385f70bf23ac446182491cfd3ade0728f8910ba3adc4754f898ee23e146644f8793be2c4270ccf2d0aae160c48c8be899772ae470c91628f3b307465d8f870ee222bc605879d01ca355472e80b10aeb132c2fa8a9d051623a4020869a8517132c2be8575051641127c3cf8518391e76072940118021dcc60c86390f3932ee60e80e5197618e48f69400816323840584cbb81ca32ec60e4f858c7203927c1c0e5197718e465d43b181d20ec46154cbba6d60392431c793079a32ea233c46710c53e0626684c500e202940cd8d8a9efb09347bdc79920893de638496410e8d0fa60728d7d07d13dde26590ca9edf0e243a34f6b9ad234dc92f801e9ed31e448224f658e121f3a7aec7091121163e446888b0b1e162c73643e999ee039407883e89e871334404857e9e2303b40e14ed183da361a75bc771184e4dbc274884f2781396e01c93c296e307e462849d58c7617f2343c4c7219513f62238fd2848f0394aa084cd01ca35f42fd80f1177a3c443a3824f048e01c4042857f09fa28421f4c3e90e7e17ea2f7c1351f5513ee385870d01c10fa60788f4c83831e6457390d282a70d6c72d801e803b01040458191038200740a984fb06aa1de40f781eb08be19b4a8283e90d121a1c9c085ef01de18743c144fb82a6070400e819109f61a2404390950cda3adc29e845713aa4b9c40388c489f7054c0e0801d0322022c0208c1d16e23b449b484fa9da3022c0c88153183a) (ReplayFast.packedGroup 6 0x7e45d7832717861114a0b432781ca23149738cfb08c20d6c2d785b70dde007c367862115ca582c19385fc87ef10e460e88c5083604cc60484fd11be305c40b80ff019a29645408b2b07562fcc294852f14ae26ec5758521111e22246c78c510a6e21dc3d585af07ee33ec5e1459f81ca10e408c8c1d118a106c0998c09291a13f446f8c17102e03fc0668a5915022cac7bb8f17099629745218a5713b60eac5f98aeb0a422234444865b0b3e2f0c67d85af10ee1bb419781ff03f2363a2cfc88f111a05dc0b98b190b1f110c6c740cd8d0e2f0c1d58bf3019a193432884fd183a04cc6048aeb01fe2234445859f1822163c46f8c17102e1f7c5a58a7d16551a1e08c948d01ca167c6088133181213f460e88df182e148407f8e3d09a228441b18687114117f6a5f85fc8d0f10e429080e5023252340998c0909fa307446f8c1701fe167c6088e3d09a228441b189e704a60eac5f9870d0d0e231497384cd0bf62af407190cb100a233c5d746878e6a33da21cc119183a0394146948c819b13f408c8b99291a30741d58bf3026630240728bc311be305c21c8675117e03347ae8c10819b03fc072888d1112033471e865b09a21a7c8338f168b3f0464a468c1d0fea1caa21cc11909fa307446f8c17291a04cc60480ff0a42039421c88c520c233dc60887351c7a1344508948d01ca132c2cf83c501cd10e608c8c1d291a0394460868708720be47bd472b823252347ae80e48d0f06f42cfd0d301c9033651889c3145a14bc2988aeb01fe1484072888f111a222c444841d27fe0fdc21f84450882110c15782a90f5e2ebc6c7804b0eaa1d5c066892909a2094c07e8a1101d20efa2c7c5290a6203fc445817716d205cc6c7882d12d113f660f81191732523460e83ab17e604cc6048aeb01fe1484072888b111213f42cf858f09961e64115828d03823d742fa8df3208a2f9460886210c76232473285310a5e14a47168b81154e2aa45558f43076e041c52c8e6b148616bc60b94a71cad167e57587d919ee1fd43ff819b08663044a1a8c17178614bc2948ed502ee31443288edc8b1f20544148f65182113f608c948d183a03941468ee511890a363cc8daa84571e647bb8f5b19ee2b9a08cc3ab17e604cc604852101ca307408c8c1711be307c35283b7001a396c5c088071c322f9208ccc1d07562fcc29080e510ba167c08c84fd1702163c33a8eb1118657d45d78ac917ca0394758824911861a443168457194616f42f98687292a228439580850456240c147828d0a3d1cae31684a70eb60a4458946879d3a138450b458f983a167c08c84fd170208041d58bf30a42039444688c52a82271c20d84c70d0e15fc5f28f1715ca4be42d785b706a60f3423386ef077228fc07e8d1d222513f60728c1d048f5624110c0ef1d62230c4e44119983a039408c80ef07b24ac475895888233091c5ff8c1d07562fcc0998c0915d603fc072888f11122e0410082210cea1a4c758805f18820b5412495f505e230445d781190a6214bc2948817078e2b245e1844109fa1cac76682af2b36295a27ec88f111210840b9906b090d08865c08201048e2ffc60e83ab17e604cc6048aeb01fe039444788890b1e12f42638e9d001a13f42ff862d114217dc06380f1010a31040388209044208ac5838c1105aa57d408c83c10a6214bc2948baf178611045b4872b0cf6108449789c107e51cae48c891b13de23dc26d8101256913f65c08be51e2e2b944028baf079a13f41c6458f970203948658be51e2e2b9440285fb09fb302407f858f0fb2039406380f1188213f4023890d0e5607f451f8a411a3a0c1435b89228e57011c4868c091822205c294885d01fe2224011872b165628845408a7f0d6e2964534892313ce0c2c64644fd9812304440b85290a622ebc07f858f0402217457584fd03fa1cac4a68a21028a1adc07e8c5119ae21cc1298a8114b2279a395cc091822205c42e8aeb01fe22247358a5b14da0c1459589e7191a245c107897304b913f66048c11102e217457580ff111228fc51e8a41129629645348305028a279c646820f09fd0fa61f280f107d1115e3649272848f14841238c1c8757307407285210d120eaca4684fd138e44d41f2845689fb039429086890cd61a7c33881690082307c447888917861cac462841b09fa3ca2395c0410e561fbc475472b81ca0eaca4688c10fb21a2429094810bf612b43358bff0d3e010460f8133181203fc6088ecb154e2934395822f072212f474e43ab8a42039434490d30d1219c4a4081b3075633dc7394a95847e50e2500c353176d27261ec89c891731a4434341338f1a04ca405c46116aa35123cec0850bed087e33483f2826704cc10f91ed1f0a04ca10fc21f28023e0c099421f8266039410f880b11722804060868b8d161e7446e86e115fa229466c8b78940303941388132936722fca578c409207231417f8eb0917304cc407ce6301c9202e09992fb01c91e765d388a5170d0e165f58e1b174d087e07284cb043d0dfe6288c84843f04cc07287071fce3ac484c413382663074a46870706fe148445094b1043d0dfe0998f812919087e07287411fce1d1467b8eb1043e3b9a099c38506fe307409980e5183a0dfc3898711010a50e43d68249001a3ac4322c4c70bf517563888713113e0f3ca8c8884826704cc07287130e22))) (q (q (ReplayFast.packedGroup 6 0x337473684d909ae389451f89b51a3a29644b889d301aa032c5ec41f78082025c2e092fb17ad069e03a8c01181630643b986f5118e0e6c319863911ea01d46058be700822b0c04b86210c7218fc73680e5187a2f5c5c184d91c4a28fc52089b51a3a39ac4b889d301aa069a08dc0751816300437a8041012e231c5778203204e2e0c0fb86210c6618e45618be701ca30f45eb88f5105a2ec45438e25222e28fc5cd89b51a3a263c1e889711ec23fa44e986b329f6238408d80d50276106c09a93ed0ee60dfa0fbd0271706304c1018c0100ea302c3d08041012e2bbc47088af183204d49f683c1150e0f6c1ea8b9b28022ec4023833f0ba220fc2e685cf03ee171c5f341f78ba20cfc6008c190ee64fb460986f515de17fc4458a4b14d2381484d8f27191a08340fb488b8ee6295c53f8d4d1d9a2d8c47990a8907f1dcc37a89dd1316447c4c890f514ae29fc5368305092226747668b631656059a03ad02700ea398c3d080751a022f9c0208c3d1c2a01ca03aca871706238460c8b9b00ea011c27492fd26de235454f407597062f9c41f870f108601d241fc041107e30f431c809717ce171c5cd8b830406222c5d88d0b067e4dac50e9401296a2772445c7a10b7101d65cd87a10082025c3b4876704a6134403a85b9176120fe02087a10b7201ca416c0411592025a414c4d11a99011e1e48041012e039461e8bd70c52170488b80d7257a2b0c35186a7013e2864671804712120f544868bb1074a248a407c70b09421d021abc357244520064009646900f10fc1f8480581a203646c547f38fd22f7a2eec0cd0bb9144647d851086b30d646ad47e98d561a843708041012d1d563aa8e4a8f5f1a2401e818b226a3c246364755903e2a8a39ac2ed1d610af634983e483331a44758868925ce066415e472b899628dc9c3471d902a353236bc3d32a320eea312c447242517f607681bb1e150f8602483d918d60f8228fc01d01390bce4a1892683cb07740f28164853708d40fbcae1001627aa0b3c8b7102e3c9c89f8fd710e60fb4570416380920f4c0fb807102ce12f414c82632a32058a14cc29905e60a6a0fbc4c70b6e147a0a6c9b51a3a385a04bc5fd17962fd404b814d0fe61b840fb83d501ee3594671888517de2f6c07e862483ef1fcc3708bf5204e2ddc0a6878b11c617f45e58ba51d822f6c3198ce309d2186c141861703da0a0436985ab262505365f68bf511ba2fd48138b77012e17f45e5814d17d62b5c370881f03ee29245288a531986241c4a789a91cbe30cc06280b9171d07de5fa80970dc2207c2fe8bcb204e2ddc31481f70d0605345f587730dea238c0728ad70dae2e3c1ed80b919c603146508f4f17b610b47a48e5f167633649228aa515522e941a6834f1cd62ac416e8d8c8daf207c31486810d061dcc5148af7154e303c48b85b10dae1c747cc8451124517f639585fd17b61cd474741f783ee2f2c5fa80c111ba2f6c37087550e572ddc1ef872a8eab07dc5e5873599b22e941ea872b9cee0152343c62f23c62a7434d45fd81822fd21eeccc31a5907de0fb902716ed07de0fb8b8f17ea02e41ed83dd1cde2374370863305962f6c66c8ba487bb07dc5c783db0bfa0f745fa85ff0c2b23747a443dd97da07dc5c78bf5017203141ee8aa711ba3ca437043dd97ea025c0a68beb03ee2e3c69283db07ba17f66718bda87bb296468e89b5149a1dcc37a88a315ae16fc7548de7220a3fa47b08cb30966031c06580d5174a041ca018bd9045e287a0fbc62917ea035c1b381370ba205345f583c90bfa286466689a9121228f456a81f7085a23747a48f7083ef0f2404b8ad71c6e338c0fb83d504022e941ee83a50de23a9459245fd87922fd404b80d7029a2fac4518ad71bfe17945ed88931c6e338c1ea8a2904020f744e88a3f154e1bc473e88ca829b3a3c5fa814d0f2e0f6c12696651ae50536111814d17da2f6cb0b877d0e0e2ddc66c8ba501ee336a0a6cb8f012e207c5ed88c71e92238c38d85fd174a0f5472e861516ee05345538e770e3a02245e5843f06b63e3462e414d96ee0f241008621136a252c68e8e77179635fc79a90e7029a1a0485d89148c2b17f492e8ba48bfb2f6c66c961716ed167e50b83628b37023c04586ce8aeb20746c74315837e10dc1c642118422085418a437d924e0df412e451b9a7242840fe4439a0563a5465a8785107e18521aec2ad0552363a099c05d13d504be1ae812e819b10e409980cd01ca4bec5d844fd8996146c28f859b1b224a1a21cc133019a039421c84fd28021e5c31c85751a6913f640780cc887310e409980cd09fa0e5476244fd819a03943178395087204cc058443988720332222c46711ae23642d64133819a04cc21cd34501c90fde7c38534875727d448b4133819a203c09980cd01ca030497d868a864f247c53a87e8826703340728133117e4262099c13301ca0a344624133819a039446190988233455c36940cd81ca046460e948d019a304407fc7f51eb903360728119183a10e4a468f7717ca04cc60484fd11be305c40b83ab17e614a429780cd14b22a0452e899b15d603fc19387d919ee21cc0cd8c5121a6410407686210d6e2e02193c0e50232307421c948d1eee3c5c5f284cb019a297c7498a5d1486295c4dd84fd17320eac5f985211112231420d859f0c9a19ec1fb81c51b3a) (ReplayFast.packedGroup 6 0x2e94675867b10dd0116471863904fe409c0438d0d218e435c2a380c720de44cc33680450d9e249400e894719863c9241ec8e901822ec20a4cbb111d2409c5b788e3018209fc5d186270292224c67580411766486c5c2414991d2398c5c3902716de23a40608ba30c4e09fc4718bad17522b1c18f82010dd628fc51d89a31a3a330c30486050c72136426b88dd1766388c0a48f99012e20f427f90c7174e031c00848e9a04e2dbc5d08021174a2ec42e08e1f11d22e1c88b86a51c6d23a65d08021174a387c3d0902716de08043148bb111c6332405c863311ba316c13f89ca91c33c9c415853102cd1cae31d872a919f133474448af916e263c58c458f97320d0445d8aeb17fe52346ac898f133a2c6469c858f0cad213e1ec8f0b1dbe188431a80fd22262f92419c0e517aa170403145e3849a33dc00685e2905b329c5a4425b84b611241cf41cb890a072c246482989f64de2413c33f222906562fd80c71341058e0b18195003d1e6e07584fb192519f6294867d0cad1e0e1a2817a8edf00845b98ba111ca490a3b2c24b20891b666588efa8dab23dc4fc46bd814e0e82098c0732c1a07c40988abc8d0f17449ce86e91b0216bc6da90ae870b0e145ee464b8c6613a430b863f91aa31c22cbd34712651626426884f2696007c3b280670d7a187a280c467097713c43b7861e88eb188c85784691ec6487a1bfce252aa106e6054819f02f505360be813d9a262c4208dccc313b245e2058c6a516da2e1c6cb8e2480eb1a947288b4680e706e410340618a6214a41548d8a808f360c023813d016201842918b9b17ae01d404b8c3d1c163e52030c0b117ae046c25d8be70042011c7058c3d012e17040398c01027a1e6c72680e518420c6c0a680611a8603f456c843f008e30841ea83b906b6519a08dc0b10042011c7058c3d17ae025c2e0811b222e360a08dc633027a1e6c5cd89551972046a0a6caab14862a9c0588bd701ca0534375863f1df22e0a18dca1d1a3a33345538dfd0bca12cc6e6414d954e05345554297831a104a145c8151abe04d2108caa513b62a9c4da867f0bca067c32d413b922e26d4590810318a22c445b28827089e263c1088d8d0bce04ec09c848a850717046fe8a0f198634444ec82f5115a00b432d80ad0c0108969008dd883ef2d8448b40b1a5f602c20efc589034f248ca9f40b1827a409c02380b10c5e1e0a0a5d4dd0109050e57f8f9c80ab18e402a413d808e23a2092c1ef00fd01d60238c2100ea2f5a08dc047016218bc0108d9a80e7011c47480730f2a04940398633204e02c2039c073008e585c3c1407387aa011c039925d17062f9c6108a9b17ae23a49dc831b17363cd461e8075862e4a94062407380e649745c18c0b17ce011c6108a870c4e01d431c80e500422f5c36a811b147e28ec4da8cc311d237f467f84ad1de901d6023829700e7409c3c180478082025c03980751762011c5618be70b8e046cb0b8a0b1705046e33a90991879011e03987a10082332c3198047099641041458686808f238460c8633203634045c18a87008e2e6a03ac7a1024a4bec039925d17062f9c3138041012e171c5618a8701ca30f45eb86d5222e28fc5cd89b512e2031cb0c407391c21e84039812500e903ce2a587d280eb01cc97d87a100ea01ccb2b8b8317ce189c6058041012e171c5618a87183203cc4108c0115de039461e8bd70daa3cd451f8a47173626d468e890906a625c47b08fe913a6031c06a8c51027644ec622407380822ec48138b8300e618cc31c837f17cd01ce8138b8300ea302c5d88c1901e6208440a811b0f42010404b8aef115e0f045438cc917365004023833f00e604f406281df19be27444e789af13763cac601892080e72a1c5c18bb115de2b0c5f380730b8e342c33d89ab144a219c48486d8827b0104112845718de0d8c676801f08c60b1c0fb903a81e7360c0d38bb100ea306408d87a10082025c09b882d199618cc1e083db150e08945cd9401008e052c0a180fd027a326c079893311aa23645e282c718aa0d8c20c81f7882202ec0c388330d363a0a0a1cbb1067e04dc6058c0118321dcc0fb8475178a0d8c2cb84d10a02297452c8a81129e3f5c0a182828b2f185c6558933075e40ea23accdf1a3e3742141c33f181630043b986f515de140452b8a5d14be296c5258e0514863a4c57b8235222a2d9c48b891b08962d145a48b250b2e262c3258f2c8287109c06981431ac601144d2828314b620a20fbc33f181630043b98aef0d3e1a8c36d861709a2140452b8a5f14b2292c6978e9315022bdc5b38b451fae21dc48b847501a6358a0a5cc19034e20b409b811b150e01d46008c0b0ee61e8466583db1736011ca0083c11762010404b8aef029613442808a5714ba297c52c8a4b129e290c4848a8115ee0e940fb8fd70d3e1a8c353901d162203f46d8891883ef2ec4020809715de07f43778b25020a41cc0fb414b8c6604dc30b8cab05061b2c49980fd075e361c022903b029603144a38c431ba120b65d88c0100ea302c3b98041012e2b0c5f38d0b0212189c50e8a21144a34745258e6b12a228fc7eb81fd03ee0dfe61e882c83ef04dc60080751816398c5cd9401063e2a1c57b80230295069e6008075181630643b986f50f42010404b81a70fce1f940fb8e332cae2e0c97d8be715862bbc0728c3d17ae)) (q (ReplayFast.packedGroup 6 0x143e40f821a89cf22cc4718a3f147634746618efb11920e6e268828a86771b648db421b9b7e2f4a0ebc7150f86061c20b404f87aa338c023804f062e2374273835b1202011c81381d7012603f417d804f062e2374273839b1152188434380b911c636a41ea809701ca0d6c372843f20463c0c209833b04364b9c62c850f0a261a6467d80130a7e00fa372c6e111664fa453c8aa715562f8c5ef8a4312e1075e023902705f6013c46e83171e92139c1cd88a90c42025c34385c10dc222cc05c88e31b520f54072835b077210fc22f93e920f608145538aa5136a276c0eb86991882316437285e50cb6031c0b481c28dcb19dc04b4699918a10c49738fdf043616dc29d850f19f5075e0eb8709218a1d02343c04f008e02e45c5831706b61b841cd83d50c42338c47288e317a62f3c40f80971166232455689091556290c5548e6b154e347456783d51792409c359801516e603f40838201079207f41dc90730dd610fc372404f87aa0c5c04b835b009e38cc3da826b245222143109251087e03f43708a7912d22f22273c0e506b6025c37088b311c602e409a869909ce397411187970c423dd47a486cd085a35c45558aad148624243438b8b159e2f4c5e88bcf1792409c00a8b7301fa2b046f782531ce11a1e5558a43154a276c5538d1d136a18846d48097116619dc32d86570bc21ba40b48521095a16bc81381530d0e140c2d644e791c6039404b86e111661a944a78bcd159e2f4c5e88bcf02ae1dcc7658e711dba139c5538aa515520c141988a4d13b629a47358a7b11c1253e37080970d4a238c09a80b91166253c4648aa7155626d45218dbf12e31b8433b86a507aa409c1cd87a1199618843758d811df22a445bc4969808e238c09a835b0172025c2e085d1116642ac7198f49273a0f5444280fd002a39a45c68911222d255633b85d1273a03948b58aa7155626d468e8a431bfa12b4343494f97261a942e08677222e409c5bd494d868205dc4c792fe92532b6c3b98cf28f1f0d9c3c78087012e171c2ff8e0911c604d410189dd067e0d0c1a288dd11f63d246b88aa71a3a24a431080150c0a135c2e588f3089e0cbc4a084850792044a494c203010e025c2e38e0913ba0cfc1cd8044924b07e42288486804f00940138372924317d467a85fa922b31441e1848d074a109461a490d977a1cfa47dc6e1183d23d629885291b1523a6758841e83bb2ed41b180e32b7a13e461581dd1f7d2306117905e85ff0ce417f48bd903a4aaa0d5d0730dd6245c0d58893884e0dda429c41b25ce12342aa81ff122d1cfe2fd8f4d099a1cfcaa0476192321d823afc717241d172e5a083450b950ec61ad8c2318c21c4c3888b2f02524c941df418d82460d6c7dd861f09de1d7c7da83bf1d72056c1d8818d20091af605586bc8d530d4c00688531aed0e661e78353001a214c1cc44fb89f658621c0c89f1d3a0e04354473386aa0f3c23088531a8a1ccc1dc475395623a142598c468ac7158c25b46d58daa14ca37fc6ff0ea623c443885b3122d21be4628ce705823ac241ec34511ed20a63cc8a2a90230c74ade47af96023fda3d6c63b083d1e7638b87150f9a168c2d08f051b6d06663498198812f025c5f9477f8df22fda20fcf23083d1d963cc87648ed710bc3d647479e461e72356d60d1589172e2e589dc8c9752e41df409b858e0b0404d801f0a7643447a3462799f21e721f0c63b07c256220b1c63b0f3e058a27bc799049a20a4a088a388753043c5a041d388962c42081d0cd0205053620e834113a2273c4d189bb06ee0fc49ff830d03a602a40cf814c84f3264c1994265865e05220aec8111179028646b877f0e0e1d9c27180a124f21dfc383876707524bac0f581e104f634fc313804909c609943bf8707114202f40ae89b104f213dc6bd462788ca231c47a80410a3e2374a528bc3152e107497c451f808e307213dc77f0e0e345413d87f50c9509ee22d84cb0efe1c1c943863915e2345428f928321a609ec0738a4484f71dfc265851f1af6138c313827b0085192e6ee9286859b3fd4166462789961dfc3838d15145e52c42cc95a88a3f1dfc3838d150ffe383460e445b8e1a3c8220fc5f50bee131c073807085031a2432583631ca909fe7a685f1177a1d1a0a4c07d08b504ee0228bae82072c943774055883e2c9437840458d5a409c5b78149174601143c5885d176204ec02a8e630c7223745c387af02061c3c04e808d04fe138c677427f8ae60a043b54103976204ec46e8bb3008a409c5b781491746398c5c387af0a3e2e944598ceb0c724dac5d3885d0c4e09fc3a58ac7175604d4a7c8015154e2a940818d1d1aea29a477d8c4d1b9d147e28f80868f5f2ecc5cf840f116a58f209dd02716de01145d8820102922e8c313827f0f162b1c0728ba120421ebc5c380b911ba2e7c2078bb3116a39645908aa715522aac5568d1d1486242479f8e2520e646ec7578e1f18a2021c244905d083e19a409d8ba68f5f2e840a48ba304fe409c5b78ac71e6a387c18b8c73173d192e34487af118246ca0a4c0450292192c5d941498d5a231c0a48d01170d052642e843b06ce2e845d88223174e01148138b6f158e18cc2748a290c2e274451f869f1776389418b8e1e808b0524474883d00aa1e8473183c117622e1c33a9099204e2dbc5d186271752238c46e8bb3008a) (ReplayFast.packedGroup 6 0x6e4449817a823303cc00e8317085a02e4471809701ca1e8c027804507c62e2c5c68b970c4623743708289116631fc19d8a7911562a945558211021e12444ed8a4313ed03ce00e83170c29017e3a5809701ca1b840ce88b31e562a945c2401ba29a13ca009cced18b231040eb819b0fea1f6405c88e3003a0c5c04b804f008a237437088b305fa0cf41b1801301e606ec17184eb0d7211647468b850c662a9c5528aa9155a186c4d789db1cd6242407e81e10ff1004e17e8363091e0cf400e8317012e237437088b3009e0114620819b0fea31643ec80b911c620543df83210232004c61b93a10502017c35c84d111922a9c5528aa9155a26d452c89db1cd6242410d81e121e22f32009c04f003a0c5c47180b911ba0bf41b1848f06421efc19e88bf18b231040ce88470026060c00d841486430cf404685ab0b52211402f819c85fb33b462c8c411142075e44f81d681e731040cd87f50fb2007407982c70026071467782e391ba02e44718317009e06ec450833d050213bc7464281812e1b843528097116601140728b85154e2a945548aad149a26d44d789db1cd6242410d81e1159e2e2c5e68bcf0786096c3b98af70a1e2c9443841e1936a086c4d18a4d012e22cc07285c1131e57ec0f0890f15d1078604b88b301ca1c0449486f518ae113464783c31c3a196c8cd80ad0e9e1bfa0ddc48f0dc2025c07280450376067419f928b17162e345c98a91172d06ee2718e8c833b3d2421680970dc222cc0229027170a4e7418f8aa7136a252c4d78d1d15d2503476d91630c1240d458240f3803a0c5c04b88dd0dc222cc0278045117e310462c80b915e604643eb8521094a2284079841502d2506c2168f490cc2276c5528d2a81e71024079801b83c2070c813801a81e7409c102801b0385017e30b861f0c6e361a00ec19d01e633b402f801d06c633bc0c381930f9210440dd82810d22011a140d2e70d3506ee676805f003a02ec7e7401d80be03cc58d8715081a06ec3ea84a1003a368c836401d80be2c6c206871503761f54250853f0a4233b400e835502d2248404b83fd033a205433a869b11ba1b847a488b30cba479c46441bb80be2c6c20680f30376368c19041bb96360d5402f84bd0bf617d40d98cf480bf0674079846f16360d540dd87bf082a0bf402f8c5905021304262887b10250a062fd85f5037a33d20ddc0f3033a11bc58d81bb05020b8c2fd81bf008d0b8e260841f00e10a06079819d08de06ec58d835516ae18f41408046803b007462542819c5606fe4618eb1058210520ddc1bb037a06fc14041bb81e6067423781bb09421f2c6d185fa83771ed41fe804f01e60674237871505c618f45658ced0faa007458d840129461b3414085ed0376167c0f885a900250b8e03582e30bed0ff60ce80f319da101c1fe818708dd0ff631783fc880f101c676819d01e6102c03888e10862118c237c3631c6a33ba231c40b00e2130417191e2886302ec58d87150a7e507a20fc89f06c61284a2c440b81e618bc203811d0862011a08ec2c10822105444f836328b2312c252811c880f18bc0ce80f30f7e4c0c20a832100d6368c4f443fd897a2a720cec0f318aa067416083fd0c72107a1fec19d05820b8a1fdc5c716a61822171ceb1008d0a064628046803b0b1c160801d2a964b3c00f85a322963c7c2068b1a833b03cc62a819d0502227c787836285032c6c0c98418833b03cc62a819d05022c6c05d841885030a040ce80f3113e0d541b187d7094217d431e8b5720de36e2140c19d01e6368c14082e30643310402342e398aa339c3e891f925ce227c38a80bb1a0506767e7819d050315f42b787d2833b03cc7e78da300e2067467792af087a2be434d85fa833b03cc038889f1e06011a079c04f033a102420581e7163633b40c980bb030e22147e7804711ba310434882c501e506766768281009e0c8458d8715080e067423788850fae12942a292fd07fa1b4a0cec3211636101c1fd833d0e2a22a41408097087e013c022804711c623747a486e1058a22cc4668aa513b6155c0ce8675117e4e9c3e887d510b2148425286571d220f0c65d82531911067646e86e1009e22cc4668aab14862a944ed8aa7135e268c58d833d0e2a123c02283e3007a418403581c31e22031c18f868b1c9e118c57e8d6306f20b8c3e687d7102a067431088e8833b06746c047cd8a42128432b85f50b8e18846c0455783c23efc31e820488c7066c0e18f11018e0c7c727947b07422bf433c8d6300220de4171891b11ee043c0808b7487fb11942318012864322a4140843f06c633bc19087cd082e0ff4023841b19de1c3c5428097009e011447188dd25ce230c370856d0aae22cc9f485fb063e1a2c55380c715fa268c91843fd86c633bc19087cd082e011c97388c30ada478a190c7b512aa33bc1b1804f058a011ca888eb10642007c0f5943301ce310401e83fd0fa50c861908e9918b21f4a4aaccef0e1e013c44284652742253e471804691c318bc77448a98172011a442c24123110a066768281008d1f0e04380468f6b237402345578c7a389a0cec6a50b8e22cc8b58aab133a195c32d8a43154e252c00a940d0dd61ba40ce8f730aae348448b404fa5f6013a372c35b163633b409446d9911a033432b46998b5a007a343caa71556347452191131b01144e4aa86771b01))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25c45d80fb008a0d1c02380f301ea01d45b993fd1d0236bc6808bc880eb349400d8e630042025c07a902701f6011c07980e50b8219dc00980c5008a0d1c45d88dd0dc2103c352823300ea23345fe8aa7155626d44d78a430bca32b42f08b4f1f3a072475a86bd027212545808b7a81eb006c7318021204e03ec02380f3008a025c0728013018a0f0479986770b82338c9ce88dd0dc23d2411980f51cce0c6c37a94a881f70d4c00980c50036398c010809711760394813804711c61cdc216939d01e623743708f4915ea2a9c55589b514b2290c07d80fd19ae33f4129826708e2079c4509433018e04646c085e5179e2f4c6ed8bcc8233025c33b8c57179e35245e940fb954e34749ce802d12221a1a079c0130f2a25da060ce9d1d8e13847688caa81731cec12040b583fe2dc2044cf150cf2197200dcd01003501de3d9835d0f61006e044804711c62f8c00980c5190e2b4c1ed91ed0f16237431086e11cc603945e4922d05962dd40228c6908da08041e380b50d3e3d2c35786b1010e1c3c82e809d17ba023400d83a520b202e4588841b0b661a0425a87e5277a1bc464e8131147e032c1c98a4d1662076200dc0450dc2004c06289d1139a26bc6618b4f00ee359c129881509c6006a05cc3c704020e9475b9058816b0f1c1008d2b154e2aac55689af148624248bf86ef20e60e9482c85b11d6d022602380890efa1c1c0d88a2b086e0f6c6b940898bfe398c916939d016a10b43f48013018a02245b9949b008a0f4446e82ca8113398c3c48cc90bfe48b49ce88e30026031405a8097117610b407287e90e9619dc06080b907b6140c14588dd0dc20b2c18d802d01120114698810f154a08cc45589db16d5030605a80970cee17fc731922d273a1fa45bc8e2509ce38da05cc0b5012e17fc731922d273a10b40728e370cee1e2447187e90bfe0c6c27385130736181205ad22d1cc6010429186e10fd217fc00980c5016a03046e980b9154e34747cb40c19c62021a05ccaab14862a944dd8aa71a3a26bc4da85ff1cc64e7402086e10c8603943f48013018a0114b3184690b7e3fa488291bd2376011c119810f0efe021c5bc877d0bb502c62cb85890a02236a02fc21d02fd004e02380130e36409c05c80c101f5004e009804f8f6a23ea009c0f3009e03040098203008a231c226804711c6021c05c93e91e922a9c4da89af1a3a04642168edb1de602c4813805f1c423b5a058c119008e02e40278045067e4a2c5c587950161046606080f30026080c0278045089a011c47193e9155a242455389af0172021c59988c71e92025c09a81bb067e46fc5b38d31078604645ef8bdd17c2096c12c86fd1d4a35545ba8f1922fe0804080841b084a23d459284df1b8234f208cc04f008a011c0dd80c101e6004c101844d11c64fa455289db010e231c7a4809707c6171c08c867502ae03cc84c8bf882af0f8c02780450026080c0238087012e03cc060844d11c64fa455289db118e3d242e381bb023219d419f813502ae078484c8bfa83c3177403141bb81722e44146909882af02e400988e30fb2055c65e90990f2a2b9a0abc7d90026021c04b85c7018203cc101804f008a113447193e9155a242455289db154e26bc05c8b33118e3d241f18b671b3a04646988675118a106c84c878e818303040f081bb179a03cc5e7801317a22b3c18b809701ca17fc101804f008a253c09a8bd302ae1dcc3198ce117160cfc41f85cd0b9e222c5258a6922b6327c14d960483c3011c46e86e10f4202c20ddc223008d03060608046833b0cfc5ce41198cae03340ce40f39152011c0798271018209ec07dc04f008a0c7c46e86e10026238c09a8087040623bc55389af15fa0cfc8b18aad12122a945348d1d1346025c345838501f6171c685898f0dee2df207dc33f1f5e2f845f18b75191a381c226919b1d4a45fc1858d8e81e7011c46e86e10f1603cc058c317008e238c05c8013040604d40278045089a232c5558a43012e170407283e30cee1a9471280b1033a355c5b640f3862e025c07280130406013c0228acf17a2011c47180b9026a2f4c5c5833f07861ed4370844d11ca2ae46478cbb154e2a9455689a314d224248cd8ea501e62f340ab86f7202e32343e38529041e20b448d40f3844606ea050c0a1097e0d8c20840138026011a00ed28d0229004e00e80130436078400e8317012e03cc46e86e11166013c08c8ced002602e4471841b08660a04677870f121e2e1455289db154e0c5c04b88b3009e039407d816922061dbc5c540fb935e0d8c07d8c2b01fa0c5c04b88b3009e01142268c8f0d2a1fe2140d2e70e2a14fc71f88a083c3078471b421b85f623120f0c01d062e1a9404b411981e617fc00980b911c6007418b8097009e011433a88c5083610cc97388dd0aaa1b84459844d0232233446588150eaa1c3c4508401255d04665568909154e26bc4d1844d01ca19ec33b8acf17161fe419f83c3233632641bb89251232250486440f38172007418b804f01e6046446e81d7812e2444022842d0dc222cc6958aa71a3a26bc77986770377409c76b40b1862e10b404b80e5009e01141f1819d1716409c058411991ba0464079801d062e10b404b80e5009e01141f186e1033b22cc19f83c31a56323c3e38e1d154e2a9469882131346276c32d8657015a073c24d88f712ae) (ReplayFast.packedGroup 6 0x222436c42c987b213da04dc2c9013506661b0819888071c4c6dd4401826223ea0c7c707031d0fde25f910e853301243c68298824b4b2409283f687fb19cc04b429984d603dc6f4829923563af2128c78704d649e46a3889f04a10fde09183d307750f4644f871304e61c441e843df8e161c3409443db916a23321ead5bd18a50f4609483be878f1074a444013802641221e1c013109d0e6e009858e872f004c41943938026524a1c2c01329190dfe0098f1686bb004c6f943598026183a19dc0130a710c86009860c8097004c025431f8026181a18bc01321090bf60098c6285f7004ca3542e38026279a165c0132c510a7600994f68537004c9fd4297802643aa145c013282d0a2600993f68103004c040428180262b9213ac0131b1109c60098aea845b004c47542238026304210dc013182d080e00988e683c3004c5f241d9802630920ebc01317a907260098b988377004c5c041b180262ffa0bfc013184d05865dc88ad1245055e4568600829b3d442e380af207e26444ce865a828713943de41398226135c47c8944826b24cc46c8eec8263004ca3141198026302207dc6f90df6024207ac01308062eba062c33311ee265a061c4bd095502fe1a288f4812b0d8c14b4087842e3bf2027c7d101361f3a023c8b30cc101160098aeb178630440bc817311e900c621582b91b6d009e31d84fc80430d1c89c8dd080374e5c33b86f507f627744c88b5d2a3e04441cb8a57133a12d410b8c4f07ee195a009c04f012a01140988013018a110405f894f01ea006c4e88aa721024fa46a1829d16e9006e0988031114a025402283c30026031420e8441017e03d401080270d4a1abc00d8b751e323264061401b817e009c02388c71e921ac435786a5004202540228013018a11044d781310786006c9208031083a268c6b186bd1f3a04dc1168b1d21922f2476a89411b2a5432013c0bf0042025400d801301ea409c5ca4021826200c404a80450786229400980c5083a268c5508235088226bc00d92411ac61af48b18027017e1fa40798d61154a2ab44848ea5004204642e88b9d0b921be47bf4021812a011409883c300260314220894f083a35845568909090a0cb466f81f31346009c01888a5154208dc4d78d9d003649048b191a101e655447528b250fd2094c7ce80fd045e358c06388c7017e0f7c0b082950c4218f43c5814f0042075a018c031012a011405f8bdd19b21412018c095008a004c062844101f6021c5a38031154d021e05f88c70036004c7a48047010e409cae24031812a011409883c30036004c92089af22c6094c4d180fb018a107422080bf01ea2d1c5ca8aad026a242401840fb812a011409883c30026031420e8441017e006c92080f50fd235840a18aa7154a2ab46988111021e38744d189bb1212094c8d083f1008e1214107832d026a046404380970b8e03ec310828d208103ee68e80fa823335845568909078610748d08aa71a3a050c0878111088204649ce85bf01f504d63cb8013018a0f7c6aa829501ca08bc5504131812a011400d8135026103d600980c5117622d407a4135a04e3d7a098c01b017e2e3404a8045002603142209241026223ec020902718cd04c604a801b017e409c57e408786b2021a07dccc509a5030e0a68e5e817f1ed405f894f087502fe04a80130036243c06180bf04ea088cacc40c3812a006c4a78013018a011437080e5121e0c7c45a840f0c66490430984e90de61c3c30d86172026277407e869f0186323c27640bf929e004c00d80bf01ca025437080c5116a103c9208021012e1a947928aad1212177c301881f0dea170492240f5812e010447d40959c66409c97d939d0026031407d8021012e22ec21680f5068203943da86e11e92046479480950cee2a9c5558687131e290c69886f5161a360207dc0fb012e011c6b2808682332f245b9841d01e503ee3218013018a03d497d90ab01f619dc61e891116e610740798e3681f74bec855878901ea004c06280fb17922dcc20e80f30b7223ea07dd0ab25f6011c9ce8643085a004c06288bb0f1203d41a080e5129e006c46e86e11e9202fc5419117088e139c55f88cd0676484c75a8b7e81eb011c46e801b12f62e3497d8b8b0026031437088b5088e3ca44a98aa71556134468e8a431e7e03f407a8021012e409c33b8c4881eb0f543c58c3a81e722d42238fa0812b004c06288b517be2deca5b963c80eb2da4044401ba04e006a017c041012d006e00d879507b635cc1269665008d006e03a82030036004c0628e09005e2dec04a8045298e0f1c00980c5068e0f6c7318ce301ca008468d921517bd025600d8075005e30145bd8bf915be382400980c507a2398c6718021179e346c3f98097008e19dc71288e3147604d460387db169500be0798097005e02541e8804711c6174407280970cee01d4101801b0026338c46e8f490dc22bd45538aab148625c41bf409580ea03cc04b802f008e238c09a85d101ca170400d8e090406004c0628045068e263c55383db19c6237404a86e081e701d43e1402f81e60d4c1e8864300ea080c00d8013018a398c6708ce317a22f34023862111ba2f247ac88e30dc2260c00a802f17a6111c59d80fd0ea23baa079c64300ea080c00d801307b6398c6708ce316e618842168f59093101d600d8013018a409c73180e50042)) (q (ReplayFast.packedGroup 6 0x69c29788c9154e2a944d18a690f76076c33a867b118a271c47e891f083607241c2893b130a0ac40028343041a0dd41bd83c901b9076e23c82230a5e160435288b111922a944ed8a690cae19743dd85c702d20a7c0f088b925ce152420b80c3913e0d8c27080c2834f0f9c0eb804708f2164447d86a50a3e088c45887e30fc21f6c13887d9034e04647658aa515562ab44ed8a43121215442c6860d1a7a1d842da8a051412248c4f0816d0cb6171c315860708a2076c082813a8c0f22c43528ecb154a276c138860d1a7a1d842da8a05124605b432d85c703c21884556835b0c0e10fc55a81db01fa35b2306c1ff03f230d2303c6a51d962a944ed8aa714b22ab445882711a7a1d842da8a0513da248c228816d03b6197432d80fd0a62171c26d91a91a4d154613886750cf6231448f891908362664588845103f20ccc24441a78e36147c02384790b2223ec3528223116216e43f187e10fb61f64303860d03fe069c2288051141a23ec2da8d3c860f0c1c1e08ebc834f07fc47d86a504e223445528aab155a276c521858d0dda18840d388fb0d4a07140b681db0cb603f42e381e10c32154430d460d8fb2181c352827112322c4422888d11556290c5f446078d4a09c433a867b118a271c48c841b1622071422881f91a6e234412889d687cf1c6c28f81d7008e11e42c888fb0d4a088c45885b90fc61f843ed82710fb22054417801310621e941f386070c1a197433a867b119a23144e38919155a106c1288b1112122492306c9db154a46dc55c81e10a8a04ea303c7a511f620c435288b104e211445b089170cf607fc32e89db147a2a940ef86ec87cf088c3d2859111f620c4009882f102a1c6c28f81d7008e11e435288b10b721f8c3f087db04e205a41f3843f08a20a746848b61124e07241288993122e19ec0ff84270c0e195c5188909060d181e1ad82710b8e2d2461181e104120f443bc43e782d223ec35281d70fb223345538aa515562ab44d189db148624241f389c70cea3ac432b843b0b8e258c21c81e087cf1a9413881c904a23a941f389191e32106c462867517d109460e483c104a20a6a1f3c6a500063a9448c891b16222d241f389248a8b4d0461143e7a1be195a023c59111f6011c306407587e20fe43348614808f164447d844707c61a9428f822311621f8c3f086f704e21f644dd89db008e01d406687ab0c6e0f9c32d860324890f9e33a864d118a106c1fa40758b2223ec22386a504e2088c3f087e3008e29a44ed83e30e36147c45885b90dee1f643dd8633055a0abc33a867b00ea02244628919091e05dc1f38b110c0e16040068545076d011e4ed89bb0d4a22c441788310f4e1e94317867b12322c440bb804711360fe231bc89b0caa0fe2319c7bb0cae0abc2e680748c5f22c441788310f4a19740bb8173186918560bb8b108c27122415683328c1f276c4dd8d3902e63a1a303c8fb08f2111c45887e30fc21bdc38d827103920e141a086070c1e26ec1f893ff0f4e1924922460f91f6183423c455189e21542303c4471162181c306caa504f9181e1a089bb13b60fc49ff8b09055e17345b445918e3604c42dc421f8b222da410f89ee8c0711e41a680448c0322dc4ed85df0a62195a2f6c4d7096631922efc9db13ba440c1a68b688b9307249da85c88bbb032c01445c9826207242af85b8844b0f341a988c5295a0e3418a823f04923ac411245978cea230ca7d455f86a6157c12088d702560f341dc455f9266236c233835320fa228438a81290abd12ee233884d0b2e12ea2dcc22304361f6c0d845ab956e38922a1c5972232236c93f8543003d167e072827b070911d633c84748b1f136c4f789f311e642440284589805e115c45c862d08ce23a446d87fd1266528415d85470e2a1f422bec1ff0b0d15763cc874088eb19ec62841a9916e38f473a8a5714b2292c4ed8a6915021ca43d88c8d08123f5c439853115c208340d4432583c204ec23c83170b8e34ea18dd24d064a0d7a07dc89701f50a0e459828286071a8423a41a986060c6a02bc6b50351014e02b805280070d0c00140c18c5a03022abc06f2581013e3af804e88df22dc23745538e223d4a2a8c6430da5153e32186968033190c00c41978c86065a2a5c6430aa11526321854e8a8f190c2a545458c86154a2a0c6430d99025e33880968a7b19ac04b45398cda025a0c9c193012d06260c480968a47198c04b45138d1e025a287c667012d06160c280968a0b199404b418b8316025a0c8c191012d140e34480968a0314f404b44ff8d1a025a27ec6c3012d13de2a3809689e71afc04b44ed8a92025a249c541012d03ee44c80fa85071ad414144758cee11d2012c02509250fb64518ab086370b5c1f642dd8dce4f4a0d4c5c70635014e02982dc80ef22dc03b4003800606a2275c66f0981139e31a8de48983229c88d44b1a39612c21d4ca632975030601c80c084231704108411182220ea2252c35b101512863c98a8c893335f439f404180821cca24ac55d190111be2e0867c88d30094402446381d21b5a000c00109fd0bd645982f488b310bc39c401591660052014c0291b1910ee0379380886f00a463c41438d92050a218c3cf0d5110b63c68d1888571c449a1440f86b6306a206c62d0eb5102e4538c2e880b1e342024409916e20aa1e2c70d0789101e4528af686c3) (ReplayFast.packedGroup 6 0x1f8437b8271060e0ea44178831070e07840ec85bf131e35644de8907133655947f4891908aa2c440e783f887530c1c0f488fb0fc61f841d48387888e0e1a1d4c71b0512174447d88b10dee09c40f081d90b7e1b1c4c78d59248a29ac4838c832aca162c22a430791f6111c15787a703d223ec45887e30fc21bdc18343879c02401c0dd438381b21c6c14489b5134617a4392903c860f1c6c14485d104e2491446985bf16722a9c0f08917136a268c341903d0e4a2f0480382fa83d307a447d42c58276114c1f183c71e3907a609d871b051222c43f187e10dee1f640f482af0466114c2df81e1168e2a9455589bb14860fc420d88c50cea38940f7c037037507a609d845303d220bc41887a7046609c42e285c3167223dc48b816b0842523a0f4c5d1116209c492288d30b7e2ce455581e1122e290c8dd81e7806e0bea041c7d904461f6c3f087e30e36147c2dc85910006056414488fb11621bdc13881190026020c09d873d08a62a9c5528aad248a29644dd890903d20d9c0f781e7167a2ce44ca8917084207fc30983f083cf0abc0f341ef8e463b345f841e9827622c438d82890dee1cf45538ff11346114c9228aad0fc61f8413881c903d22ce42348917084606820f4c6f7055e08d40f3c25912b5020e38d851f04461bdc3f1859100060a243ec87db0fc216e40ac81190106072411188fb07c622c41d48447154e380416581b5944606ea041c3e30e360a2447d88b104e2390476585c50b8616fc5528aab03c226ec52181e7088e06ec7128b0f0cea245c462808311e10566111815911f6004c1a081c9069a0f8c190834f11360cf472f8aa7155626d452181b50d3e0dfc4508fff0e360a242e881bb05f607a40f6c6831d3507a638d828904e207a20dac8fb088e174408c83e30e360a2411188b104e206d445081e703760bec58781e9922e00a447885e7091e031c54a871883cf0d7c18d84711d5619020dac5d104e207840ec89532376135c6c54159868207241a683e306420d3c19e88fb0dee05645528aab155a290c484815b036a175445041b591f6111c1a081c9069a0f8c190834f11360cf42e8827105f606ec8dd8e250402247c01486750dde266446285af0836416424483c1065a0fb41838771264e220c6d9888682b71a7c1bf88a129ba052e388814a82b3111c4588f291cbe2ee42f5869f06fe20c4025848f29ba052e0948e12808f270c1fc40038e36147c0eb85910b721f640018503118a011c0a581590bf617dc162853d012e07a47d3415991f611e4223822302322d7c55289bb08360dec0ed85f502b214e42d1862d0d3e188447d8447044604645af8aad1212166c42d863b037608042448d6f065a16bc3cf888682b306f423c841b116205a49ee919716860fcc14581e702760cf41c383b8829723ec23c84470a06231420d8223116206d40de837b03b617d40ac853902d24f748cb81e7029607846a18aa5155a26ec484828b01de0e0a0a5c6310c3e41bc277814a82b311e420d88fb0d3e168c0ac8d370d9e18c430881bb17123c7407a947482b306f406388fb08f2111c20d84fd03da07bc0f08d43154e2ab44d18909070603bc0ac815b1d2e06843c38d848707106c0dd80f320b207241e080f507060ee21bdc53d28e2025a0edcfd51cf6532c29c41b591f6140c462841b044617ec2fb82c5012e06d48cb8503012e05a41ae8479088e22c40ed8f3b02762a944dd932705150b167ea856d292214e4aa08507036a3a5a0edc503012e0d740b492e11e75011e28188c50836271c9738047011206ea0d3c7130e22038a0d0c1c902760e4c19f8d62811318ec691404791f6011c21f80890539058e28188b906b6088c0f08cff02c60462044c35b026e140c45c81e10112058e61187130e22064c05fc7790b3614e2044c22311621bdc08c801319fe2a9453483b7098e14842fd87bb20de3b0a03dcc2307621c4c1e8871109e6064c0a940478392088c47d88b11f4222e40f040038e36147c0eb82230b2223ec45885b90fc61f843ed82710fb21a94023847907ce069c180807b089e23445538aa515562ab44d789db148624240ed8089003e000c09b82011e5a1bac31082810ec222e497388c50332068409593690c31000e180801f11f61a9422788d1154a276c0eb81db06c22ab44848a69154e268c23c822311621bdc0dd80030946271c217835522fa3ac41768098800706ec180801f06c211e40eb822304e20d6c55a8515023e072400183c11f6a0ef40f082630b8e38e40a9408991f61a9422788d1154a276c1b08aad12122aac5218a69154e26bc4d1847903ae22c437b8271011a0dec0dd82c50a2a072400183c10c76058c21985fd1189000e4d186f700063a9447e891b12b22d2405f80888a2b0d6c2178bb6858b06ec0eb88fb058a128c4e3842f06aa45f439a9204894704ec352827103920e4c49c80031d4a2d2448d437b80f609c409b82011e5a1bac2d78621050222e43b084e525ce23140cc837b034304ec07a8487091606847508eee86f7308c30d8129094614520edc8fb0d4a113c4688aa514d2276c5538479044622c438d82710cea19ec4e388fd123607241c289590cf61bdc04486471aea02fe05f898e811301e43dd82ab169202243c1898e834f0f9c38d851f03ae011c23c859111f61a9411188b10fc61f8437b82710fb2))) (q (q (ReplayFast.packedGroup 6 0x2b14a1d80c707b20bec90095750bca2af45078cc316be350c466811903c21a7c70941e791623a2c41881e685e711e40e4842f067a088c47d88b1043a0f340db81690cea23ec09d824900e213fc35291e91571083e27f8070827b011c23c851f0fb2271c21785910006037c2e8833d07160e3418a813d043a5834107807109fe065c00c80e0843b36dc74c805e841f0cf4a4a41e7977217ac588413d8116017c04c404d867a11e447d8223087e0a74026813d0392271c21783cf240a34240db838b071a017c10e8431011602ec0cb84fe827b10fc2e8889b067a09c41a18345027a4b240ec413d88a2113c09e860d12462474588891712b22cd4ab280d9084e33344da892b147a060435291ba827b22c441786af11922a9c55289b514d2559448f8917130a23c4158852d19050136228844f087e174444d833d08f21c6c14488b104e206ec17d81d10392035c1a18345009a2cd43418b11005220bc3578cc10bcd0136228844f222e013435286af027a0602026c0d707920804228844f222e353c04f86af14320134213893083a310bc684960d020b0f341c640df8e36147c023847900061744111859111f622c43f187e104e21f640e88119041e17142df81e101be10fc14e844d089e11441ad92c903760bec082820107ce0f2406b8949154a051c4e282f3022d037e06f813b0446164447d81d102322d7c55389b51346000c10785bf03c2288c00181d10e36147c02384790ba2088c3f187e104e21f640dd82fb03ce04160e4842f0449037e001820f0b7e07842c888fb03a2004c08c804708f2088c458851f0fc61f843ec839501be1abc4698aa7154a26bc52c8a69020a0e9c1cf8d2701fa0f0426880f5072618d40248165138e31ac8a1861c820b23ec35785c30b8a004c08c8223116209c412c8b3911ee245c4c08683225e320c2c181ff1a79037e2df81e10b86171437b871b051207dc45887e304e20bf435888d3154a29a4082825911ee037a082c8b10d62234c55389af038a0e9c1cf80fd020a0f040dd8635009242ca17ec71b051207dc1388b51284a16fc2e188b10fc21bdc6938dcb0e46136c4f789f313be2cf402885330556320c4ad8a70841f164447d81d102321c6c02380030512088c45887e30dee263c5538b5f11f6088c08c801305fa1abc35886ab0dee22c438d828913ba295c4c78a6b03ee11342278b11124e25fc4f8837d0562083c00484db1a4d0df658889df11621bdc6418da70012125c1be8d2685fb1c6c1448e4083ef1a942e08e4083a3011c00182230b221d2c0fb82fd02b219dc2e088fb0d4a22c43f1827103a2283c6668cc313b228f432b87a50a5e2344227858c83a319dc2e088fb0d4a1c6c14488b10fc61f8437b82710bca263c5169103033e23f44ac81d0861f1e1480381bb01ae1dac0e441d18b8222c44c78a2d154e195c88187a5015205ec0e888d285fb19dc2e088fb0d4a1c6c14485d111621f8c37b827103c207646de83fb131e27744c6889d2a3e28b45538a1d141e1c9432b9103029a17943d287ab189a073c0cf88d312b60c3c6c741f78e36000c14485d10446164447d88b10fc61f8437b827105fa07841bf81d90b7e263c51f8aa718fa46ec0fb88c885fb147c02384790b221f6401882fd087e01ec14e4031938e0d54a6e88a10a2613fc3888071032610ec0188c15078e384a17ec71b0b72000c2c888fb04461f8c3f081c905fa2744553825087cf333469781e687570f1c22e807a84a307244588271119617ac1c188151062183448b82512a610e0e4588bb916c2232a17ec1590fc61f8413889b5134600dc0dd81e781ae1c6c14483c91b2a364c00889170e4a2ce42f3418d831a0f1c22e884107a2497a0b7c9a30e360a2414d898f0bb2004459c41598ba2079a041c1bb1c2603f401540478e36000c14482230b2223ec45885b90a3e1f8c3f087db0dee09c43ec815901061a7c1bf86a50d621abc1d581c907ce111c0b789a305fa0e0c58882ad131e1bdc2e285c307da017447e89fd12b2369c0be804714e10fb62e185c50dee108c81e83f1046a26fc0058a6d13fa369a1c1c9a3166a24641c1903d046a2cf217ec9a30e360a2445886f71062263c7f885c507d905be0e48223116209c44de8a6b02de0fc4215842303ed05be0e483e30ba2088c13882ad055e2c4459e8b3512320364211828b02d205bc29c83fd009613fc247854d2c4213c417e825109810f9e0e488fb0d5e1ac438d828904461bdc00983e688570fe43dd81690a420ff21f6c2711622012c48c823520790f9e4588e5f088e10745538aa5131e3fc44dd85c507ce0fc21d5c8fb0d5e1ac435281590e360a2411188b10dee09c4223815b0232004c5af8aa7154a263c7f889bb14d217141d583e7855a0abc02543ab87e2369c21083aa82b723ec223837f0d4a1a7c458815b02760c1c74e84ef0c3e03f41d488151a6e232c0908aa701ea26bc6e843a989de1e1c58543079c2607a6450871129ba52e460a85390a2613fc0068c3f00e1056e1a9815a81071f6411187db0fc21f8c38d851f0b721644001815907c60a2437b808303d20c1c0e483a9265a4c9c3c3826b110604ac6d98dd7085604a21e3c4fd09e6007a1dec5c10cee2a2471243b584e60ed47558e12875323ec0f085bf088e22c44c78aa707b50c1e0f4871b0512174447d88b10fc6) (ReplayFast.packedGroup 6 0x88c1258eb1118a106c97384cd1aba065408c899f2b5e330c21f8ebb02c5099e001851f00d223ec01a81bb0402226c19e81b104e21f640eb82fb04ce07241a0833f0792035c23c813b05c208bc125837d045a231442e841b25ce0dcc2aa89a71a5e241c4e795651e7a079a1bec675222e1a94289820e85c307240eb88fb03760b8497388c50cea341c11691170f260dfc35287490e8612fc38683df032630aa170c8fb05c2445c34f86a509fe308c63d85390e16064a170c6750cee08b43c987490e86130c2b6870d0326025a133c03505f6075c001851f00d223ec0dd82011136223c0d8822304e21f640c7824d0232004c13384790642111c72f9619295a2a9c55680c7083600344da8909091215542f282e10d0606040f3426791f6271c2178ac50cea52b4063829d0bca317c5af4069806a0cf400181b10fb201a409d8321067e0724126851f08b2271c2178ac5287632fcb06957500de0baa034c37d0d3e099c01780350376080444c833d000606c41c781d705f619dc1d38341257a11e45078a19199a147c230930d14aa254451e88df0a86205401586f10436046407e886900d10e9e0d881c9049a0f3459f437d84ce000c0d8837d071f08ac28f437d805e00d40dd888f000606c40eb82fb077a031c06b96190391099e01780350376223c00181b10fb207841bf828104ce075c1de8677018e035c56481c92c3204ea133c51f067a0df422c81c9067e04ec2308c7b071e0704133906f0ef10e3e23084a5077e10cc461910121a50df623c83210682072417ecd7d121a39e201ac003036200d40eb82fd071e147c19e837d08c22284385870d2a320e661e983b8871f00d40eb800303620e0e3ec872b04590df623c83410392233c1cc42fd806a075c00181b102760c8419f81c908b2147a01ac003036200d42e881d9144604ec19f82b185920722142c4e107ed06367dd86190c8220420abc70d1d3d00d644c833d112a000c0d8822304e21f6401a815711f6147c0c686750ace19dc34188c5162e08b408c801310ba079c15882db08362d7c5528aad137629a448487bb1a1e14841e0809702d20fd423c842f07fe3ed41c9418d8006147c0ab88fb006a0cf40d88223050a063417e837d141e330c5af8b1702310df63ef821b1136223c3ec85e1095a1cc4447889b0bca031c19e811916be2ab44848d0f07820dac0e4824d071d0bf619e82b1887e4b2414e42859136226419e888f112a000c0d882230aaa156c2b285e1141e330c5338b170232004c5af8e5f0f7610fc23c81d5853e4b9c208418d91f606340c082710fd6079c5398a7503fe0e0c4fd8aab1486161a0c6c8fb04e210fc223829d089e11441af81c903020d141a1889b113222543f581e714e655944be88f116c2248c50782b10a5a299c3dd4157806a0cf400181b10a3e055c0e48341067e11e409d84612591055e19e8157050a0c820abc42f0f5100d609b889b1132223c44a8003036207841bf851f031a07240ab88fb005e19dc01a89b51a3a17942f0814d018e159485d961902760d2421b4035805e19dc0e4813711362254111827113a228b451f865b0cae46ec3f680b30a6200d423c8603068e0d341f58d0f11e626dc1e54035816609c41f1842f02f601044ab80350275055e09b818d0392000c28f837f03c222540d882230fb2055c5538d2d1e52494c464813b08f2086c00984fb0732271c3bd880082af231c28f837f03c204dc44d888f112a1f6468e8609015e0bf44e381d50cea2aec51d83dd02ad0bf6463851f03620c8427d8399030206c4086821a83ab34743028585136a271c33a822d0bc2217485d8494831b000c28f837f03c2226c44788950362088c13887d9238a063450282890436237c47d82fd03aa0df45538d1d0c0a16142da437d977222b40ef41d5867e0d141a0847911be23ec0ab837f03c222543748d790cea231497381d51a3a2a9c46480130e0e04320eac34506860cfc44d82710c0a1824089894111e6135c08c84c912c9055e0f0889b112a28fc51d8d1d19861aec0ea815685fb15842b3856515762adc75442898fbe1f7448b418d867e0dfc0f091c5068a0d0c28f889b112a000c111827111e2063421282e10fbe086c14488df11f50a2614489cd05fa11440fc848885fb24fc0898b611f463cfa144ccc30d7605820c6c34506860dfc0f0888f04e2063401788fb0302079c2b0856720022adc55d41e780ba29dc3f5418d9136223c44a867711ea195c51689b51a3a42ec2f0418190ba08b20abc89b112a07841bf81570c1104f6462851e81bf188482082fa809b226c44a86a50d8a2322023c9ff0325000e06f889b008e11e400182230b2223ec458871b0b72147c3f187e10dee09c43ec804d027a0cfc1a18345027606045538aa5155a26d468e8a5914d224240f3836f06e20dac06c80d708d22494242848711fa247c48b802903762d844a2898523b6044c64b87711e7e1eec0f085310a5a125c0c6860d0232468469341e78e360a242e881e70d0600a42f382f383b2288c17d41e78e360a242e88d4f0bca06ec0d7ca2303b106061b388b104e22d7c7458bb90bd623341c181e7023220c430686a5122e344c59a825101b2109c0c081af139d04f63ec82230fc21f8c38d851f0b22000c02380df009a174444d833d08f20a2447d88b10392271c33a813d05e6)) (q (ReplayFast.packedGroup 6 0xbc11188b7007e046437e820304361f7c3ee80a10bfe075c33b85c101ca147c0d882710fb20e5c4c68991131e295c507899d14d609a431082fb02da17a4063819f0d3e1a9c351818d041207dc14480d9039222041ab84c9001907de2e088170dfa22dc690892303ee197c2988469056107de45b865123b206e20cfc0c7005e19dc2e088b704e2195c88181690152067c47a8209031a0a140fb95bd18560d8c23c416d8446046410d85ff04d2170437e88b71322267433b8817036209c4256826b0cae440c298852f0972278c4f589ed00ba136c0b681710eba248c12b843684d7188434f83c5031909a645b86fd0b82263c5358991133a26345078677102e09c4a8f85e502661a9c3518269000e002429884910cbe1eec3ae819f06162ca2134c4ad036209c425c89e313d627b402e84db01b238f416981c88267170445b8657220614c409940a183ae19dc2e080e5023209c40f0837f059607640509397145a26348818a0f0bca04ce25c819f0265099e32b90a10dd5080e021840083ef00bc33b85c1116e1a7c49991030cae34e418081771b1d02860ec951e807f000c0d8804311f61f6401f80a081a712ec2a1403f8e0e1e040ab88ed04d630b43a0884d093e324423380e9007e0efa050c04311f6147c0fb81c9000606c4383802f0fb21e040ab80d30e861d04166822f095a0e4c0508479083a09ec2cf81d7035a2a842e0867719a102863c087070e82132497380a083ef000c0d887d903ee3a7425f896483ef000c58b81b083cf0d5458b41ad85f633a40ec416b86aa10bc4e3821d100206dc2a74163918e08b2021c8c7008608b2066c27103c20dfc78d404382c6000c0d887810e0e010c43f876904ee421c28f40438fb2000c0d880cd02c605ac42e818f03921e0438381d701ca088c4638035035a205469b8203210e055c3a0822f00be010c1358c2d093e03a401f8463077e06ec21f8eb31c0211e2021c1b10f021c1c3ec8741095a063c0e488b1118e09c409d829d07263a2c1a88aa704a626d44d183750836107413f84790ace3f0c754836303c213bc02141ad8f021c1c443874109ea261a0b5c7810e0e210413483370eda221c27a874082c703340eb80e5006a000c0d882230fb20464009816302d603cc28f86fd1162231c116879302ae060434f83c71d960cdc5528a69034606b428984ff118601c412582b905fd06b6462809725ce1484407856b0f760d8c443829f065210620d1c50503262314385859325cd06063c981570302062c0c9870b101e1d0425085790a7906063c9853907fa144c27f880f0a9a588403885990672200a0b5c003006a03340b180130232075c0728223035a11e409d84530dfa22c446381b104e21f6428f8e5f154e2a945568ff1131e26ec534919f121206040b5841b083a0b9c21088c50392144c27f822d049a01c442e82ff03ce0a7c7ed416b88a622c45a183f103460ab416d82af0fba23dc786816b0d5e16c469e41ad88f2000c0d88035019a058c11181190dfa004c0eb80e5116209c41ca8e5f088e2a9c5528aad1fe2263c4dd89090b8a06b41f883f303460ab416d82af0fba23cc47b8f0d02d625d424486af04ba21ac73841ad88361074b2481c8834717141f883f3055a0b6c1578b3911ee264c539895706661fac244805903f205f20c0c7d90cea159c34188c5045a106c42e83f105b6079a0b1c2230232075c07281f682a713cc1e38ab526c1011e1ad8c231eea011c74c8153078e139428440f383c20dfca7340df8e1613143a040d38e0e1e0457140cd800603340dd81b1118e0e0a066c51f000606c4463803504461f6409b80cd039211646be847901be08b406981191aba5502069c1b106fa111c10088b12b5e2d7c2108aab074e290c6f540cd8346080428f82231162231c01a8003036209c43ec83c9030203cc23c81ad1e7a099c78c843f053a058c1ad827b154e2a9455681190026268c53486fd03aa079c069893106ee05a40669577083107562aa81d51fb5099e28f80f308f2088c00181b10346060410d8201116209c43ec827f027a158475885030d4a34f400987070ef6242c7f341ad81e611e411180030362147c3ec89cd1986058c5af82e082c7231c111843f053a09ec08c8ebb0a06058c97440f38446000c0d8851f0302086c1e48201116200d43ec9081088e107407989cf139a56bc0f089bb198604641f887071aba1dec3d387411ad22344262854d06b9060646381808347231c1168003006a088c45881ad03920f242b382010a3e17440d882710fb2217413f81a303ce0b9416d8f3d04ce27444e789cd0192268c4ed8a6919860dd4894888d019a2ee43dd8831105e2d8451986850d4a09f45a688cc834707241e48675040204dc11188b1118e066c0d188c5077a4b9c2668d5d0bf604648378b572202492c05e95af087e0a749ae8778877b072423c9081088e273c4dd828a835b159c28f88c70362116423c8447045a0df41d381a3035a50121d3c85d04e20e9c17381e6874f111c0d8827110ba0df40f3905905b647fa1bec13710c603d2170c27b023104f620d813c84ff109421381e684cf0b941738f3d1a660dca034c5ab0bc100d60348035000606c43ec851f04ce0b8423c8321068207241268d7d295a09fc98b800c85c323ec22c822d03920cfc09d8f69037607241e487930402) (ReplayFast.packedGroup 6 0x3c40e190c1047e37c40c340bd801e1fbc05e8221058502f646f829d11f6003c3f7885d028204ec13880150376336410081e1017a19d42818eb111662ae435282d5154e2a9455689af13b624241b0848b1e2604640d98321063e32ec7958eef0b9e096406241b3aab23ac205ec13b138e5504462832108f2106c45a9059139e27344dd8cc307e62ae40b48493012d003e0078eb1017a03bc15b40bd801e19d40d988fb11be00bc0a0813b03762b2405e81e08073115c1688f4512664dbcaef400f836623ec46f81411406003c0778039010a155c038400f828206cc47d88df140600bc09d81bb04c607841bf82811a16171c512949b12a211e40078355018e155c322807084c706cc47d814111be02f20d9c163044622c409d844d02820c5c0d986750a063ac455c86a5154a276c1b0826303c233642e392130376196c19080ef02d210ea131c1b30a061a9433a813b15722a944ed8361154e2934758843502820c5c00181b104c64644256872f045e00e48be4263827606cc2818ab9155a24245528a691d6210d415e844d002a06ec100848b065a098c21c80c112c630fa131c435044622c40018119002644fc14f8249120506ce09d81b304c50b0e07780852a8106ce161801526ea04ec226822303662ae45af853902320ebc65a42c382761134111869f1e7600540d9826383c23364ac481ba83672ab4484937503760804243841b07d223120a0cd7d0932243422c80f119ee550446284cd1edd04be1f2822c810b131c4ea4015802a04bc19a4015866a0d4c1e08093002a003403880f1071900561e0833501263ac41a981b307820cd40498eb105fa005407e932706a602141ae88b906fe231409fc06d007a088c08c81b10ae20f942bb817f027e22841dc84a7088904fe10d881711f622c42ce4085866a024c75882fd002a03f41a983c1027e02142f88d6b0c4d04fe217847900da0f0419a81bb05fa005407e932701263ac40a083530fb2383c2b88c4106f6041e11181190436205c0bf81b10dea06ec07e82710776094c45c81e106fe041c2e382e30a36295c5348076810b0cd40dd80931d620f0421782fd002a03f49938119027e05041a982c31f220eec1318085163612a4111837b0afe16bc55988fb0b6e119a161ce79066904be53780ef140218ec17c800d1d622bb200ac3c1066a051447d80931d6256241a981b301e201c445c81e1025e0a0404280150a020edc116414581263ac41a988df085a05fc0d980f100e222e41a980931d6206cc063842d0232237c10d802f2b1206ec0f0812f06fe0a0488982011442289468e8e6b12a228fc0fe9073010a051458d80230446205c59541b3871a0b0c2fd412f84c604ba049c4352be900562ff8353002a29e421f844708f210bc28a8e45071a0e2c04981b306324c9c01e8012866b091c07a42b7886a27220fdc1fb18a10a4e35e80dc85231a9c58841d38892074a130c3470436088c08c8441102e31da05ec62d117203040d4800d04920e4405e823c835320340de40bd88ae22e42de80bc82a3382413881b10446000c08c8817035102f645c862d02a202f40068249018210342708b1305220e2a11ec8b908ae237c2de862d1d2a186430b84e1157a054411e83e1001a52b495195ed1e0d054603582b7017a18648808abd00922efc0a8823d04c20cd414942b789c23b4c0248b12817b2354499833518e20e3c15b80bc871f24cc46c88d529de31c405ec0bd1bb106f60388eb10bee06f446243898d9624cc22b862d29423d04a4288e880c322dc3d1800304e21ec403087b284d3111c45888d304d22a941548a69227d0e0e34288fd14690df62b7854a808b11e411180030f660ab43d8827100ee14bc022842121ba012a1b9c79309390d9637982750fa10d7674e8b0301090d5e0c5833b1e72064a19dc4ed0e2a1f3a19bc89f0e2a064c20b401b89b2006a199d2df012d0ca6163884b0fa10ac6387884505610b9e17387ce86171f3c21e82e7892601c2170c5c70cee188c7f485e501fa182a169c6f502310b36024879924910ae61e3853c856313dc3e7428d8e0e35a2144c4930a790a1640a92ae84ff205498340df8316025a013c27b09961e641c780270a3e0a3414090d3018e037c4488c290e8a1f6467b880920de08bc732819b04fe088c08c821b039206ec0f0837f0dfa205c138822d005e171c14284791a8a04ec6fc90e1001d0a1620e801706e601dc533899e84ff0e3c01387990996037c614827e81bf147c146838f004e243406f827f83920f240dd40df8a3e0a3422d90d30e16039c67b890d071e009c3cc84cb0446086c0e481bb03c20dfc0ca899f198634446fa88fb005e037c685813a804f1e6413d8049004d09de973841284db170429e426b832614e2134c5c11162111c4698aa513b611bc300425782d2105a0fbc71109de12aa0e0c7070ef63daa021c51d0b52482201ac1b10f26055c3a1889f0e1630aa001c2230fb2000c0d8804311f600bc101821b0a3e1f7c01a84cb01be04ec44881c10c7628da0e0c1bb051a080413888c51eee106c0f0837f0b8e2b244d58a1b0cf6112c2248b2481bf132c3cc8f7d0eca116c14681c11122037c3a488c50f5a41bc44f8abd07120d94230805f0831067e4ec899e82db0cec7de403f8c6a048c0c687f704da215423388da806b010c47d8003006a)))) (q (q (q (ReplayFast.packedGroup 6 0x22f412e40bf949629a477081d5096d023646f800f03920e142d3808504460c5c076808d06b602fc611408d805e22dc0f085c706fe04ec1fd8dbd01fa042426881bb0f1a012431d83ad0ae612f4046832326aa038c7df89b081db0cf419f88a1027602fe389871108c21de4a5c8ca481771f6410540a78dd61ba475a85b30c1902160428e4718c1023e23a814909150226147851c810b210c3878d98805b0f041c9808124a1007647d802d001e17440e481b108f222d422380890bfe021435288cd155a242484081bb14460e4c00e4085811218b400781c9005a11e420e8447116a06c428180850bee031c1bd84f7011e1a7c4668aa7155a268c4849081034206ec56e8124811f140c86584bd0c5a17dc04288b90a7205a49ee80bb10a2061476a8717057e0a12044c00f039200b423c841d088e22d41a081b104e20e142e8837f03c23ca47d08aa7154a06ec4d189bb051605a404481872426183c0bc86f50df204640ce813b01ee3182044c63b001e072423c841d0a06021404b85390bee13dc3678a99018e078c1a581a0805b23ec0078385036200b445c862d25ce0224053822d11661a9478987ef023206f446282c10332023c5538aa5155a26bc48480bf081e1b946a040bf85aa1bd442e86a5116618b40e4827107260a7409d833f246e24e412d824704b21dc45a481dd132e2c8c0dd408f919a232421f881510dd022601688b925ce18b400783850006088c18b88b101121a940478aa7154a2ab44d189af14d2242405f835b18464d0400987b3053e288c20b840f20de13942fb85f91956066475340bf8d4a088c4588003039209c41c9829d02763a9419f8c8f246e24e48cd80fd0b9e32d408c801304b223d426f408f916234ac765813b0a8a0462044c62d001e140c04480ec805b06c400781c904e20e140f0837f005a029c11688b30a82171c3f7808f154e2a945568d1d1aea276c48480bf02760d6c5e381190dea041c044813d03760a0435b8f191df6113c2e541078cea3ac4461865b0582095a05fc7ef19b224e40dd86f304ea18ec3f8875f11d1023e11687ef014e22cc00788cd11923bc421f829d102a0d6c4378f0325ce10cc46187ad027e23a2016c37f03c206c400781c907c60e140018223062e22c40838aa7154a276c534808f0b8e35d44c78345005a113c22880bf01cf14c4297804a817f22c45a6882f0f6100b600781c9020e2a9c11188b103c2023c2e3898f068a0cf41bf8939027635d45568909154a29a4526800304e20f8c2e8802d00261ecc3d8853111ee23c44c089e3192e2b84397836d06d21212016c107154e003c0e482231162078404785c71aea2a944ed8d1d06fe308c3888713005a0a0404481412a3219d471c8c2a805b308c38987110e96171c11188b104e23bec0168c4d01fa195c3308c8b0cea05a410d80e71855023e55689091556290c1bf81e1001e072413885d10a0602240dd828107923364100813b06b602fc21f8f191d4a023a083c22311620dfc0f0800f039209c41f188ad119a23245dc843f053a205400985ef105e2c441ad8c230e221c4c05f80a5165e15042e38107143a081431082811f7e02240a095190aa60df47e3850b0365081677d81fb89a22e2209fc4c70b76081c09f85fa820f276c6a88221169903b686581070bed023e2128204811318ec04485f725ce03b404740bf814e140c00781fb25ce10cc26380890bf641bc92580be83f7140c047818b0825029e281822d0fde23140e192e6803b1a9423c8447039210744598f1d027607ec5ac8aa7154a2ab464789af0c1e242405382931aa60072131d07d1e5e228211ecc230e2608f2123ce05045e0bfa11ecc2307621c4422e845f02524cac30f42218a6223ca102c6eb20e60e0a0fdc1a1027637b44cf41f58e2a14fc3e741c38926025c0c8c357032220ea073cc230e261c441ad82231162050460a80e7017606ec1f2813d1f4210fc1df82730ef106ce1ad8c230e262cbca8c83bf04e61d8c34c4187870a23ec0e481e108f20c5c1a0862482c70f4c14c41458e0e308a0a0c1a7184504fe462843325ce41bc2f891010da233ec29d801f08be07c2097c08913664ba2083d06f01790416216817e81e3121424381f503f5021604285f6818b36442d080c481df16f489380c590921f4a060c02f0a92168c2d29632817b025c7ea8538811f04bc462408b825e271a042c37b03b617d201ec8951136197a00ac02f011e022c74c93f3032e1c62007c00f06a6005401e800d1186131c58d87270bf500f60078015010a00f2049d3b50abd00f61a980bd00790216afa8eb0802b003c00a80931d610056007801501de02145004015802a0304217816311f60504007802f001a22e4140847900060d4c1e6842d020e0512060c00f002a08b40a088c501820dfc1a983cd012610b41c6814506ba203407e813e81830d4c45c8457114218b440684670bee1d1c17882f7047a089c46a832b126500560dd8223002a237c47d88b10182106c217800d08f222e4223905925660782060c00f06a623141f280bd81e20412007c247001d0216042800c801f02f4007822d005e04ec0dd80c50cea3ac44618ac903c203041248b1b0e4e0e42062c0bd001e08b4017813b018a11e40c3862d164e1d1a0c3c1bb03c20a042e3837f293503162178355138e049c01e87fb040a) (ReplayFast.packedGroup 6 0x107401788bb04e20e140018223102e018c0b681bb040222e43168c8503520cc40358ed301d2228438c8209249617e42568ee11492294c53389a91e4e367c88888f480c704641a088bb04e207841bf85c700c626444c789cf133a29ac6a98d3900ed008600b8119001e00740e4803908f206c401783850ba20e4c09d88df02fe086c040802103c2377c0468a570111023623c84410dea10741a088bb04e2292c69789bb13ba101c1ba828b046a023a010c119027611e41a0808708821bd420e88bb04e2171c90a83591a762774010894d139a267c12c8a570222043c75283771a9a037449b89668103088c00184410362046437a841d068209c40bf821b04c2021c40b82590102273c52b8a7f1aa612147528b631fae3142040c8bb137629a44ee84090119005e007801d0392005c021c393079206ec46f8162802f007401c81b1001e02ec4d689cf002e0c5c37d86f9010211e40e4841d0262086c077874b04e204ec6ef8ea30a22010c0524017803a237c007801d039200e423c80bb139e28f41c2821b018a02c407689a5133e276400b80818e960204061401794da005a076c479083a086c07780b101d903be22190f881db06c41a0841d06ea08dc1bb837f0436354c138816303760a04100810281c7058c0dd40c5801e00740e4803908f202ec4e78d53143a26b420e8341005e22ec1c2813b0882337c78c84851d4a07cc0dd832f018a210c38780e3133e26e414583f102d20a7c3e892af117e4db2071c1bb0e960d040d885d106ee0dd411a8037027622ec0f085c71a760a4c12f897912750316197833108f204ec220841d117606c41388003044603144d2899f120a29b44dc80770516206c432817909622c42062c74b08f210741a081b1070a0ddc1ba8235006e088c23c813b088222ec138838503c20dfc19285c707361af437184d281771d2c007801d039200e423c89db14d202ec058808111be030c18b8016818702c4421870f04de098c59b40bf853e201a00bc02f03c2171c1bf8d3904e2000c1118163080a1b040dd8ca5002e2a64767807680f301e440e80768177003c00e81c903620e1401c8479068210746978375046a08dc4dd802f117609c409d844105160fc414f88df043602ec37983170df21c7c390884316d21f5c33c85b30a4215a205dc9bb001e00740e4803908f2107401788bb068204ec220828b1a5e06c413883850ba22774047c17302f2110420e85cd0c9e19245b4819d0b6641fc86a8f2c811b2c54a2e4089805e22e431684570112151c47487fd0712528430c926b003d022622b802f1172151c3168717114208a434e87d709a21c72021cc610e1e210c0178229275a4abc3eb806d0b42151a01cc01d008622e4316845700724b9c7a28ced11d201ac3fe811c810f085c63a825a807322e497384570c5a237c01781a90a92030c01c408586b6034a021c01d11be003c0e483850ba206c40f0808d010e18841408085023205fc05f89b3025e230c758869103320b0451380ef0276010c4d68a57011221bc2088815083e380c6a64089887e3d142328b6715f63efc07e871501c613e2021c00f039204bc4618eb10582289c09d833f0d22237c4d980ef02321bd4702822f12060124044886f037e0904021828f03c902260248f4508ca2bec8d780c501110216007801d03c2023404382810c420dfc0e483850b4e0214076802f044622dc18b80030b8e237c0d88271131622744c78905121228b43c68049011e12b426384bd0e5e06a41b18237046a228438981a7014a17dc33a8d050cae05a447a9131087e3a92047c5f50d224272046c8df03920e142e883c107260f24016925106b6118445081bb0e96089c31d80bf1e0623a2043c37f003a237c10d81e1036209c41f1800f039200bc46383850ba2023408c817f0dea02fc05d80f7139e287451e8a571ea21acc07e808702760d6c23083bf0772094c1e987570376208c10086b7011e1baa043c5c7143a181426b86b31ea2295c51e89ad0dea09c42e88df71b3a096c685810f022210fc0e98087037608d44f288150c7626cc2b18e2f10dd03de2e8800f070a00740e488df03c2023405f81b102321bd40bf837f043609c40178a4b1a5e041c09d835b08c241f458d8f03014a3ac43d681bb01ee004411a80c71b861cb2083c00f0392237c10d8a4b080e02ec37a802f0b8e09c40838ad11cda289468e882310423a4c51f8d9d014e2c4433c867b1231041e00781c911be086c52584070dea09c401784d109b2041c0dd863b136604bc7028eb10d261a44461822f00920b0407789030a3a145c14785f31599041e2e38a0b1bf2042433c867b144a245c7498b44817700bc2e388df043609c419e833f06860d1409d846120fa3c0c75887ad0376080407b8a4914a2294c5258d111486242453f86051ea21acc05d84d7000314dc00040f784021bd42e385d1080e03dc26b8ad11cda288468e882314b628fc6a581fd20e624648d240f791e223cc07b8a3f1a3a29647a886b701fa259c93683be81ef278c2b181fd20e6149a05fc1b102321bd40bf802f0b8e086c13880030446054445b881709b2135c05f80631316263c87a8a5714fe24145368305145a0b8c5958a7b02cd02fe111821b0232205c01788b700061bd4138833d067e0d0c1a2813b11e223cc23089e312ea02fc52b8a7f05c6)) (q (ReplayFast.packedGroup 6 0x8b40078203062e00c4009811903ae0394015889b01e6005c5528a690f62148489f8aab14862a9c52683670362022c0dd80991c4a175c397820d05b22fc204cc69f04da230c45f82248117003c0eb85c50b7e226c47d88b104e208b442e80e5053a04ec0888aa7154a2aac5568a4d135e29a45218909227e01ec09b808b03920e4c5b391bf04b6096459e8941132a04540fc80c481171714138885d06ce054423c82a9055e2fc459e872f140e12d42eb857d005101ee09d889b04e206ec07a820106a2096c0628259167a2652015c8fb0062004c08c81b1062e088c116800f0406075c072807b0bfe02640e480af072a00ac0dd8fff0d3e13cc720833d024900ae4588271011600ac094cecb021328a4553408b93ba26344a48a0f133e30ca015c6b10d5e1a7c1e4820111620d0c015844f16be137cad78aa70a42109c4da808b0a7900ae1a18345124e012c4a184b3022e04244a4802a815f23ec458813b1ece044204cc00f01ca23ec0eb822d0406088c18b81b100620464009807b116201fc00b8aa7154a26d44c78a690f62148404c81bb079e0c6c2cb82b8813323ec11188b1045a003c10183170062004c07281d70362046403d8017154a29a43d88521154e263c89f8215053e26d47b0807f04e2217410081ed011614f434f84f31ade160c04c847905521d8204cc42f081d022e33a851309fe17842f2807105aa177200bc8fb1cbe3a2c00b847880ff23ec458822d001e03940888aa7154a263c534833d064244fc2178151053e105c0c5960d011630fc107407b916209c40f0837f01e60a1c67f9035015e2a9c55289b51a3a29a47b090af227e1ec426b82150da900c600781d7006205640ec4031862e088c00781d700f616fc0f0803100fe026423c83ab047902660e4838711f501fe0e481d70b7e078444d88fb116206c4072829d072601fc79d8aa715562ab44d18a431212466c0f789a304e20804712816f035501fe09d829d03ae16fc0f0869f006e075c0418e13128e03f46218b668063003c0eb807b0b7e07843a581b1062e088c116820311f62174072803100fe11e404c816d154e2aac5568a4d1486242401b8271037603d41008e2520b241cc2eb86691dc229843bb4099801e075c2df81e111f608b434f8099154a044440a87870f8a3a741834099801e075c2df81e114d200dc47d869f001e075c2df81e1116208b470981e9075e3a741fe83a90a42451203fc13f028e13cc27e807f1a6e1e14412407b82b606c418b8223045a003c10181d711f6039404c8129039205dc0a08aa51e523cec23c843f00f5050645881b103ae03946668d2f13ba3544b308109006e55941a28479005206ec18783c915a904a6116800f0406088c18b815b013223ec45880e502da00c4a6e8aa7131e0cf419088a1028e1c441da812919ad02663a588fb116206c400781d7045a217407281e1013207240bb8179143a2a944648815028105e60f091c5116209c452589dd1aa204241a284b3039a002c3948a650eed02660f088fb1162003c0eb80e502da2a9c5528d1d131e29a479f90af01fa4c9c26888fb001e075c79f80af067a1d2c4588271045a04ec1908349085e31343c287b90f620a7c40a920501324e343b6415b86fe1a7c0d883170446003c0eb88fb045a03940ad81c902ee08f41c3847882ef072447d88b1053a04ec1c9833f13ba26344e78aa5141e267c8cd8f6104a1056e1bf8223045a00c40ad847882db22c4695813b1e7610fc996416786360f1a0a8c355085e0f649e19305071603ac27f958e81571ba4055852f0b6a036c49e8a0c8297276c2f281b92205051e1a9813f11420f441e3414183f642ba09fd4dd06a6052c4504031a9ba00c421783e503163c02097c4ff051104760eb867701ca07640f085bf222e015c5474113a376245c340908a82230a7474540618b82088c37e84471162000c1388269248a234c33f834d069e2a9453480608213292c66689dd2ace1cba083c5c10cfe54ca081c531009504063cc85da81ff1e641d940f78fea259425f8a9281db10bcb2440dd859206ea064c6f51246163c4b584b30471031624582df090d030e58889231232335425a915a817712cc8b84017801e10fc14e8355002d023e49f89230892044a035c92300c7314466a88728073170425a90e8804f3104173401786be0742007c00f002e237c07f8026801f005c00787f50e124e1c116400f8446005c13d8119099623ec00781c9045a1ffc3c8872b037608ac1e4820103c20dfc1408cff154e2aac4d18a431db20652010c0c90202051a00ec3431079005e00e88df004206c400b81190dea003c00e81c9007211e420e8341005e22ec138838502fe086c03183c9037605b40f0837f0b8e27744c8898f1316295c53f899d137a241469c8089080e01ac22183111046424414584d71fae2da2035c6f50b8e277452b806a811b09c40018223102e01da031c21b002e05fc010800f003a072401c8479036200bc1c28063010241f431685891e823db41204089917605dcab6408182321bd420e8341117609c40f0837f0b8e27744c8898b139e295c4ce89051aa603bc69c840700d72c9403587e519aa2464491896709b23532035c6f5132226744ee8a7f14ae43d45b1887908ea31442ac865680c7086c00b817f004206c408c86f5001e00740e4803908f2) (ReplayFast.packedGroup 6 0xe2c17f80e1113e56842768b1f0529009e47d822d0022005c23c88b50362004c08c86f5064204ec14e800f03ae09c442e80e5004e188417d803b119a08cc5538aad135e24245a78f9d04b6096407e8b3d07b201244ca816503e6031201dc00f03ae009c0ec82fb0c4223ec1168011002e11e445a81b10026046437a832102760a7413887ef01ca1a7c36e86af0d6204bc039800d2a822744289848b00e20cb4121818c804f23ec1168011002e11e445a81b10026046437a832102760a7400781d704e21e8c0728027119a08cc5538aa515562ab42e185c5135e26ec5218909169e3e7412d91bb04b223dc4ab89810076414c1f782b2804f23ec1168011002e11e445a81b10026046437a832106ce04ec14e800f03ae09c43f787a301ca1a7c35786b1025e550433a851300e20b5403989bd13a228fc553802700fe20d472f407f916a1bd44918b11126a344c4bf8917096a547c2e28b5102fa49641fc89ad21fe292c666872f165a55ac6f54073935e263c5a88b4e80c313fc3f7812f2a8101363f78191009a015e27f81c2809b1b441ad92e70826105c22f82c1003e01c427b851301bd011e09785390057144c038402783fe108424340178fde064421789c71b6e144c27f953a802708b400887ef10721c3c158916106761f442498e9d001a550428985230a1e009c18582bf05da0aec2368391003e038455e807303e10046116800f0022080c1118013035a0bec0ec81190dfa00ac007801303b20bec511801680630b2417d4013844608b4007820303ae23ec13880110ffe039401886a50cee1704023804d0392015c08c80131d7601847208aa5155602cc03dca430fd9015e00781d7006219dc2e088fb0d4a08b4008820301ca1ffc023804d0392445c0dd8395044622c439884ad0bc2283c4ec86570a5e0a0c80381e0809b075c2e0867711f61a9411188b101ca0d4c02b811900261bf475d80611c820134552847902d229a42178ca90f65015e0eb85c10cee1ffc07290870ef61c1c398816b095a11e42f08a0f198609f2023c5c10cee23ec3528223116209c414e813b1e7622ac5538aa5155612b44da89db14d21d6452187310bca440c23786570fda046400980a910ae14bc29886fd0f6623cc1518b108063088c47d88b1045a003c0eb801101ca005c0188479088e022c0e483411c0206ec0238119144603ca023c8fb013207846d08952806b1a040514031802e088c47d88b1045a003c10181d704e2004438d80e5006207240a281190026011c37e81e106fe03cc67f85bf154e2a9481a89b51a3a29a430287b109ae325400e8ea913f21a042994031802e03b40084017844623ec458822d00221ffc38d800f01ca0a7409d8017154e2a944d189af137600c423c832100ae07241c9841d27fe37141ba837702d203f411780c70069015e47d800f03ae005c55380e500620c84008822d0f262ab448489af154a0a743ff8223116221740c7824d125a046400986f3113e277403d879b247900c6008822d027623ec00b8aa70f26268c14e800f03ae039405581c9067e088c45887ff0e36055c018807f0346033402b909e8157004411680170f262aac521800f03ae1ffc4e380ab0cea06ec712869f0061005e09d822311f622c4008822d022234b4695801303c21a7c00b40b393b622dc2e08657015e14c400e8956815f1704666814a81571ffc4e3851309fe01c4127879b1589005e3ff877b0e620a3473d801681171ffcb24961906e6230c0454047a7b60d6c611870b07be064c023815304d5011e461804681332c5c0e080e909fa04ac678408b83b60dea03fc7ff03021e4c0ab83c70346015c4628e990a2613fc44f84a080af106c4618e3b017a3eda018c7ff0301005e383853d0a2613fc2504011845a003c1018223062e004400b82fb03b200ae511800f03ae19dc2e088fb0d4a22c4138822d10ba039414e813b1e7608cc49c8aa5155611e40e489db14d2467c3ac8a43085e11bc881865702d214c42978db711e60a7c5f488310f65005e00781d7002223ec11181b1062e08b4101885d01ca005c33b85c10d4a088c45882710232004c75d8e41009a2a9c5528aab042202cc4da8a6914863d842f08409227e1fb437484b30ec20854151804a802f003c07281d70362005c1ca86770b8223ec35288b104e21d2c01581c9222e06ec80381e100ae42bc0a68031154e2a946ba89db103100c635288b117722324456882f023900ae00781d70cee170447d86a5116206c4116885d01ca0d9c0b68aa7154a2aac10889b5131e276c5218f610bca195c71280aa802f19dc2e088fb0d4a22c4138829d02763cec1198aa7154a2aac4da815513b6290c2f2895722061fb40dc401191f6088c45881b1062e08b4007820303ae09c407280310232004c00886290c460bcc14e813b0222005c5538aa5155a170c2e285d3149a26bc53489090e5e44fc10682d9167a23dc5f8894113020a6c5b391bf022a354c8974017801e039403f80af0391004647d8031002604640d88317044608b4007820303ae0394015889b0b8616fc2e280f301160e5400b81c9036a09c404c81290d5e1ac40084099889e04245af401181ae0f2448e804b128a004408b8cb6802f08b4007820304460c5c0d88031023223ec009802b0116075c072889b01e6005c18d83c71ffd005e47d82231162))) (q (q (ReplayFast.packedGroup 6 0x2af421d82ea8003006c07f800f03ae06c40f0800b005e19dc1bf804d02321bd407285ed0036004c23c88bb0b8209c41e680270436041402b87a304de00040dd843100de15543fd806b23761bac75a806503e6335403089f5145a3722035c8bb0cee17041b38a3f147a28ec4da8d1d13b61d4c2f2814d1a724cc2032c00b005e11e445d800f03ae19dc2e0827101ca1bac75a81f3016a01845168a810cae21cc290827e80c326d468e82e080031bd433b85ed117617040348e25096a28fc51e8a41147634742ef8e6b1d0a444c3e087e70001015e1118003036200bc33b86f50b8209c410d8105102e2abc7368b4b09b228ec53e87ed237622f4035404d803610b4005401b801600bc0f0801b001e075c33b85c102760dfc50580dc803706c40f0800b005e003c0eb86770b8204ec1bf8a0b037609c4072804d02321bd402b8131043605fc02f8479064222ec220801b2851017e1ec800b005e003c2178355009e049cac993c307161f6412083150a9e08fc0fa80e080af06c408c86f5001600bc00781d70cee170409d8a0b037609c40728003044622dc027847906420d6422088af14762d7424086ea809f04641ec81b1001600bc00781d70cee1704072842f06aa009c9e1838b02fe031c11785e5149e327a026c00b009a210c387809d1b32138ca23404d83c2002c017800f03ae19dc2e0813b06fe282c0dd804907b21e3493180e504460c5c45b804d08f20c84a1489dd2a3e134451e84ad00ca487a026c3d9085e0d542d393c30716038402f84cf1e8a4812023c3cd049a0b3c926940e8083063c40485e28057079c005802f0b82003c07285e1095a2c5c74e81f7018220242b783811189009e46f800a80270d4c005800f085e118402081d0802322f43f689268017003c11680110016004c01388fb03ae072435285c10cee445c0dd81af03ae19dc47d80e5008e06c402688b30d4a09f40158478809b1c242e087ef154e26d42f084ad0f261d02015c7090fde23244668815087e00ac01d40478b8223ec45981c904e22174023847904fa0d046698aa505a62772023c67711661a941f1835b009a2a94555807b008d01361f186770b8222cc35282f5115a233402389cf147a3fec37586e902c211f40ef805b0072283c08d847b10a5011e6668b5b199a17042f084b31aa23ab4057403b86b6013c13b402b8e120432013c013001e0bcc0098353002224040d8800b001e075c2e088fb116619dc352836700221e8c072802708f209f40a78aa7154a2aac10889b513b6290c2f285e11ec2440c32b8e25096602a42c1853501b624f44fe40278016003c0eb85c10cee23ec352801306a60394217811b141e28ec2f28e25018e39240dd40138016003c07280130e36009c1c9827111f6075c09d81c90d4a19dc55c88b30b820cfc88b8c8f12722a945868cbb0426276c32b9103093602b40e788f9128a0452013c011002623fc1164013801608b400887ef001e03940158013117623ec0eb81b102761a9433b827d0b8208cc0138aa48057039447d81d7036204ec0e48ab90d4a19dc45985c1154a24e4013c9db0de609d483886568027002c008800f01ca0d9c47d81d7053a04ec23c86a50cee22cc2e08ab9085e0d545538aa5155626d44ed8a430cb638940b481bb1a123cc474c8d1708e607140f580270bca004c06383c10719009e31081d90c3a13846064013954e26bc4da8aa50b8208442f280af0d7a03e2005c011045a002c0098901009a1c243f780e9067613b4b20887d0489004e008800b0e1208b43f7800f01ca009c00981c9072623ec09d8479083a1e4c0ab82450e820434117824b097e12845508189133e011c6618ef680271e442ed400b802208b400780e511f6075c0d88013009a11e445a8447001607241a08e01037600ac669811907b61bd45538a23059500ae47d822d0022004c0268479088e003c0eb800b0392380400bc1bb001b1a7c7ff837e801708b40088013009a11e41ca81b111f61fbc42e800f06a638c408c86f500560f0400b800d00da155427f8493001604bc04b88a1078e465c9d48f908017111c1ed8aab14862a9c08c88b503ae09c407281d903c20b2c2df8953206a0d3c1a684d7001628342da8d790dde080401d402b836208b400880131c62046437a88fb009a11e422383950fde003c01583db155a242400684ff118a106c82c8925037601840b3803b87b62a9c68e8119116a075c13880e503b2078416585bf12a618241a7834d02710036116801100261fbc006402b8fde005e03f800d801a550428995f500e1004e0d8800f03ae23ec11680110fde1e8c072829d0276004c0e48393067e005c0138479116a10741ed82c5154e2a94556829f134626ec48483651c7636548cd8b43233e071a013c22d00221fbc02b8011045a1fbc0c892e71e62009c0158d17058e0cdc9d3402ba5ce1054160802b1189005e09d801303920cfc1c9829d0362003c0eb88fb04e20044116885d01ca1a7c1bf86af0d6201fc00b81190dea009c23c88b5083a01cc4de89d1154e0fc42428e5f061a0b5c2ca8278804f1fbc0c892e7008e0ff416084ed1d7d005e1168f130021004e09d829d11f608b400887ef0026005c23c88b5004e0f0407a803b09fe124c462841b00fe23341998aa480ff1a7c097403b8fde0034aa0851300e20ce415b82490486) (ReplayFast.packedGroup 6 0x444c23c81bb01fa0d6c2308398803b002c007802f000207240d88011043605fc01581190dea075c33b85c104e203945258ccd1a5e101c083803916b6178448d8e29039a12cc014801d0fb2000c1ba82090836107423c835b08c23514513812701360a7c12087cf04321c54129864a805704640eb86770b8209c4072813b07260cfc0438027005628f43f68eb51246005448b80c3149e00e200ac407198e0052015c1d70b820cfc01380870dea09c40728a4b199a0e5c2758e29080e2d6c2f0841d19aa00a40e6897d04b20ad410c4011801600040e480430016003c00081c911be00bc0eb80e5005625244d689cf143a28f453f8011016219dc0f0837f1e6a038a008c21b0e9600bc0eb86770b8206c4072813b067e009c0088771006200dc0dd80830d3e3892018c5c10cee04ec19f80271d6a1fb413881e106fe441490f91130c0a06ec2d785b3021e13440248519095a3aa45078a1913b226a400a891b122e03ec4f88d212a3e137445d849702f61962013c0d9084e1302008c13b043600bc0eb86771d6a1fb43a581b1118e004401887a3004e16cc3f28fd710f20c2441b402784e2009a018c5c104e2088c5578027922a08040f7401182760cfc10d802f03ae19dc75a87ed0e9606c413888c703c20dfc882921f222642bc2d9810f09a200443d18b37004e094c031808f237d00460eb867704363ad40d8800304460a5c05d8010805700bc33b85c1199a041c95e8b5b0bc206ec0b181b1039a34bc525802f0b8204ec19f80151c7600a420d841d04121bec23c802b0e521dc46a888b70446210c387809d0ece1194271809480571f6400188430e1e1f4414f86df0431009e77f883680330d042e08271059626344de8a6b141e02240838076802b08dc2128e3a8003003c00080310002003c005801505f60764091835f0636119c49987f6802b06c4000800b005e003c0eb85c104e20d9c072813b004e1e8c098821b03b217fc33b8015023205fc37a801908f20c8445d8441131a26444c5898f149228ec4e6899d14b626f410b802b0fca1f9c0208ecd1a9a011c00384d5092e03243538656808f22ec10f40419042218442f860d0dda1224334805680571bd42e088bb131e26f44c58a5b131a29f452490f50e522d8c25a807521fe0b64106850c80330004007800b004e076417d8621005e10bc1aa8127026a06347988019036e564a013c001001600bc00781d70b8203940018223062e22dc00a802708f20c841ac8991131629f44ce8a6d0cee237c08c88b7036209c410d817f102e323443886db1611009e0008621001e002c017842f06aa0bec0ec802700d201241ec93c3071642cc075823f043a065c55e40158002004e00782fb006e0762000c00f0016000400980470029006e25688c0802b006c00980150201006e00d8119001600bc00a847911760c8400781d7002619dc38d85c101ca000c11186fd072e2634a8f898b147a283c2568a6d0fda1794015821b102e023479387b300b2033c29882af086d00ae3ff83728037004c00d87f5031d006e0058013005e003c0eb8677000200ac00781d70016004c0178ccd147a1fb450c89090276005423c84410cee09c40c7804111be33dc0dd80f50436066c1008487074a015200ac01306aa079c08c89010016237c10d800304461bf440b800b005e22dc1aa842f001e075c00986770b82039412687a9158a031cb0685e51b6e499450740138002002c00781d706ce03940d8801506a6237c06985c9002605fc23c8093005e04642e086f5043609c41118817155e006c0ff8421009a06ec18d8933007d006e33b85c1003628f451d8a6916961a9c03b401b8cee1fb475a801a809b19dc2e0817303da0354022c9b51255006e03b8c5119c90056005802f001e075c33b81b1000217fc2e0827101ca04ec00d81190dea00543d18131043605fc0228479064222ec220898b2a3e263c4ee898d120a296c25a84b3137a274451f8a1d141e085c3f68eb50bca014403e8b1100ea031c02689f3130a19a41e184db21fe07cc6a68dd5193d0116005801506aa10bc0938001048204d494f801f0b02236c21f83e3003604c40bf821b0362046437a802f001e075c33b85c104e20d9c072805f037603d4100831d09ca0114677861f0f3a0ebc55e85ad08762b142d785b7045e1bc40388a13147e291c0cd8a4d096a242464f80f10fce10a2022c42f1e6208fc35640158362006c08c86f50276002c017800f03ae19dc2e080e5044622dc00a832106b20e5c4c5889d2a3e292451d8a7d14ae29b44e184b30fda237c022404d827609c40dd80f501962c04694404588f2110411188b70362046437a821b02fe0b8c40b825900a6011200ac00b0036000c00088df009e0d5421788a100d201344998e9907ae0052026d29f009901a6af68c6e809b0c7400f871909ca04b430f401b8016000400d870f108613a46cc401b8016237c18b82230006002c00781d703620004072821b0036013202bc6a30521013609d847908820c8401788b70cee170413880370376080402680690a36389413384b5147a14bc4dd89db14d22c2403c8074809b00dc07a84e9005e170434f86a71c2603f402683a31b3232bc40a8253073a26b46668a6903da01da026d30f11b62a7c235401b801610bc1aa84e9006e100c4508711003618fc30f401b875e)) (q (ReplayFast.packedGroup 6 0x2c017800f03ae19dc75a87ed0f4600040e485c1067e009c008871b008e17fc010811904b6249c4a18049022a09647fb4009801600bc00781d70b82004400081c901ca333469785e1003638ea002c01500020e4c09d821b008226b44e78a3d14fe002c017800f03ae19dc75a87ed0002072421287a30b820cfc013827100221c6c01880050012011c2ff8021007204642d98b010de211dc8df4031801600bc00781d70cee004400081c90fea04f4212841b0b820cfc01382710e3601245ad8a191352102c117804320be09142aa85b30ee2153c37881b709063cc443b803101490126005802f001e075c33b8eb50fda00443d180010392170419f80270e36011c0108119150a096c247804a808f19dc13881e106fe487c05385b31dde3bfc12d8919064e21cc53087748083002c00a802f001e075c2e0867701ca33342f084ad00221c243fa855c802b002c00081c9005e003c0eb85c102760cfc1c98677004e086c13880e50446005423c841d088213047f780d1007626b44e78a3d1aa603bc2428eb5124e248c198894302261a8408a8dc48077107445b86770b8233344dd89db01120fc415482af055a2c243518cce802b002c00081c9005e003c0eb813b0726086c00880e507c6005201cc005067e246448a894103a62c44100811504aa0e7201ac8f5005200d42d984af200226d44c44035916e246447e8b1112b220740bd87b10af6197a014c223000609c447b804b12360cbc40e85b310e900962e08ccd0bca17845ad89db116e01048008024802b088c45b85c1067e19dc138871b002a130406b80d1006a1bf43818705023223dc4798957007226b451e87ed1d6a06e401485ff006d00e62e08ccd1a5e178471d84ad045e45da01bc67704e207841bf8d05007228b450e8a3d136a0c0a01ac33f0b8219dc11180150982034445b800304e2262c4c7889d006a29b44e88a3f13521fb475a8e3b23360b64118844902061eda00ac8b70b820cfc33b802704e2109401a87030e0a00ec2ff8041129226b44e78a3d0fda3ad400a803716b6283c50c89d91352102c02185b30a521bc432f8477015a0e82021c91f12de08ea020c8b70b8233344ed8b5b0bca23dc47a8957230500ee2e0833f0cee009c13881e106fe00ec3f68de3054d00ee33b833f0b8200e44d68a1d147a02442d9921e807333340578b5b1d5900d645b85c1067e19dc0138271131e264444e951f05de28b451f89071d261fb475a8b5b0bca00d42ff80291a2624642949182806b19dc2e085e504e20dfc01a8132806f23cc0144031902a30c2015c0f7002100a64a08b11022a209a010c0110016210c8324015840200841d288f711e6249c02b85b10ddd00460058001001e004446f8014804722bc4e786dd19bd00560eb86230c52076417d86210362039410d803702fe008c5118a3d139e046437a802f0cee170413881c902760e4c19f801503fe03642138d95091a267c4d3898d120e24bc2f4865302e212cc376886d10ce222a00ac015067e021c53f8a57147a26b4017867704e200ac59280290d4620843768d4d10ee11f426883a101fa186a015c33f14ae28f44e789ad0cee170435381f90896369437683a110ce21b40e7810b1a9a222c61c84971492276432c40298cee17040618b251622248c4938a51149a246466a8943120e12d44c485e90a4a034486487ae8047076417d8a230232072452584071a5e333437a81d70c4200bc33b85c104e2039409d8393003a0cfc04389dd0446365445d8479009200a451f8a41148e26bc52c8e6b1212008c061882116c635347668fd709aa11a42f4872506f1008e697833f1b2a276c33b85c10d4e112c0118da507420e7c66a8861039e042c12c88f11a9a125c32c4029805e1bd407285c103920cfc4ee88bb1a5e36540438a4b080e276c33b802901862c942c086a310421bb47a2803106ee034461c87e519aa3484015403183e6072420d848308ee3b2443b818d150224cc4d782c716ce105407e8ee302bd00ae19f85c11c760ddc11a81b908d214ac32c40299a5e0cfc6ca802f0cee071435381f904821bb401187d910be21b43af8da5031a27444998a590652353438a84d107a9008e19f8a4b0b82327c8ad8c3908fe042c0ba80b68023002c46f8010803b046409d833f072d00460d88011001600bc00781d70002072446380e5043605fc015801d07820f240dd8023143a28f452b8a7f144619dc75a87ed023200e437a85c104e207841bf85ed238a1bac62881f300860b8403087a3142a28b4482840700ba23f45ec89fd029a40fc45d815c8047002c00081c9003a0f240dd83c1001e00bc0d88011043605fc01581190dea075c33b85c101ca292c6668407020e2d6c2f085e51c5200a41b587d9000608244ee88bb08f20d6c23083b9023e5464120871503ea00ea00ec00f001600bc00081c90362004410d817f00560e540eb86770b82231c072801d139e287451e8a5714fe1fb475a8031004607fc7528427004e12341a082648047086c01786770fda046401c8041004606d201cc7e5096a384401c40238cee170410080d70066027c6d680228087000c8d38222808300bc75a839504e2231c1a0847900824c3434f89330dd20c042d98149034a029a020c33d04e220547298fd704a6314403388730482000a018c02f0cee07841bf80811e6a) (ReplayFast.packedGroup 6 0x28f800b11be001400782f3000a00440058001039200bc007821b05f607640018479000e1fd43848799048a1d04b208e430992050c2a340078276110420e802f03ae19dc19f85c104e2039411181ad0232007437e802280070014007800b03b20bec00083930022072401783e3000e000c3fa8709065224cc2734003823204ec19f81d70b8209c40728003044622dc00e86fd102e26b44c6898b004a096c4cf8a6d1b2a3c9c004842505b238ea004c5291b1e245c225897d225e0e7a003c013000b002c46f800f03ae004438d800b0002072401780e50436001433b80070fea1c24015800908f222ec1a0841d002a273c50e8a3d14fe003400d82e505b6005c1e083c90376288c0f0837f0dd607cc23d806125dd005e198802f0cee3ad423c8019083a0d0445d81190b8213040778485091a00cc55080d1087e06ec4cf80170e02263200dc21b001e002c00080110e36001400387f50e1200ac0048015139e287451e8a7f001a0cc416a805b005e075c33b8eb5039211e400c811901ca006c1e083c90376288c0f0837f04de007c56886eb13c6279423d892312ce0194150875112c1007e00580010392003c072802f03ae086c0028007005604640048479002a273c50e8a3d00221c6c3fa870914fe003400d83c903760f0416a805b068222ec33b85c103c20dfc1378ad1272e12e4032874d2a3d006e19886771d6a006420e83410b8213040778485091a035c068843f0376005c152823112ba2a8200bc2710096123c07480172592078200bc5c105ba487a006c0e5005e07240eb8479003e10741a088bb0f4619dc10d85c104e2003419385b30aca156c6f5921f0dd217840f9820103c21a7c50781bb024626e44ec865f02d202e43e880bf11b500360eb8479068222ec33b821b04e2005c1e481bb0036003405340178cee10741a085c104e2130407780d7002e029a00fc41d0cee07fc08380d902e6011200dc11904360cbc411853710ea288c2d981e101421d345684015801600040e48005000e002423c802f117600443fa800f03ae19dc2e080e5199a276c2f092bd095a06ec7bc8521224e195c166837e8013244c0084007801600bc00781d7000a19dc10d85c104e2004400081c901ca000c111800708f20d0420e801900120cc4154801b139e28f400a8eb5098203bc58880d1003e23cc118895d06e9007e0178223116e000c38185312afa1ee200dc2a9066210741a088b704e233344dd8a6912be2d6c1f882310886039c3db40198fda02244dc8a3a8013002c00081c9000e11e420e83410446000c017800f03ae001433b821b0b8209c400880e50012273c51e8015098203bc06b80a703761a7c1bf80b1007d005601788b703920f240dd8a8b02321bf440b8a23003100261a0802f116e19dc2e08271199a276c534810716b600ec2218d8f1e4e195c08c80b106fd001e005802f044622dc001800f03ae001433b839504361704008871b0002072446380e507c6002400a89cf143a28f43f68eb50042006c0038331090a052418982a3003e130406880250e0a0f8c0178223116e000c2e08271004a1bf4381811911f202144ac817b006d0096abe87b2803f22643d98a6b14e226d4b1b82e8803711841ad81c9005e0f041e483b903764b2407e911303c1001e003800f01ca002c01780010392075c10d800507c6004400a8a7f147a1fb433b8eb50e36002401080250446000c2e082710e0a22dc00f898d041a37ea003c00f01ca002c01780010392075c10d800507c6004400a8a7f147a1fb433b8eb50e360024010802508c20d6c11188b70b8209c400d800701a22d6c2608a0f143200b453389a90dfa205c0ea896c8037088c01487030035009644c83450686006a010c02f044622dc001867703fe041c06c91bb141e28641bf8a67126202c43288f270231006e11180030cee17041388034802b039438d81d70012088c01786770b82333495e85e503760054198802106d6006c0e590d50fd9006e1a183e3044600bc33b827101661a8c00d4021805e2a2c1cb8118803700bc2e08ccd0bca2d6c53483e3044622dc001827111320dc4059895f0d3e0a8c986804b102a14c43d84015805e19dc2e08ccd0bca17840838a6913b611841ad83e30446000c1388025002a1a9c2378132802b1c1401788b700360a7c15584191b1e3782004c02f0446000c33b82710836109c2128d45144e05a414f8009147a1fb400a8020803722dc00d402187c600bc11188b700061704138801f0dfa1c0c3828119010a00da00fc8b7131629b400dc7b30aea1ee200ac5c1068a0d0c1b788f50bca3d5c01e400987c600bc45b89db14d2009488187050d3e571c3d940058436002c017800f03ae17041388001039204ec1c9833f0cee00540028479083a110426080091fde26b44e78a3d1ba2354c07784851d6a249c49183311286044c35090c8800b005400887090fea002c00081c9005e003c0eb85c102760cfc1c98677004e086c13880e507c60ca400284c101ae03440dd8009135a273c50e8a3d14fe1fb475a801b00b60b541988915090a07cc21f844903a6344c4ef817b004224cc98d88db003e048439d81831051008602d802f0cee3ad43d1813b0b8209c40f0837f243e42bc268802102320b7426b82310a6a38ec0cf865880431c244218d988037)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h48 h59 h60 h62 h84 h100 h105 h122 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2791,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u48 (R u32 Z758 32) 48),Z3674,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,⟨Z1459,(R Z4151 u62 62),Z1459,Z1459⟩,Z2179⟩,⟨⟨(R u71 Z302 71),(R u128 Z2896 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u84 Z985 84),Z3828,(R u84 Z985 84),(R u84 Z985 84)⟩,(R u32 Z1599 32),(R u48 Z2340 48)⟩,⟨⟨Z477,Z3331,Z477,Z477⟩,⟨Z1110,Z3947,Z1110,Z1110⟩,(R u100 Z1833 100),(R u57 Z2503 57)⟩,⟨⟨(R Z606 u5 5),Z3521,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨Z1300,(R Z4029 u60 60),Z1300,Z1300⟩,Z1958,(R u84 Z2677 84)⟩⟩,⟨⟨⟨Z35,Z2812,Z35,Z35⟩,⟨(R u65 Z828 65),Z3721,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R u32 Z1484 32),(R Z4167 u62 62),(R u32 Z1484 32),(R u32 Z1484 32)⟩,Z2223⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1006,Z3880,Z1006,Z1006⟩,(R u65 Z1673 65),(R u48 Z2383 48)⟩,⟨⟨Z507,Z3380,Z507,Z507⟩,⟨(R u71 Z1150 71),Z3969,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1852,Z2551⟩,⟨⟨(R u6 Z641 6),Z3564,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1345 u59 59),Z4066,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z1997 71),(R u100 (R u84 Z2693 84) 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2839,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z875 84),Z3761,(R u84 Z875 84),(R u84 Z875 84)⟩,(R u32 Z1535 32),(R Z2272 u112 112)⟩,⟨⟨(R u65 Z408 65),(R u128 Z3199 128),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1039,Z3904,Z1039,Z1039⟩,Z1724,Z2420⟩,⟨⟨Z537,Z3424,Z537,Z537⟩,⟨(R u57 Z1223 57),Z3987,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1886,(R Z2588 u122 122)⟩,⟨⟨(R u70 Z679 70),Z3595,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1375,Z4086,Z1375,Z1375⟩,(R u57 Z2070 57),Z2732⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2863,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u84 Z925 84),Z3794,(R u84 Z925 84),(R u84 Z925 84)⟩,Z1573,Z2302⟩,⟨⟨Z450,(R u128 Z3295 128),Z450,Z450⟩,⟨(R u6 Z1073 6),Z3928,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1774 100),(R u48 Z2446 48)⟩,⟨⟨Z576,Z3458,Z576,Z576⟩,⟨(R u121 Z1260 121),(R Z4009 u60 60),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1921 6),Z2632⟩,⟨⟨(R u71 Z720 71),Z3629,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1424 u96 96),Z4127,(R Z1424 u96 96),(R Z1424 u96 96)⟩,Z2138,Z2759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2796,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z792,Z3691,Z792,Z792⟩,⟨Z1466,(R Z4155 u60 60),Z1466,Z1466⟩,(R Z2193 u59 59)⟩,⟨⟨(R u71 Z310 71),(R u57 Z2915 57),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u84 Z991 84),Z3833,(R u84 Z991 84),(R u84 Z991 84)⟩,(R (R u32 Z1611 32) u64 64),Z2361⟩,⟨⟨Z484,Z3339,Z484,Z484⟩,⟨(R u7 Z1120 7),Z3951,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1837 100),(R u121 Z2519 121)⟩,⟨⟨Z613,Z3530,Z613,Z613⟩,⟨Z1312,Z4049,Z1312,Z1312⟩,(R u7 Z1968 7),(R u100 Z2681 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2817,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u65 Z835 65),Z3733,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1506 u62 62),(R u48 Z2236 48)⟩,⟨⟨(R u1 Z373 1),(R u128 Z3095 128),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1013,Z3884,Z1013,Z1013⟩,(R u65 Z1685 65),(R u48 Z2387 48)⟩,⟨⟨Z516,Z3386,Z516,Z516⟩,⟨(R u71 Z1156 71),(R Z3973 u60 60),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1860,Z2563⟩,⟨⟨(R u6 Z650 6),Z3570,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1350,Z4071,Z1350,Z1350⟩,(R u71 Z2003 71),Z2709⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z2846,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z882 84),Z3775,(R u84 Z882 84),(R u84 Z882 84)⟩,(R u32 Z1539 32),Z2283⟩,⟨⟨Z424,(R (R Z3232 u59 59) u64 64),Z424,Z424⟩,⟨Z1048,Z3910,Z1048,Z1048⟩,(R u100 Z1731 100),Z2425⟩,⟨⟨Z551,Z3433,Z551,Z551⟩,⟨(R u57 Z1231 57),Z3995,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1895,(R Z2593 u122 122)⟩,⟨⟨(R u7 Z691 7),Z3611,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u32 Z1387 32),Z4113,(R u32 Z1387 32),(R u32 Z1387 32)⟩,(R u57 Z2078 57),Z2739⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2871,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u84 Z931 84),Z3803,(R u84 Z931 84),(R u84 Z931 84)⟩,Z1579,Z2317⟩,⟨⟨Z457,(R u128 (R (R Z3314 u96 96) u112 112) 128),Z457,Z457⟩,⟨Z1079,Z3932,Z1079,Z1079⟩,(R u100 Z1780 100),(R (R u48 Z2456 48) u64 64)⟩,⟨⟨Z580,Z3486,Z580,Z580⟩,⟨Z1271,Z4013,Z1271,Z1271⟩,Z1926,(R Z2642 u123 123)⟩,⟨⟨(R u71 Z727 71),Z3639,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1438,Z4131,Z1438,Z1438⟩,Z2142,(R Z2778 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2804,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z806 1),Z3708,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R Z1476 u125 125),(R Z4159 u60 60),(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2201⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u57 Z2923 57),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u84 Z997 84),Z3840,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u1 Z1644 1),Z2372⟩,⟨⟨Z493,Z3353,Z493,Z493⟩,⟨(R u7 Z1129 7),Z3959,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1841 100),(R u121 Z2528 121)⟩,⟨⟨Z622,Z3543,Z622,Z622⟩,⟨(R Z1320 u122 122),Z4056,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1976 7),(R u100 Z2685 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2821,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z850,Z3741,Z850,Z850⟩,Z1516,Z2253⟩,⟨⟨(R u1 Z383 1),(R u57 Z3116 57),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1025 u5 5),Z3896,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1699,(R u48 Z2392 48)⟩,⟨⟨Z524,Z3405,Z524,Z524⟩,⟨(R u32 Z1178 32),Z3977,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1869,Z2567⟩,⟨⟨(R u70 Z661 70),Z3577,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1356,(R Z4075 u62 62),Z1356,Z1356⟩,(R u48 Z2019 48),Z2721⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2853,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z896,Z3782,Z896,Z896⟩,(R u32 Z1544 32),Z2291⟩,⟨⟨Z431,(R (R Z3236 u59 59) u64 64),Z431,Z431⟩,⟨(R Z1055 u69 69),Z3918,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1746,(R Z2431 u112 112)⟩,⟨⟨Z556,Z3439,Z556,Z556⟩,⟨Z1237,Z4001,Z1237,Z1237⟩,(R Z1903 u69 69),Z2604⟩,⟨⟨(R u7 Z700 7),Z3616,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1405,Z4118,Z1405,Z1405⟩,Z2117,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z2880 u64 64),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z939,Z3809,Z939,Z939⟩,(R Z1584 u96 96),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z466,Z3318,Z466,Z466⟩,⟨(R u70 Z1093 70),(R Z3936 u62 62),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1789,(R (R u48 Z2461 48) u64 64)⟩,⟨⟨Z587,Z3496,Z587,Z587⟩,⟨Z1277,Z4018,Z1277,Z1277⟩,(R u70 Z1941 70),Z2647⟩,⟨⟨Z735,Z3645,Z735,Z735⟩,⟨Z1450,Z4136,Z1450,Z1450⟩,Z2158,Z2782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2808,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z814,Z3715,Z814,Z814⟩,⟨(R Z1480 u125 125),(R Z4163 u62 62),(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u57 Z2927 57),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u84 Z1001 84),Z3866,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u1 Z1656 1),(R Z2378 u112 112)⟩,⟨⟨Z501,Z3373,Z501,Z501⟩,⟨(R u71 Z1142 71),Z3965,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1848 100),Z2537⟩,⟨⟨(R Z631 u69 69),Z3550,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1336,(R Z4060 u60 60),Z1336,Z1336⟩,(R u71 Z1988 71),(R u100 (R u84 Z2689 84) 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2833,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z866 u20 20),Z3756,(R Z866 u20 20),(R Z866 u20 20)⟩,(R Z1528 u96 96),(R u100 Z2263 100)⟩,⟨⟨(R u65 Z396 65),(R u57 Z3123 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1032,Z3900,Z1032,Z1032⟩,(R Z1716 u36 36),Z2398⟩,⟨⟨Z528,Z3415,Z528,Z528⟩,⟨(R u84 Z1202 84),Z3983,(R u84 Z1202 84),(R u84 Z1202 84)⟩,Z1880,Z2577⟩,⟨⟨(R u70 Z670 70),Z3589,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1371 u123 123),Z4081,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z2040,Z2725⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2857,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z913,Z3787,Z913,Z913⟩,Z1553,Z2298⟩,⟨⟨Z440,(R u128 Z3247 128),Z440,Z440⟩,⟨(R u6 Z1063 6),Z3922,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1763,(R u48 Z2439 48)⟩,⟨⟨Z568,Z3446,Z568,Z568⟩,⟨(R u121 Z1252 121),Z4005,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1912 6),Z2617⟩,⟨⟨(R u7 Z706 7),Z3620,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u84 Z1415 84),Z4122,(R u84 Z1415 84),(R u84 Z1415 84)⟩,Z2124,Z2753⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z2885 u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u84 Z979 84),Z3823,(R u84 Z979 84),(R u84 Z979 84)⟩,(R u32 Z1592 32),(R u48 Z2331 48)⟩,⟨⟨Z472,Z3323,Z472,Z472⟩,⟨(R u70 Z1100 70),Z3941,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1828 100),(R u57 Z2496 57)⟩,⟨⟨Z599,Z3503,Z599,Z599⟩,⟨Z1293,Z4025,Z1293,Z1293⟩,(R u70 Z1949 70),(R (R (R Z2673 u20 20) u36 36) u60 60)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3665,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,⟨Z1454,Z4147,Z1454,Z1454⟩,(R (R Z2167 u105 105) u122 122),Z2786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2792,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z789 u96 96) u112 112),Z3686,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,⟨Z1460,Z4152,Z1460,Z1460⟩,Z2188⟩,⟨⟨(R u71 Z303 71),(R u128 Z2899 128),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u84 Z986 84),Z3829,(R u84 Z986 84),(R u84 Z986 84)⟩,(R u32 Z1601 32),(R u48 Z2342 48)⟩,⟨⟨Z478,Z3333,Z478,Z478⟩,⟨(R u7 Z1113 7),Z3948,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1834 100),(R u57 Z2505 57)⟩,⟨⟨Z609,Z3522,Z609,Z609⟩,⟨Z1301,(R Z4030 u62 62),Z1301,Z1301⟩,(R u7 Z1962 7),Z2678⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2813,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u65 Z830 65),Z3722,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1487,(R u48 Z2224 48)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u57 Z2954 57),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1008,Z3881,Z1008,Z1008⟩,(R u65 Z1676 65),(R u48 Z2384 48)⟩,⟨⟨Z510,Z3382,Z510,Z510⟩,⟨(R u71 Z1152 71),Z3970,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1854,Z2554⟩,⟨⟨(R u6 Z642 6),Z3566,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1346 u59 59),Z4067,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z1999 71),Z2700⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2843,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z876,Z3762,Z876,Z876⟩,(R u32 Z1536 32),Z2276⟩,⟨⟨(R u65 Z411 65),(R u128 Z3200 128),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1041,Z3907,Z1041,Z1041⟩,Z1725,Z2421⟩,⟨⟨Z548,Z3425,Z548,Z548⟩,⟨(R u57 Z1225 57),Z3988,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1889,(R Z2589 u122 122)⟩,⟨⟨Z682,Z3596,Z682,Z682⟩,⟨(R u32 Z1376 32),(R Z4087 u60 60),(R u32 Z1376 32),(R u32 Z1376 32)⟩,(R u57 Z2072 57),Z2733⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2865,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u84 Z926 84),Z3799,(R u84 Z926 84),(R u84 Z926 84)⟩,Z1575,Z2304⟩,⟨⟨Z451,(R u128 Z3301 128),Z451,Z451⟩,⟨(R u6 Z1074 6),Z3929,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1775 100),(R u48 Z2448 48)⟩,⟨⟨Z577,Z3462,Z577,Z577⟩,⟨(R u121 Z1261 121),(R Z4010 u60 60),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1923 6),Z2636⟩,⟨⟨(R u71 Z721 71),Z3632,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1428,Z4128,Z1428,Z1428⟩,Z2139,Z2760⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2797,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z795 1),Z3694,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1468,(R Z4156 u62 62),Z1468,Z1468⟩,(R Z2194 u59 59)⟩,⟨⟨(R u71 Z311 71),(R u57 Z2916 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u84 Z992 84),Z3835,(R u84 Z992 84),(R u84 Z992 84)⟩,(R (R u32 Z1612 32) u64 64),Z2362⟩,⟨⟨Z486,Z3341,Z486,Z486⟩,⟨(R u7 Z1122 7),Z3952,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1838 100),(R u121 Z2522 121)⟩,⟨⟨Z616,Z3534,Z616,Z616⟩,⟨(R Z1317 u122 122),Z4052,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1971 7),(R u84 Z2682 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2818,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u65 Z837 65),Z3735,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1512,(R (R Z2247 u36 36) u60 60)⟩,⟨⟨(R u1 Z376 1),(R u128 Z3096 128),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1017,Z3885,Z1017,Z1017⟩,(R Z1687 u105 105),(R u48 Z2388 48)⟩,⟨⟨Z519,Z3388,Z519,Z519⟩,⟨Z1158,(R Z3974 u60 60),Z1158,Z1158⟩,Z1863,Z2564⟩,⟨⟨(R u6 Z651 6),Z3572,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1351,Z4072,Z1351,Z1351⟩,(R u71 Z2004 71),Z2710⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2847,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u84 Z884 84),Z3776,(R u84 Z884 84),(R u84 Z884 84)⟩,(R u32 Z1540 32),Z2284⟩,⟨⟨Z425,(R (R Z3233 u59 59) u64 64),Z425,Z425⟩,⟨(R Z1051 u69 69),Z3911,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1733 100),Z2427⟩,⟨⟨Z552,Z3434,Z552,Z552⟩,⟨(R u57 Z1232 57),Z3996,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1900 u69 69),Z2594⟩,⟨⟨(R u7 Z694 7),Z3613,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R (R Z1399 u20 20) u60 60),Z4114,(R (R Z1399 u20 20) u60 60),(R (R Z1399 u20 20) u60 60)⟩,(R u57 Z2080 57),Z2742⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2872,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u84 Z933 84),Z3805,(R u84 Z933 84),(R u84 Z933 84)⟩,(R Z1581 u96 96),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z459,(R u128 (R (R Z3315 u96 96) u112 112) 128),Z459,Z459⟩,⟨(R u70 Z1086 70),(R Z3933 u60 60),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1783,(R (R u48 Z2458 48) u64 64)⟩,⟨⟨Z583,Z3488,Z583,Z583⟩,⟨Z1272,Z4014,Z1272,Z1272⟩,(R u70 Z1935 70),(R Z2644 u123 123)⟩,⟨⟨(R u71 Z729 71),Z3641,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1440,Z4133,Z1440,Z1440⟩,Z2143,(R Z2779 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2805,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z808 1),Z3710,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨(R Z1477 u125 125),(R Z4160 u62 62),(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2203⟩,⟨⟨Z315,(R u57 Z2924 57),Z315,Z315⟩,⟨(R u84 Z998 84),Z3841,(R u84 Z998 84),(R u84 Z998 84)⟩,(R u1 Z1647 1),Z2374⟩,⟨⟨Z495,Z3357,Z495,Z495⟩,⟨(R u7 Z1130 7),Z3960,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1843 100),(R u121 Z2529 121)⟩,⟨⟨Z625,Z3545,Z625,Z625⟩,⟨(R Z1321 u122 122),Z4057,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1977 7),(R u84 Z2686 84)⟩⟩,⟨⟨⟨Z88,Z2823,Z88,Z88⟩,⟨Z852,Z3742,Z852,Z852⟩,Z1517,(R u100 Z2257 100)⟩,⟨⟨(R u1 Z385 1),(R u57 Z3117 57),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1027 u5 5),Z3897,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1701,Z2393⟩,⟨⟨Z525,Z3410,Z525,Z525⟩,⟨(R Z1186 u20 20),Z3978,(R Z1186 u20 20),(R Z1186 u20 20)⟩,(R Z1874 u5 5),Z2570⟩,⟨⟨(R u70 Z664 70),Z3578,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1360,Z4076,Z1360,Z1360⟩,(R u48 Z2025 48),Z2722⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2854,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z898,Z3783,Z898,Z898⟩,Z1547,Z2292⟩,⟨⟨Z433,(R Z3237 u59 59),Z433,Z433⟩,⟨(R Z1056 u69 69),Z3919,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1757,(R Z2432 u112 112)⟩,⟨⟨Z561,Z3441,Z561,Z561⟩,⟨(R u121 Z1246 121),Z4002,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R Z1904 u69 69),Z2607⟩,⟨⟨(R u7 Z701 7),Z3617,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u84 Z1409 84),Z4119,(R u84 Z1409 84),(R u84 Z1409 84)⟩,Z2119,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z2881 u64 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z942,Z3810,Z942,Z942⟩,(R Z1585 u96 96),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z468,Z3319,Z468,Z468⟩,⟨(R u70 Z1095 70),Z3937,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1798,Z2488⟩,⟨⟨Z590,Z3498,Z590,Z590⟩,⟨Z1290,Z4021,Z1290,Z1290⟩,(R u70 Z1944 70),Z2648⟩,⟨⟨Z739,Z3651,Z739,Z739⟩,⟨Z1451,(R Z4137 u60 60),Z1451,Z1451⟩,Z2161,Z2783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2809,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z821 65),Z3716,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1481,Z4164,Z1481,Z1481⟩,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u57 Z2928 57),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u84 Z1002 84),Z3868,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u1 Z1659 1),(R Z2379 u112 112)⟩,⟨⟨Z503,Z3375,Z503,Z503⟩,⟨(R u71 Z1144 71),Z3966,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1849 100),Z2541⟩,⟨⟨Z633,Z3557,Z633,Z633⟩,⟨Z1339,(R Z4061 u62 62),Z1339,Z1339⟩,(R u71 Z1991 71),(R u100 Z2690 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2835,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z868 u20 20),Z3758,(R Z868 u20 20),(R Z868 u20 20)⟩,(R Z1531 u96 96),(R u100 Z2264 100)⟩,⟨⟨(R u65 Z399 65),(R u57 Z3124 57),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1034,Z3901,Z1034,Z1034⟩,(R u100 Z1720 100),Z2399⟩,⟨⟨Z530,Z3417,Z530,Z530⟩,⟨(R Z1213 u96 96),Z3984,(R Z1213 u96 96),(R Z1213 u96 96)⟩,Z1881,Z2579⟩,⟨⟨(R u70 Z674 70),Z3591,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1372 u123 123),Z4083,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u100 Z2049 100),Z2726⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2858,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z916,Z3789,Z916,Z916⟩,Z1560,Z2299⟩,⟨⟨Z442,(R (R Z3263 u123 123) u125 125),Z442,Z442⟩,⟨(R u6 Z1067 6),Z3925,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1768 u36 36),(R u48 Z2440 48)⟩,⟨⟨Z569,Z3452,Z569,Z569⟩,⟨(R u121 Z1255 121),Z4006,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u6 Z1915 6),(R Z2618 u59 59)⟩,⟨⟨Z709,Z3623,Z709,Z709⟩,⟨(R u84 Z1416 84),Z4123,(R u84 Z1416 84),(R u84 Z1416 84)⟩,Z2130,Z2754⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u128 Z2887 128),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u84 Z980 84),Z3825,(R u84 Z980 84),(R u84 Z980 84)⟩,(R u32 Z1593 32),(R u48 Z2333 48)⟩,⟨⟨Z473,Z3325,Z473,Z473⟩,⟨(R u70 Z1102 70),Z3942,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1829 100),(R u57 Z2497 57)⟩,⟨⟨(R Z601 u5 5),Z3505,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1294,Z4026,Z1294,Z1294⟩,(R u70 Z1950 70),Z2674⟩,⟨⟨(R u32 Z751 32),Z3666,(R u32 Z751 32),(R u32 Z751 32)⟩,⟨Z1455,Z4148,Z1455,Z1455⟩,(R (R Z2168 u105 105) u122 122),Z2787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2793,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z790 u96 96) u112 112),Z3689,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,⟨Z1462,Z4153,Z1462,Z1462⟩,(R Z2191 u59 59)⟩,⟨⟨(R u71 Z308 71),(R u128 Z2903 128),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u84 Z988 84),Z3830,(R u84 Z988 84),(R u84 Z988 84)⟩,(R (R u32 Z1609 32) u64 64),(R Z2354 u62 62)⟩,⟨⟨Z480,Z3335,Z480,Z480⟩,⟨(R u7 Z1116 7),Z3949,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1835 100),(R u57 Z2506 57)⟩,⟨⟨Z610,Z3524,Z610,Z610⟩,⟨Z1303,Z4031,Z1303,Z1303⟩,(R u7 Z1965 7),(R u100 Z2679 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2814,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u65 Z832 65),Z3724,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1492 32),Z2227⟩,⟨⟨Z368,(R u57 Z2955 57),Z368,Z368⟩,⟨Z1009,Z3882,Z1009,Z1009⟩,(R u65 Z1679 65),(R u48 Z2385 48)⟩,⟨⟨Z512,Z3384,Z512,Z512⟩,⟨(R u71 Z1153 71),Z3971,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1857,Z2560⟩,⟨⟨(R u6 Z644 6),Z3568,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1347 u59 59),Z4068,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z2000 71),Z2703⟩⟩,⟨⟨⟨Z141,Z2844,Z141,Z141⟩,⟨Z878,Z3763,Z878,Z878⟩,(R u32 Z1537 32),Z2278⟩,⟨⟨(R Z417 u105 105),(R (R Z3209 u122 122) u125 125),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1043,Z3908,Z1043,Z1043⟩,Z1727,Z2422⟩,⟨⟨Z549,Z3427,Z549,Z549⟩,⟨(R u57 Z1226 57),Z3993,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1890,(R Z2591 u122 122)⟩,⟨⟨Z686,Z3598,Z686,Z686⟩,⟨Z1378,(R Z4088 u62 62),Z1378,Z1378⟩,(R u57 Z2074 57),Z2736⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2866,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u84 Z928 84),Z3800,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1576,Z2306⟩,⟨⟨Z453,(R u128 (R Z3312 u96 96) 128),Z453,Z453⟩,⟨(R u6 Z1076 6),Z3930,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1777 100),(R u48 Z2450 48)⟩,⟨⟨Z578,Z3467,Z578,Z578⟩,⟨Z1263,(R Z4011 u62 62),Z1263,Z1263⟩,(R u6 Z1924 6),Z2639⟩,⟨⟨(R u71 Z723 71),Z3633,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1431,(R Z4129 u60 60),Z1431,Z1431⟩,Z2140,Z2765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2802,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z798 1),Z3696,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1471,Z4157,Z1471,Z1471⟩,(R Z2195 u59 59)⟩,⟨⟨(R u71 Z312 71),(R u57 Z2917 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u84 Z994 84),Z3837,(R u84 Z994 84),(R u84 Z994 84)⟩,(R (R u32 Z1613 32) u64 64),Z2363⟩,⟨⟨Z487,Z3351,Z487,Z487⟩,⟨(R u7 Z1126 7),Z3957,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1839 100),(R u121 Z2523 121)⟩,⟨⟨Z618,Z3538,Z618,Z618⟩,⟨(R Z1318 u122 122),Z4053,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1973 7),(R u100 (R u84 Z2683 84) 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2819,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z840,Z3737,Z840,Z840⟩,Z1513,(R u100 Z2251 100)⟩,⟨⟨(R u1 Z379 1),(R u128 Z3097 128),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1019,Z3886,Z1019,Z1019⟩,Z1693,(R u48 Z2389 48)⟩,⟨⟨Z521,Z3390,Z521,Z521⟩,⟨Z1163,(R Z3975 u62 62),Z1163,Z1163⟩,Z1864,Z2565⟩,⟨⟨(R u6 Z653 6),Z3574,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1353,Z4073,Z1353,Z1353⟩,Z2005,Z2712⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2849,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u84 Z886 84),Z3778,(R u84 Z886 84),(R u84 Z886 84)⟩,(R u32 Z1541 32),Z2285⟩,⟨⟨Z427,(R (R Z3234 u59 59) u64 64),Z427,Z427⟩,⟨(R Z1053 u69 69),Z3912,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1736,(R Z2429 u112 112)⟩,⟨⟨Z553,Z3436,Z553,Z553⟩,⟨(R u57 Z1234 57),Z3997,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1901 u69 69),Z2597⟩,⟨⟨(R u7 Z695 7),Z3614,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u84 Z1403 84),Z4116,(R u84 Z1403 84),(R u84 Z1403 84)⟩,(R u57 Z2081 57),Z2745⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2875,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z935,Z3806,Z935,Z935⟩,(R Z1582 u96 96),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z460,(R u128 (R (R Z3316 u96 96) u112 112) 128),Z460,Z460⟩,⟨(R u70 Z1089 70),(R Z3934 u60 60),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1784,(R (R u48 Z2459 48) u64 64)⟩,⟨⟨Z584,Z3491,Z584,Z584⟩,⟨Z1274,Z4016,Z1274,Z1274⟩,(R u70 Z1938 70),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z730 71),Z3642,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1444,Z4134,Z1444,Z1444⟩,Z2154,Z2780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2806,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z809 1),Z3712,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨(R Z1478 u125 125),Z4161,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2214⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u57 Z2925 57),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u84 Z999 84),Z3854,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u1 Z1650 1),(R Z2376 u112 112)⟩,⟨⟨Z496,Z3359,Z496,Z496⟩,⟨Z1132,Z3961,Z1132,Z1132⟩,(R u100 Z1846 100),(R u121 Z2531 121)⟩,⟨⟨(R Z627 u69 69),Z3546,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1322,Z4058,Z1322,Z1322⟩,(R u7 Z1978 7),(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2824,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z854,Z3746,Z854,Z854⟩,Z1525,(R u100 Z2258 100)⟩,⟨⟨(R u1 Z386 1),(R u57 Z3118 57),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1028 u5 5),Z3898,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1710,Z2394⟩,⟨⟨Z526,Z3412,Z526,Z526⟩,⟨(R u84 Z1190 84),Z3979,(R u84 Z1190 84),(R u84 Z1190 84)⟩,(R Z1875 u5 5),Z2573⟩,⟨⟨(R u70 Z667 70),Z3579,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1365,Z4079,Z1365,Z1365⟩,(R Z2034 u36 36),Z2723⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2855,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z909,Z3784,Z909,Z909⟩,Z1549,Z2294⟩,⟨⟨Z434,(R u128 Z3245 128),Z434,Z434⟩,⟨Z1057,Z3920,Z1057,Z1057⟩,Z1758,(R Z2433 u112 112)⟩,⟨⟨Z562,Z3443,Z562,Z562⟩,⟨(R u121 Z1249 121),Z4003,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1905,(R Z2615 u59 59)⟩,⟨⟨(R u7 Z703 7),Z3618,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u84 Z1410 84),(R Z4120 u60 60),(R u84 Z1410 84),(R u84 Z1410 84)⟩,Z2121,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z2883 u64 64),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z950,Z3816,Z950,Z950⟩,(R u32 Z1589 32),Z2329⟩,⟨⟨Z469,Z3320,Z469,Z469⟩,⟨(R u70 Z1097 70),Z3938,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1826 100),(R u57 Z2490 57)⟩,⟨⟨Z593,Z3500,Z593,Z593⟩,⟨Z1291,Z4022,Z1291,Z1291⟩,(R u70 Z1946 70),(R (R (R Z2671 u20 20) u36 36) u60 60)⟩,⟨⟨(R u32 Z745 32),Z3661,(R u32 Z745 32),(R u32 Z745 32)⟩,⟨Z1452,(R Z4138 u62 62),Z1452,Z1452⟩,(R (R Z2164 u105 105) u122 122),Z2784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2810,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z824 65),Z3718,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R u32 Z1482 32),(R (R Z4165 u60 60) u62 62),(R u32 Z1482 32),(R u32 Z1482 32)⟩,(R Z2221 u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R u57 Z2929 57) u59 59),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u84 Z1003 84),Z3870,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1661,(R Z2381 u112 112)⟩,⟨⟨Z504,Z3376,Z504,Z504⟩,⟨(R u71 Z1146 71),Z3967,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1850 100),Z2547⟩,⟨⟨(R u6 Z635 6),Z3559,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1343,Z4062,Z1343,Z1343⟩,(R u71 Z1993 71),(R u84 Z2691 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2836,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z872 84),Z3759,(R u84 Z872 84),(R u84 Z872 84)⟩,(R Z1533 u96 96),Z2265⟩,⟨⟨(R u65 Z402 65),(R Z3129 u62 62),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1035,Z3902,Z1035,Z1035⟩,(R u100 Z1721 100),Z2401⟩,⟨⟨Z531,Z3420,Z531,Z531⟩,⟨Z1216,Z3985,Z1216,Z1216⟩,Z1883,Z2583⟩,⟨⟨(R u70 Z676 70),Z3593,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1373 u123 123),Z4084,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R Z2061 u112 112),Z2729⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2859,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z919 u20 20),Z3791,(R Z919 u20 20),(R Z919 u20 20)⟩,Z1571,Z2300⟩,⟨⟨Z443,(R u128 Z3291 128),Z443,Z443⟩,⟨(R u6 Z1069 6),Z3926,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1769 u36 36),(R u48 Z2442 48)⟩,⟨⟨Z574,Z3454,Z574,Z574⟩,⟨(R u121 Z1257 121),Z4007,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u6 Z1918 6),(R Z2620 u59 59)⟩,⟨⟨(R u71 Z714 71),Z3625,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1417,Z4125,Z1417,Z1417⟩,Z2135,Z2756⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u128 Z2890 128),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u84 Z981 84),Z3826,(R u84 Z981 84),(R u84 Z981 84)⟩,(R u32 Z1595 32),Z2334⟩,⟨⟨Z474,Z3327,Z474,Z474⟩,⟨(R u70 Z1103 70),Z3943,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1831 100),(R u57 Z2499 57)⟩,⟨⟨(R Z602 u5 5),Z3517,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1295,Z4027,Z1295,Z1295⟩,(R u70 Z1951 70),Z2675⟩,⟨⟨(R u48 Z752 48),Z3670,(R u48 Z752 48),(R u48 Z752 48)⟩,⟨Z1456,Z4149,Z1456,Z1456⟩,(R Z2169 u122 122),Z2788⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2794,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z791 u96 96) u112 112),Z3690,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,⟨Z1465,Z4154,Z1465,Z1465⟩,Z2192⟩,⟨⟨(R u71 Z309 71),Z2908,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u84 Z989 84),Z3832,(R u84 Z989 84),(R u84 Z989 84)⟩,(R (R u32 Z1610 32) u64 64),Z2360⟩,⟨⟨Z481,Z3337,Z481,Z481⟩,⟨(R u7 Z1118 7),Z3950,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1836 100),(R u121 Z2516 121)⟩,⟨⟨Z612,Z3528,Z612,Z612⟩,⟨Z1307,Z4048,Z1307,Z1307⟩,(R u7 Z1967 7),(R u84 Z2680 84)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2815,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u65 Z834 65),Z3727,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1493 32),(R u48 Z2230 48)⟩,⟨⟨(R u1 Z370 1),(R u57 Z2956 57),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1011,Z3883,Z1011,Z1011⟩,(R u65 Z1682 65),(R u48 Z2386 48)⟩,⟨⟨Z513,Z3385,Z513,Z513⟩,⟨(R u71 Z1155 71),Z3972,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1858,Z2562⟩,⟨⟨(R u6 Z648 6),Z3569,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1348 u59 59),Z4070,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z2002 71),Z2704⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z2845,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z880,Z3764,Z880,Z880⟩,(R u32 Z1538 32),Z2281⟩,⟨⟨Z421,Z3211,Z421,Z421⟩,⟨Z1045,Z3909,Z1045,Z1045⟩,(R u100 Z1730 100),Z2424⟩,⟨⟨Z550,Z3432,Z550,Z550⟩,⟨(R u57 Z1229 57),Z3994,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1892,(R Z2592 u122 122)⟩,⟨⟨(R u7 Z688 7),Z3602,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u32 Z1381 32),Z4089,(R u32 Z1381 32),(R u32 Z1381 32)⟩,(R u57 Z2076 57),Z2738⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2869,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u84 Z929 84),Z3801,(R u84 Z929 84),(R u84 Z929 84)⟩,Z1578,Z2311⟩,⟨⟨Z454,(R u128 (R (R Z3313 u96 96) u112 112) 128),Z454,Z454⟩,⟨(R u6 Z1077 6),Z3931,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1778 100),(R u48 Z2453 48)⟩,⟨⟨Z579,Z3479,Z579,Z579⟩,⟨Z1269,(R Z4012 u62 62),Z1269,Z1269⟩,(R u6 Z1925 6),(R Z2641 u123 123)⟩,⟨⟨(R u71 Z726 71),Z3635,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1436,(R Z4130 u62 62),Z1436,Z1436⟩,Z2141,Z2766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2803,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z804 1),Z3707,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1475,Z4158,Z1475,Z1475⟩,(R Z2196 u59 59)⟩,⟨⟨(R u71 Z313 71),(R u57 Z2918 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u84 Z995 84),Z3839,(R u84 Z995 84),(R u84 Z995 84)⟩,Z1640,Z2365⟩,⟨⟨Z490,Z3352,Z490,Z490⟩,⟨(R u7 Z1127 7),Z3958,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1840 100),(R u121 Z2525 121)⟩,⟨⟨Z619,Z3540,Z619,Z619⟩,⟨(R Z1319 u122 122),Z4054,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1974 7),Z2684⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2820,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z845,Z3739,Z845,Z845⟩,Z1514,Z2252⟩,⟨⟨(R u1 Z382 1),(R (R Z3102 u122 122) u123 123),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1022,Z3895,Z1022,Z1022⟩,Z1698,(R u48 Z2390 48)⟩,⟨⟨Z522,Z3403,Z522,Z522⟩,⟨(R u32 Z1172 32),(R Z3976 u62 62),(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1866,Z2566⟩,⟨⟨Z656,Z3575,Z656,Z656⟩,⟨Z1354,(R Z4074 u60 60),Z1354,Z1354⟩,Z2011,Z2716⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2850,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z889,Z3780,Z889,Z889⟩,(R u32 Z1543 32),Z2289⟩,⟨⟨Z428,(R Z3235 u64 64),Z428,Z428⟩,⟨(R Z1054 u69 69),Z3917,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1744,(R Z2430 u112 112)⟩,⟨⟨Z555,Z3437,Z555,Z555⟩,⟨(R u57 Z1235 57),Z3998,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1902 u69 69),Z2598⟩,⟨⟨(R u7 Z697 7),Z3615,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1404,Z4117,Z1404,Z1404⟩,(R u57 Z2083 57),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2878,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z937,Z3808,Z937,Z937⟩,(R Z1583 u96 96),(R Z2326 u125 125)⟩,⟨⟨Z463,Z3317,Z463,Z463⟩,⟨(R u70 Z1091 70),(R Z3935 u62 62),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1786,(R (R u48 Z2460 48) u64 64)⟩,⟨⟨Z586,Z3495,Z586,Z586⟩,⟨Z1275,Z4017,Z1275,Z1275⟩,(R u70 Z1940 70),(R Z2646 u123 123)⟩,⟨⟨(R u71 Z732 71),Z3644,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1449,Z4135,Z1449,Z1449⟩,Z2156,Z2781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2807,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z811 1),Z3713,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R Z1479 u125 125),(R Z4162 u60 60),(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u57 Z2926 57),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u84 Z1000 84),Z3861,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u1 Z1653 1),(R Z2377 u112 112)⟩,⟨⟨Z500,Z3372,Z500,Z500⟩,⟨(R u71 Z1139 71),Z3962,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1847 100),(R u121 Z2532 121)⟩,⟨⟨(R Z628 u69 69),Z3547,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1330,Z4059,Z1330,Z1330⟩,Z1979,(R u84 Z2688 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2832,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z863,Z3749,Z863,Z863⟩,Z1526,Z2259⟩,⟨⟨Z391,(R u57 Z3122 57),Z391,Z391⟩,⟨Z1031,Z3899,Z1031,Z1031⟩,(R Z1715 u36 36),Z2395⟩,⟨⟨Z527,Z3413,Z527,Z527⟩,⟨(R u84 Z1196 84),Z3980,(R u84 Z1196 84),(R u84 Z1196 84)⟩,(R Z1876 u5 5),Z2574⟩,⟨⟨(R u70 Z668 70),Z3582,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1370 u123 123),Z4080,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u100 Z2038 100),Z2724⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2856,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z911,Z3786,Z911,Z911⟩,Z1550,Z2297⟩,⟨⟨Z437,(R u128 Z3246 128),Z437,Z437⟩,⟨(R u6 Z1060 6),Z3921,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1760,(R u48 Z2437 48)⟩,⟨⟨Z567,Z3445,Z567,Z567⟩,⟨(R u121 Z1251 121),Z4004,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u6 Z1909 6),(R Z2616 u59 59)⟩,⟨⟨(R u7 Z704 7),Z3619,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1411,(R Z4121 u62 62),Z1411,Z1411⟩,Z2122,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z2884 u64 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u84 Z978 84),Z3817,(R u84 Z978 84),(R u84 Z978 84)⟩,(R u32 Z1590 32),(R u48 Z2330 48)⟩,⟨⟨Z471,Z3321,Z471,Z471⟩,⟨(R u70 Z1099 70),Z3940,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1827 100),(R u57 Z2493 57)⟩,⟨⟨Z596,Z3501,Z596,Z596⟩,⟨Z1292,Z4023,Z1292,Z1292⟩,(R u70 Z1947 70),(R (R (R Z2672 u20 20) u36 36) u60 60)⟩,⟨⟨(R u48 Z746 48),Z3663,(R u48 Z746 48),(R u48 Z746 48)⟩,⟨Z1453,Z4139,Z1453,Z1453⟩,(R (R Z2166 u105 105) u122 122),Z2785⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2811,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z826 65),Z3719,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R u32 Z1483 32),(R Z4166 u60 60),(R u32 Z1483 32),(R u32 Z1483 32)⟩,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u121 Z2943 121),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1004,Z3875,Z1004,Z1004⟩,(R u65 Z1670 65),Z2382⟩,⟨⟨Z506,Z3378,Z506,Z506⟩,⟨(R u71 Z1148 71),Z3968,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1851 100),Z2548⟩,⟨⟨(R u6 Z638 6),Z3563,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1344 u59 59),Z4063,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z1994 71),(R u100 (R u84 Z2692 84) 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2838,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z873 84),Z3760,(R u84 Z873 84),(R u84 Z873 84)⟩,Z1534,(R u100 Z2269 100)⟩,⟨⟨(R u65 Z405 65),(R u128 Z3198 128),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1037,Z3903,Z1037,Z1037⟩,(R u100 Z1722 100),Z2419⟩,⟨⟨Z533,Z3422,Z533,Z533⟩,⟨(R u57 Z1220 57),Z3986,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1884,Z2586⟩,⟨⟨(R u70 Z677 70),Z3594,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1374 u123 123),Z4085,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u57 Z2067 57),Z2730⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2862,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z921 u20 20),Z3792,(R Z921 u20 20),(R Z921 u20 20)⟩,Z1572,Z2301⟩,⟨⟨Z446,(R u128 Z3292 128),Z446,Z446⟩,⟨(R u6 Z1071 6),Z3927,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1773 100),(R u48 Z2444 48)⟩,⟨⟨Z575,Z3456,Z575,Z575⟩,⟨(R u121 Z1258 121),Z4008,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u6 Z1920 6),Z2623⟩,⟨⟨(R u71 Z717 71),Z3627,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u84 Z1421 84),Z4126,(R u84 Z1421 84),(R u84 Z1421 84)⟩,Z2136,Z2757⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u128 Z2894 128),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u84 Z982 84),Z3827,(R u84 Z982 84),(R u84 Z982 84)⟩,(R u32 Z1598 32),Z2336⟩,⟨⟨Z475,Z3328,Z475,Z475⟩,⟨Z1105,Z3944,Z1105,Z1105⟩,(R u100 Z1832 100),(R u57 Z2502 57)⟩,⟨⟨(R Z604 u5 5),Z3519,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1297,Z4028,Z1297,Z1297⟩,Z1952,(R u100 Z2676 100)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3672,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,⟨Z1457,(R Z4150 u60 60),Z1457,Z1457⟩,Z2170,Z2790⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
