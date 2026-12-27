import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 835670) (lf 286725) (lf 286725)) (lf 102815948431523) (lf 14832738501) (lf 8523735103)) (node (lf 1695903) (lf 103915996881045) (lf 122060556427466) (lf 3178861)) (node (lf 119309428007061) (lf 103916399665309) (lf 141302345490649) (lf 15704580202)) (node (lf 123708011454621) (lf 125907571876035) (lf 130307900350669) (lf 128654135607336))) (node (node (node (lf 172037) (lf 128657893703776) (lf 172037) (lf 172037)) (lf 7315234853) (lf 14966972615) (lf 3227907)) (node (lf 10403094675) (lf 66524816023605) (lf 68725987057693) (lf 11275378728)) (node (lf 120409073901723) (lf 35738356244511) (lf 129757943210180) (lf 12885426193)) (node (lf 29140078370853) (lf 47834058006599) (lf 61030076833871) (lf 105565599039546))) (node (node (node (lf 79790579942186610048679940) (lf 15704457322) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4228243495) (lf 8855446076609772716176) (lf 3326223)) (node (lf 117108257235091) (lf 106115288604825) (lf 139103322218701) (lf 835589)) (node (lf 10805813397) (lf 35738221944865) (lf 66527500509225) (lf 15704342545)) (node (lf 8412490009117514285188) (lf 128107668971721) (lf 141303419314385) (lf 119859653066816))) (node (node (lf 1679493) (lf 106114751783085) (lf 52232641372183) (lf 3277119)) (node (lf 10256777031044682629126) (lf 33539064504365) (lf 52232909938719) (lf 11274616839)) (node (lf 12819095707) (lf 4765294659) (lf 1071986469458493610) (lf 10201382936)) (node (lf 3837174991453258285064) (lf 129207314768067) (lf 876603) (lf 16107765832)))) (node (node (node (node (lf 1204357) (lf 16912449622) (lf 1204357) (lf 1204357)) (lf 129204361715875) (lf 1695823) (lf 141304224686305)) (node (lf 139273) (lf 101167217803412) (lf 122060489179290) (lf 3285391)) (node (lf 7969822190145161576584) (lf 106115557138605) (lf 9445746397716005191840) (lf 16912449543)) (node (lf 8265006124671624773776) (lf 117111747322053) (lf 139104396091621) (lf 102266661453876))) (node (node (node (lf 1220741) (lf 15033417824) (lf 1220741) (lf 1220741)) (lf 12684992683) (lf 1712209) (lf 3227913)) (node (lf 29138736029715) (lf 35737953443865) (lf 123709890978005) (lf 12483338298)) (node (lf 981886983952629915) (lf 11732696719070832476190) (lf 61029808136231) (lf 14227767313)) (node (lf 88253503491431971867082756) (lf 98530627489893313900199942) (lf 13503584176538449985582) (lf 119859250413626))) (node (node (node (lf 7379382255801213173892) (lf 16913399932) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819243183) (lf 6174711828) (lf 3162391)) (node (lf 99516339658901) (lf 105016045559963) (lf 8265136760400524181660) (lf 1966085)) (node (lf 14832345237) (lf 292766964886405152) (lf 132506789159081) (lf 983057)) (node (lf 56628003266595) (lf 8560262138234951729288) (lf 8892402629997261095088) (lf 128655746220096))) (node (node (lf 918828892453732484) (lf 106114751766697) (lf 123709622493385) (lf 3227973)) (node (lf 711652314142883974) (lf 35738221977629) (lf 123710025195679) (lf 12886007872)) (node (lf 14966841503) (lf 13624729795) (lf 68726792478821) (lf 138548666662936)) (node (lf 128104447402149) (lf 7315497035) (lf 8389500989) (lf 14227783764)))) (node (node (node (node (lf 1335431) (lf 14630568026) (lf 1335431) (lf 1335431)) (lf 1053937981860438178) (lf 6375989319) (lf 141304157569248)) (node (lf 1187977) (lf 1564857) (lf 53332555816989) (lf 3219847)) (node (lf 87421711769747) (lf 139101174472861) (lf 1876069) (lf 10200743953)) (node (lf 11208532131) (lf 7822338331541218279556) (lf 139104396091565) (lf 12080300084))) (node (node (node (lf 188423) (lf 138553766936676) (lf 188423) (lf 188423)) (lf 15906250925) (lf 114912858317001) (lf 3260685)) (node (lf 29139004497941) (lf 12953526453) (lf 121510733455565) (lf 14227767301)) (node (lf 4093878293) (lf 12953575599) (lf 1908841) (lf 14630469649)) (node (lf 99517413499043) (lf 468418346611163204) (lf 131957436268718) (lf 128655343566906))) (node (node (node (lf 630801) (lf 16912466044) (lf 630801) (lf 630801)) (lf 16040452263) (lf 119311307415701) (lf 3227941)) (node (lf 6641530511650192507012) (lf 104466222637210) (lf 69825498701915) (lf 16912449541)) (node (lf 4228112407) (lf 141300197744801) (lf 131957033337000) (lf 1032209)) (node (lf 11745435815) (lf 120410416455883) (lf 1040509) (lf 12885934144))) (node (node (lf 9961593105864873607174) (lf 7084346957107568115856) (lf 123159866671304) (lf 3195211)) (node (lf 252219172996694036) (lf 95507501207548606221221916) (lf 53332690051153) (lf 1106006)) (node (lf 35736342732825) (lf 55531042021443) (lf 68726792429613) (lf 105564391079976)) (node (lf 6789194545579406164104) (lf 6241755205) (lf 141304224522429) (lf 14227914836)))) (node (node (node (node (lf 1597603) (lf 138553095848026) (lf 1597603) (lf 1597603)) (lf 3288703013) (lf 14966989007) (lf 3162371)) (node (lf 1204243) (lf 104465954029718) (lf 53332555767885) (lf 1187973)) (node (lf 120407060603027) (lf 9298023808194401632412) (lf 59380406452260) (lf 12080021521)) (node (lf 1351717) (lf 8412670172896167501956) (lf 9298226494919463764140) (lf 128654940913716))) (node (node (node (lf 1237127) (lf 983142) (lf 1237127) (lf 1237127)) (lf 8707709976289488486564) (lf 132505178579145) (lf 3211535)) (node (lf 83417800140907063963435012) (lf 12953526425) (lf 139103053766813) (lf 14630821978)) (node (lf 10805813403) (lf 864796144299262110) (lf 66527500755017) (lf 15301640209)) (node (lf 125905692598437) (lf 128106595147973) (lf 132507192074417) (lf 12483280954))) (node (node (lf 1417361) (lf 35737416622121) (lf 120960776315028) (lf 3195179)) (node (lf 47830433718291) (lf 1548349) (lf 69825498701903) (lf 1187847)) (node (lf 10805829783) (lf 9445602264933595480224) (lf 130307900137643) (lf 102264782405656)) (node (lf 22542605918217) (lf 129207314784459) (lf 1040491) (lf 123158724870216))) (node (node (lf 1302663) (lf 30789882642452) (lf 122610379350219) (lf 3195229)) (node (lf 119307817394327) (lf 106115557187757) (lf 53332622835744) (lf 15301927012)) (node (lf 123705863954585) (lf 55531042086981) (lf 139104396091627) (lf 119858042454056)) (node (lf 25841543503907) (lf 14832738507) (lf 140754468700348) (lf 14228111444))))) (node (node (node (node (node (lf 286739) (lf 15704342614) (lf 286739) (lf 286739)) (lf 129204227498147) (lf 15906480325) (lf 8523604031)) (node (lf 1695919) (lf 846777897163456660) (lf 122060556427418) (lf 3195245)) (node (lf 6789122479188201341064) (lf 139100906021045) (lf 123710025113761) (lf 1966087)) (node (lf 123708011454617) (lf 117111747289283) (lf 130307900350637) (lf 11275272232))) (node (node (node (lf 303109) (lf 16107962464) (lf 303109) (lf 303109)) (lf 7315365933) (lf 16040714439) (lf 3350935)) (node (lf 10403111059) (lf 31339638497305) (lf 68725718556701) (lf 12080021509)) (node (lf 120409073868947) (lf 69823350956091) (lf 129757943210148) (lf 12886089792)) (node (lf 55528357437477) (lf 56630687899719) (lf 61030076833839) (lf 109963645616186))) (node (node (node (lf 79791760533807327459983364) (lf 138554169589866) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7449468967) (lf 1744981) (lf 3178773)) (node (lf 99516339626131) (lf 864792845361676440) (lf 139103322218653) (lf 1089638)) (node (lf 12684894365) (lf 292768064666533936) (lf 132506789388489) (lf 15704662122)) (node (lf 1368103) (lf 8560262142083443769540) (lf 141303419314353) (lf 123158187999296))) (node (node (lf 1417373) (lf 106114751783081) (lf 6308945990) (lf 3309887)) (node (lf 10268893331) (lf 33539064504349) (lf 69825364418639) (lf 11275395112)) (node (lf 14966579355) (lf 40686628405315) (lf 129758144315562) (lf 128653061865496)) (node (lf 3837174995301750325256) (lf 981897982156300482) (lf 745531) (lf 13422755912)))) (node (node (node (node (lf 1335429) (lf 1032278) (lf 1335429) (lf 1335429)) (lf 129205167055019) (lf 5436465223) (lf 141304224686273)) (node (lf 270353) (lf 103366241058964) (lf 1810525) (lf 3342703)) (node (lf 7969822190145161560200) (lf 106115557138589) (lf 9445746397716005126304) (lf 16912539772)) (node (lf 1335331) (lf 125907840344261) (lf 132507057823949) (lf 105565196386356))) (node (node (node (lf 1351813) (lf 15301656676) (lf 1351813) (lf 1351813)) (lf 15906218155) (lf 53331750412361) (lf 3178765)) (node (lf 46730922074131) (lf 66524816023593) (lf 123709890977997) (lf 12885426181)) (node (lf 1286173) (lf 12953575611) (lf 60480119693382) (lf 14228267092)) (node (lf 95119098552483) (lf 113812943986883) (lf 132507192090831) (lf 123157785346106))) (node (node (node (lf 7379454313395251101828) (lf 1966206) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12819226795) (lf 5704810516) (lf 3211543)) (node (lf 117108525703317) (lf 103916399583387) (lf 9298167940976408625308) (lf 1966213)) (node (lf 14832607389) (lf 141300197744829) (lf 131957033566408) (lf 1187960)) (node (lf 10846892702916925472774) (lf 8560262142083443769480) (lf 9445818464107209818288) (lf 16107700288))) (node (node (lf 253969) (lf 132503030833321) (lf 123709622493337) (lf 3162439)) (node (lf 1253401) (lf 68723839311925) (lf 123160269275294) (lf 13422878792)) (node (lf 1318945) (lf 111063963566275) (lf 59930565189709) (lf 10201579544)) (node (lf 128104984289447) (lf 5436448837) (lf 68726725247036) (lf 119860995244116)))) (node (node (node (node (lf 1597575) (lf 128657491050586) (lf 1597575) (lf 1597575)) (lf 1053944579064430763) (lf 7449731143) (lf 141304157569216)) (node (lf 1319057) (lf 1515687) (lf 51133398294605) (lf 1089543)) (node (lf 102815008792731) (lf 139100905971885) (lf 59380608049220) (lf 10201735192)) (node (lf 11476967587) (lf 8412634141899923931268) (lf 139104127590605) (lf 119858847760436))) (node (node (node (lf 319495) (lf 15301853284) (lf 319495) (lf 319495)) (lf 12684992677) (lf 123709085573321) (lf 3293453)) (node (lf 46731190542357) (lf 12416622761) (lf 139103053766869) (lf 14228168788)) (node (lf 6241361941) (lf 12953575583) (lf 66527500755045) (lf 14630920282)) (node (lf 125905692565667) (lf 468414498119122952) (lf 131957436039342) (lf 16107651130))) (node (node (lf 630813) (lf 16040583343) (lf 121510330671253) (lf 3211559)) (node (lf 7822122132367603810436) (lf 855787295844155546) (lf 53332690001999) (lf 16912523388)) (node (lf 6375596055) (lf 7121298999747529801888) (lf 1925227) (lf 1187966)) (node (lf 11745419427) (lf 129206509478091) (lf 1024107) (lf 116561655005256))) (node (node (lf 1302673) (lf 1482805) (lf 123159866671256) (lf 3178833)) (node (lf 252215324504653832) (lf 95509714830349899919622172) (lf 53332622934096) (lf 14630838362)) (node (lf 53328528777241) (lf 46734412161093) (lf 13429720636300764741676) (lf 109962437656616)) (node (lf 8560118005452542083208) (lf 7315497029) (lf 139104127525053) (lf 128657088397396)))) (node (node (node (node (lf 873787397950718084) (lf 14630764634) (lf 873787397950718084) (lf 873787397950718084)) (lf 4094042157) (lf 13893198023) (lf 3187075)) (node (lf 1543675923) (lf 1515577) (lf 68725987057749) (lf 10200743941)) (node (lf 120409073885339) (lf 9298023808193998979228) (lf 130307766132933) (lf 12080783412)) (node (lf 29139809902627) (lf 1630279) (lf 9298240007367613317292) (lf 16107601972))) (node (node (node (lf 1368199) (lf 16912449638) (lf 1368199) (lf 1368199)) (lf 3288719399) (lf 132506252353741) (lf 3244303)) (node (lf 83418980732527781374738436) (lf 12416524441) (lf 123709890928845) (lf 15033475168)) (node (lf 10537361557) (lf 1581121) (lf 66527500754985) (lf 15302008932)) (node (lf 125906229469349) (lf 128107132035269) (lf 141303419347177) (lf 109964048269376))) (node (node (lf 1679505) (lf 35737416605737) (lf 118761551593620) (lf 3309873)) (node (lf 47830836387863) (lf 35738222026805) (lf 69825498701855) (lf 1105937)) (node (lf 12819112095) (lf 9445602264933327044768) (lf 131407411765419) (lf 105563317338136)) (node (lf 26940786663433) (lf 120410416439491) (lf 1040475) (lf 125357748158536))) (node (node (lf 1433735) (lf 270246767524872212) (lf 122610379350171) (lf 3277149)) (node (lf 88520954912905) (lf 106115557187741) (lf 53332488618016) (lf 835591)) (node (lf 123708011454623) (lf 97926090784102505085681668) (lf 132507057873101) (lf 123156577386536)) (node (lf 10994736881380318609451) (lf 15906480331) (lf 139104060407996) (lf 14630469718))))) (node (node (node (node (node (lf 548899) (lf 1966166) (lf 548899) (lf 548899)) (lf 129205167038635) (lf 15906611405) (lf 69826438225983)) (node (lf 927837191354318982) (lf 103366442524836) (lf 999920078253801626) (lf 3309933)) (node (lf 7969714099905612644488) (lf 139100906021037) (lf 9445746397716005191888) (lf 1966215)) (node (lf 7084274890716363292816) (lf 125907840311491) (lf 139104127639757) (lf 138549740404776))) (node (node (node (lf 565253) (lf 15033368672) (lf 565253) (lf 565253)) (lf 11879686315) (lf 16040845519) (lf 3178761)) (node (lf 84672462880915) (lf 66524279119913) (lf 105181121531399715726917660) (lf 12080685108)) (node (lf 837756402579759250) (lf 69823350956079) (lf 127558718357668) (lf 13422362641)) (node (lf 55528894308389) (lf 56630687883331) (lf 69826438291535) (lf 116560715481146))) (node (node (node (lf 79791760605864921497911300) (lf 15704506474) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449600047) (lf 51132995510293) (lf 3195157)) (node (lf 117108525670547) (lf 1531963) (lf 139103053717709) (lf 15704342533)) (node (lf 14832378013) (lf 292768064666533920) (lf 132506789388457) (lf 1966097)) (node (lf 56627600613411) (lf 7969930299079227113608) (lf 141303419117745) (lf 125357211287616))) (node (node (lf 1679517) (lf 132503030849705) (lf 6308945942) (lf 3350935)) (node (lf 10671562903) (lf 68723570860085) (lf 69825364418591) (lf 12080701492)) (node (lf 12819095703) (lf 13356277955) (lf 130857655943338) (lf 16107372568)) (node (lf 3837174995301750308872) (lf 1053955576194228418) (lf 2072701) (lf 138551887888456)))) (node (node (node (node (lf 1597573) (lf 123159932829786) (lf 1597573) (lf 1597573)) (lf 129205167022243) (lf 6376005711) (lf 141304224555201)) (node (lf 401425) (lf 846777897163456660) (lf 53332555817045) (lf 3252619)) (node (lf 1269787) (lf 139101174472885) (lf 9445746397715736690848) (lf 1032199)) (node (lf 2617548835) (lf 125908377215173) (lf 132507057823917) (lf 109963242962996))) (node (node (node (lf 1613957) (lf 128658162139236) (lf 1613957) (lf 1613957)) (lf 11879686309) (lf 53331750395977) (lf 3195149)) (node (lf 46731190509587) (lf 66524816023577) (lf 139103322218715) (lf 12885991488)) (node (lf 2214830101) (lf 106115691405487) (lf 60480119693350) (lf 704529)) (node (lf 99517145063587) (lf 113263053914246) (lf 132507192090799) (lf 125356808634426))) (node (node (node (lf 237585) (lf 16912449656) (lf 237585) (lf 237585)) (lf 16040452267) (lf 50583239688212) (lf 3277079)) (node (lf 117110136316053) (lf 105015911211163) (lf 1826911) (lf 983045)) (node (lf 8117414157133615939732) (lf 106115691389105) (lf 131957033566376) (lf 16912449553)) (node (lf 96218610196643) (lf 8560262142083443753096) (lf 9445818464106941382832) (lf 12885884992))) (node (node (lf 385041) (lf 132504104607917) (lf 119311307448473) (lf 3211591)) (node (lf 13745439023113) (lf 68723839311917) (lf 122610177917086) (lf 14228185172)) (node (lf 35736342749209) (lf 1613893) (lf 59930565189677) (lf 98967321215016)) (node (lf 128104984289445) (lf 6241787981) (lf 141304224653533) (lf 123159530176596)))) (node (node (node (node (lf 1335443) (lf 16107913306) (lf 1335443) (lf 1335443)) (lf 1053944579064422562) (lf 7449862223) (lf 141304157438144)) (node (lf 1450129) (lf 1564839) (lf 68725718605909) (lf 1187845)) (node (lf 120407194837147) (lf 139100905971869) (lf 59380608049188) (lf 11274616849)) (node (lf 11476983971) (lf 8412670170696942895236) (lf 139104127590573) (lf 123157382692916))) (node (node (node (lf 581639) (lf 15704342630) (lf 581639) (lf 581639)) (lf 15906218149) (lf 132505178595529) (lf 3326221)) (node (lf 46732801155093) (lf 12416622745) (lf 121510733455517) (lf 1089622)) (node (lf 6241624093) (lf 12819325103) (lf 57731273498697) (lf 15033171985)) (node (lf 125906229436579) (lf 468418346611163144) (lf 141303419363561) (lf 12483231802))) (node (node (lf 9887797121271134814212) (lf 8781505959783715651750) (lf 120960776315076) (lf 3227943)) (node (lf 7822230220957683957892) (lf 103366643761306) (lf 69825498701911) (lf 1032197)) (node (lf 6375858207) (lf 9445602264933595545776) (lf 61030211084363) (lf 92369177608216)) (node (lf 783718705347707014) (lf 120410282221763) (lf 1024091) (lf 13422477384))) (node (node (lf 1433745) (lf 32989107363876) (lf 123159866572952) (lf 3211601)) (node (lf 252219172996694024) (lf 95509714816837451367415836) (lf 53332622934048) (lf 15033491552)) (node (lf 53330676293661) (lf 55530505183301) (lf 13429788191944845393964) (lf 116559507521576)) (node (lf 8560118009301034123400) (lf 7315628109) (lf 140754468831452) (lf 16107864148)))) (node (node (node (node (lf 1089541) (lf 125359358771296) (lf 1089541) (lf 1089541)) (lf 7315267629) (lf 14966972619) (lf 3195139)) (node (lf 14295127719955) (lf 35737953542185) (lf 53332555767837) (lf 10201636888)) (node (lf 102815008776339) (lf 1564735) (lf 128108474179749) (lf 12482723857)) (node (lf 55528088969251) (lf 47833655337027) (lf 1957999) (lf 138550545711156))) (node (node (node (lf 1630343) (lf 1032294) (lf 1630343) (lf 1630343)) (lf 4228259887) (lf 132506252353737) (lf 3260687)) (node (lf 86321931657363) (lf 106115288703145) (lf 139103322218709) (lf 15301640197)) (node (lf 12684861595) (lf 35738356260897) (lf 66527500738633) (lf 835601)) (node (lf 125906229502117) (lf 128107668906181) (lf 132507057856721) (lf 116561118134336))) (node (node (lf 1286277) (lf 11215841098488869093392) (lf 120960574849172) (lf 3277117)) (node (lf 47830836371475) (lf 35738222026781) (lf 52232909938767) (lf 1187975)) (node (lf 14966595743) (lf 9445602263833815416992) (lf 130857723322570) (lf 10201251864)) (node (lf 26940786647049) (lf 129206509461699) (lf 1040443) (lf 13422608456))) (node (node (lf 1695879) (lf 103916265447589) (lf 121510733373595) (lf 3342685)) (node (lf 101715631349909) (lf 139101174472891) (lf 141302345490653) (lf 1106022)) (node (lf 106113677893785) (lf 112713432342723) (lf 132507057873069) (lf 125355600674856)) (node (lf 102816082665643) (lf 14027432133) (lf 1153060608667254972) (lf 15033172054))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 983126) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102816082649251) (lf 8707854109071898132676) (lf 69826371108926)) (node (lf 1187857) (lf 103366442524820) (lf 120960977551514) (lf 3342701)) (node (lf 7969822186296669536392) (lf 139100906021021) (lf 8302034753247350751392) (lf 1106040)) (node (lf 8264866511433774596240) (lf 125908377182403) (lf 139104127639725) (lf 11275321384))) (node (node (node (lf 1122437) (lf 138553498501216) (lf 1122437) (lf 1122437)) (lf 11611234469) (lf 8781650092566125297862) (lf 3211529)) (node (lf 1220629) (lf 66524279119897) (lf 105181121517887267174711324) (lf 12482723845)) (node (lf 981871590655615122) (lf 69823350956063) (lf 129757741613220) (lf 13422960712)) (node (lf 55528894341157) (lf 56630687948871) (lf 69826438291503) (lf 12482953274))) (node (node (node (lf 110512261243017) (lf 1966200) (lf 110512261243017) (lf 110512261243017)) (lf 11879702699) (lf 6174711876) (lf 3227925)) (node (lf 117110136283283) (lf 105016045559979) (lf 139103053717661) (lf 15704563818)) (node (lf 12684861589) (lf 292768064398032928) (lf 128108474212521) (lf 1966225)) (node (lf 56628003282983) (lf 8560226109437932765320) (lf 9445818464107210014928) (lf 12885737536))) (node (node (lf 1679533) (lf 132504104607919) (lf 5839044630) (lf 3178821)) (node (lf 10671546515) (lf 35738221977645) (lf 123710025195727) (lf 12483354682)) (node (lf 14966579351) (lf 13624713411) (lf 1941613) (lf 10201530392)) (node (lf 92919941079177) (lf 1679437) (lf 8389501021) (lf 13422805064)))) (node (node (node (node (lf 1204359) (lf 125358956118106) (lf 1204359) (lf 1204359)) (lf 837765199746654370) (lf 7449747535) (lf 141303419248833)) (node (lf 663569) (lf 12819308695) (lf 53332555817037) (lf 3187075)) (node (lf 10404369013426501156891) (lf 139101174472877) (lf 9445746396616225063072) (lf 1106046)) (node (lf 23092294615075) (lf 125908377247941) (lf 139104396091597) (lf 116560312827956))) (node (node (node (lf 73735) (lf 16107995236) (lf 73735) (lf 73735)) (lf 12685025453) (lf 12396576851988690042896) (lf 3244301)) (node (lf 46732801122323) (lf 66524279021593) (lf 123709890977949) (lf 13422862408)) (node (lf 6241394717) (lf 106115691405471) (lf 57181517430822) (lf 1187926)) (node (lf 125905424130211) (lf 1646665) (lf 131957436268750) (lf 12483084346))) (node (node (node (lf 368657) (lf 1032312) (lf 368657) (lf 368657)) (lf 12819226791) (lf 121510599237829) (lf 3162395)) (node (lf 117110136348821) (lf 104466222637226) (lf 53332690034775) (lf 1089656)) (node (lf 2214846487) (lf 141300197744825) (lf 128108407095464) (lf 16912621692)) (node (lf 11342766243) (lf 12175328519692063703115) (lf 9445818463007429755056) (lf 138551351017536))) (node (node (lf 647185) (lf 132504104607913) (lf 123709622395033) (lf 3227975)) (node (lf 18143619751945) (lf 68723570810909) (lf 1843297) (lf 704519)) (node (lf 53330676293663) (lf 46734412128323) (lf 68726792429645) (lf 102265856147496)) (node (lf 128105521225897) (lf 7315529805) (lf 141304224653501) (lf 125358553464916)))) (node (node (node (node (lf 1597587) (lf 14630715482) (lf 1597587) (lf 1597587)) (lf 1417261) (lf 14027448523) (lf 141303352131776)) (node (lf 1712273) (lf 1368215) (lf 51133398294557) (lf 1089553)) (node (lf 102814874558611) (lf 7084401006900703232156) (lf 57181383196708) (lf 11275477032)) (node (lf 93469629776035) (lf 8412670172895966150788) (lf 8855504637150434525356) (lf 12080431156))) (node (node (node (lf 1122439) (lf 1966182) (lf 1122439) (lf 1122439)) (lf 15906349229) (lf 123709085556937) (lf 3162383)) (node (lf 46732801187861) (lf 12953526441) (lf 139103053766861) (lf 14630469637)) (node (lf 3394471143134332141588) (lf 12819325087) (lf 57731273498665) (lf 15033573472)) (node (lf 99517413531813) (lf 468418346611146760) (lf 132507192074449) (lf 138550948364346))) (node (node (lf 1286289) (lf 1450033) (lf 990910679573102740) (lf 3309863)) (node (lf 1237015) (lf 104466155389082) (lf 53332690001951) (lf 1089662)) (node (lf 10805829787) (lf 9445602264933595545760) (lf 131407546245323) (lf 98966247473176)) (node (lf 1384489) (lf 129206375243971) (lf 1024059) (lf 119860189937736))) (node (node (lf 1695889) (lf 32989107363860) (lf 1794139) (lf 3342673)) (node (lf 252219172996677640) (lf 106115557187765) (lf 436900847076114464) (lf 15301640199)) (node (lf 53330676293657) (lf 55531042054213) (lf 132507057873125) (lf 11274993704)) (node (lf 8560118009301034107016) (lf 13758980293) (lf 140754468831420) (lf 138552693194836)))) (node (node (node (node (lf 73733) (lf 15033221216) (lf 73733) (lf 73733)) (lf 4094009381) (lf 16040714443) (lf 3219847)) (node (lf 10134659219) (lf 35737953542169) (lf 68725987057741) (lf 11274616837)) (node (lf 120407194820755) (lf 35738356244527) (lf 130307497435301) (lf 12483436602)) (node (lf 55528894275619) (lf 56629748359235) (lf 69826438324327) (lf 12080627764))) (node (node (node (lf 40134926082057) (lf 16108044394) (lf 40134926082057) (lf 40134926082057)) (lf 7449485359) (lf 8265082710607389065360) (lf 3293455)) (node (lf 99516071190675) (lf 101716973658265) (lf 123709890928797) (lf 15301910628)) (node (lf 14832345243) (lf 35738356162593) (lf 66527500738601) (lf 1187942)) (node (lf 6641602578041397330052) (lf 128106595131529) (lf 141303419347153) (lf 12885606464))) (node (node (lf 1417349) (lf 97318524526761) (lf 990910679573102740) (lf 3309885)) (node (lf 10256524826167014998022) (lf 68723839311931) (lf 69825364451415) (lf 10201653272)) (node (lf 10671579287) (lf 1597507) (lf 130857723322538) (lf 119856968712216)) (node (lf 3837174995301750325284) (lf 129207314800843) (lf 876635) (lf 128656283091016))) (node (node (lf 1433759) (lf 103916265447573) (lf 122610245001371) (lf 3318163)) (node (lf 119307280490633) (lf 103916399665325) (lf 123710025179345) (lf 15704342535)) (node (lf 123705863938201) (lf 117111478853827) (lf 139104127639781) (lf 11275124776)) (node (lf 129204361732267) (lf 14832771277) (lf 8523735135) (lf 15301640278))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe4601683908313024c0c441d5807607521cbc02d072d0e4e0168392873300b41cc41c1805607020dfc02b037d061e04981868c330fdc30c48cd805a23324aec177053e0d124adc047021125661ef848092af0f7c2b1495583020d724a9c5790bed254602383ca929f0f7c213494d808e042a4a5c16305a125262bd857d00d1251e10282ce8c5b18b403849458802149a319c0550cfe18ca4a1c4df08c5198633080708c3b1874003494189161202334c05506f618bc3468668927f0654167493d844e0b3a432c42f10ca01c249dc20d059d24de1cd8936830f055c09c81869273070c296493788520f1249ac38b0a4124ce2e887f692630b5c167813d10f122e62c688b88cd71a3c335492f80ca018c2cb492d8906120411b813d07f601a2495c4c7098a01a2260c4c1098601a2494c4d309f2102c231492780ca019c18b49258a6614ba483c1af0a4522c601d88b08c8b00a4016845a8c6f08bc18b462d8d1e18da30cc36707c907e6014802d08b902e639f872f0c9a12cc39584ad0e6e1d2c39d86d9010e122c299892508e603ac05c84490a562234297846708c6090c04d84d70c7902e6397839b0c9a12cc256848b0e6e249423884730e761cac04b8091120e1c8c223836d06f20f1c22487530e760e941d380eb09aa119427984f5013605bc0ba8747075e1b6404386950a9210bc38b86730cea1a3c34886190c6e18b4322800700e2015405c81c5033e07e40c749078c9a12cc39784ad09161cdc49284730e56024c048875309aa119406b8449014e241a492c72b0ea61354223836d08c6245e04b809107360e8c48b4923812e024436e807707960f341bf83ac807f00fc1d949218a861d1a48fc39b08c524762a188b48c7718ec038491b8746119a48cc0d70205193648c87328c7b01c431e86890c9a037a48cc5db0ea523de00b812311ed245e1e2872692030e6c4804915814e0db422d4913834a1452488c1a50a2d243e2b38512921b15e43a344ed80ee01cc3a984eb09da242e25689098ba21d3a483c2b9020524160538448920705dc27a428f820a0a3c08549018b3a14aa47fc53d111123f616c85fa91f712b42fc48f98c121d1a47bc3e5091123d62cf852a91e7167c29648f185620d72477c48b08b923b630485f491d7029c474c2b50511239e24585fa8ad715ac1bc851291cb029c14440b182e202c4078461d8d22187231cc63900e1238e10f8219069123863a185d90ea5237e058827691bb02d422548db85420b6c13a48d98a921d1a315c62b00a9235e305874691ab0cac1a948cf816a1122436c53d119d186e30d886c91a70e8c23148d1816a09da467c3770a2523361b383f7072d227e30588cb112a163c44f48cb8bf217dc26388ae912b0c4444a48c987f60f8a2ccc40500d2130c2cc48c788020e42455c401072d0c3e18785930b2a22aa460c30f0b22163c455c87d00d2227618885f8861f17d42fb830f10fb12e443e46ab8582060c08446a384de0d5228cc695003a03ac366851905360a9c15686a30d561b5445585dd0ba2176c2ec86a70da21adc36283030236048c14388631182034a44bc8930d79146636a8023004217742e885db0bb21a9c36886b70d8a225c01280230606227435884b30bf6159c2bf85190d79198631e86890cc123162c883130bed230e1d1852a918312cc2fd48bf85ee0a12320c2bd04de0d4a311c0710c46190245ec12309110d5e195835691770c0c2fd48b98b1601a245bc30d0bf122d61c6852091670cac16848af8b1e22ba458c24f010922be2c88068915b0e2422a464f8d1e193a455c8ad065622aa456c8ad0da2174436a48ad914a22ae35385dd0da922a6137835a914f0c0c16848a585fa0b42451c38308a922862ca8068913f13142fa489d804a0084225489b87c2122244cc4a90905225e13c86a2912b0c3c0344893804a008c28b46558d1a1952448c023004209e2447c57f0bed22361d38463082a14aa337c68d0cdd137626e83a708c5222e200806891130ddc28b43fb87f20fea43bc5250a46100c2c6806890eb08342b2487383320a2a437c86f1042176441443fb87f617d242fc85f000d21be4148877104e21cc43a820b041a081439b86f50d76176c437880d07c20f7c1ec801b010a01a409184b9110f0b440b48482910b048c2414883865e0b42440c377088d21ce43a820b040a1cdc37a86bb10e620a42e885db104e2034090811b010a218c034855d096e1094240487f880a1572439c875040a21cc39b86bb090e20a42e8882710fe12e40344867800e069c433487f896e121a43ec4b700d121d643a882890f70c1c431487590ea1cdc35d85d1104e21ec16a886f8ba2209c183886e90f7158c431830705a921d639b86bb10ea04f441485d110de209c431856290f3157c2b2823707f601a243ac7370d7621cc08d82cf10ea157c431882710ef1744414487582c21cdc37a86bb04a6021420f88290ac617442ed8827101a046c4314873901a21c62ed882890df1cdc35d85d10bb6209c406830507b201a231cc6390c3f015430f862c90db1864003486b87c2158a434c00710cf015430c868f0c55219631b868f0ce5218e2c3858500d1218617b82d090bf01c430e86910c71217631c807090b70d9c2ae48598576042242bc0cd08b52156423882f0a6620da429c029014204ec092807300d1) (ReplayFast.packedGroup 6 0x1e1c18780bb10661be407040bb8bba214405d898a8c972514325498b8bba213c187884b0c1616243e888db0332262c2f08987108a12dc325498b8c161f4446d81990b120b142f085fb108a249c325c5270a4616d42a1885b072103863e8860b109502ee2ee8787109e0a94428830f13ea182c3e882db0dea20cc05d84cd0c161f4416d82a504ee029c46d81990b121d4c36b897909661204241845d0bf60fdc09e806904520384321c5e1108903863a986d710f216d44c540bb8bba20a43c3884f10a20c3c4fa860b0fa203844c382db054a1dac221870d0daa20a440588db04ee066c05389d113e611b43f382a30176190c30d83ed873a118a151c175026613d2070c2a505b61d4438686d5120605dc46d827709f20d1437680a907da0c7c19081dd054603d4325885d125203824fac5dd109527ce259845893e30fdc24349ef8ae2187a170c107021205040c442a385460b8c17049ed88360f924f3c9e7090127ae2bb852093d3149c375856293cf058c24349e589f20fb427a49e38276028406849e18afe17ea46fc57f0a4d0b8e17188de93bf15c437449dd82ee0d124edc71b001e004c008868e93b30554269885c93af14dc28b49d5802219fa4e9c0110db5191e32380ba93a3026c232442b885613e24e7c38d08a90b86170861e861f0c3c162870e939b104c231430f861e272e2ee879e93930de431c49c78bf217dc2ca887c815b18b442e899d0892111c1bc83710c5602b430e49c5816602ac315836f0c39270e26a8464861f0c3c4c2c5dd10a10c3e4c289870bba0c3c42749c1816e02bc315862f0c3618a40e289bf803e0782187c5dd0bc221143c3830f0fa21be446d8833033215fc2fa852712e7122c1b68446861f17743c382a505c226b43a987510daa1b5c2f0830f106625cc0d285150a2e0de44cc49bd85b625724ddc089011a07924dcc23f0486077a4dbc62d0c762174315899d06de001c4dac0af08910dbe1b784469367080c2af49b185b626be0b78344935b0b8c4d5c0b704ed26164c385dd0bc21e1c42887f9108a12cc2fc85f5130a0b642bf829d0dea20ca01dc013001e00ea4d4c5771091269e2c18526934b13543f4492d8bf224b42fa49a390c617da4d0c41d0c31267e339842e9303124c4c0499d893a126430f499b854a0b824c9c499132526662ba80550d0d1bee39e86fb0c71265e0d289148a8315043ed49158a2e245413c4995838e071442f46678c5a199a4c9c42d09e526462c485c685c30b840d0c1a104e923262bf88c9125617d2464c5950bee08cc11485270abe158c1c3841f1191263e13b82d90bf9263624684488fc30e8c3f0498b8a46162442546478c8e18ba4c2c6d70ea621144c287d09313023c04584f8930b261426384c510c622542fb47338e66004c00780110ce1261e2ee85e3103526162fa85f90622218a4c1c49913030de4223497f85b209d24bec97d05560a843b6497d8ee20a943c546f985b61be24bdc5dd0bb61ea24bcc97912f6203426f87fc92f7134426a87fa92f320a440584cf103525de0ff85608833106421083ca92eb08344984973906614fc3c348b9917201a41c7852692e30934128819692df08344a4855e92db25242ae496b810610742b286f1041d25a6210841d06d5259e210839492c7258c2b4c8450ad220ca4b2c1630249258e289883292c315a4289495f80fe13aa463c02b00520a22460c07d00f213aa452c5b50b761572387c5d70ba21ee201bc091006d1c0627684b10e011c2e112855e8e0f019409247058a4e1bae0c986ea8e0311e425a86f100d11bf614482870466070237cc29d0deb069413a46f387c20daa378c55d04561592376c17705520d22375c227037d1ba60d185148dcf14cc449401b8d96006a372c6b50dd91b8e35986ea8dbf1ab437446d38da61b9a36ec6bb0dc91b6e36786e28d731b5c36f46998d8e1b72348c6af0db51a3e35286908d1b1a7434746898d861a32341c6bf0d1119fe35086828cf31aa433f46718d7219e2332c32b1149021634c867080931a5c3324037804e00da022c0270091007e044801e80830224020402f8112011200fc02f003d01060178040808b00bc022401380260212008c0110109003e007808480371c1400d46ed8de2006a375c6ed00351ba6374801a8dcf1c2c00d46e58dea006a371c70700351b7e387801a8dbb1c0400d46db8dd6006a348c6e500351a3e36f801a8d1b1bf400d46898df2006a341c6e3003519fe373801a8cf31bcc00d46718dba006a332c6db003501ee03d801a80f301e400d403d807a006a01dc03b003501f603e801a807300e400d40558cca0152038c67f00e118863448620800f1a3400346518d1a1942323c68d0c8d18a634686288cb31a4434146498d2219e231fc6910ce118d634886588c631a3c32440718c7e01c202ac63500a918be31780548c4318c402a40078c42001a14fc60b118102c614f80b0875314dc489425d811a097205dc021017506a601181a881c300c407040df8062037a0e5c03303950dee01a83a8808700941bd401f803e010a020c01f008110be047842e808b007c02248ab805a231a1d6c02d11550e5601e83ac809700b41ca4037806e012a220c097088110fe04b843e81a300a406840d38052034a06ac02901a909c604a8270830b024c0c24049806e0122074c03901d1)) (q (ReplayFast.packedGroup 6 0xd1c0ef8245033a28c21f4c6c70d7e1a5c349801d04b609640ee89c90a2d0f3e27286d682db0d8c35a86c70d7e003400580090cfe14dc446805f0d5a1a8c0e381c500c211941e7816d02aa03d40ed8346879f071c0e280610d8e1afc29b86970d26007442e8a310c9202ac224844b01e603c41bc81d902e212944f7851480c31a5c349801d00c10d8e35a86c70d7e003400580090cfe14dc44686970d26007423389250a56036c06c81c7132a21741b883630c7e144c1f48555079d03ce36386bf08960dc429b86970d26007407980f701b603640b8899503c2078c0d1825908250e5629b83a306ee00fa0fcc4a903f10a0e1f989c080bf1b5c36386bf001a002c004805d0db60ac434782b70cfe29040d282b90d1a0cec02f406181b60364518405f8d46003400580090ba217742ed82750da619c41118a5100c10176006800900161b5c02e805f072a1b2a02fc00d0012002c34486db118e1a3c35a805d0d46295436982830d42017c00d42838d8e1afc0d283a90ace25fc2fb405f8d8e1afc013802b050609bc35781f10746017a1cac60b06df174436942838a9228ea07cc5490035018652986e280bb0034005800900ba006a02fc1c31249017602f805d00c2231c18b80f880c3018407cc00b00120034015802905061a3c1b786db0d8e1afc07c86b3005a009c36b86b50d1214cc2df86bb01c21a7434883c7079a0e6c1ca896708de118c20d868d09be233c4a086708d3b1b1c35f80f90d66003400580090db61a2429986b506de009c01588ef07461a8449285c5838607ca070c6c70d7e10a421e86af06ee03822dfc0f90d66003400580090d6a1a2436b802b00520a0c347836f005a009c2e884d50d3a1b4c23188d309160e6c34885f90bf616fc1e3406186de0034005800900be0174016802700560b6446386d70d6a1a24347831b0dea16742cf86990af2157c2ae82c70416018430486bb09aa270c23188d301ae0e6c3488299078e07542e281f680c3002c004800d118e1a3c1b780f90d6601842fa85c70916105c34e83e3095a1aea37ac6c70d7e1a8c006800b00121b6c299836f004e00ac29681c303e61bd433f45e7895a17d21d9c4df08c90dbe014802b06de29c21cfc5e7088d0dbe351800d0016002429886c70d7e03e435986ad0d2600743658a050d421524357868906ee144c4448221033e112c05780b5016e0e7c1f783f506de0edc30d862500810e7e34b8693003a187c31586270c3601041cf83b2940b14c436386bf001a002c00481a511de1a244eb837913830dc436386bf034a1a5c349801d04f2068405a89c091df1b1c35f81a511111a76014802709aa233c4e184f5147a1a7207cc00d0012002c53c80f9005a00a425e845c81f30034004800b0db603e434686ad005a00a435d86b514aa1b4c5298671099e0566477890281f303e4361410b899e119207cc00b00120034221805d0052009c07c810b020e28640ac8189140a12a448cc6d30baa19c207cc6c70d7e00a4013846b08da1abc35a83a3124a070c48c805d01f206240ad82988d9f135436b46a38d461b3a539c49b088d1a8e14d802900561a8c53986ac8d470a6c014800d001600240158a7705061a3c15286a10d460cac53a46a3801a002c00486a314f3295436946a3801a002400586a3003529de006800b0012295436982fd14eb1aa42ee86d694e70a84538c2890d4929be2408a6d884a1572363c00d00160024365802d00561b1c29349199232119a535c2b3051108ee120823a94d3063413a423b84760d0a363c5770b121b1c2e986d294cf13ec206842e94cb00a40158a6386060a2a209c6970d260074297852d0826217430f8a6186f2144c52fc3f5088d125624a844883430b9c0d0421984320d0a04ec0af0139297617481750689296e10582d694b3084416a49ab85d226aa52bc4e30742118a52ac5d10dad294e016802909661172528c0b50d2e0074467844b026a0fc4527c2f30cbb188432e46a38c161a8a502c009001a002c371846b14090bc6310865d05e100be01780f2949b0bf416749b1864226c2097ca4d068a04bc0968448949b04d4525c131089129260d38a4785ce09d2522c20b0abd290e006800b0012122c24d81f90dc528ee013802b1475290629f8912947f05a40b182d2947b035c0b58102947709bc0fb4a39936a069c0cf80b7146f0de41b88868946b107424342ed8ae20bb42f54583834e14522c0c5830b0201a2519c0cd050d28c61d283a710bd28be189831500d1222e2fb85f506260c544454a2d860a0c1c4958069080617d2515c365072928a611582d4944f0b4411482d6944b055c2834a238376148a510c86f0f551b7639b8011001e1b72433c19f10cd287e208815510b90e761ce8466815302a413b4a1d8022004c01c4a1b854a1bd250cc029005a117a50bc36d08a928560478089076e1c92509c1a504f1284613685ca941f18242fc4a0d815e001a505c3b906ca0e4a504c4a908b1281e1b680a7089522862c988a0940726ec0d2873889db13b45014a05805200b435984bd08bd13b6049809709da143a501c093012e1432500c0350062119a4ffc0550ced27f6152829d0f9927ee24588fc93f30aa40bb834693ef071429649f588aa272e1b3898b87ee0e4a4a2c0bb13950c3e4f1845c8177175c05d40e187460ec205dc5dd10a2) (ReplayFast.packedGroup 6 0x48c10745cd8c9a025c04a85cd0b9215e430a48b98af217d245bc4df11a522be06d84e508c9228620a89cc8c9b193444fc74f112b17443a9464d91f21932446c3e109011936326890d11c119362fa84ad0c99222e15388d090fb182c45b487b843a0d0a43cc57911d921de09182d485df0bbc13a412d825a218e4ff842e90a719d4217471b85b209ea276c123090d016e39f8097012213b402d88d30e4e118c1cd89210795016e02d80b9121113b626a873700e601d403b84df0e66024c26680971216141a02dc4ed0e6e135439d84ed0e6e01dc03984eb0a66016c3898877142e145c38d81a50e2e118c1d1872711b2248a276c86309d9016e39d807300ee1cdc275887708b2285c075853300ea01cc03b85130ace176c399890900b2016c2fd848310a60c0c4f1487780ea01cc03b872b08c6245c1b688cd088e1234240873290d31354481471b8e36219e066845890c723e44844701879628ac1e646f58aba108c1b546d786561b5c09d88608daf0ac4143431186220782367c303059d1b2e42d898a8d8f08342b146bb85120a140a386ba8d870a1435fc2ff060201a235dc23700d11ad616882d7029608a403446b3880a052c03446af8d52130c20983950d5b0c142fb46a98bf217d418383948d0f078418a85f88ae710f42348504873f10f4307850e80bb0a84175805d136a174c13a839f1356088401783f300aa1a1c2b946a5946a120a346c7130022004c007868c8d4705d424e84f48d43051c068469d877a22aa34bc36108c50026004888a8d2700245164661801228ba32bc0091439192600488a08b0300242c046458012268a31fc0091259187600489c68077002401d45bf801222e22ccc00911911556004896e89c300244ba407b801201ea260c0091181128e004896c892b00243804079801201e201cc009007101f6004807c807b002401e4493801224aa209c00909810fa60048930879f00244a443b38012232a1cec0090b310e5600488ae86c7002444f429f80122252141c009053d0966004887c83f3002443b4069801201a20f1c00910f10786004886283bf002443d41d9829604fc1694171947211220b6c46d01a10566236810481f30fdc1f140f5855a2772079c13d024903be10a823881db089c10740b1850e05242fc40ab8566070202fc4d509e5017617585ea805f0de41b88866803b009c00e8029005d007628a86e9003900be4ca885d03be087430f4029838e26e42964027834600760ce8868801b150c00d400b833e09e2004c6c30012003400586e50d8e1afc351805f0d5a002c004800d00ba00a4159868f0db60aec34680270d6602d4030853303ae1a5c349801d111a112c1bc837706e209e40cf802f05d204bc058817101520d2406d861d047a2172017c6970d260074315861f0c36189c06c802e80c30b9c0d3827a804f0034005800900c21aec0558671004e1abc35a80e1874600b62678462804f003400580090dca0024006800b015619c402e802905761a3402f86ad00c21aec0bb802d004e133c23184f9073610a407c83c681570034005800914a629e2030c6c70d7e0034005800900ba00a436d853305661a3c15d868d03ae017c35686a30d2e1a4c00e806114321ad423486af074624942958243015619c452986d305d602a453481cb0ca6195c30e839d111a234c0a980708157234c26f86d680c300340058009095212f448c40298d6a003400580090cfe017c35686c70d7e00b401380610d7600a422180e10d1a11cc0bb83950d2202ac231893709f102ae35a80610d9e1aea014c009001a002c37180610d761ad433f805f0d5a017435186c70d7e02ac3388a530da600a415a868f0057069417582748053003400580090cfe1ab402e86a30d2e1a4c014802b0d1a0b0c0bb8a4309f60a2c48185d7081a0b6426a84d70dda0d1412c8661065102ae006800b00121aec356802d0052133c46986910c8a11b40ac868c80c30034005800900c219c405586e3001a002c004802d0052117425e85d50da502ae36386bf0d6a003400580090cfe14dc02f86ad0d46038434680ed034a067435286db111a03d407989250a5a02ac24a86d314ca178c35440ab8d8e1afc29b86970d2600740558a3104b209140f180ef068d03ce36386bf033a068c34b8693003a071c0ec885d0c5a03cc05989c50926187a076c6c70d7e003400580090cfe275c1b883790a6e038434686b500be1ab435186970d26007444680f502da14b412d80ed1372112442e84970c3d05b635a86c70d7e03d4006800b001219fc29b888d0d2e1a4c00e899501b20ecc36b40f581b603d2076c0b303c2077c07683e901eb138423240e18d8e1afc006800b001219fc29b805f0d5a017435180e080c31b1c35f800d0016002433f853700be1ab402e86a303f21acc03080e1856a1b6c3478a41034a275c444828280c31ad436386bf08ee13bc006800b001219fc29b805f0d5a1a8c34686db111a0d8c0b6852d0b3a03d406d855500c2067428a81e103be159c076825707d2112436584a301c2172c30486d281eb1b1c35f86a300be1ab4006800b001219fc29b86db09de11dc346816d04b61ad42968363111a11941e780f502e2104c2aac5a70dad096e12d81a303bd03d635a86c70d7e003400580090cfe14dc02f86ad0d461a5c349801d01e203d405980ab07d2))) (q (q (ReplayFast.packedGroup 6 0x14324bac5330a5921f60e181cf107a21f4296496f838e25b62d1852c92570044495435b84c60cc41ad496b8d4a1864243494b88ba029c13b4949896618742fa857f0c9204f40a386a5090e186422e46638b96171c12382250a8a09c2194c6630651251e0b182d70e4e08a41084941801e006a15cc2b9053113f628084fd08a924de0bb8828925b24944964931853e17f2124c2490b9523862fa88e1141d24b60b4842504a624ae00780130d712496212816904a60042328c6510c5d248e009800f00221b92490c0110035246623584bb08b1245e18188bb050e03241ca430b8b8616ec11c430986160c24034490d8906120408d83d900d1242e182894692131d8c15687c891f30ecc47088ef8bee17d4262866091db17e42fa88e18b1e1982104c209002123660e7855091af170428448d585aa058409348d1866a0042465c2fb05f201a2464c5fb118f0c1c458c30500d122be2fc85f5060e1922357c6090d5d21ee111887a8433087c10c489f8b5616b4007489590fa1df429d882a90fb14cc29f877e862320c429f878480af015c18846b380ae1aca35ac0570d691b0e02b86c28d5f015c35746a980ae1aa2004c05700111a4e02b86928cc3015c330464980ae19222c0c0570b01191602b86448c7f015c31f461d80ae18722dfc0570b7d166602b85988aab015c2aa44e180ae1382251c0570945004602b8010801f015c007401380ae004a249c0570925104e02b841287d3015c1f443cf80ae0f3a1d9c05707650e7602b839c872b015c1ca436380ae0d8a14fc057053d0a0e02b828284b3015c12c41f980ae07e2022c057008901a602b806883c7015c0f141e180ae07820efc05703bd218e13a82790a2e04c41f9862e8ea714cc0d38515044609d23a7c5330a251d2e2bc85608e8f015c25a84b100d11aee02b801313a506ee02b81bb1446149420186ba8d7f015c35f474389e60a8c431473f80ae07842af473b80ae01a412c83d509011cde02b801313a91c9e0b4894a897f116422e8469072512ee02b84bb097e01a2391c4b1090d175639188510baa206a391c5d10bb620622f9c8490163174442540ab80ae1a1c393857f0be607842c3813f02921c8c05882d50516083405547238d0e1c9c2bc871f0e451c9e39386870e3e17dc181873392f61ee2397c5630aba0934107472b80ae004400780130cf11c9e343871f130d1c8e3d985e310291c7e02b84b709721984322468780ae1a1c2fa40b180ae0c0c058864487bb00641ee82108c9b057c326471782d21c4e0b084828df7046c16a46e98b3e1e62286c1830a19173e2a485ce8dbf0594052450380ae140c0c083cf0b9514d61d185350a551b661fc83e48cbb1eb40d2876e8caf018c265464d81460492325c057001e195a2e6c147063516c602b80110026003c36943c987920f2c1fe83968b5f011c0fb425184a200ee02b803a8b0715b42c1453780ae04ec03445298b5e020c2d840278046009a017c023005d0a762bb864a834300cc4ca41938d821bea076c29d0341025e29b86e8812710944b540918a6e277a03bc035143d01d60c980ec80e7015c008800f00261b7a02dc057116100ee008803a80af14a439380570e762484048807700ea01cc02d89db01260a843a540938126193444a874f00ae1cec3a385cd0a420db404b848b088d193602b86d90e75025e03b807500e6016c4ed80570e76066428f8712812b0bf42fc40938e56197404940918122227a049c5290e4e015c45a873a812302443918747012e02542e6860b0b9d016e02d80570e7614a4393838d0cba015c39d85290e4e2484290405b80ae1cec29487271242016a048c0570e7614a4490872680b71cbc3a5872b0c9a1cdc2948727012e024c048875300b613544e1847308c6035c15a839b078e281c081471391fa09d236cc65d0a4514a63a9873f0a52234c39746958dd60b3a32ec5cd0e8d034600a80d08b9b015c39d8589113d0ec61d183b109e2234a288c0cd057e0a22215c2b30509015e02b875285eb064c0e0425d8cba0bd212dc0cd08b90636106855e81770d141a4823d04b902e60598448810f063428a40578e7e01dc03a807304b6276c326842b01761c7c38b80570e4614441d485670ba21d3c05c82fd010d10ae2ee842a8a531934463873688571c7c48480570e460bf404a8093056e235212dc25b12110fbe1b6851284b7015c3918511017221f43a3408791ae17f202bc64d0e6e1d2c39f833b00ae16742cf87430e8e17342d385a50db2021c39784d500b60fbc21584f904b603ac23a83af085e19cc457862c84b7193439b872f09aa1d2c39f853300ae16942d38747067616742cf87430b9a016c1f7842b09f213d404386950e26118c46985290e4e10bc23685490cea1cac38b825b133910ae299864d0e6e1b64043869502ea05bc316862b08c614a41d187270a921c5c12dc2ab04b50fbe326873713ca05dc389846307461c9c23689830e55026e1fa83ef09f5021626c842a80af193439b85110db2021c03a80730d2a01dc464831d06460c9c192871f0e961cbc26a84650ba213ac2ed874f0bb21ccc05c84630e86120c240812307c2021402b818b059e1b3c39f82d913b628c4150809b04ed232632687370c0e231e26a872e9183066414240598af217ea02bc07300ae016400a820d0249016603a8059010a) (ReplayFast.packedGroup 6 0xefc1dd86e5095212d422984b30e8e0dfc0ad8295010201fc54f85b313650a56308829504a60ce4198801b001e0f7c2a6848904d20adc3268107030e0d74199c2290ac50cc6101895700210a56534894082b71d1c25984a90916152419885ad0b56056c199872b00221bf44a2415b93e2056c54f828f04060a540d889450f4e1eac3d0875910d21ee2198c94f13662a7c4f8833114220d34395834b050e251254fc16502c2029403c42df85ca0b7c3c54941929e26cc4a049f186721854124c25304910d4620089cb06a20e4a4acc08102c21864244492d888e1fba383c53112c51b9646683ad06a3005c109c489027e0584092400d84261b9400683510a3a29a44968707070e1c5c4ac8a99153525665348885121a120c03e82050592157c11c85b90b6524b64f08305060e0b1c03483f70ac51c1e372835114d20034109870702d22a644968381153524b638381690dca29a4546855d084a1b2c49647078dca0d440068213111a221438347138d7e0a2a1a8c00d13e20d4438b800d0e262a7c54c86e5042625641bf8a9b86de1ae24acc9cb090e0b342b147138e2e00343728213111a221424182c90bf61ae403d807d0d9717442d84351801a1b9410988cd06a213b424086cb0aba24b4212801306de158c16385fa8d97094c42d807a801b1b943658a69001a1c5c1c78aa30d9600341c382130e2e1b9453489590126003c389872a92b329a42418959024a19e409e85fb0e27175c369400d8dca1b2c53482130e2605a40498013001e003454d4aa394760ce2389c6e50d9629a4109888d1536150c389801b12b325640074a9b951a2a6c1c847078902003454646cb8e2e2a7c36585fb0bea0d2c19c46cb953e084c37287070e2e2a84551800f0d4a109451788d90d952a8e10986e50e0e1c5c551837f154b1c3c3694aa39396121c09280630e5d1b2e365855c9543120424189cb145e236254fca690dc92a7613b87888e0f23341a88a730e0e024c2404707919a1c1c2434a9b80ce1cba539c2530ab91b9632186e513e317ec1648305060e27c403446e5842629cc32186e5070e25ac0918a858da6174c34c46e5842629cc3218a97150a0cd437285430702006c54cc00f083a13b2372c4cd06da1b9400984e714622872372ca8d09da1b92148c38505221b0a372c6e50d22234c3444a97910a29ec2404a9594ca212a511c8410fc620e45118806807f1f9c3c3883d101600fc3b54a938fbe1e0441a8803007e1d8a548ca8310952a3e49585dd0e552a361fb836707212a2e4c287b695131ed42ee884e950f0c24145403f874600fa34dc5190d352a16040861906a12a0e2ee87b2950325143dc4105820a0b0a539ca7312d60b242fd8a5294ff18542e5854a94f718641b3807c94e729cc38b8a550bf625ac2fa8a2f069627cc1de89cb0902140453d833894fb19743c446e98dd21e5a37ec2b10df929ee04184ea94f313fc28085ca940b29d45024a77857e0a1a53ac3bb07fa10fa539c643119a29d45294a318bb21f7c51888348e0f004c0078707072d03ce07985fa8c87190c2ee85d90f61190e32187b8945f0284517424f87760ff41cc4213849e084c38b88d0869f06c411c424f84261c5c008824b00b6093c28e8196849f29a403f824f003200544b58125145e019446c8392849f084c00c834f14e614741278011024205a4242861907b208341c8855f0a8616ca127c24f040e065a539c34f04262334539816911a129d62fd82c9090d29ce242812111a129962ec883e94a72774529434f8426299428e834f0c3229a4008816914d21c4c0084a718e1e17743db4a6984a6092c2af434f869e29c40b48a6894e3121408a8a698022016c125819694cb00641cb88cd00ca0d3a52ac70f14a7210c4284a518c1e172a515ca1f109d0d3e1a7835182d20584242434f802a28aa109c34f06a2084c1de8081002a1a9422c8a2f82760492109c081069e020c00a8a2f0a3a294420e84250aba084a528c9590102020c00a82138d4a049403182130529290e4a287b2945f02041a78019002a0e4c03281250d4923661de845886a30d3c041808100320db451788d907a2105c20e8391077a150c19c8a3b139a14141a88506947b041c084814101a928b63f988f30fe123661a78a2f0102020c19c851d06da28b424084e7084a157446c838b139a28ee14f85fa94730c2451ac2b10509236600c839111b2065c0338212945b02041a78a2f003200542a18a2d072128c64698802945f0d3c04088cd002a00641cb8a2d80ca28ae0928486869f1a94166834f0a3a0a52511c3a311e90d3e35282c90bf60db42988a23083a1b1c4b1434d869e0d342e54a238d4a0b24298848107be0db42fd89639086258a50fc5d91081258e4b18850908727742ec8842943b274c4284a198bb221bc3e4879912ba1d8a503ca070f3d285e2e8883a941f145c4194a078f0e2444419427184e2281630a85ca93ff0a1414582b501a527be428880909aa209a4e2c9c50ffd200640f84d51001277e425880509aa208a3f0c7e1106d27762e889d58ba621124e6c9cd1091274e4148a730ff127363fa8a7310450a5614a81969393201c26a8824938f17ec2fa82fd0c2d271626a881c93830a1414582bf01a526e6183806893471744495499580d2262e1ec84a28df71afc37d497f82ca057c16b450d8c1e)) (q (ReplayFast.packedGroup 6 0x122c1b680090ca2185a308c5d70c21194654380a7089a1fd227fc83d0fce20a41d8c7f910160ec422344858c86012c54584850a8a2a42242c5f50bf6121428e85510b6a1824452855f07ee2a3411486610b7e04f424189450f461ebc26688d30f4d12162a18a90877f00ec325829882bf059c0af8484873f140427f86630abd0e4e065845886bb0f7c537426184c208e21a8c3df14d90d3e3d584d50f4d0b7e3cf82a10fa10a3e4d185b085130f7c273848084db157c128835d0b6509363f887e911a61f4a0ffc9890e6906a632881a88267112c0998446809707fc147804b049a02044f3861907b2272c2fd829f077a0eec2fa861709d22894241424d83fe0a3c0258643049a09b42fd85f515420b6428084e71412029c55b814707b2272c0348661077e08bc11982290a9a1cfc12881f10536212c2ee8a9c84db190c0ff828f072e23340328067090e1cdc092424d8c8607fc147804b0a9609341c485f51476185a126c28f1569089624d881e842715741268562841f074412a41ff80960d4208fc1ab032d028e0db82848097003408f828f03fe1a342a4806507ee012c1c38487156e17ec1b189650146216c49341ff8c86153c1de811f051e22e414185fb0b6a083c1c489f30cc2051c18b82290e7d047e321800d06da047c0ff8401075a114c3a382130d1a09b455e8309044a16d41588354844b2af44d986fc83ff047c321836d03fe279c1ec88cd13961a341de82250b72156c16f8abd0512116216fc17b073d0a2606780c7061201a41a78078844b190c0ff89e713960ef41ec868d119a0db443e848308b213a455e80cf018e1eda0ffc64303fe1a342a4806500ce0fdc559838683ff190c38586430a9e0eec1de811f041e0e242af8459156e0f7c1048ab903fe0894113872b14a228e44a242098412157a107c8cd0ab9047e321836d041e10041d684530e8e084c1c9868d0776281416f811f08fa156c55e828900f2039c05242898362065c1498288823f296403c811f091229e60b380a494b3080c2b142df8c2a0b7a502c61505be1c2e2d58aba85bf1c2c2e5420f8c860b7c346854900ca019c1fb804b070e121c55b89e712ca005444f8561041e1164041826514f22812138c9e707b201fc43e848302ce13a40528a5904e121f608a811f0f6f296403442df8c86153c1de8531156a0e2422c8ab705be2a942ce855b0b6a1edc2748aab018e1304067887d00d11ede1c4853109061edc29b80a100f22aac43ec1b1032e070c43e852d107121f60e1887d0a5a1eba43ec5dd10fa20ca552c36d156213a45528abd928a1eb43b78a7d13ae1eba16fc6430a9e0ef455a8459156e0f7c1c482df157716b4538892a85bf157c5528209157207fc16f85b0957301a410780c500f52a9606780c700d226cc5524ab7890221a42434ab5872e2334032806709022ace24389650e6f005439742df801e1cdc39586bb13b61a0c16f8a1a9563120c5508537014229664d9807892c7202441d88d30fc925662ee87b490d3058c517485b8a9e0acc53581e905311ede1de83bb0a09113e3d683230f890e1e4e583930802120214ac7b706461f3a148c1a50f390a3e25983ac842712a41d64093906e167c41f4073899a1222006c093001a084c42d8259095a0c1430e80730656185a039c07301260a5422782130a3a003442d84b9095a0e1c1c0801709160db42988545050600dc0c4829108e20354147896310d1216e0398093052a294a166c33514b1084e039821312b20dfc2a5429586ce158c534885b059a12240b4829492b30034109848b06da0d2a109c07306ce024c00682130e8e29d400682130966294a109c07306ce024c006821304b2256453ac2050ac52566006848b06da29ca109c09300e60d9c1098489059a21ac5294869888e1fe2383c4270025084e039836d02d21c1c534885b0b56004a039c093001a100410984b30e8e01cc3468aa914a51a362a285490725092640184d5104101ce03982490425113e0b48958849315341c6855080e7024c195800d042612cc049845310d20e342548747096a113c245836d0a6218541248037066e0624147803f12c608142b183df12461a3403949638bb22a4a124c08314ea0922434c09306560034200839307760efc10987470966114c25a84a9089e024c245836d0a621854124833703120a3c4b182050ac60f7c491807312561a3636e88690d192abe2b183df13452a9e28b868284270034049840106da0eb44558543042612bc0348aa9154d2ab6100801a955329a4102855f0ac60f7c2d94aa7891629ce2238a7284270eb41b68212939b111c3714957859a1222109c32b0c2e27340adc259060a1872049c00d0c8629a40ad80190426024c0b4801282b700340ad84a9154d1a7621284ea82b700340ad848b06da22ac2a18956889f113c34e4aa78c86056c0068aa709662a2e55485d715152aae4a28aa98e1e1eda553c51d08020db445585470a86122c3728a39069a185c38f84ca8427005c1f08212954712bc0344a738fe627c62ec87f892af212c2ee86109283111c3fb434d82920d32372c9450c23111c3d2435d832e01ea1a8c8490bae1eca1a6c14b05150d2e22387f4852b1094009415b8c8600340ad847914e605a414a8747095205a4198809309d50a561d680190126004a0adc643001a10045058351077a) (q (ReplayFast.packedGroup 6 0x7f4167404b807e0eb4245836d0982098201bc03f075a122c1b6834b075a00fc1c884ad01e6012c1c084710802147400c836704b2005c25c827109120494040807f01de055c326800d0a8a00dc0ea82990772035408243b98cc227fa077c283053e154437e826901dd0e46079803f075a122c1b682618c222502079c4510a3a0eb4138803f0802122c00684c104b212e425683050c3a185c079839107720eec1df8529077a0e041b688f704c10e465468391088229d41b285290912109c0908012898300fc200800d098201a408d86b4877b0ef421344c1801a00fc1df8a5284c31304090826100f1130600889cc88a314741d68271007e10042a18a8d07220d94244813f024201a422883050c3a17042da81fd061511461d68543151a00fc2008271091204fc0348a7514a50ff640487e5118620ea1dfc3bd14e907f60fe8706875b00fc2598747075a294c1b38a7515150eb601f84b3001a012c1d68a530e8e158c1dec47d144d0eb62598747040a294a1aac8cb05a509c601f835504b209c423d800d144e190a1aac27114a50a3623d8a270e8d09c61388019007e11e4200836d10d60d441098247051a0d5439780630452132c37e837d914a17da1aac48b040a096450e85d112810a36138803f096621ac3a38205151509c601f847b0802003435a804a84c3080416b424789ce13a400941eb859e091c1aa40f3919607ac034403f807e0d9c0798480832f235c28340f3807e0d9c00b819704c2121c4f380f2841f0994107426d85620a32130c03f032e0d9c0228a54832f065c01f836704c2121c08d826d06fa09c42a5439f8f1e06943ba4271807e0d9c0cb804513ce0db4298826106fa0e0c13886af09d50d7632a81ca84e313342738a3109fd098601f8367090e046c130819684db0e14130c8b10bf507ae0fe826083d320ac3ed88d30ffd074e0fe81e90471065e01f836714a601164f3835d0426004a01fc03f009600340e98045073e09b2022c00d009600fc0e9827104da011434683f709da121c16585610b6a1ae42fa836e808b09b4006804b007e074c1388197008a153c1dd81ea84e31b1c23f815e83d70db412883f7118e094423f82d7040a082c2ad806905f6051c0f58271153109b601f804b001a24ec0e9804b001a17ec136419783a600fc025800d06ba065c2a28387073f09441fb820784a211fc0af82d7040a082c0348147003629e454c41978a3a074c01f804b001a081c4f0826d041a24fc0cb426d84da13b454d43878dfa09b623f82d0840f074c01f804b001a081c2a1825107ee11fc546815f04a211fc16b826d040a059c03c8069028e0292136c25108fe0b5c102820b0ab601a454c82fb028e13041cf845884a3121c1658562840f074c01f804b001a15441de83bb0716231c1ae86fd08fe057c1ae82d7040a01a417d8143028e184c28784c114f213aa0e9c03f009600342408483121a0fdc1ef820503a61a34167820502422214119826c83a7074c022803f009624341028483024212041ef800d06da0b3c442823303d613844b8801083d71a3c34186890cfe06944eb41d3807e012c24083df0906048448682050abe094428e8207110a07bc369807b155d00fe0e981eb099a00fc2a48a31052d07360e68254852f1f9c41e8293899a234c405403f807e0114298836d140e1764416879912221e02148c77f0b3e1e020f5c04b052200341c38201059e0c1452941d394a617ec006804b007e0a4414989a113ce121c52985290a9a0b2c4e384e7002207340f581d2852715341c38201030f073c08f403f809601141b685310a3a0a4400a83ad0a8a150c01b8a530d5e17ec16c8305060e16fc54684870596065c0e1847105260a5c51e803f14462a4c4798a2d030e1e5a1d6c04b0522147452989c70bf60c141c384e709d2074a1c3c48109060fdc08d80688523012c54b89a109da1a642ec86b8840f012c48683050bf507be100819683d307a412a41ed85221e120f5c1ed04a9061e445876082bf083416b4045809600340af80450802114c3a380e98d7e24f438940458096057c1b68045077a114407489cb09da14c42a78187033206b4553418794d6153a074c51d071e1c4a022c38702be116406380cf009622ec006836d0a620eb433183f709021304025815f0a620db400688bb10ce116406780c7070e0eb433183f709021c8c0c38389008a153c4f383fd077e06b4103842501d207ac320828503de29fa0f5c54f05ee09fc53f81eb0531198e35f8069059e0804102872b0d050eb61df851d071e16fc35f83ac877f1f4c1c787b6870f057c02588bb001a116439b80c710ce216c33189cb0a9e01141c389e709ce081c03d82b3077d081e0d68011040e073413282cf04fe07c2331c459018e033c1c4866290b71cdc06380cf0fa7152c1c487b78d7e01a455682ce8e6f031c067838f0cc71afc03483ad859e08141008a8482bf012c006815f08020eb445586bf0a860b4409186628e571a644b086d282bf012c006815f1176294c27686c71535074e008820703a6065a385c6c700fa1bf62ae82130b65198e28e838b0d7e1c4c16782d1155a14da0afc3f7119a1afc28e82cf05a21c4c0918537040a080453d40e982be03a2328c08312bd12160408a2e844b089441d404b809614742428a8b096622ac2a38543095a290c25684b30802) (ReplayFast.packedGroup 6 0xd451c8720806b02340458035068d09c621e860f04e215f4508427180d20604138452986120cac36b82cf0777081403440498af60f642558406806b0234045831d06460d2438e82d9059e24ec16882050246074c4468048805314c401988930aa614742e8879d0fee07b415283ad148200a428b85a507e60eec2728808806700d4019852e8a3b1c641528a028a1b074c486450b807e0924213850989c2271227fc259121913862568878898311bc286447187b2101a213c5d110610e663378004849300fc1cc85d90492109c52984b311f216ec2ee88bb0f610416234810488a314c41b6890f0019109e3c08835105a1b1437f874104e61fcc52985e507820a0c41087c90556177435187b1084e181c2d285a708a20ff4220445186f2126453944418c3e09744d7885c884f0c0c18e86cf114e046c09189ff05eb089c17a42498bb20e6452983c104910ff643d8096843b0aac26d84d90c0a0c944fb83d50c76025c0d1821d044618a40f286ed003d0f5626d80ac800b00140e2837b0a5d0f161bc856f0a250f06256860911c10efe3bb84d50ef50e6601f853114a617942ec87410dfe1b1441688350f321e0452081a5054a159c006851707320fcc3f983b90f92182c1de8217133609643d882fd0bf90ef615285750d0a18cc05b8278875b0694152851706e229044fb875307590ee60d282a50a2e29041f98029077216941dd832710f615d434289ab0c650eee152862d0d021d4c2ba43b9834a0a9428b8371148227dc07683ad90c6283413c4399896611742fd80a70e350e5e05b82e904f50e460ab813903090e1e44c843d08d212a42b981970b76055c09c800d030a0f1407d845683230aac1568754807f00fc0c8884a86bf031c22e434b869606f412c89e0869708cc2bf81b50cc20f6439740c38bba1e9201fc1911506030c01f81910afe29920c8c0c306be162401f81910696149c0de81b504b21cbc4f083d90cc10d2e0618589007e190a172c7c309aa1efa0c8c0c30b1200fc1af86430b12149c0c885f50c3a08cc12c40c381860e1c425420788da215a071c0e30071030e103835f0a860d2c2bb8387107a1f9c1728527037a06d439783d907c201a435c81190186029406b891b10150b9642887b90a8a15dc1af879f05ca149c42787870f3e0a940cc8274859b033c1664387840e29c21afc51b00190d2e1038a5484ab27544284207840e17ca10ac2f904560b3a103c03f0aee294a0ecc49b105106fe3a3848282b71f941d18808807f00340ec803f0a4e0df40ad8191069606fc12c89e1060e01a41ec84ed0e1506fe1198aa9077e27820c8c5450b6a1bac2af415b82b617d201fc191007e212a0d9c33711a106862ec88028323299401fc1d90a8a0034293837d0dd600fc0d081b3032209642fa85fb0b8216d42e1830700d2101c1e88255040d068629881d90d5e1514006852706fa1e7c2a187e710521e1c41e86eb037e08cc2fd861d10ee122c25985c10b6a1ae43fc89b5042a25a40d04215842a095619b8335125506861af86d50ea210241ed8427073614bc40581a109ae234a01fc545001a0764293837d0dd61abc01f81b3032209642fa85fb0b8216d42e1830700d2101c1e882070592120c0b484ea849f28c42ec8248840f0b5c12a8121002100fe2a281d9001a149c1be86eb037e08cc2fd8877040e093c51f847b12d2004c19a803e86fb22ec0de8258840f00340ec85270d5e150c2a28531037e08cc2fd861d0b8216d4103824f8bb21a62103c1bf04661bac1038215049e0c2e23e82d4849f0cd401b4215837e08cc34a420787b6109c1cd8a31100223d412441d994a608540ec83510dfa11e41f0820714d205a454c8920840f0d4437e83e108f20f64103838683b3003410a8a530a4e0d2c127870b06160f641ef820d0366157c48680690b6629a40ec424f82460a3c4428489155229a41ec83df00d2093c007430b801a0c2a1a5c3e106d6157421186fc86170c2c1ef86f500f90c2e37e83e100350b363a3845c8573120c240811b07aa01a2147c123110a289c16884890e8e074c0a5827d87f2132a0b6c74708ba05b422a427183a6098628583c10a11085600685450a86294c10a883d0fce0a4c0c781fd125609840c781fd04e224aa01fc6eb007e06fa10ac21514a607f42a2800d051e149c0da81d5057205a40b3872704fa0a6215cc1fd031e1b2a147c1fd031e1c142b1847f0d9605a416b42618a4e06f4130424f82ca093a138c52702421bac13881bf066e057a138c23305a9097e00786ba842b294c00682150a4e06f412f82618242243424483d9066e1ad212fc1fd031e0a3a127c1490149085652985430a8a003429885270dd6157c2ce85d107f907f62d68a4483a712ac551418f87be16ac2ae412586560ae2082c4a908a903ce0cd81c5031d03be033865681ab0d344ff404b859a0b4201fc23305a500de0098121091100361d6803f09160db41a583ad006e233401f8401072e09c40258489002e12e4006812500fe12b412c848b01aa21ac114837c81ab0e642a4839700320db429882150dca0024330830b0332145c496400d875a00dc466803f08020e5c138804b091209641278a0b001a0c1453a812101aa153429484270026097c0e940d5875a00dc466803f08020e5c138804b0912048412c8305049e282c00685f70b6a))))) (q (q (q (ReplayFast.packedGroup 6 0x12241ef82490da601e44d14249851e1b7c00741ed849207b426542498236052c16a422587c2063c0fe8036844701944ca41ed87b2158a0eac6fb00d1047e077888d110a047c3ee87f1044a220208fc20506de26cc08f859d1271050626680290a921434266820510d60504442818706dd065e0fe80108283122c2e887e511021fda097c23910ee06640d588ff0d2100a60a0812f0af200a4515412f805204bc50f41858d4613cc30f840b0cea00ca097c02912b200fc2a780290282003419f812f033a05a419a818f04bd04be0148141007e153c006833f025e06720a0c029025904be19b833504be0f7c2d589570ac104b62e8884c807b16941d3852a80672174217816f09ed00a601f8249006600a42bc8426805300cc01f854f049200a401e812d096613840bd8059061104b601f8033084d027e3a3890c806700fc2a78249005200f401984b306c615e445c800d0bf605ec22a845d0c1211b44f182c30d42120c3528015013e13ac328871703aa0a62019c03f0a9e0924014803d0a6200cc09685670afa16ec2de83cf0e8e05040c2812f0efe244c3cb412f807e153c0c289450ace14c40f6819708a204ba0f6c78914821dba0cbc11b05f622ca0c2c747059a033c46c414188d2143c0a08a08825b285c1248029025a0034019803f0a9e00f4298812f067629c42ee85d10da21d343c285290f3a07b41528a4113ae1d4c13c827507e604c4527414f91960cac0a741359196053a097c5530ba21844368874d0f0a1f3c272812f0f3a07b4185412f8f0a1f3c155874d0e121b441398295040e1da4481817713ca0d1409a812e825b003401f81050a9d00f62bd83d908720e242588406806700fc2a78249005213340198398806b085c034403388d212a444c8573032e0a2444685bb0b6a183c09c8157001a0e1c0c2820908ae030401e40298492154c01f854f00521cf4360877f10561fc450b85e50af2003419f84e1103e17744c187af025a1e5c0d282a5148209d411183bc805300a401f82490a9e0ebc29880350af2003419f80330d7a1ce43f784e1103a17743d680ad00b3231c02c40ad8916111c27983eb05ca02b2184c9450f5900ce2bc800d067e14c427080330eea1dec2ee89830ede04b43b6830905061dc2184c7150dc21a7c2bc85e50aa61a8c15087530c661a142ba874f0a2a00bc05789b513f609da019c4e10af2003419f85e50aa60ebc29885dd00661ca435887a5025a1e3c1cf830906172904155827501da275c17483f3133104b62bc866102f602ac12c85b5040a0c2c3a540338c2215e42a98893130607fc019812d091602b427982e58b4a0706205852a825b17940bd82e5112625f43c58753034a0ef452040ad8916096422484f509e6085c096403389ca00cc4c188930bba17942a982ab07721a8c097831d0c020c9c0e0852b091602b41acc40b09e50cfe2bc83d9087212dc20342e58c1624c2136c439080d07060bd8789033b053c48589b882f719842fd40ad8c5a1894155848b04b213d44818217067e007c056819d03c900d601f842709c600a401a81ff126605ec01a803f0492153c53885d10c221f3c228898304da0a6c152879d0a520cac17b80671276070445f426d8aa60b9417b852900ce15ec1ec8439080e1b1c24581c10892029c13642e58da21e740f683a90ea60ef2138c065131505ee01a8029007e09242a7853108a207fc49984e50066224c155833b0aa60ebc2e8861107721e743518983025e0c9c30082950a5615ec1ec8439080e122c279840b10c904be2ee860707fa16942204035807e09242a7843d009200d415582a5025e13a42738270825f174421e80490f9e05ec3ce4035849200fc2a7843d009214c401a84e909ce0874097827194e217443e785b10c1e232c2d68267065a140c1ac421d8ba21d32097c9330066224c2a98a710ba20ee42d8879d04161afc19a82ce806b00fc124854f005200d409789330a6200cc449843d009217443e7817b04e21e742ce83ac829f0b44167811b077500d621e80490a6200d428e412f92660cec2988033112610f40248553025e024410e83fc825f14c42ee833b09ca00cc449843d0092154c2e883b90f3a0a5430385a51012167c232812f04ba187c1a2814f10b9087614a83b90f3900a601f82490a9e142c01484e1100213841df84e1043a0aac14182e4843b138410e84c086130a0c3de409b82ee026c27d83eb0e9d08762708579043a023c045808d0e6a0a0c27d8721091623f41a4421d8a62139401984e10af20ebc18481a313ae0dc410e861309aa136426d863b0cde0dec2ff852a843b025c01988930bca154c1dc887b043a16e43ca430989c20c22309c2830f850c2629883af061218462ee8a208b730c7419187ab117616ce4858258805300a450b40498af6003402440298052138e2e88784805300a41cc44c1934a1fb21eac42f09f50e662e889ee86131394019889309aa136426d83d5073218ea014c03f0a9e10f428584cd049214c42288029009213042e884e502f61f3c14a82ab09c505ee307830904e216e42d585ad0b6205ec47844e5838e169c2964295863a0a5435f82cf12760b4410281c10a6e0a2a271c03311260ff440484e30fee20242cf84e5025e18e22cfc7f706f225042a8c3f50a25130621e803505560abc39084c10e2100d629889bb0332) (ReplayFast.packedGroup 6 0x221435c88c70b1e0034181803f090605b4240863f05960b24090854f07a216d42e181cd12550436463858f060e0c1439d8259110a1ae40c3884f06060b7c3e882090d5e20a206ac09f021a07640138099845e17e2013c0290f7220a43e8803f106620f44278531091612cc12c87f9042e0924013856b01aa14c438686d50ea20ebc2a48787055625bc0c2824d02ea0b7427d809906890936315861f0c5a19d40b783d484931fe43dc87d10f3e0b6c1384027909e085c3dc85e50fa220f401380d584be153a013c8290a621fe424588330e1a1b543a883af0a921e1c155802706f2026c507844d0ed6066447540278916009c351817505ba13ec1a2840d063e02661908864804f122c31986850aea111c28a83710332009c04c80d483b3027c086802910521f44427883d007e076400e803305be08241d9822f8b7617ea104c53110661fe400281ef0a921f9c1bb83b083df1e7c4198787140e04de0d2844504f100164228531106615ac3cf85830e1a1b543a88004821b182447d4033917616ec354401d805221143e8803f106620f4427870d0daa1d44298848b096612dc12c84b9095a1fe410b88290ad604343cf82df000b26d444087e70a921e1c50381a512de0dc40c283970c56187c00e866b0c3619d401984d70009043629880290ff200fc419856b042e0b142f2827303de043416882d5063a089c361829b068a05dc15a876a821b00a441e803f10660b143fc8217109e14c42b5827303de043409181370412153a09bc2730a62085c162870d0daa1d441d785490f0e0aac4b78185045e05d409b8345014e0c74074422f8c56187c220862d0cea055401941858b4214ac208818483df1b543a88a4b04b907662bc827d04b209342da85f6813f00a401f8833107a214412a870f10a20b642e98845109e076404f857d046608bc17f82250f3e0b7c166884f10a2174c422809f0afa089403384a90c2a09dc13a80a7034a1e1c2a4829509120f7c21f85cb0b3a16b44ba892b0492070c0f78078852b11f40918a590d71076642882d90ba6211442787f9052a0c2c2b382370bd614340ec430b90a2174c422888d059b221435c820d0406048419b82d6852b214416c85d3108a122c0a583cf044a09c435f83f90d8e22f435c42718f3e0b7c44082750fce06942a4878684ab00a4428870f007e00a4138827d0052095213ec885111a1ae4106893b05aa058408d83cf040509c642887d11066213c29882550bae1ee424588510e1a1b543a882710ace15f41e7809f02921fe402e851510e61e7a138c271044a09f410182950d720f7c45e427d824209f40df82b9840a0b5213ec12105a20b540b2820d0d720294244814904f90a56101892b0d72082c43b4271895e074c1e7824d040a16ac2d6892b02420b52126c205044a26cc43b86b8849712b4354412f84960b4208fc0130db901661e785ad12ed00a602c8029023e15242668a30823f0164321811f007e00a42a48059025e221424184810c7e04842dd85b50b8617ec18288c705960b2415c83d10bb21a640e6801084470ddc50a412f891612cc09781338bb220b2097c12f0bb222043f9412f8bb21f7a02cc11f025e016409941e98af200340bd86870b8211c202cc05912b104ce014812f023e256414a84fe825f0dbc08f8029007e04bc09980590bba1eb202cc579001a07a402c806500ce11c42db899483d3096423c8a74826715240f48579001a04cc2fd85f508ba17042da814708e201a4114855e8267154c2f2854904461774353871d0f461e941bb88ff0266111c185886c844707a41cc81ff049a0e6430885311126154c2f28983061209c4303831d044616d445c4223833a242c11142718b3a09c42bc819d0aba05a41f0820305990c26440886d1112127418442cd82d20b3434843998af2182402488c70bf907a62bc848b04b212cc23c8a75073d04be1b7811f0052152401f812f03d10e1e2ee87ae825f14c42a483990aa61794270889303fe1774308812f0f461e941bb886d11fe264c1c3412f8a920e64097439f8bba1e8c44087a486df047c1b784e113910a561358579044a0c1414a436f807e047c014836f0a1106ae12c84b703550dbe266836f073315e400684b3090612042fd888d0bea11741ec85b50a6e21f41828a2e86df0dbc270880086df14c42a985e50a92224c270836f025a17fc30888c30fd20ddc47f886d13060e1e099830886df1f5426a87d886170fd4184c221133106ae330825e825f15e411284ff060a09ac10281ab025e21dc37142e58bba1e22166c33515310b0e1f081ed023612d4243411f823e00a42a485d112c504b604780890e5a0e8c1da40498876012208fc11f02590a56102887703561b6a08fc11f14a50a2617f80a284bf06dc2154209836e2702101c18f002216b4104411f823e29c20f6c3e106d6240425141ab8356080c11c404180820eda0cbc3e10de1047e266803f0052152408f85670afa027c2e888310fca21b43fb411f807e047c213418787b21b1a0a0c3d9029201a208fc0290a92047c0a084cd013e08140c384cd013e09ac1028067044a0dbc091828f10ee122417c83df0c2a10fc2e58337113d050626682250952226414488850242065c1b7411f8a6200a42a484cd0282047c48684cd044a07b4106820b04be132c1ec848902460dba12fc1490236)) (q (ReplayFast.packedGroup 6 0xc942d38606838315dc0c741ab8afe14842918a8d030f084c03a8562830b0e6c21483c282fb06642e240d3814204ec069416d9006270c410414d880a166a09bc3770fcd04b60cc88e4824b1ba43cf410d8b2612dc2fa402f816e00ba082c41f07c903c641081770ec50356189825e815b0fc42a840a983c608a418c409787b221fa02bc3cf031d012639e812d0e4901162b6809680871ebc3d388d30f4500761f08044800b001400e884a807f0814056886b0d7100be057802e803b00fc002882f000a0074423403383be17e2013c515005e144a00ec005106e00145328027000a007401980490086159c0f0879b0a62015c228874f015211744f1814709061a9424384eb0ab228fc54140a98ace1d9428a81a7054e1c0c364874503c204ac2f287f515060de401782c503be18cc05485f90cbe185c19d82f2804f001401f854b003a00cc021856703c204ac3cd84ef0bca14c423b87450d921c0c22885150e9e04140d387f506f200bc02a80271369015e12c858714c9010e0028a65001a00fc002854b00ae010c1ec80d508e1010e01f80050a9600740068057147603c402185fa81e3185c2fa4057803a12cc24580490066001402b40ad840a21da02bc79b0eca233c3fa4049800a211c0028837000a00fc2a6854b003a00cc0248a65015a0a7c02b84b707b2003420380d588621bf2056c0d50a6202b44ef880508ca177406b87b30a5a070c09240ad81aa208c3cd87030d921d141d785310b4a169c078846d0fea277c40280ad1306270c2fd856703c214543a7812b034e00bc30f80dd10b903c62d385a501aa208c160804701e217ec0f0817d021a0422078c7030e8a0ebc24584b30fea03c4086c0d713862012078c1070212029c0b5844d09ea13ec1bc84db10c903561608047095a18340c1846f0d56098427384e906b6192a024c0050092299204fc46d08a902460e781f08093001442380910092007401f80050a96114406a8617013e17d206ac043013f077c54140438086231c54140918092007400280910133185c2fc4091809200cc00e80050bca14c441b879b00ba17ec2b385150e9e069c541817f02561b243a284ef08ee046c0a680a701961fd41bc8029089101760f085fa80930074002825900920c145414049800a0074256861709721912019c01d00660c3401f80050a9a0af429880490bf6159c4608514809312dc08682588067007401f80050a9a012430b8033035617e402cc3030c8501260028a65007e14c4002854d0a960074256804900ca05ec2b380590332145202cc3150855012625681e1001a17ec25686870cc217bc021c43708e100ce38f8686805706dc034402980aa009e33e84a4803b17cc002c029107a00142a487e70526027a002c02b050600a401f884f013e00ac2a7804910520ebc3c384cd106620f438687510a621f441558451000a110c259845d0132115405382d9101611b43b5817701ea1bb44f284f901ee03c40a8823d03ba076c28b852d0d2e103c3338042800b00fc014802b009200145408185005600fc014883302da009a002c0290fa200fc427802b0a9e01244148787055614c43fc8833107a11442f286d50ea200743cf8a07034a29041f980050aa600cc1de831d07f9001642787870a620aac0f7800480670cfc0ce401d8056027c181803304b211e400e859114e901263c3883300920a0c3e8404987821e7c30486f904961ee2015c02b0052027c2a48296805700a4428870f007e153c1d780290f0e214404f84cd1066213c36a87510a6200ac024882900b2110c02e879f034a0a94520856f0ae2145c405869705de19a202ec833107a14c417b8727039a11441af84eb083a10944ee82c310ea1ae202cc09f007e00a4419883d109e14c43fc849b08a2174c42280590f3e0a940ec405985ee1c9c02c811b02460f3c0f682030d71016617b88b2809300ac014803f0a9e214404f84e709d2183c21e892b00b21e1c419883d00920ea43cf405984ce159c2b485ad14a1012627384e912560cb417b82b103d500ae01f854f075e00a43c38851013e1334419883d109e1b543a885310fa20aac2288091009220a402e80590ed6081c015879e80b3240c0bb849f0942016427c405d899a1b543a887f9078a126c35184f300b3187c33a842f081e0702024c7d110a2041427384e9125614c43fc89dd0092017435f805880bb20cc3c3884f05561c3436a87510f3e281c09b805c80b3012410582d503aa11fc08d8058813f027c141802901aa1c3c428410d836e28e206ac02910a2027c06a89dd110a09f444688cb0d7215ec0c340d58052214404f80d50ff21d1c4ee82f90afa0814112810c81ab122c01480d50f3e214401f8833109e076415287870a9222043f341d99066213c3cf88810fce15243c38a41034a17a413a41cd907a14c425a874708a2174c42282c3079e0814086c29505a9035604f82f70052214406a827d13a90356014809f10a2174c42282f7065614a4459893b080a048c11286b8813f00a401f8833013e0354086816d05b2213c0e6879f05be286c13b8787014e114422e85310a921f9c2f286d50ea21fe4321855309c220a412484990611073606a809f005200fc419810d02da06160f4864282db213c24584b3096e1984124410d81aa027c014803f107a043404f80d5060e0c1439d802904b2) (q (ReplayFast.packedGroup 6 0x213c36a870d0ea2159c05883cf106604ac2268515088e049c1bc821f05e2067c22b44518bca17544ee870f08a2212c1e784b505f7046c17d8440894b0f3c4254451893611441ec83df1196127c00744518d8e1142250c069097622b2126c6c7049911f63a7883c88f31cd4045808f0e5a116e26a84f8871b0e34234845a88af26d422380b7146d0a4e14988510916115c425870f13ba07f40e0892b066e0484147815f099a11e414683530ff2202c4e9844908c60db4053839b06d6029222bc29315160a4c52984af03a60a54102847d07be115c16b4293800a096414984b312e61fe224fc1211105126e196821309230f6409a425b839e096a23fc0cf0c9111c62228276806700cc2fa41158296051c08a83e1014910de119814700d1061621b838b0799020e223836d09e60614231407583b215fc0c3852101f20e2c1c0808300ea0b3a22bc3d108a70cdc0074451849a29d43a342cf8abe158c20f83e281b70b3c19b8335001d036606d80d910bd04b60968516889b14cc41e4441888204bc2418487083a003a220c121110d0d9626a87d086270e8c3dd41cf89260c4c24981bd0516124c0de84c70c92114c2934107808e073c21e846f040e0f341b280bf01c6041a121c52f048614aa21fc2b5146510ee307826f087a173a218c42108361202205c36d12d10f0630483c08583060c30782c0829b136c0a6439788160e5c343442f9516190c3dc842f0862179c4bd44318af21eca217c5dd14e218243d942b1814e029213cc0af04f1044601c81110149049e24d85ea818f04741584079818e01e208bc11700f104460888078823b047403c40bd817a01e2060c0c100f102fe05f80788247048c03c4017802e049a00ac015024d109e023885887670ecc4144119823201e2058c5770162109a215c15f124a21d2213c57f135106ce1ef81b2844f060c2378506833b052424984b3018e089c0ce440d819a23a20efc40b060a077c24985f4881717e42638644880f051c1198281062d0ff63e485d90fa10fe63cc85d90f3d0fd645784930b2a1ab209dc399108a177c40d40a5814a01e2073c13f05a100e6073803881430c0c53182d5014204ec0ce42558a86095210ac40503d208521f8c30d0c1a17f2131c5f904c617da1c2c79109aa1e7a08fc0c9056a0a1a004c11f0afe1a1c447800902960e121bec59506f90f762d585ad001d0f562af841f0ac50f4619a8a5a867302040418338842b0b4410a813f00d103160628078878b2234442807880fb083416a407b865e003a03cc07900fa01ec0074115822a121a17fc18308de0bfa1ddc46f008e0f121dbc0cd06e311ac1df4131833e000c00582750262191a144c2b30512124c45d434d8bba1f42160c2c111510c2e2a388b484a317e42618644836b115422c84030a6d067618188d50d9d047e18185f70bf2223c3248595027e0d340da804a80370c2c22340118afe27a2007c92b0d96004c008800f0036067408f80130022003c2ee83b6833b17641b8800f0022004c2ed8671033a2a3c365859d09de0eec27584fe833b1b2c1ea80130022003c54786070bb6176418e867106e206740328585096e0f6412883d087ab135449143d18b6601721e2c43d0a920f2a1e0c4bd11710efe25e8458877b11a425e89ce8777018c102873e8773182c4a943b78d5e19e21d9c7f909362142199c1e902960cca1d8c1e90296149c199c40106ce0ccc034424d803a0932078c0f10f910eb63ae87fd12061efa1d4ca270b9a0b421d2c4bd0591055e0a1815703110e7e46382d0873317642ed88128147028c034437b833209ea0b9c49102e50d861b0837a872f07a4477412d825a112a1a9c16709d5098e20284c880b7020c03f826303ea016c1a941cf835a073c0f943858b02149c0de81b50e5e0fe403441378ff204dc419437d837a148a1b8c013001e004434c436f8ee20abc3ad4271824209c21afc58d0b9108be117844686b70e9c269846286930ddc47f844b03320cfe0538a6283f307e40dc8068806300c431e4159808e0562132c2bb008e099218cc71914061c5218ac0470e010bfe160895a813f027c17f430b87e20fac2794309837a269a17fc30f09050bbe177883485e71a2c2d442ef90061f7c29a882c859b192403485fb0466148a165c26b03ee08d42e442c98d2617e2161c53d0a7e1dca15ec71305fe089c16a42b180fe084610882d6852f080416a41fd8aee07f214ac2050b02158a149c525046a1482147c03702420a3c0af8078806f01fc040803685071b1437f87410c7109f635e86f70e7218e2132c26503a207d2097c12f05a909c624486d9090509a611b831a84cf0e14290426187be121a12fc09700d109562c58934849b13b435c424b88720f1a124c6bf0d860a1c0de80c900d100362bf837d0a4e00342914211944e084211ec3a50a55043630e810d118d05ce0b984f4829b05bc27c403787c200da077c0ef029908be0178274844b175c4c24209936a009a0eec26903720772103c46f087a254205bc0b7093a11220b8c0b708910086010817083df05a40f74203929216620f8c609118a104c476417193121d0a012c02502e107be03f894681d3019c07441ed854229720f5c08307b903e61b380f883d308dc35941dd858216ba0edc321135d0236045808d069107662bf852283ab135c0b784f4839b) (ReplayFast.packedGroup 6 0x2a430b85791176122c22440e9860619842c28642814303a41608819023e124c146813b033a081405040e98582206408f8493098a131c146813b01d20af410281e102c2005c167411f8582206408f88bb0519047e40a82c105f22062035c45d00d60e3c28f817a810f0474429400b8a660a84005819f010e1d4c151851707e6088a051c661023e028a0f2c16f00c20d1200fc881024e007c1a081e483d7019c249838f02ab17ec16c894a82a31a8c01340e7902e0bc429981550ef102560f5832b102a0b0440c815103d600a430582fd04c6039c04a41eb92f6206a0a8c2c102a220620aac30b101d05461b1881480c305440aa846480530b040f58818804b26ac530824d0052112401282250a2a0b9c1114029888a0184014424d888e145c0d38028818b09340624079849a01e20f5c815130e1abc3d4407584a605a4212800e80a3082c1028075001e0f4c0f5805085f315e409d407b865a01ea179c8a300f10bc640b853b10210bae40b85331021027e26689790e8e027a062c45508b20e24062806885cb01c419442cd8a72230a161c45908aa032c1c782cc84b70e3c12d419183220dba160c5e50ba90ade038865a843314cc43d82190a2905e615b8560821305e40728108856f0f7c00742af86ce1482152c3d1001d0a364c3873284ff176c425422d854a284a0fac1f3045a07d20aec41906a613ac0ae810884fb060c179427186ba064a137c185133d01e603c845884bb17b41c981e0845f101c293422785ca1e7a10dc347018f086c10e403788da117a00cc019018e00dc1f089e70e8e081453a8237147d00660638019024201fc19b8210837f048403f8a2705a2084408a831a818f048406381bf066e289a0cac84f106625d441e40c7818e05a40b3828d0376279a063c08104e205a414689e707ca019409082d7018e0654393812112d611740b38169044e09fc14c4227824225ac22a845d02ce05a40688101053106ee09082d1144e0f640af811500d106c60918486817f08cc0d882b5017d03660dd8116811f061408b4049811e012406c4209811e01241044131809204c20d4c04903510896024808f045d00c60248030844701244cc402f8092023c0174029809200a2013c049011e009a10ec04904b90096024808f004901de0248076842b01244ce41ff811e01244db41dd811e01244ec4007811e001a0ddc08f0c3506d6047804910b9064e04780490c750616024808f0c59060e04780490c4501c6047804900e106060248620829f01243194055809201520a4c0490c5d0476024861e822f0124315411387ba128a086c7c306ca1efa083c2c30a821df207bc549078502fe05f8286815302ac1cc408f94021bba046c1e3041a02a2045c119014902261c2879480eb0834102811d02260f5c034406f8102036a024c0490e9101b617e83b880d7073c22e838f0cc20a2a02dc2fd012a08542fb4051822e01a2027c3fb118d01263a280490e4201d438c810d011a0b6c38e82eb0e9a1abc0ff404d845606d2024c72d0092060439a4049809201d438c810d0112022c0268711032603dc05380b5071a1ca2026c72d0092023c38a804d0e4a1cf429c83a3029d01360c182b708de151c17f8047129a0774072818500d2051c0a4805b001e10cc20c82268093013c028806b00da01bc026827d0ea206ec39a81070e7a0cac38e85d70e9a18340478715056e14cc3a2826f0092163c1ca829f12a90126047871508760122083c21d00ea1c640868745011e1c54044808b05821c4407b80b506c61ca203ac08f0e2a0acc03a810703fd01d603a81ff8e6a06ee3968181931213543a840758e22023c38a82b3021a022404580f7014e0a1c08682d90e8a060403a410d8ea2043423c41938e4a064c024410d821a1c4415382ad0e321c843a28181811e1c543a881810439064e29c873c8303183c13781ff061a06dc478841303020e541f8410d8e8a0a6c083871905421c84047871505820cac0c94107811e1c54086810704461ce40dd85310091041e0478715020e15243a24107811e1c54083874484471ca4392853d044504360668511036e2462047c72d0ea2022c047810d08b61cd2086c749021a0aac39082af0e22060c152871905361d14307819305ee0d5a0c9c2f10ea104363a88745043a043438c822500d601b4027806f009a01440c980890e9214ec4dd819901160a1414582b5014e03dc38841ff861a28d2086c06b00da013c037804d00a2064c3a4853b03ae022c047827306321624086860b0c121c8439a808d05b217ec24584fa821b1d4417c87350bba1c74086873109a207fa17cc7510d5e0bc62ee871c85d70bac046424d86fe1152112c2d9061a01d60468720801b0764006837d0afe14840c3807507ee2a34249817a801b00341a541fd8452104a0a7c089011e0ed2093ca6709e900fe2f2870f13ba1754093814f044a07f4363824d007e074a112c5e50e1e277409384a5029f175425782fa807f0be401f413587c2007453a81d2824f11443fc85e5044a2774387833b1052212c1d98127029e111c1b68449014e212c42785d5026a20cc22681fd0d8e093441e84cb012e16741ee852b065e04841478167043f0e6c37980a483fb0f6446580690936127c198803e826b0a4c0e081fd049a24ac1ec832f0269053e2f289dd0e1e1754032814e824f)))) (q (q (ReplayFast.packedGroup 6 0x152413282270bb600a423280d7004315e40c7800f066e04840dd85b3090d00762bc80470a9207644f58255035e0e0446381f901c617ec05e8145020500663ce884d05421f3a009c5490629001652985d5151600140098123041a00642b281b307d10066545800502420072009ca8b000a048408d83e10026120400c801d87ba17ca00cc19704bd004e5458005023611ec00e83cf0be500160098005015a17441f084871136133454582d106660dac48f880a8027001405685d107c2121c245889b151601d40b48565092a082c3fc80130816111a002ca8b0162006416882d500fa08142208039000a174401f8020807305a40b2848902820292010ca8b00320b54102807d0882074c437874709160b4409785d105261fe43e88833088e0ddc1bc844905da029c0528165001e10241ef8073004100660588a8b0032174401f8039151602c40738a8b0032174401f808d078a09841e8800f02d2059c0df408d8032174454580b1007e023416c80a103d2031c10280a70ac202941ef897f0549023600c85d1109e023401f82de811b02c454582f700731afc18083d9011a025c0d84019803202c454580390d7e0c041ec8723011a06c43fb848b091200142248167056100660588a8b11960f6443a8018807302c454583d101ce00e40528147075209a4163833702f100e654580b101ce0f4401c800f000a0982073c8750366057a058ca8b01620f7c2ad855705ae29a422940c784ee1e7a058c489151602c4212842b0362122c0e9874706a6029405380e70ba211243fc40b1840a0b5411b8562815b0f840568486800b212454580ad016215541e78123000a291400740b19516052c09f812f000a003a056ca8b07c202b440483e11516226c26680b102d20b44199891f06d502c644d8a8b018e065c24a81d3016213aa063c69d03a6091c09a8205046e094c16940ad82360484089884880332a2c00c80ef015a031a077c261090e01ec24840c78fee2a2c06380ef00f6001442440ef9516213443082d10f3a0b6444580e30ed1031e54583e1113602c40b3807b01de004a00cca8b018e02b400c848b01cd03be1058213080a0d5200cc0c710122a2c052889b016201ec1688333003102c644d800509ce0d4405880ee81cf24143fb40c79516213424383d907c2029422080a705b2232c35f87cf0f3a015e15082768033133410f8462800b17544288843109a1b4420485ab03820f7c13080051062122424583110f0a1334273882709e6015c0c784950256159c3fb851510da29840d18086800b214442185d5151600641ee80c7001e0f7c07b800509ce1222002ca8b0baa00641ee80c7001e0f7c43a80f704c22024426883b038220c429989ef01ce0e6c0ad8435129e119406b818f092a159c1f7800481ef046c02b40e7901227bc231401990760cdc00c8121051e0b440af8a27099a13a40b381bb022a20244f3806908020ffc2318005800a0e6c0ad86f301ee0f1c05280ff08e5031e1058335041d03160e785f881671ef424687c2815b12c43a388cb057102860a5831a812b0814056407189260312014c13b058220640508793012a1f0440b8029130e1ea41508071101e15fc0598617138e223c16c88c704ea10040cc88de816704ec04a87c1102e02843c989870f5201c440782c1103215fc15080b305b2231c13a825503d606640ec88df08022a3445288ae816704ec05089870f5201c440780b3040a0b0440c857f111e278424584930fd60a7422386eb06da151429040b38582206409d857f01421e4c40b80950f820a8401485630abe107c07c88df0a42066413a82d9111e16d430b4071902a205c04a87c101421e4c1608819023e01c43eb813b005220344c387a90af2031c1f38983118e1fac2fd848b092602cc07380950f8200a4406846d12f2240c3af40e781421e4c1608819102e02543e082a1027615e448a80e7102102ce09d80a10f26261c3d48205058220642bc8199034a02ca08fc2a11491031e03887d70052203404a87c1102e02843c982a10582206c04285d90d6e088c08b814f1482196c063811f029a0c9c19e818512521fea0a6c029101a02543e0881701421e4c150881b010a1adc08b811f02aa021c0a6818482ab206c014880d09b2181c45087fa823f206c01480950f8220444bc81cc818f1de42a480a10f26205c04a87c1054200a44068275017606640bb875f008e031c1a18257057607da063c0950f8200a4406816f10360c941758185102200f43fd408585d2297413b8603054501c640d85d902760b0440c80a10f2602543e08817005220344c387a905421adc05487eb03be185c2bc808506da0dd40aa8493018e085c03840c7827602543e08817005220340508793130e1ea416088190d6e206c2ec80a90fd60a840ef86170af202141b68155092608142f8853d0a2a29040cc80b38ef202b61358238810b025401482c10d6e205c40687c101421e4c40d85d90a7a0a8428b8513034e01c4056842d00be1fea038c2230aea29740ba8685064e0c940428070815302dc4c1886d11fe088411140a18052203405087eb05822064146813b012a206c05486170af222ec24587c1023e0c0c143829b088e11244c382730d6e0acc15a87790ebe05dc059890309f6180c1f589f9018e0d1208fc02901421fac1608819012a029c40d828d0276) (ReplayFast.packedGroup 6 0x57e0358079019e019408a85fb013211742b3836d06fe0a2c0cc815d01de06b444a80c50a2a04ca0aec029134203e2067c4bd08d2116200ac201052e01bc00a407980f2033c0adc48b016604ee2ed812390521f443b580e31205033e0678079013302641ca85fa806700cc425407980f207c454840838252048c22a407980d612f42348079019e020c100829700de036c1c88015086604ea035c43f00d612f4059848b10e2038c1d685db0fce0536070883c81c7133c268880a80d701ac049c9e10bf615e42b3805d019e04541458199106e01fc417406b8bf617e421f806b01c6057430b406b83e2212c2fd806b03e2024c2ec82ee81d303a40a6406b88fe01aa062c47d1065019606280650c2d04560ad8114806f033401b415788ba272c0c34115945604541e08846822b10fc3b387cd104a05dc5158397109e185c2bc85fb091602cc26884f4820f19841818593071e08bc22e40d5811204a2032c589039e05ec03585fb00ca019c14085be814b041c06a80a50322057c262816100ca0c0c14485f9072a185a083c0d5014a041c1568109869a1e82083c7590bba1daa081c5e30eb1038e23a8458814b057c262816100ca0a6c20680cd022a10fc08381ad08ba0fdc1c180e3014a055c08181e705322a7c19c810909d60072083c15f098a033401b80d5081a066412d8115020e11741b6816502ce145c3e24167855617743b741658fa20aac3c34037871200da0b0c3b703e203540b082ad0f9505860f8876482bf035414d8661087e0a1c14280cf00d206dc0c8415d819e0e5206ac0d5022a2a2206ac7cd05361d9c154878301aa05743308069019e0a1a0aec06502b61d9c0ae8395108d05763e682a90f06035424985fa82b70c0c544415582a6278c01480f907ee13f20a9c45908ba14041fb801c80f70dec29340398b2e01a42498459028e17ea019c5db006600e417e8a8280732a0c01c85db016617ec03d8a6500ba1614063839e8073176c05980f90bb22a0c0638038829f129c0c0867a80f7176c01980b30bb22a0c17e807b083a050c01cc05d107d00ce05986170bf217d416c80391506004c164803312960fe207bc0c70226155407b411381161572056c213001e02b400e4097811a044c04b808d029b02ac00e414b811200720a2c59d0ab9050e06380288283028400e413f81ee03e2051c2b50491025e04b80a300d104ee05585068273028445d410586d227b2072c0e501ee17ec13388c6804315144838021018e03dc15785210102100400e40218a8a03e401080e701620abc1f2810500d2105c135835e826b22bc2fb80b1118d04c607380b100d1034e18186cf114e034c143828b05660bd2095c5f70bea02c414f40b9893a02e2094c01d10d200a2091c9a10c32121407c412188da22b208dc08f06890466108865101f10456181843e811f05d40b7808e806308ec4b640038f7e004c4be87c70f160a9c3ad87cb022a0a6c00187bb0a92011c1dd846f087a1c0421183ab12ce0b2c3e884630eb60eec20d8423087a11bc0238549079a137c08c806900620e2c29987c4823305fc051850680631d6c237811511ea119c3e480d7084e05fc2514003802625f43e3878b054e1d6c3e5811513fa1f4429c88d31236295c0a9852f048609c40018030822b0e6c1dd83130f7d044e0318294802b11dc00a401788ee005a086c47707c5042623b81288053121c01440f9890600a207bc123005103be08c802881d30f6c01440e7897200a2072c47b0051031e08d8028817b048401440b3896600a2058c4b7005102b627480288157139c01440a3895e00a2050c4ad0051025e2558028811b0f7c014408b87c200a2044c3d9005100060008130810711a425040818a8a07e2035c1cf00d501fe2998514809314640244023804606a203ac2b501450146106805080e71134427405f85be213a01fc909108100ee37386cc807303a4002401981560012009c01305421f1c00982a10f7e00e400982a10032234c3dd403980260a84086401d890200a200cc013054225f400c85490f95006600982a10072004c15087cb0032004c4be843505420a9c3ad87bf008e0a6c04082e108da1ef4086834d08c61e841cd83c706da111c225848b0166029c0148103031204e40a18440803300644be81d10076004c15087cb00260074002401980260a844be82a70eb60a6c3e5826500720a6401f800f003a0cdc00c85d70f4100fe14d897d00260a84153875b00721f2c02381f503e604343df8081086a0b84236803f035e1ef4231839b078e0db41c0838b088e112c03480b3014e022c014403f80260a84153875b053625f402387cb086a07cc0cc81f50f8a14cc16f85d10bb6145c3e7802906da096421883c68073035c08684650f7d004e3c582ad0eae00e4009878c80731e4404488d30f2d004e009879a80431224014401d85420a9c3ad80e500fe0b7c2ed80290bba1e842ec80210f91004e4be854904ca011c14d80050072004c084843d040e18244ed84230842171c4c882cb0a0a15e41ce4013853625f4002803905be011c2a48795070a1e440ae8227003a17643cc8579007e1e3c02f8013079a02042d5837f05c20634071405f885210e402f88c711cd00fe22185db08c6020c014839b091622341e4401d803a00fa01cc79f007200fe2ec879880731e44237808912fa)) (q (ReplayFast.packedGroup 6 0x2562001c04b0066000c016883300e607c43cf805f00021fe43e886d50af2154c30485e5002e1ee44d6811f00c2009411140618a2a144c104802f0916263a02cc06105ca091402c403380061abc019402d8af2182401640638b06045a02ec49702e1012e00b8642805b17d405081f10af21824357888f0bea012c493802d0825012e30488b903fa0942016c23307aa158c1d8810c802f1abc001c84b0066000c00b8a648007212c019884700061f2a012c3f314bd000e54a855309de00042f286c90fea20bc016879b0006176c42a8024805b2a542ed8303014204e402e8587018e00b409787270156003a019c5dd085d00b605081410112022c4638069027e031c03e40178bb615fc04b80a1002e02b404488c6802f02842fd4015837a0cfa000c001002a005c016857f0406247430b4017802e2a2400a8017104a00b403288390fc60384403402d9456005e00b804b0211005e00080170b12247402580330002005c016801500c61ee454088db0a8a06640ec864280c7005402580630bba010a025c001002e162448e804b00ce01bc2ed87e701c2202a037c5db1079019e02580151052207c3ec88b70ff9012e0198001002e16240168015002602cc2fd82d9118e0e3c22e80a700f500ce019802d044d00ce00a8001002e00b42c487950066012c3cb80e10f2100ce00a8001002e00b42c4879700ca0494019804b923a1e32019c2cd0f21005e00a8032800300040258067106600b402f879f0f721f4416d801504ee029c427811f1502075c414880b0bc626c416d86d508861794059845908da1dac0bb89bd05c6005c05d831f09a60ada033c06700962562033c5db005a0054009804b0002110c2f280b30c86018c1138891150618442ee85790f4e1e843d685fb08ca021408f82d901ae005c13a827702d605dc32e80a702b21d62031c5dd069d012e016801500ce017c419884b10521f4436a884f0f3e00041d7880b00c6038c2ef884503be01cc2bc883d09ba047c025876b08da033c48a8997092617c40cc80950f0d012e0bb804b02e6021c27c4063909e005441487d10daa00b43cf84430bca02cc03180790ed605dc038831d03da020c4ae406780ce00542ed806480cf287c2ed8015000202cc03c8065005a004c22185e500c601bc033869b00e20c742ec8a1907fa0214078808385ce005a03cc46d0242116446380cb013101c603280b3005a01c446383070712048422e89e301a20462038c0b30132031c168406f802a019401683f880cb02cc0ef86170af201942fd4067802a1842032c039118d018e059802d099a03e40638099060a231c1c4809e80b309040ca404b891e026a00bc4f513ca053a000c001002e012c02bc5e30f71012e2ed8016806f01e43e140178002190c0598001002e005401688b90af217ec16c804b062e18dc1148233019a117422a80a708ea03fc08081e30b6a07dc4a28a7d0f6a1e24009827a8003005400080b3006e020a026c5df1089000600b8015000215e42fd88c70072020c2ed8039811200a400ec0f7017a0f72000ca2b009a21142ef804d108a00b43cf8015002620cc3f3853d0b06202c41487d10daa110c01c809905b2231c1f38277014e116422e8475139603ac00e8001099a0fb415189d101b1013600a824e8073031c0ae845d08aa032c23a40179522212c4238017006f176c0594017802a185c164845d014e17e416c81df005a015a00ac0150d5e0f043214015802e00b454884bd08d211541bf8389077e0ef446385fb006e033c06580c100e200e40268015046a08c421980ab003a141c08280fd01f60f2c048854c806f11541c4806313c601c200bc84710962a0c00b84bd006e11ac0494037802e00b413f83f5097a00dc4f085fb00b2031c3244017952209fc25e801708d611541d289cb06e2029c01680c5005202ac02682d9118e17bc1c180a500af0ff402b83f8809b17ec02680da802f005c548404b828e04f422e89cb0051005e01680170096212c40287e11285012e0ef84bd006e019402e4017952200b425e8017009617ea001c2a10005005e49784bd005a005c025c27f006d005e00b8067080611744f180d10095005e034822b05aa036c03789e3097e005c07440cf83be048412e88c8819b272c2b140c593ea0072052c08902a61b1c060409388aa0b0c1c7851b119101c64638039145217ea031c9e300c6051c18280d100e1018e02e807d00c601c2032c143018e272c27e80f880b303e40ae84fc806f12f4463815507f61a4c1878028805b019433084c5005a00dc06681070606103402c858502ad020e3f3880b029a20a202cc05900c901e641483230f5501ae014816307ba1572016c0650606042403c806b00ca198401683af07ce0c0c16c80a50106040c2ed87b9101620a418f81db01c605dc494826f09f101e60328661005a0e24262830308ba04a40448642809317643e4402d80d6019433084c506060b64052847505e6062c03c81090106040c2ed87b90fce202c414831f099e00b408583ed07420122041c1030bb624dc1a24079898a01e406a845880d707c4032827f0606190c33084c506060224094806a80f3020c22c406b898a11740a9840311dd019621f8065097a056a032c093087e0194059848b00d601e4067813a80cb01ac03c80cf02be019408a85fb0ace11741b685db0189) (q (ReplayFast.packedGroup 6 0x4e00e85790a8a241c0d581d90a4209540c381b90702020404680e701de17ec01f8437022213aa006c001002e001c005801d0012000c00985790f721e843d58789069e1e9c01487af039a1e9405b87af0d4e1e9c021801506b6150c0da81d9023a066452340098af200240068543114a0224546817b061200aa005c00b109e005c003801d12b1002e0058017000e0074084400b802e001c00e8553000600042f2800b0daa1fe441488330f7201cc00d80130f3e047c4d582db04ee02bc01389830445006e001800b105200043fc8007106601cc00b801d0f7220f400f801b06420c7c01086a30046122c01a802509e6103c29540238af200e2010c01d0f720c7c190883300e620f42a985e5099a011424580e7016201a410b80210a56104403b8185004a1964339805302ea15d443681268043105413e401f8016005c0038165055a00c43b584cd008e01d200dc02d0ff220cc41e801d0f72008c10c801b003e122c2f889030ed60ad44828286803f20cc36a85790aa617940bd83e70112088c3a7836d04da04da00dc83300e620f410c801d0f72008c13986d50af2154c2f284cd003e06542958411008a006c01281c70392008200fc4cd005a20f42ce81130082039c05885f100d2007c11f834702ee1dac15a80bf0509007e20a803b0037135c405400b802e001c00e8553000600042f2801b064600dc22783250d4e1e9402480130f121ebc29980b7007a1804530811f12ea0474111800b003d00f626a86050079012600e83230f4a0c8c00e87af0a660c9c1928579069e18042958035007301540bd40358d46122c1ac802581ce02c401a803a8037005c003801d0af2154c0018039004a012402580130bba17943d687890d4e14cc10c8a5d14c2006a025c0490072009400b80070006012c15582ad0bba013202ac08900d6011a026c01d0af21dbc3ac80750112011c26681450c0d012e00e85e50bba012a01dc185007614cc5308116809709cc3d686a70a660864530834f039a181c35185a5043a046a024c017000e00741c34047816201162bc8041803205ea01cc017000e007400080c2803b15e400e8041016200e2020c3d1118e0b4416a8337040a003c034808d01ce050a01fc01901f200ae07380688043260c010402382ea0b741a240218046088c03f401f8ca6012a00dc2230e9e08244fd8470802b126400d4007945600540268006802b176c003c643058a000c00a882100021fcc3e488450d8a005c00385891006135441a801f00261e6423186a3074e0e8c3ef81cd005200840da87810c6a03b40fd80f303fd007e45d848b0162240c0518762802b190c2ec801f107a202c00188290fa21b5400b80070b120054009879f016e0d6c01588d30fce00843c3853b12de00a40da80ed042a006c08e402983aa27ec0f240218a861624483802103de0394275869d086a10742e4802904d604c2015c35b016e1b5426684d700421e1c29d896f036a064c31480ed042a04740ff8447119e0dcc0e2819b137d005600b85891176122c07380b10892005403440218b12008200fc00113e1001e515803f108a177c000803f000620a441988450fa2005c003802b00261e7c41e87f90daa1a8c29980610c6215ac2c1880b08ca234c1ad87e7010e13e40b78177011e007c3b585a30f0e037c02389750a920aec0be82788057001c000803f0ff2000c41488450fa2005c01886430bc2202c419883d0a66260c13986a30daa17941ad80410ed600ac3c3804512de045c10e81e50309010641e835b1066260c35186d500b20122018c0010ff220cc3e8801705360594156876b00ea20f4299880b025a118c1b6813707361524023824a800f000401f87f9000620a441988450fa21b5441e85330ad6190c2f0803100260fe405b8583023a007c3138041101614cc05b80610c9e160c2b5814909ae015408785a3048625d411e8461039202740034031800620a43e88017000200c40b282ad00561daa018c7f910660d242f0883d0a6615ac36a80310ed600ac3c3804512de202c02ac4d706b6060c0da808f0cee0854093403184e61fe4419883d0a6615ac36a85e502ee02e402a821d023a202c01881dd01e900ae18182bf14ee245c14280c9016200aa02ac56d11c6145200fc983016e08b40d28055029202d428b82750cee18a4222801e808314f41bb888111ba13c4020404982ee086c07a403f8bb60124099800300be000403180650bb220d40e685330d8a1a8c2f2880302da0d6c4c1803f0f32047c111828301ba054201fc0010006017c03280630c86176441a81cd02da200c4c180d70a661a8c2ee803f0c0e14b418e81c301a60ad414c403f84e620d400b85e50c02019c14d82ab007e245c14880b100e9019e1ad86c504320a0c10e81e480cb176441040638bb21fca01ec533007901862b5806280bf009426a81a0804b000c3084017802e211a00cc0b10295005e00186170032212c2ed85dd002d00663e580031096000400c80131046215444b882f106e00943cd404b9482072a01ec52b09b2298405480850ea60474111866d06c21d3a012c7f513be20140e6803d13be201446986a313061d4c043802480332a5400186170031005e00b87b2806715fc2af855d0dd62a3446f402d8d0e039c05886610c89009604784f8802f22bc09a80e70c91000e001884f002e) (ReplayFast.packedGroup 3 0x280010006182c00486430002000c003806d0bb6015a004c32b00b5001e00180010c1604ac2c8839502622272001c84b14ca17743d985db00020cac332890b149a082c02880bd018e003c0f080690aba109400c4001801200042ed884e800300340018009002e001c2bc80010bca002c3fc8829091a111c1b680130a42237c2a185450dd62a04008803307aa16d402780da80271fe4414879f091a111c4c6805d0fa21b542a9883300e626040178515023e088a006c0090016015c0008003001600243fc8829131a029c2468303050e0ad4091400b8bb60026003801700060004005801d0012004c4a2800d0f69))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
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
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  intro h44 h56 h58 h59 h61 h64 h91 h122 h123 h125 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4126 u107 107) u115 115),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1035,(R u70 Z1949 70),(R u61 Z3226 61)⟩,⟨(R u71 Z312 71),Z1312,(R (R Z2323 u105 105) u125 125),Z3810⟩,⟨Z569,Z1513,Z2467,Z3970⟩,⟨Z781,Z1722,Z2785,Z4043⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4142,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1076 6),(R u71 Z2002 71),Z3321⟩,⟨(R u65 Z399 65),Z1388,Z2345,Z3906⟩,⟨Z622,Z1537,(R (R Z2588 u113 113) u122 122),Z3989⟩,⟨Z856,Z1751,Z2818,Z4077⟩⟩,⟨⟨⟨Z162,(R Z4159 u124 124),Z162,Z162⟩,(R u7 Z1127 7),Z2063,Z3390⟩,⟨Z451,Z1418,Z2369,(R Z3927 u115 115)⟩,⟨(R u70 Z670 70),Z1601,Z2667,Z4005⟩,⟨Z894,Z1842,Z2902,Z4093⟩⟩,⟨⟨(R u70 Z276 70),Z1191,Z2188,Z3610⟩,⟨(R Z500 u27 27),Z1486,Z2395,Z3945⟩,⟨(R u71 Z726 71),(R u1 Z1644 1),(R Z2750 u125 125),(R Z4026 u115 115)⟩,⟨(R Z975 u148 148),Z1895,(R u61 (R u57 Z3123 57) 61),(R Z4109 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4130 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1043,Z1958,Z3304⟩,⟨(R u7 (R u6 Z316 6) 7),(R (R Z1319 u89 89) u122 122),(R (R Z2328 u105 105) u125 125),Z3823⟩,⟨Z578,Z1518,Z2484,Z3975⟩,⟨Z789,Z1730,Z2790,Z4049⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4146 u127 127),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1091 70),Z2011,Z3353⟩,⟨Z424,Z1392,Z2356,Z3912⟩,⟨(R Z630 u69 69),(R Z1560 u27 27),Z2613,Z3993⟩,⟨Z866,Z1768,(R Z2830 u56 56),Z4081⟩⟩,⟨⟨⟨Z189,(R Z4163 u56 56),Z189,Z189⟩,(R u71 Z1144 71),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3422⟩,⟨Z459,Z1457,Z2377,(R Z3931 u56 56)⟩,⟨(R u70 Z677 70),(R (R Z1613 u64 64) u160 160),Z2692,(R Z4009 u124 124)⟩,⟨Z911,Z1849,Z2908,Z4097⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1200,Z2260,Z3635⟩,⟨(R Z522 u107 107),Z1493,Z2412,Z3954⟩,⟨(R u71 Z732 71),(R u65 Z1679 65),Z2758,Z4030⟩,⟨Z981,(R u6 Z1915 6),(R u61 Z3167 61),(R Z4113 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4134 u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1053 u69 69),(R u7 Z1976 7),(R (R Z3311 u124 124) u127 127)⟩,⟨(R u71 (R u70 Z342 70) 71),(R u123 (R u91 Z1355 91) 123),Z2333,Z3868⟩,⟨Z607,Z1523,Z2541,Z3979⟩,⟨(R u65 Z821 65),Z1741,Z2794,(R Z4053 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4151,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1099 70),Z2038,Z3376⟩,⟨Z433,(R u91 Z1402 91),Z2360,Z3917⟩,⟨(R u6 Z650 6),(R u91 Z1565 91),Z2647,Z3997⟩,⟨Z876,(R (R Z1820 u44 44) u164 164),(R (R Z2854 u115 115) u127 127),Z4085⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4167 u127 127),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1155 71),Z2158,Z3491⟩,⟨Z468,(R (R Z1477 u89 89) u125 125),Z2385,Z3935⟩,⟨(R u7 Z703 7),Z1623,(R (R Z2698 u115 115) u124 124),(R Z4013 u127 127)⟩,⟨(R u91 Z929 91),Z1880,(R u61 (R u57 Z3106 57) 61),(R Z4101 u127 127)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1210,(R (R Z2270 u107 107) u124 124),Z3663⟩,⟨(R (R Z550 u44 44) u140 140),Z1502,Z2437,(R Z3960 u107 107)⟩,⟨Z751,Z1701,Z2771,Z4035⟩,⟨Z998,(R u6 Z1923 6),Z3200,(R Z4117 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4138,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1069 6),(R u71 Z1993 71),Z3317⟩,⟨Z368,(R u91 (R Z1369 u89 89) 91),Z2340,Z3902⟩,⟨Z613,Z1531,(R (R (R Z2566 u49 49) u58 58) u178 178),Z3983⟩,⟨Z845,Z1745,Z2804,Z4058⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4155 u115 115) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1105,Z2049,Z3384⟩,⟨Z442,(R u91 Z1407 91),Z2365,Z3922⟩,⟨(R u70 Z661 70),(R Z1584 u127 127),Z2655,Z4001⟩,⟨Z884,Z1828,Z2892,(R Z4089 u127 127)⟩⟩,⟨⟨(R u70 Z272 70),Z1168,(R (R Z2166 u105 105) u122 122),Z3519⟩,⟨Z478,Z1481,Z2390,Z3940⟩,⟨(R u71 Z717 71),Z1637,Z2736,Z4018⟩,⟨Z954,Z1886,(R u61 (R u57 Z3116 57) 61),Z4105⟩⟩,⟨⟨(R u71 Z308 71),(R (R (R Z1293 u25 25) u58 58) u154 154),Z2304,Z3743⟩,⟨Z560,Z1509,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3966⟩,⟨Z772,Z1710,Z2781,Z4039⟩,⟨Z1005,(R u70 Z1940 70),(R (R Z3207 u122 122) u125 125),(R Z4122 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4127 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1037,(R u70 Z1950 70),(R u61 Z3227 61)⟩,⟨(R u71 Z313 71),(R Z1316 u89 89),(R (R Z2325 u105 105) u125 125),Z3811⟩,⟨Z574,Z1514,Z2470,(R Z3971 u56 56)⟩,⟨Z784,Z1724,Z2786,(R Z4045 u124 124)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4143 u56 56),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1077 6),(R u71 Z2003 71),Z3328⟩,⟨(R u65 Z405 65),Z1389,Z2348,Z3907⟩,⟨Z625,Z1538,(R (R Z2589 u113 113) u122 122),Z3990⟩,⟨Z858,Z1754,Z2819,Z4078⟩⟩,⟨⟨⟨Z163,Z4160,Z163,Z163⟩,(R u7 Z1129 7),Z2117,Z3412⟩,⟨Z453,(R Z1427 u124 124),Z2371,(R Z3928 u115 115)⟩,⟨(R u70 Z673 70),(R (R Z1609 u64 64) u160 160),Z2685,Z4006⟩,⟨Z898,Z1846,Z2903,Z4094⟩⟩,⟨⟨(R u70 Z277 70),Z1194,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3611⟩,⟨(R u91 Z503 91),Z1487,Z2399,Z3946⟩,⟨(R u71 Z727 71),(R (R (R Z1661 u41 41) u49 49) u161 161),(R (R Z2751 u113 113) u125 125),Z4027⟩,⟨(R Z976 u148 148),(R Z1900 u69 69),(R u61 (R u57 Z3124 57) 61),(R Z4110 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4131 u107 107) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1045,(R u7 Z1965 7),Z3305⟩,⟨(R u7 (R u6 Z317 6) 7),(R (R Z1320 u89 89) u122 122),Z2329,Z3825⟩,⟨Z579,Z1519,Z2485,Z3976⟩,⟨Z792,Z1731,Z2791,Z4050⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4147 u115 115),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1093 70),Z2016,Z3372⟩,⟨Z425,Z1393,Z2357,Z3913⟩,⟨Z633,(R u91 Z1561 91),(R (R (R Z2615 u49 49) u59 59) u179 179),Z3994⟩,⟨Z872,Z1773,Z2835,Z4082⟩⟩,⟨⟨⟨Z190,(R (R Z4164 u56 56) u127 127),Z190,Z190⟩,(R u71 Z1150 71),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3424⟩,⟨Z460,Z1462,Z2381,(R Z3932 u56 56)⟩,⟨(R u70 Z679 70),Z1617,(R (R Z2694 u115 115) u124 124),(R Z4010 u124 124)⟩,⟨(R Z919 u27 27),Z1850,Z2909,(R Z4098 u56 56)⟩⟩,⟨⟨(R u7 Z285 7),Z1202,Z2262,Z3642⟩,⟨Z527,Z1494,(R (R Z2433 u107 107) u127 127),Z3956⟩,⟨Z739,(R (R Z1687 u105 105) u113 113),Z2759,(R Z4031 u127 127)⟩,⟨Z984,(R u6 Z1918 6),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4135,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1054 u69 69),(R u7 Z1977 7),(R (R Z3312 u124 124) u127 127)⟩,⟨(R u71 (R u70 Z343 70) 71),(R u123 (R u91 Z1357 91) 123),Z2334,Z3897⟩,⟨Z609,Z1525,(R (R (R Z2562 u49 49) u58 58) u178 178),Z3980⟩,⟨(R u65 Z824 65),Z1742,Z2796,Z4054⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4152 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1100 70),Z2042,Z3378⟩,⟨Z434,(R u91 Z1403 91),Z2361,Z3918⟩,⟨(R u6 Z651 6),(R u91 Z1566 91),Z2649,Z3998⟩,⟨Z878,(R (R Z1823 u44 44) u164 164),(R (R Z2857 u115 115) u127 127),(R Z4086 u56 56)⟩⟩,⟨⟨(R u6 Z262 6),(R u71 Z1156 71),Z2161,Z3500⟩,⟨Z469,(R Z1478 u125 125),Z2387,Z3936⟩,⟨(R u7 Z704 7),Z1634,Z2700,(R Z4014 u127 127)⟩,⟨(R u91 Z935 91),Z1881,(R u61 (R u57 Z3110 57) 61),Z4102⟩⟩,⟨⟨(R u71 Z301 71),Z1269,(R (R Z2272 u107 107) u124 124),Z3689⟩,⟨(R (R Z551 u44 44) u140 140),Z1505,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3962⟩,⟨Z752,Z1704,(R Z2776 u56 56),Z4036⟩,⟨Z1001,(R u6 Z1924 6),Z3204,Z4118⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4139 u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1071 6),(R u71 Z1997 71),Z3318⟩,⟨(R u1 Z370 1),Z1375,Z2341,Z3903⟩,⟨Z616,Z1533,Z2579,Z3984⟩,⟨Z847,Z1746,Z2805,(R Z4059 u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4156 u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1116 7),Z2051,Z3385⟩,⟨Z443,(R u91 Z1409 91),Z2366,Z3924⟩,⟨(R u70 Z664 70),Z1587,Z2656,Z4002⟩,⟨Z886,Z1837,Z2896,Z4090⟩⟩,⟨⟨(R u70 Z273 70),Z1174,(R (R Z2167 u105 105) u122 122),Z3550⟩,⟨Z481,Z1482,Z2392,Z3941⟩,⟨(R u71 Z720 71),Z1638,Z2742,Z4019⟩,⟨Z957,Z1889,(R u61 (R u57 Z3117 57) 61),Z4106⟩⟩,⟨⟨(R u71 Z309 71),(R (R Z1295 u58 58) u154 154),Z2306,Z3746⟩,⟨Z564,Z1510,(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3967 u115 115)⟩,⟨Z775,Z1715,Z2782,Z4040⟩,⟨(R Z1028 u5 5),(R u70 Z1941 70),(R (R Z3209 u122 122) u125 125),(R Z4123 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4128 u56 56) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1039,(R u70 Z1951 70),Z3231⟩,⟨(R u71 (R Z314 u69 69) 71),(R (R Z1317 u89 89) u122 122),(R Z2326 u125 125),Z3816⟩,⟨Z575,Z1516,Z2482,(R Z3972 u56 56)⟩,⟨Z786,Z1725,Z2787,Z4046⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4144 u124 124),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1086 70),(R u71 Z2004 71),Z3351⟩,⟨(R (R Z417 u89 89) u105 105),Z1390,Z2353,Z3908⟩,⟨(R Z627 u69 69),Z1543,(R (R Z2591 u113 113) u122 122),Z3991⟩,⟨Z860,Z1760,Z2823,Z4079⟩⟩,⟨⟨⟨Z164,(R Z4161 u127 127),Z164,Z164⟩,(R u7 Z1130 7),Z2135,Z3413⟩,⟨Z454,Z1428,Z2372,Z3929⟩,⟨(R u70 Z674 70),(R (R Z1610 u64 64) u160 160),Z2686,(R Z4007 u56 56)⟩,⟨Z902,Z1847,Z2905,Z4095⟩⟩,⟨⟨(R u70 Z278 70),Z1196,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3613⟩,⟨(R u91 Z506 91),Z1488,Z2401,Z3948⟩,⟨(R u71 Z729 71),(R u65 Z1670 65),(R (R Z2752 u113 113) u125 125),(R Z4028 u56 56)⟩,⟨(R Z977 u148 148),(R Z1901 u69 69),Z3158,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4132,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1048,(R u7 Z1967 7),Z3306⟩,⟨(R u7 (R u6 Z318 6) 7),(R Z1321 u122 122),Z2330,Z3854⟩,⟨Z580,Z1520,Z2486,(R Z3977 u127 127)⟩,⟨(R u1 Z795 1),Z1733,Z2792,Z4051⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4148,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1095 70),Z2022,Z3373⟩,⟨Z428,Z1394,Z2358,Z3914⟩,⟨(R u6 Z644 6),Z1562,(R (R (R Z2616 u49 49) u59 59) u179 179),(R Z3995 u107 107)⟩,⟨Z873,(R (R Z1798 u107 107) u115 115),Z2836,Z4083⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4165 u124 124),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1152 71),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3427⟩,⟨Z463,Z1468,Z2382,(R Z3933 u124 124)⟩,⟨Z682,Z1618,(R (R Z2695 u115 115) u124 124),Z4011⟩,⟨Z925,Z1851,Z2910,(R Z4099 u124 124)⟩⟩,⟨⟨(R u7 Z286 7),Z1204,Z2264,Z3644⟩,⟨Z529,Z1496,(R (R Z2434 u107 107) u127 127),Z3958⟩,⟨Z745,Z1693,Z2760,Z4032⟩,⟨Z990,(R u6 Z1920 6),Z3198,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4136 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1056 u69 69),(R u7 Z1978 7),(R (R Z3313 u124 124) u127 127)⟩,⟨(R u71 (R u70 Z344 70) 71),(R u123 (R u91 Z1366 91) 123),Z2335,Z3900⟩,⟨Z610,Z1526,(R (R (R Z2563 u49 49) u58 58) u178 178),Z3981⟩,⟨(R u65 Z830 65),Z1743,Z2797,Z4055⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4153 u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1102 70),Z2043,Z3380⟩,⟨Z437,(R u91 Z1404 91),Z2362,(R Z3920 u107 107)⟩,⟨(R u6 Z653 6),(R u91 Z1571 91),Z2650,Z3999⟩,⟨Z880,(R (R Z1824 u44 44) u164 164),Z2890,(R Z4087 u124 124)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1158,(R (R Z2164 u105 105) u122 122),Z3501⟩,⟨Z472,(R (R Z1479 u89 89) u125 125),Z2388,(R Z3937 u127 127)⟩,⟨(R u7 Z706 7),Z1635,Z2703,Z4015⟩,⟨(R Z947 u115 115),Z1883,(R u61 (R u57 Z3111 57) 61),(R Z4103 u107 107)⟩⟩,⟨⟨(R u71 Z302 71),(R (R (R Z1291 u25 25) u58 58) u154 154),(R (R Z2274 u107 107) u124 124),Z3690⟩,⟨(R (R Z552 u44 44) u140 140),Z1506,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3964⟩,⟨Z755,Z1705,(R Z2777 u56 56),Z4037⟩,⟨Z1002,(R u6 Z1925 6),(R (R Z3205 u122 122) u125 125),(R Z4119 u56 56)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4140,Z35,Z35⟩,(R u6 Z1073 6),(R u71 Z1999 71),Z3319⟩,⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z1386,Z2342,Z3904⟩,⟨Z618,Z1534,Z2583,Z3987⟩,⟨Z849,Z1748,Z2806,Z4061⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4157 u115 115) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1118 7),Z2054,Z3386⟩,⟨Z448,Z1412,Z2367,Z3925⟩,⟨(R u70 Z667 70),Z1590,Z2661,(R Z4003 u115 115)⟩,⟨Z889,Z1839,Z2897,Z4091⟩⟩,⟨⟨(R u70 Z274 70),(R Z1186 u56 56),(R (R Z2168 u105 105) u122 122),Z3602⟩,⟨Z487,Z1484,Z2393,Z3942⟩,⟨(R u71 Z721 71),Z1639,(R (R Z2747 u113 113) u125 125),(R Z4022 u107 107)⟩,⟨Z963,Z1890,(R u61 (R u57 Z3118 57) 61),(R Z4107 u115 115)⟩⟩,⟨⟨(R u71 Z310 71),Z1306,Z2311,Z3749⟩,⟨Z565,Z1511,Z2464,(R Z3968 u115 115)⟩,⟨Z777,Z1720,Z2783,Z4041⟩,⟨Z1032,(R u70 Z1944 70),(R Z3210 u122 122),(R Z4124 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z4129 u107 107) u124 124),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1041,Z1952,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z315,(R (R Z1318 u89 89) u122 122),(R (R Z2327 u105 105) u125 125),Z3817⟩,⟨Z577,Z1517,Z2483,(R Z3974 u124 124)⟩,⟨Z787,Z1727,Z2788,(R Z4047 u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4145,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1089 70),Z2005,Z3352⟩,⟨Z421,Z1391,Z2354,Z3911⟩,⟨(R Z628 u69 69),Z1544,(R (R Z2592 u113 113) u122 122),Z3992⟩,⟨Z863,Z1763,Z2824,(R Z4080 u107 107)⟩⟩,⟨⟨⟨Z187,(R (R Z4162 u56 56) u124 124),Z187,Z187⟩,(R u71 Z1139 71),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3415⟩,⟨Z457,Z1456,Z2374,Z3930⟩,⟨(R u70 Z676 70),(R (R Z1612 u64 64) u160 160),Z2689,(R Z4008 u56 56)⟩,⟨Z905,Z1848,Z2906,(R Z4096 u115 115)⟩⟩,⟨⟨(R u70 Z279 70),Z1198,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3632⟩,⟨(R u91 Z512 91),Z1492,Z2410,Z3952⟩,⟨(R u71 Z730 71),(R u65 Z1673 65),Z2753,(R Z4029 u124 124)⟩,⟨Z980,Z1905,(R u61 Z3166 61),(R Z4112 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4133,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1051 u69 69),(R u7 Z1968 7),Z3310⟩,⟨(R u7 (R u6 Z319 6) 7),(R u91 Z1354 91),Z2331,Z3866⟩,⟨(R Z604 u5 5),Z1522,Z2487,(R Z3978 u127 127)⟩,⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z1736,Z2793,Z4052⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4149 u56 56),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1097 70),(R Z2034 u56 56),Z3375⟩,⟨Z431,Z1395,Z2359,Z3916⟩,⟨(R u6 Z648 6),Z1563,(R (R (R Z2618 u49 49) u59 59) u179 179),(R Z3996 u107 107)⟩,⟨Z875,Z1799,(R (R Z2853 u115 115) u127 127),(R Z4084 u115 115)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z4166 u124 124) u127 127),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1153 71),Z2154,Z3441⟩,⟨Z466,(R (R Z1476 u89 89) u125 125),Z2383,(R Z3934 u124 124)⟩,⟨(R u7 Z691 7),Z1620,(R (R Z2697 u115 115) u124 124),Z4012⟩,⟨(R u91 Z926 91),(R Z1876 u5 5),Z2911,Z4100⟩⟩,⟨⟨(R u7 Z287 7),Z1207,Z2267,Z3645⟩,⟨Z538,Z1500,Z2435,(R Z3959 u107 107)⟩,⟨Z749,Z1698,Z2770,Z4034⟩,⟨Z995,(R u6 Z1921 6),Z3199,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4137 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1057,(R u71 Z1988 71),(R (R Z3315 u124 124) u127 127)⟩,⟨(R u71 (R u70 Z345 70) 71),(R u123 (R u91 Z1368 91) 123),Z2336,Z3901⟩,⟨Z612,Z1528,(R (R (R Z2565 u49 49) u58 58) u178 178),Z3982⟩,⟨(R (R Z840 u89 89) u113 113),Z1744,Z2802,(R Z4057 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4154 u56 56) u115 115),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1103 70),Z2048,Z3382⟩,⟨Z440,(R u91 Z1406 91),Z2363,Z3921⟩,⟨(R Z656 u142 142),(R u91 Z1572 91),Z2651,Z4000⟩,⟨Z882,(R (R Z1825 u44 44) u164 164),Z2891,Z4088⟩⟩,⟨⟨(R u70 Z271 70),Z1163,(R Z2165 u105 105),Z3505⟩,⟨Z474,(R (R Z1480 u89 89) u125 125),Z2389,(R Z3938 u127 127)⟩,⟨(R u71 Z714 71),Z1636,Z2729,Z4016⟩,⟨Z951,Z1884,(R u61 (R u57 Z3112 57) 61),Z4104⟩⟩,⟨⟨(R u71 Z303 71),(R (R (R Z1292 u25 25) u58 58) u154 154),Z2276,Z3696⟩,⟨(R (R Z553 u44 44) u140 140),Z1508,(R (R Z2459 u64 64) u176 176),Z3965⟩,⟨Z758,Z1707,Z2780,(R Z4038 u107 107)⟩,⟨Z1003,(R u70 Z1938 70),(R (R Z3206 u122 122) u125 125),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4141 u115 115),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1074 6),(R u71 Z2000 71),Z3320⟩,⟨(R u65 Z396 65),Z1387,Z2343,Z3905⟩,⟨Z619,Z1536,Z2586,Z3988⟩,⟨Z854,Z1749,Z2817,(R Z4062 u127 127)⟩⟩,⟨⟨⟨Z161,(R Z4158 u56 56),Z161,Z161⟩,(R u7 Z1120 7),Z2059,Z3388⟩,⟨Z450,Z1415,Z2368,Z3926⟩,⟨(R u70 Z668 70),Z1595,Z2662,(R Z4004 u115 115)⟩,⟨Z892,Z1841,Z2899,(R Z4092 u107 107)⟩⟩,⟨⟨(R u70 Z275 70),Z1190,(R Z2169 u122 122),Z3603⟩,⟨(R Z495 u27 27),Z1485,Z2394,Z3944⟩,⟨(R u71 Z723 71),Z1640,(R (R Z2748 u113 113) u125 125),Z4023⟩,⟨(R Z973 u148 148),Z1892,(R u61 (R u57 Z3122 57) 61),Z4108⟩⟩,⟨⟨(R u71 Z311 71),Z1307,Z2317,Z3756⟩,⟨Z568,Z1512,Z2466,Z3969⟩,⟨Z778,Z1721,Z2784,(R Z4042 u115 115)⟩,⟨Z1034,(R u70 Z1946 70),(R u61 Z3225 61),(R Z4125 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
