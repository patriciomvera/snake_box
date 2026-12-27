import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1499191) (lf 13134568226422339960868) (lf 1089622)) (node (lf 117108525670547) (lf 139100905971885) (lf 130307900350669) (lf 139649252048936)) (node (lf 1318945) (lf 56630151012419) (lf 2039929) (lf 15033172054)) (node (lf 129204361732267) (lf 6510256201) (lf 3293455) (lf 129204361732267))) (node (node (lf 1122437) (lf 66524279136297) (lf 128108608413863) (lf 12483354682)) (node (lf 819742003734659206) (lf 106115691405487) (lf 62129856897103) (lf 12214517814)) (node (lf 55528894275619) (lf 981897982156300482) (lf 139104127525053) (lf 131956428636256)) (node (lf 11611234469) (lf 999920078253801626) (lf 3408183) (lf 11611234469))) (node (node (lf 1417373) (lf 136902151184537) (lf 57731139051561) (lf 10201735192)) (node (lf 837756402579759250) (lf 96716463925156082222497824) (lf 9372026984762097385646) (lf 15704997946)) (node (lf 8412526040113757855876) (lf 7449731143) (lf 141304359002305) (lf 16644915320)) (node (lf 11879702695) (lf 139103322218709) (lf 3539301) (lf 11879702695))) (node (node (lf 1187977) (lf 35738222026805) (lf 131407546245323) (lf 123155503644696)) (node (lf 8117414157133615939732) (lf 1613893) (lf 132507057660081) (lf 15301640264)) (node (lf 89464347826477860678582308) (lf 121510330671253) (lf 3195139) (lf 89464347826477860678582308)) (node (lf 132503030833321) (lf 123710025212113) (lf 3187075) (lf 132503030833321)))) (node (node (node (lf 1204359) (lf 12819308727) (lf 130307497435301) (lf 15436128358)) (node (lf 117110136348821) (lf 9298023808194401697948) (lf 139104396091621) (lf 12080185396)) (node (lf 123708011454623) (lf 126457663250566) (lf 16712016057) (lf 16643981398)) (node (lf 102816082649251) (lf 5704851481) (lf 3211559) (lf 102816082649251))) (node (node (lf 73735) (lf 35737953443865) (lf 57731273498697) (lf 1106006)) (node (lf 720660063086346376) (lf 105015911309471) (lf 140203907735787) (lf 15704965174)) (node (lf 95119098552483) (lf 13758980293) (lf 139104060407996) (lf 126459138850916)) (node (lf 12685025453) (lf 68725718605909) (lf 3178813) (lf 12685025453))) (node (node (lf 9961593105864873607174) (lf 1531963) (lf 136904835916005) (lf 1187912)) (node (lf 2214830101) (lf 141300197744829) (lf 62129856913457) (lf 139650460008506)) (node (lf 56628003282983) (lf 16040730831) (lf 141304224751841) (lf 138554572243056)) (node (lf 16040452267) (lf 139103053717709) (lf 3539303) (lf 16040452267))) (node (node (lf 1543675923) (lf 95509714830349899919622172) (lf 1071986469458493610) (lf 139648178307096)) (node (lf 6375596055) (lf 55531042054213) (lf 9445818464107210014928) (lf 16912449608)) (node (lf 128104447402149) (lf 120960574849172) (lf 3416479) (lf 128104447402149)) (node (lf 8855301943827497320592) (lf 141302345490593) (lf 3359103) (lf 8855301943827497320592)))) (node (node (node (lf 1597587) (lf 35737953558581) (lf 129757741613220) (lf 16912523388)) (node (lf 7822230220957683957892) (lf 35738356244535) (lf 139104396091565) (lf 15704948788)) (node (lf 8265006124671490523280) (lf 129206509478091) (lf 1024091) (lf 126458467762266)) (node (lf 837765199746654370) (lf 8120967193) (lf 3457321) (lf 837765199746654370))) (node (node (lf 1368199) (lf 106115288703145) (lf 62129454243881) (lf 15436144742)) (node (lf 120407194837147) (lf 7084410014100092207262) (lf 140203907735727) (lf 105565599039546)) (node (lf 125906229436579) (lf 14832771277) (lf 17249067199) (lf 138553766936676)) (node (lf 15906349229) (lf 139103322218715) (lf 3440961) (lf 15906349229))) (node (node (lf 1433735) (lf 103916399583387) (lf 136905372803301) (lf 16644186232)) (node (lf 12684861595) (lf 9445602264933595545760) (lf 141303419363565) (lf 125357211287616)) (node (lf 100616656707747) (lf 16040845519) (lf 141304224555201) (lf 139654889193596)) (node (lf 8781505959783715651750) (lf 140202833862875) (lf 3482023) (lf 8781505959783715651750))) (node (node (lf 84672462880915) (lf 139101174472891) (lf 68727060930661) (lf 105564391079976)) (node (lf 14966595743) (lf 125908377182403) (lf 9445818463007429755056) (lf 123159530176596)) (node (lf 128104984289417) (lf 8120885333) (lf 3383707) (lf 128104984289417)) (node (lf 1387139475112755220) (lf 1153045214564941984) (lf 11275378728) (lf 1387139475112755220)))) (node (node (node (lf 73733) (lf 35737953558569) (lf 13208364209916567142438) (lf 11275395112)) (node (lf 47832446984211) (lf 69823350956087) (lf 9298226494919463764140) (lf 102266795671606)) (node (lf 11476983971) (lf 120410416439491) (lf 745531) (lf 139652607492186)) (node (lf 4094042157) (lf 121510733373595) (lf 3391797) (lf 4094042157))) (node (node (lf 79791760533807327459983364) (lf 136901614280873) (lf 66528037642341) (lf 16912449543)) (node (lf 102815008776339) (lf 9371810785588483047582) (lf 140203773485263) (lf 119859250413626)) (node (lf 125906229502117) (lf 15906611405) (lf 1153061708313116862) (lf 136354877866086)) (node (lf 4228243495) (lf 121510733455517) (lf 3318163) (lf 4228243495))) (node (node (lf 1695919) (lf 855787295844155546) (lf 1117024664621465828) (lf 102264782405656)) (node (lf 14832378013) (lf 1597507) (lf 132507192074417) (lf 14227767368)) (node (lf 8486285992611741450374) (lf 132506252353741) (lf 9482770506747171700928) (lf 8486285992611741450374)) (node (lf 106114751783085) (lf 1008928926708908190) (lf 3424633) (lf 106114751783085))) (node (node (lf 46732801187861) (lf 139100906021037) (lf 139104396091627) (lf 123156577386536)) (node (lf 12819095703) (lf 1026937276495052932) (lf 2089191) (lf 136353669906516)) (node (lf 8560118009301034123400) (lf 6510272537) (lf 3244301) (lf 8560118009301034123400)) (node (lf 103366442524836) (lf 1876069) (lf 12483338298) (lf 103366442524836))))) (node (node (node (node (lf 1204357) (lf 1396149973103861798) (lf 130307766132933) (lf 14630821978)) (node (lf 117110136283283) (lf 139100905971869) (lf 130307900350637) (lf 100067638165556)) (node (lf 87046200935750735069642768) (lf 56630687883331) (lf 206716307046456) (lf 15301640278)) (node (lf 102815948431523) (lf 8120967253) (lf 3195157) (lf 102815948431523))) (node (node (lf 1220741) (lf 35737953542185) (lf 1908841) (lf 12886007872)) (node (lf 1253401) (lf 106115691405471) (lf 62129856897071) (lf 119858981978166)) (node (lf 29140078370853) (lf 1053955576194228418) (lf 140754468831452) (lf 136354475212896)) (node (lf 12684992683) (lf 120960977551514) (lf 3473719) (lf 12684992683))) (node (node (lf 1679517) (lf 136901614182553) (lf 66528037642313) (lf 12080783412)) (node (lf 981871590655615122) (lf 11806208975238779568176) (lf 9372022478413690945710) (lf 131953878499386)) (node (lf 1368103) (lf 7449862223) (lf 141304358904033) (lf 16913350780)) (node (lf 12819243183) (lf 123709890928797) (lf 3359079) (lf 12819243183))) (node (node (lf 1319057) (lf 68723839311931) (lf 130307900137643) (lf 15704719384)) (node (lf 1302559) (lf 55530236715075) (lf 141303419314385) (lf 1917000)) (node (lf 89464347826474012186542088) (lf 14765695172) (lf 3219847) (lf 89464347826474012186542088)) (node (lf 132504104607917) (lf 141302345490653) (lf 3219847) (lf 132504104607917)))) (node (node (node (lf 1335431) (lf 12819292327) (lf 129757943210180) (lf 1917061)) (node (lf 6641530511650192507012) (lf 9298023808194401632412) (lf 132507057823949) (lf 116560312827956)) (node (lf 123708011454621) (lf 1663051) (lf 141303956185273) (lf 16912449622)) (node (lf 129204361715875) (lf 8120868889) (lf 3309863) (lf 129204361715875))) (node (node (lf 319495) (lf 66524816023593) (lf 57731273498665) (lf 14630838362)) (node (lf 828746454143238280) (lf 140200551866551) (lf 132507192090831) (lf 136351656640566)) (node (lf 99517145063587) (lf 14832738507) (lf 2089087) (lf 15705342052)) (node (lf 15906250925) (lf 68725718556749) (lf 3309885) (lf 15906250925))) (node (node (lf 1302673) (lf 11584834534455803985946) (lf 128108608659625) (lf 14228267092)) (node (lf 4093878293) (lf 106115691323553) (lf 13577312605488510992464) (lf 116561118134336)) (node (lf 56628540153895) (lf 14966972619) (lf 141304224751809) (lf 139654083887216)) (node (lf 12819226791) (lf 139103053717661) (lf 3408241) (lf 12819226791))) (node (node (lf 10134659219) (lf 106115557187765) (lf 129758144315562) (lf 98967321215016)) (node (lf 10805829787) (lf 55531042086981) (lf 9445818464107210014896) (lf 17046683720)) (node (lf 128104984289447) (lf 120960574849172) (lf 3449251) (lf 128104984289447)) (node (lf 1482805) (lf 123709890896033) (lf 3383707) (lf 1482805)))) (node (node (node (lf 1597603) (lf 31339772813353) (lf 1612349146718330950) (lf 17046683653)) (node (lf 1237015) (lf 69823350956091) (lf 139104127590605) (lf 136351522422836)) (node (lf 2617548835) (lf 120410282221763) (lf 1024059) (lf 15705260122)) (node (lf 1053937981860438178) (lf 8120770585) (lf 3522857) (lf 1053937981860438178))) (node (node (lf 1630343) (lf 106115288703129) (lf 66527500755017) (lf 1917063)) (node (lf 102814874558611) (lf 9371810785588751548590) (lf 140203773485287) (lf 12482838586)) (node (lf 99517413531813) (lf 15906513101) (lf 17114718399) (lf 139653278580836)) (node (lf 8707709976289488486564) (lf 123709890977949) (lf 3522881) (lf 8707709976289488486564))) (node (node (lf 1695879) (lf 105015911211163) (lf 132506789388457) (lf 16912449553)) (node (lf 14832345243) (lf 9445602264933595480224) (lf 132507192107217) (lf 15705047104)) (node (lf 127004935774371) (lf 8781650092566125297862) (lf 141303956250849) (lf 127004935774371)) (node (lf 1450033) (lf 123710025195679) (lf 3252619) (lf 1450033))) (node (node (lf 1220629) (lf 103916399665325) (lf 62129722662989) (lf 116559507521576)) (node (lf 10671579287) (lf 125908377247941) (lf 2089209) (lf 125358553464916)) (node (lf 6789194545579406164104) (lf 5839167513) (lf 3178761) (lf 6789194545579406164104)) (node (lf 103916265447589) (lf 9445746397716005126304) (lf 12080685108) (lf 103916265447589)))) (node (node (node (lf 172037) (lf 35737953558553) (lf 16040927463) (lf 12080701492)) (node (lf 47832447049751) (lf 69823216705591) (lf 9298240007367613317292) (lf 105565330604086)) (node (lf 93469629776035) (lf 129206509461699) (lf 2072701) (lf 125359358771296)) (node (lf 4094009381) (lf 122610245001371) (lf 3473717) (lf 4094009381))) (node (node (lf 684626317392527492) (lf 136901614280857) (lf 62129454227529) (lf 16912539772)) (node (lf 120407194820755) (lf 9371806279240076607646) (lf 140203773485231) (lf 123157785346106)) (node (lf 6641602578041397330052) (lf 8707854109071898132676) (lf 141304359002361) (lf 138553901154406)) (node (lf 7449468967) (lf 139103053766861) (lf 3375461) (lf 7449468967))) (node (node (lf 927837191354318982) (lf 103366643761306) (lf 1117020816129425576) (lf 10201137176)) (node (lf 12684861589) (lf 1450199766641705027) (lf 141303419347177) (lf 704584)) (node (lf 8486322021408760414342) (lf 1008921229322190992) (lf 9482770504547611443392) (lf 8486322021408760414342)) (node (lf 132503030849705) (lf 1144037465621381278) (lf 3449251) (lf 132503030849705))) (node (node (lf 83418980732527781374738436) (lf 139100906021021) (lf 132507057873101) (lf 125355600674856)) (node (lf 14966579351) (lf 8412670172895966150788) (lf 2089143) (lf 138552693194836)) (node (lf 8560118009301034107016) (lf 8120885321) (lf 3293453) (lf 8560118009301034107016)) (node (lf 103366442524820) (lf 1603340847951945796) (lf 12885991488) (lf 103366442524820))))) (node (node (node (node (lf 1335429) (lf 1396149973103861782) (lf 130307766132901) (lf 15033475168)) (node (lf 117108525703317) (lf 7084401006900703232156) (lf 139104127639757) (lf 102266661453876)) (node (lf 123705863954589) (lf 56630687948871) (lf 17249018089) (lf 15435874390)) (node (lf 129204227498147) (lf 6510256153) (lf 3178785) (lf 129204227498147))) (node (node (lf 1351813) (lf 66524816023605) (lf 62129454243941) (lf 1105992)) (node (lf 2214797335) (lf 140200686117051) (lf 69826572574799) (lf 123157516910646)) (node (lf 55528894308389) (lf 5436448837) (lf 140754468831420) (lf 138553498501216)) (node (lf 15906218155) (lf 122060489179290) (lf 3522871) (lf 15906218155))) (node (node (lf 1679533) (lf 7084382990303170461848) (lf 62129453998121) (lf 12215001142)) (node (lf 1286173) (lf 11806208975238779568160) (lf 1974385) (lf 136351925076026)) (node (lf 30239321546787) (lf 14027448523) (lf 141304358904001) (lf 17047568510)) (node (lf 16040468655) (lf 139103322218701) (lf 3408231) (lf 16040468655))) (node (node (lf 1450129) (lf 35738221977629) (lf 130857723322570) (lf 136349643374616)) (node (lf 2214846487) (lf 55530505150531) (lf 141303419314353) (lf 16107044936)) (node (lf 89464347826477860678582280) (lf 14765695124) (lf 3227907) (lf 89464347826477860678582280)) (node (lf 132504104607913) (lf 123710025212065) (lf 3391869) (lf 132504104607913)))) (node (node (node (lf 1597575) (lf 855785096552431766) (lf 129757943210148) (lf 16107217008)) (node (lf 7822122132367603810436) (lf 9298023808193998979228) (lf 132507057823917) (lf 12080300084)) (node (lf 123708011454617) (lf 113813212455107) (lf 140754200363192) (lf 17046683734)) (node (lf 129205167055019) (lf 8120967241) (lf 3375401) (lf 129205167055019))) (node (node (lf 1122439) (lf 66524816023577) (lf 66528037642343) (lf 15033491552)) (node (lf 828750302635278472) (lf 140200551866543) (lf 132507192090799) (lf 138550679928886)) (node (lf 125905424130211) (lf 15906480331) (lf 1720444884026638398) (lf 131956697071716)) (node (lf 12684992677) (lf 123709890978005) (lf 3375425) (lf 12684992677))) (node (node (lf 1695889) (lf 105016045559979) (lf 136905372803303) (lf 1187926)) (node (lf 10805813403) (lf 141300197728417) (lf 13577312605488510992432) (lf 12885606464)) (node (lf 88859811084653856798556166) (lf 16040714443) (lf 141304224686305) (lf 138555109113976)) (node (lf 16040452263) (lf 9298167940976408625308) (lf 3441009) (lf 16040452263))) (node (node (lf 10403094675) (lf 106115557187757) (lf 130857655943338) (lf 100066832859176)) (node (lf 10805829783) (lf 117111747289283) (lf 9445818464107209818288) (lf 14227783764)) (node (lf 128104984289445) (lf 6510272597) (lf 3482023) (lf 128104984289445)) (node (lf 1387141674337476644) (lf 1153045214564942032) (lf 1089553) (lf 1387141674337476644)))) (node (node (node (lf 873787397950718084) (lf 31339772813337) (lf 1612349146718330918) (lf 17046741118)) (node (lf 47832447000599) (lf 35738356211759) (lf 139104127590573) (lf 138550545711156)) (node (lf 11208532131) (lf 129206375243971) (lf 1040475) (lf 136354072559706)) (node (lf 1417261) (lf 122610379350219) (lf 3309867) (lf 1417261))) (node (node (lf 1122313) (lf 136902151184565) (lf 66527500754985) (lf 16107233392)) (node (lf 120407060603027) (lf 9371810785588751548574) (lf 131407411994831) (lf 116560715481146)) (node (lf 125905692598437) (lf 14832738501) (lf 17114587327) (lf 15705358438)) (node (lf 3288719399) (lf 121510733455565) (lf 3547567) (lf 3288719399))) (node (node (lf 1433759) (lf 104466222637226) (lf 136904835899561) (lf 17046683665)) (node (lf 10805813397) (lf 9445602264933327044768) (lf 141303419363561) (lf 136352327729216)) (node (lf 127005338427555) (lf 132505178595533) (lf 141303956250817) (lf 127005338427555)) (node (lf 62126769446959) (lf 140202699612367) (lf 3375481) (lf 62126769446959))) (node (node (lf 46732801122323) (lf 103916399665309) (lf 62129722662957) (lf 11274993704)) (node (lf 12819095707) (lf 954875284410613892) (lf 2040039) (lf 126458065109076)) (node (lf 8560081976655523119240) (lf 6510272585) (lf 3178765) (lf 8560081976655523119240)) (node (lf 103916265447573) (lf 1153045214564843680) (lf 12214902838) (lf 103916265447573)))) (node (node (node (lf 303109) (lf 66524816023607) (lf 131407277777063) (lf 12214919222)) (node (lf 100615582834835) (lf 69823216672815) (lf 1957999) (lf 12214403126)) (node (lf 1351717) (lf 129207314800843) (lf 1711436585126035516) (lf 126458870415456)) (node (lf 7315365933) (lf 122060556427466) (lf 3522869) (lf 7315365933))) (node (node (lf 756683911430455428) (lf 106115288604825) (lf 66527500738633) (lf 17046683655)) (node (lf 120409073901723) (lf 1581121) (lf 9372026984762366017742) (lf 125356808634426)) (node (lf 8412490009117514285188) (lf 5436465223) (lf 141304359002353) (lf 139653412798566)) (node (lf 7449600047) (lf 139103053766813) (lf 3391845) (lf 7449600047))) (node (node (lf 139273) (lf 104466155389082) (lf 1117024664621465768) (lf 116558433779736)) (node (lf 14832345237) (lf 13624713411) (lf 132507057856721) (lf 14630469704)) (node (lf 8486322024707362447494) (lf 1080978823360118928) (lf 3162371) (lf 8486322024707362447494)) (node (lf 132504104607919) (lf 1144036915530023070) (lf 3473785) (lf 132504104607919))) (node (node (lf 86321931657363) (lf 139101174472877) (lf 132507057873069) (lf 15704850472)) (node (lf 14966841503) (lf 1026937276964839556) (lf 1892535) (lf 139652204838996)) (node (lf 1342097980676988962) (lf 5839069209) (lf 3162383) (lf 1342097980676988962)) (node (lf 101167217803412) (lf 1603340847951945764) (lf 1089608) (lf 101167217803412))))) (node (node (node (node (lf 1597573) (lf 1396146674501730326) (lf 128108474179749) (lf 15301910628)) (node (lf 117110136316053) (lf 9298023808194401697964) (lf 139104127639725) (lf 105565196386356)) (node (lf 123705863954585) (lf 126457193447558) (lf 17249018041) (lf 1917014)) (node (lf 129205167038635) (lf 8120868937) (lf 3211553) (lf 129205167038635))) (node (node (lf 1613957) (lf 66524279119913) (lf 66527500755045) (lf 14228185172)) (node (lf 101715631349909) (lf 106115691372719) (lf 69826572574767) (lf 125356540198966)) (node (lf 55528894341157) (lf 14027432139) (lf 140754468700348) (lf 139653010145376)) (node (lf 11879686309) (lf 1810525) (lf 3359035) (lf 11879686309))) (node (node (lf 918828892453732484) (lf 9150449853405433594024) (lf 132506789404901) (lf 12482723857)) (node (lf 2214830107) (lf 11806208974138999439392) (lf 62129856946225) (lf 138550948364346)) (node (lf 30239724216359) (lf 14027448519) (lf 141304224751857) (lf 136355548954736)) (node (lf 12819226795) (lf 139103322218653) (lf 3457383) (lf 12819226795))) (node (node (lf 1712273) (lf 68723839311925) (lf 130857723322538) (lf 138548666662936)) (node (lf 4228112407) (lf 55531042021443) (lf 132506789224625) (lf 16643981384)) (node (lf 89464347826477860678565896) (lf 14295793812) (lf 3293443) (lf 89464347826477860678565896)) (node (lf 7084346957107568115856) (lf 141302345490641) (lf 3416479) (lf 7084346957107568115856)))) (node (node (node (lf 1335443) (lf 1515577) (lf 127558718357668) (lf 16644087928)) (node (lf 7822230218758660702340) (lf 1564735) (lf 139104396091597) (lf 123157382692916)) (node (lf 7084274890716363292816) (lf 120410416455883) (lf 1040509) (lf 123159932829786)) (node (lf 129205167022243) (lf 6510157849) (lf 3408169) (lf 129205167022243))) (node (node (lf 1237127) (lf 136901614297257) (lf 62129454243913) (lf 15301927012)) (node (lf 828750302635262088) (lf 140200551866527) (lf 140203907735759) (lf 139650191573046)) (node (lf 125905692565667) (lf 14027432133) (lf 17249067231) (lf 136354743648356)) (node (lf 15906218149) (lf 123709890977997) (lf 3408193) (lf 15906218149))) (node (node (lf 1302663) (lf 105016045559963) (lf 132506789404841) (lf 15033573472)) (node (lf 10537361557) (lf 9445602264933595545776) (lf 132507192107241) (lf 123158187999296)) (node (lf 96218610196643) (lf 16040714439) (lf 141304224686273) (lf 139654620758136)) (node (lf 16040583343) (lf 123710025195727) (lf 3457393) (lf 16040583343))) (node (node (lf 10403111059) (lf 106115557187741) (lf 1941613) (lf 102265856147496)) (node (lf 12819112095) (lf 125907840311491) (lf 9445818464106941382832) (lf 119860995244116)) (node (lf 128105521160357) (lf 5839167561) (lf 3547567) (lf 128105521160357)) (node (lf 1387141674337476628) (lf 1013431976714698912) (lf 10201636888) (lf 1387141674337476628)))) (node (node (node (lf 1089541) (lf 66524279136309) (lf 1612345848116068390) (lf 10201653272)) (node (lf 30238650327059) (lf 35738356211743) (lf 8855504637150434525356) (lf 139650057355316)) (node (lf 11476967587) (lf 129207314784459) (lf 1040443) (lf 138553095848026)) (node (lf 3288703013) (lf 122610379350171) (lf 3375413) (lf 3288703013))) (node (node (lf 40134926082057) (lf 101716973658265) (lf 57731273269289) (lf 16644104312)) (node (lf 120409073885339) (lf 9371810785588751483038) (lf 131407411994799) (lf 12482953274)) (node (lf 125906229469349) (lf 15906480325) (lf 140203773386943) (lf 131956831289446)) (node (lf 7449485359) (lf 139103053766869) (lf 3391811) (lf 7449485359))) (node (node (lf 1695903) (lf 104466222637210) (lf 136905372803241) (lf 17046839422)) (node (lf 12684894365) (lf 9445602263833815416992) (lf 132507192074449) (lf 139650862661696)) (node (lf 127005875298467) (lf 132506252353743) (lf 141303956119745) (lf 127005875298467)) (node (lf 62126769446953) (lf 140202699612319) (lf 3408249) (lf 62126769446953))) (node (node (lf 46732801155093) (lf 139100906021045) (lf 132507057873125) (lf 119858042454056)) (node (lf 14966579355) (lf 1026932878448541828) (lf 2039991) (lf 15705210964)) (node (lf 8560118005452542083208) (lf 8120967255) (lf 3195149) (lf 8560118005452542083208)) (node (lf 103915996881045) (lf 1153045214430625952) (lf 12482723845) (lf 103915996881045)))) (node (node (node (lf 565253) (lf 31339772715033) (lf 15638257831) (lf 12482723847)) (node (lf 819738705199775878) (lf 106115691405495) (lf 69826572574823) (lf 116560447045686)) (node (lf 29139809902627) (lf 129207314768067) (lf 141304224653533) (lf 15705309280)) (node (lf 11879686315) (lf 122060556427418) (lf 3359031) (lf 11879686315))) (node (node (lf 9887797121271134814212) (lf 136902151184553) (lf 66527500738601) (lf 17046757502)) (node (lf 120409073868947) (lf 35738356260913) (lf 9372026984762366017710) (lf 126456320278586)) (node (lf 8412526040113556504708) (lf 6376005711) (lf 141304359002337) (lf 16108044400)) (node (lf 11879702699) (lf 123709890928845) (lf 3457381) (lf 11879702699))) (node (node (lf 270353) (lf 1548349) (lf 1117024664621449384) (lf 10201251864)) (node (lf 14832607389) (lf 111063963566275) (lf 132507057856689) (lf 15033172040)) (node (lf 8486322024707295297670) (lf 1744981) (lf 3187075) (lf 8486322024707295297670)) (node (lf 106114751766697) (lf 1843297) (lf 3539321) (lf 106114751766697))) (node (node (lf 117108257235091) (lf 139101174472861) (lf 139104127639781) (lf 138549740404776)) (node (lf 8191210140627843104918) (lf 56630687899719) (lf 139654621610166) (lf 14630469718)) (node (lf 102816082665643) (lf 8120885273) (lf 3211535) (lf 102816082665643)) (node (lf 103366241058964) (lf 1603338648727093284) (lf 14228168788) (lf 103366241058964))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x11bc1fd45c7824a07b42ed85c68c97192c326836f0c911ece18a83fc8f630ec429347af86460e923d6c53d0a4916ce29e85228adf15bc2d947ab852208123d4c14b082d15862f185608aeb0984162455f8aea00fa2aec55f0ab90a2616e832905f50a1e1448041050d1dfe2a787a70bd2123c3bf47a78a4e14941e5878e8f230d643c845e984fe17a23d2c31b06411e8e19c8047078e12623d0c33505e91e662118025004e17f422085ad881e181a05cc3bd017116762ce87990a05036606c83390b590b3e0f282ce838b0714274479f835a011a0b3c1d702cd1e762e185ba8f370bfc20947998ade177a3cbc26b03f11e5613b85288f27122c02345938ade164a3c8c48b09e11e3e24785ac8bd7127c20945d98b3216ba2d4c5a904d116662f385988b7b179c2de45ad8922011a2c6c7710b19167e2cf85eb0b5915ae2b585d88f1b12bc1ab84ec8b230bcc023456d8ada16423c2c495008d1dfe1e485228bcb179c2f24765875a0e7a390c56f0b3917a613e80468bb715042cd45cd8bd617a22d3c5d90bb617322b8c5710b4d1c6e23f852486230c442cc45c38bd6170a347c335008d171e17483fe86370cac18d45bf881e103419b848d008d15de0c7846c885b0cb40d28046816702cc38f431b865a148a18ac5bd0623179c2eb424d8b4604462e885c681670c6c393878f0aee1c9421680b3030e193c302811106560f2c02341118aee1c9418d8727016610b4231818d031e061c327862d0c0a14a4291831504a20934138827b002a011c188832900b60da4297806b00fe044407f431b8aee1c9421680b3031a063c0c3864f0c5a181428a831b0e1e0c7c18e8317002a016c02380bf077a16fa2bbc42d016606340c781870c9e18b4302850f0a221c9c387831f063a0c5c00a805b008e15dc05f82af01be095a2dfc25701fa0e7a2bbc42d016606340c7864f0c5a181428785110e4e1c3c18f868f002a15a605f839e8a8315b42df453b812a0812216c0b3031a061c327862d0c0a1dfc21687270a1e1454392870f017a02dc02d876d008e11941dd8351073910b63bf80b3031a061c327862d0c0a10b439285110e1e02f405b868f0aee011c1ce833908c910b63bf842d0c9e18143c285290a4e13e4237876d08fe11e42a0853b0e3a033c38d87210d9e1c8c39b84fb0d4a08743b085d70ad216f41fd82e106d21d9437847858efe02cc0c3864f0c0a034c02383c90eda10b4292853b0ea51dfe327842d0efe0e9438785150e4e144439287850c0a1e343b683cb0f1f13cc3a9478d88ca18b4327842d0efe0e9438785150e4e15dc15782568f0b095c29885268eff10b4059818d030e1dfc38785150e4e14d412b477f8c9e18b430283a30d1e1c9c28787250efe0ef4023442d81660634327862d04a21e14393842d0e4a144438783a50d1f0f5c1ea805a885b1e14393864f0c0a09c413b877d0d9e10b4347478b8ad216640f7442d8f161c8427c871d09e610b23c5c4a908c910b63918225085a140c2ea85710b861e2c24e84648f17104c38082ff0dbd1e1e378836f0dbd1dde00081270eed1e160598251030e193c302850f0a2a1c94387827b008e1dfe1dd83a281730eec02340b38166096c316864f01721c9c3bf857708da119c05986050efa1c94288870f063a016c3c1c2ad04b91dfe05c872701660abc12e477d84f61db218ac64f0c0a0c7c18a870f0a221c9413d8279008d02e6059864f0c0a143c39280b904b60c6e287872504f61dfa05cc46b0eda09ec12d40b38c9e18b430280b301a202e405e80c30aee1c9c287877f0e4a1db423540c388ce11b40d8832d008d02e605980d10c9e181438780b90a221df2059c64f0c0a030c05f80b30e1e095428887830e4a1db423340c38c9e18b430280c3017a02dc12a878308ce11b43b6831d0e4a016c28787868187030c39186050c5a1c3c28a85110e4e1c9418d801504aa0a3c3c182ab054a119c35286cf08de11e423f821d0e421c6c21c875f0baa175c2b885690b3e16f4101878507f90c6e3c582550f060c6c236478b8e1e145439382af04a9030e302862d0c9e095407a878308ce11b4196831b002a030c05b831d008e016c0d787898396046a061c70f0186145428880d30e4e1c9429d85268637193c316831f06361c3c02d85150f0f0ab4393478381ea193c3168605039e016c25c834d0e4e11ac28785150e4a1c3c05b876c81731c3c28887250a2a1c9c235864f0c5a181412f80d104e209e413b86cf008e1a3c18a83110f0602e400a8467093a12a425987210e3a1e1c27987228f0f089421685030baa175c2b885690b86166420a81ed0f0b050c08e811a8f071c3c28a87270c9e18b402d87818976119a3bfc64f0c0a143c28a87250e1e09e418b80468aef12ec25c805a8ac700fc2b185768efb1db4392455d8aba00023bdc31f08d51de60008777807e15742f085748eeb080c3b9c5d50ee317ac2cf476f88720ff23b6c487090a011a3b5c31d0ed30f541ce476784d6095a3b2c2e90dbd15fe2bf80488ec70b742324761885a140a3afc4390a051d76112869a8eb71d6c380838d0db51d6e1bb837b0dbd1d663ab869b044a1a0a3abc217043a1a1a39bc7370e5e1ce421287468e6f1cdc394842d0e591cde21384390e6d1d4e3a987558eaa1bb41bb86f08eab0e0c1b887008ea71be4384836d0e45) (q (ReplayFast.packedGroup 6 0x1b8c1c386f68f0b124c3c2485986f617f242ac0d507ed019e01280270821013642a806300ce01341fb485786f61b8a13ec6870fd609f43e5485580c6019c1fa45738782149a00cc57d0ae60062429c70b0dd20dec3a6483b9076119a428c363109f0b74426c32905ed212e28b881890930edc1b1484785ea1042422c6dd06ea1bfa41cc8390739210e23b840a9083068c233481190221c8a41fc411107b185c235483b8c2e103241cc0f70745022e067806d01151dd623f8528886b10d40a587750a05190e3218009001a002c2bc483788560ffa41ac00b027d20ce00585b890630c5c1ad481190220ddc1ba86e6905f0bc41b1482d8a4e149424a80b883771b5c14886ae836f06dc0dd81608c17181c23f860a8c1313d4304482b8bb207ba0c2c18508cd20a603c81ee806300340048030904f120c2084825888e10322cec59d03d9208e06d8364904307bc405c07306c90ad629382b50a451fee34383bb077a202a3e8c34b0f811ebe1db85270a4606c43d787d1103e036c023831b074601b43fd481f876e0d9240ec71b0e89206e23f87448f4b103c20581af02751e1e23f87870f9a148a3c3c4950a4a06b40d1841108ce11ac178834d0f490e061b686fc85af0b5c1c086ec85af1e1c1b682d690331c9c38683750dd5205e3a2847f081a148c29281ad0f992056228840c90270904286429b85360812408c75b0e11203e17882de901b0a4436b480b8eda17a429246df8dbe0e0638083810db520260eb859e8dbf0dbc1b686de900f145c28c87188d0f148c293827f0ed91a0e18d82df066e0cd4291467186da1bfa115c6710456089433546718ce2089c343466d8cda088411386828cdb19ac10b866c8c3b098430e48058a2e145435c4803831e1f4a400c1c9039a046a3ffc7ed08c91ff602c834b08da18640c8469b8a261b02149c29305361a6a3fdc0f701811ea6340873d0f521aba3fcc351098201541ed47e1804a008c0fe47d980a6013c1ed47b989aa136c232463f8a2618ee28786c88c5718c4315463781f6028201dc061007518c6318870106fe198231ac36701ba0d8a319c5110a261ae2318c3770722197a317c5c706ee1842316c2dd05da189a311c00f0c4518ae391870906f21992314c0430181189e2328619093518962088617822e185a311c08303fa07ec0d6813c8c430c7c18b839505ee0d8a30ec223024a07b230dc31f05bd186623281a508d9185e0d0813a8b3f0a4410c814b0406167c16145db8856176a2f5c4250bd5005630680148c23180431046038bfe18722f3c5fb0c35178e2fa86188ba7184430b45c78c0a179a2dcc60f0bc516de30a85d28b07182c2e345818bfa16e22bcc5f30b6d159e2f785828acb18242c044418c0e15e209fc5f10acd01962fc856480bb180c220402d804200b202dc025027d00f60df80648077008401e4029804200ea00cc05d00520062006c00d00b5002e005805a8013002402d40158c6a0052310c6290029187631380148c37188c00a46198c3a005230bc63b0029179e31680148bc718dc00a45d38c7e00522e3c633002916e631280148b6f186c00a45838c2e00522c0c631002915e631780148acf186400a45658c420052220c62b002901460288014809f013c00a403180620052016c02d0029014e0298014805f00bc00a40498b720122000c5b90001040e2e9810285b7178c2c1414d8bce16dc16d40498b02012201fc579007d00062b3800082071594000407b8882171a02fc42b0f7100e602f81028037006c03d402b8056053200cc019007104fe0d0813e8f43152c3f041e9846a1e5a032c06503d108c611887d8860f009c3d0403380660c1a184c03306110be601382f8807b00b401e435b80ce0d6a1aec06706b9022e011808a811f008c047408d80460232048c0230121079e03281e6821f018c087403b805a00ea04fc02f013d0576018815c814300bc05042f5804e0bd20a0c0250281056e018815a82bf00c40af41598062056217dc02705f50bde01382f685fb009c17e413d804a04f209dc02502751f7e01187de8f830ca43e04289804e0a220f4c19f03d11fde240840c8feb037c1e68045051903662a780d88fe715543f8c4570a190b5e1ba86d881b309c406c82d6869313ac1a484f0896b0c7425a84648fdf03dc12b40d98a4a036429347ed88f611f402347eb8eda14923f4c18704a915f62be80488fcf06940c941bd837a06ec101457b807e16e42bd47e589d60ccc27747e386ea1bc22b0c56100011f8613885248fbf01b40678090827f045c09f4119823209523eec1a104a91f6e0c782548fb304dc3cb4109821202f407f47d78dda0dfc32e47d58dda0dec36c47d384ba095406880c28f2712343c944978086010424b47d1876e149c15ac39f073a06c4068831b008d0ace15a805505651f3e0e481928f9b0f2c1e480468f970f141e380468f93010c02282848f8f086414882028f8b008c01383668bb704942ed87b88f8718dc02d45e189e61c222bec5e10af9176e2ed81ec8f830b74191479d88261e741fd47bf8046036c3c747af8046009c1b445d187621d4a2dac419049a080a2d2c5b50b49173e2e885ce8c97004405f87ae809b01341ee84f30ca10f76326837b0c910136325804d00960f6c1d683dc8f7b130423247bb810e02ba3dcc12507f91ede22484c08f6b) (ReplayFast.packedGroup 6 0x7b4092860a852f1f142ff8007000a000c1b885b88137084414b809b04090a46132882884d3084414885748043008c0108003015602bc0f2c0ed0141075600380050006097c13385d30a92149a00bc0050006001c00b85ac833b18041be85fc802f005c307860106da0dcc302859f0bdd005e2c78023004a005c2f9826b03fd005e2c785f503aa185400380050006079400b80678a1e174a013c027004a108c2074017800e0014001813f002e181c3058066802f092400380050006143c2e98271024a10fc10b85030bae166418281f103da032c0018005000e174c15e85ed002e11bc0ce82690b5615ec239860d0a9e149211ec37f0c2107960f281d50a1e18520f2c58f000e001400185d303ca159c0018005000e174c138823d07221812163c02700460edc1b4423d8006001400385d30aa2149c1e0838b0bfd07962fa8217000e0014001823d03ca005416384310a050b1e11e80230042172c05541e58b1e09c40108005004a079416382cf02e6113c150815e859f153c16745cb8baa1dc42c782710bea085c0018093040a0a3c12b80f3014116b63e286028b3f0904011802110d5163e0ea86150a2e17e22bfc5a5040d14762dc84cd90b218020eac007000a000c0ea86108863108c0138025087216b220cc3d7073907560038005000613cc42c85b8814b029416241bd83aa06f426643ab831a119a1d4c62f0b710e9e04a8610814b040404980230042029405485ee86170a6410142c7804200941634305887e0494181c7b30a050b661b88610858f07940bd429586e6159a13fc36d0bfd07be17582e70ef1074e1a583a282cb120c2408046829b021c0fd411f8086010424c405f85020a0c02340358a4a148c14082830d1d006627a84f70e1a1424283820f00be00d408f86690486006440686ea82471494291840d01be1e7a00cc2e10cae185400c88170e65047e01a805f0e1a141c40486570c2a01f440386c90116149429387cd090e1d12045c27904f61f3402383370a4501f63d783b70a4e148c13c827b066e011a01ac70d04fe0c143998509006a11bc206811d0ea213dc35781eb09ea1cf4107824304821a0430b86d70296099c0f685970ee2080c14782910d92097412a803f835a022a01ac3050e661d4427b86af09ea1cf43868509041e195c32a863d0c2a184c20c874b007e163c2d085af0b96040c12182410d021b5c0a5843104ce075c10382030e8a167c0b084cd02ca0b1c049809901360a3c14a86c9023a047c24e84a1006a04043e9840d0fee200c2bf80a9034a158402382d900fa16da081c27f0e1900fe3a8870d041e00fc33481030dae18d4375410383a6202201fc5990bca10643a583050e661d4402f82e109ee1abc27a873d0e1a142410786570caa18f430a86130486090434086d704ce075c0e981ed03de167c28e86fd023a048c08f807500f21b241d383a90756103438c803f0e8a0cdc081848306060534023830b0bb702dc1d14419860a1ccc3a884f70d5e07ac27a873d0e1a142410786eb05fe18d436b85db04861a040a58437083217140e9880d86de1bf220cc419093a1d1423b883a83a7099c2f2859903a6208231ac70d0482176e1be866887030dcc3344305841e13dc27a870d00be0b8400c824304ff19a41be86ea83a70e9c28e40198e7a1abc32a863d0d02052c092842b106e16ec2e085c30ee2164c3d48415040e058c17f8305037a026c04a801880bf13dc35781eb09ea1cf42848507041e017c3a8887b0486090434086d7029621cc13381ed0b36165c2b681110ee2080c14782910d9209fc39985db085611bc2388161082a1d2c0e9849d09d509fe20787a5025e185c12a825d01170344146405f89ee1abc27a873d0e1a1424283820f01161a040a5887307021b2431a846f04fe207439985db00be09842dd86d70ee2090410380950cd109fe237814b0cae185412f81ed0bb6165c39987710f0a080c13f880c8c6b1a04439873d0a4a102c12f873303da10ac2cd811110f21ea21c0c70d0a0e195c30a86350a4a148c13c87cb0f9a0e04393463581161a0427a873d041e195c30a846f0c6a097c13d85db0f0a1cca31ac70d0a0e195c30a88770dfa18d43f58744811713dc357870d0a0e083c11f824301161b5a43bc36f0dd521ce08e812510fd022e0f586570c2a19a404a887311021b2404585a1040a0a3c43b8808811719a443981eb0cae18542cc81ef04be1494293880906ce1f3404581a504b522061488261040a1e2e3c585a090ff103c399487b8cd221cc38684f70d5e02540f584f50e7a083c3a8887b0b2e0dcc3b886fd040e08141b3863502960a3c0458681047e21f436b82910d9121f612b825d03460a3243dc509041e07c40f7811d04ce103c36b8733047e0494340487985fe1baa43bc36706c6022c3e6887584ae068c12e487380e601dc1b386fc90130dcc37e426384c620222d3c4cb0b4e140a438c0eb07dd188634383ad01160e7c31083a290df03c4087486d855609523cbc0b30d75171e327800b0012171a3bbc1210eed08ce11987968b230d941b380df0b2110162028407067500be005800d005d21ae08680ae87270e4c1be870890d30dfc36d486788de148a432c54d0a45218e1ac83ec90c3078c2764311862207ba42fc67306e219d242ec1b105091a1e1d6836484fb1a1c1e3827c90b7))) (q (q (ReplayFast.packedGroup 6 0x12c15a459d809616c22c9c04b0f5d163e02585aa8b0f012c2d1457b80961682005c04b001500260258008801b012c00640d9809603622bac04b0b3d15ae025859c8aa3012c2c7454f809615ea28ec04b0ae9134e02587be89a3012c2b544cd8096154221fc04b0a9d10c6025851c885b012c26940b9809602e2215c04b0859109e02584cc8053012c01440478096011a061c04b0185105e025843e87ff012c21843b5884e0fea1a0c04b07720ed402342db81ae053215fc04b001a20ca139c04b07aa0f5c3e1420787e20fd4198835c8407012c13941f185b6161a0ccc04b087e119a013c4d1004d0526025800d1069039e07e87ee8197084c0a5842b024a0ffc2dd85c10b861dc42c98721082a105c1018207029205840f681f10682039c0cc82bf019615f42d445ad80960efc1e180468a430a64296438387061d4428887188707143c28a8716841f012c14185e108fe148421f848701a603741e583c70706096c0c7820f0ea50c0e21c83028707012c14185e1087e0f1c1e586550b5a0e0a2f0c04b0caa0a0c2d68525050209dc2cf858f0707201435a86bb07061b220c8c46b08ca07240c8438387060db42f046718096002c004800d00c9195e29984648cab012c14185ad0a321954140858f0e1e167c33886ee8cab012c28c82830b5a16fc1e3870f07961bbc403838309e61c522d6c04b07760ef402f85be8507012c14185228a97012c2a585ac8ca3052c21b8416847f08fc3f9464f80960c5c02383b301620e7a326c0b704b519260c384668abf1a241bd868c837b157c0de857c8c8b0d741f6464189d6067c0f3463580960c7c18b80b7017e011c2f980508c5f0ba4316c2ff08521e7230ac2110f55183e07c82b08c1b01041e6402f80960024017453b8f1614ea2fec04b0016003400485d2897f07340184385870a197a018c04b006112f602580cf008d06e625e8059097d007600e81b8861b0c342fe4305844e0c1213fc3510ff900662798018822f045c13f460b8096002c004800d0ac9179e025800b001200342f3460980fe01c2018c00b0061181e13885268097012c324458d84ce08440f6457f8c2e09521d3c57f0b9104f608b813c8227044c1fe4163840e16340b1404b80960e9c327460588ea157a1eec2190856052c20a85c90b4a0c2a026c4790a45012e324804d07ba1944283804b0c9a0df4320422985e218b2025c4f70095086e10d807704ce1e2c3024167888a00dc1148166868702340ff433f867e0d0c2654605853214ea300c31f0739131e29f8526894f11bc263852904be0b0a031c0bf04b5018605f83a28097018c030804b00d50a7614e84a70a5901ae05780ad00d602822ffc08706c917f624082ef08ca0d3c16f45fb8ec621322fcc18f08d517d60fc827384e609d4023440f83fa07e4206840f01b60cdc0d880468be711840d787890af517c60c687808bdf063412a81cf08cd17b612b825d01be068c02345e98672037c02345e58ace0f1c2c7854f04f214922b3c5270a4609ec2a74283887e0a0c29344018c8a002c004800d0bc5007e00f801d0801074e0e9839e806b1904005800d0012159a001c003006901f6001807c8117000c045405f8006017a017c003005d172e001878482cb000c0b245bf80061faa091c003024516460018590856b000c15a45b1800620b22d6c0030ff500c600180308b57000c3c345a38006200a028c00300a1168600187fe809f000c02740538006014a06cc00301b1167e00187cc8b3b000c3c9458f80061f2a2bdc0030fa515d600187ec8ad7000c3d3455180061e8a2a7c0030f1d1476001877e89a7000c2f440b9800602e2216c0030859133600185be808f000c02340c38006030a21fc0030ed910c6001877c874f0dd4326437f866e0bda1bbc32906410b9e00187d885c7034406042c78782219213fc1a10321035606a82d284fb085c2ce423d8b721844117c37b0b01083e0fd81ff047204f20dac0030369075629f852283730bac1738776836f043c1f94149829206dc20a41b58aa209f20cec22f0fe102960ce85b880bb12dc1d5402789a60fca012c3b10a45008e17183fe80430e7400bc35108c9000e266860f09ee000a003c37b0c2100160dc81b50585000e00380050006008428e85f5002e17ec14c837e8043008402e85f3041e1f82010c05d0be6008c00380050006009405285a30b4a04442ef80270c1e07f411c813f00421e6427a8565082e001c001800509ea159430082ff0b01009e011802500ba17cc0fe8007000a000c28180270be208dc0cec23d0acd02962fa8007000a000c10280a50b6215ac0ce85b900ba17cc0118007000a000c01281fd03aa17bc11b813f0a06009e21f80270c0d07562fa8007000a000c1d3419d833a17d2052c5f5040a01742f980170bf6008c01281ff04be029202ec60103aa18141bb8615000e0014001850f0ba6145402e82c704fd065e0cb82c286ef000c00380050c02075430284f306ee16e20eac003000e00140ea8610852f073c15c41d5852e07541bfc4f30c290b3e0c6878283ab001c002800303aa019a0cec2030043001c0028003033a17bc0108243027e0b3c2fa41d5800e001400181d50a2a01720eac297002e17ec2fa8299000e0014001819d0bde0084121813f0422075410182cf829618220eac5490762148c0ea85a10b32) (ReplayFast.packedGroup 6 0x6cc26c841b09810bee29a82c3030e14cc23342d9865211aa145c2d901fa074c0ef82090f320d2c17d815d056611941a8800d0b020a2c00342fb8a6a0b660ef8209080e18041ce8317108d0b2610181fe8413074c0ef884f0746094c23541d383a60824178815d0f16077c3cc82ef04fe00242c082c9057613dc003c009000d0b26104878b03be074c3cc815d05e20bbc13f80090b020f4430883750b8d0a2e22887b68413077c3cc815d051603f413f800d04110a2e0ef815d0c02082615982c905e9074e104815d03be0b643c582fb00120a2c0e942fb82ba077c3c5884f07460304020819085df0a2c1cf420983be073c2fd820885b30a243c7820905b209fc1ce42d985120bec1d142c9808a0642104c1cf08c9077e0ae81df04120b241788779017e160a164c15d03be101c10482ef0f8a0b2422a803b0566018416c84f7057207a42c1800d0faa0e8c1e786370fbe1424055837885b301843d942c982ba077c203820905de1f143ea834b05b20b223eac5690f3e0e72177c059038e070c3e080610746014412780b705de1fba1a5c0090696018216cc66100190b262dc82d90c05082610482c90d351f3639a849f0e7d1efe1c387d4856f1f3437e42b386520b7417a42878d8a145c3a742098f8a077c20387bf05660adc02c87c1050e14a41d180d10e860304008820903fa207c3e482f4845708ac28142878f8a1efc15b815d0386071c0ef84070fa60bc4179805106ca020c04082870fdf06cc02347ed8d8e1fae28b87508fc30dbc37147d98a2e1ada3e9c6f70dc60dbc38347cd8dd60dbc38647bf8a6a1efa3e5c6b70d660df432c47c580ae1f043c747c390961b223dfc4fb073e0e7407a87c100b20ac20efc1df02ba1de405f879f049e14a43c58639055a1ece3b4870e8f3f1f0416e80528ebb085c35446d58e861a1a1c7c6e30e3e0e3c33141df83be1de407a828b8e860d920efc28b05121e7c0ef40b381661b8c1ba870683bf077c0ae86d50c711d5e00480148dab0a243c787690f65077e1458289055a077c1d146ab8c521aac10886d48c531d5c3ae438786e20e1c36d428b85121e3c14542fb801a002431482fa8f6700343d7c0090b050b8e17185288f131d1428b86c085170a2414583a28e8701b43c4469b8d361d0a145c2f905fa004431441cb80860114145415d82ba1e2c005879903961de4127852902ba1e2c00582ad0c71072e0ae878b0396002a3c5c0fd01ea0e7a3c2c6eb070b0dec38641cb8f3201540e5800f0f0a1de20e5c15d00261e2c1c284070396002c05e80fd07421f0418b82f48397072c3d5c18902351e9e15682af00151e8e38483730cc91e7e294824f07451e7631f85170d8d1e660e781c708cd1e4e340874f0d2e089c340873d0e9e10d4357478b80260bd402183290f161e3e07e80f507411e2e00780c107451e2606780c08f0f212c36344218eb620420aec42102ba015c00781d30f0b030406783648843004c1c2840708420c3c42346ad8dee1d041b8870688430e14203815d00ae004c0078421108e010c06083a1079e0d44232867f90961b02329c42d0a5110860ae80570026003c10580c100860bd2164c5290592148a105c3d50741057602c815d03a6094c210840708a6111c105442180260bdc19487690bf2074c0efc24f0a5218e20b5c54307d9057602c81df03a6094c27a816b080e11540ae416b83a6093c294816b08420d2c2fc8639883a1d0a210c0130f0e0e72065c7310c72194c39d867f0d5a032c34a415d89ee057408d420b8236082c0ae441d8a1e1d120efc16b00ae1e14203841d03a60bcc129824f016e046c023841f02a203cc0d981df08b910763308785080e05ac00982f508420ca42fc83a10372094c20e811a8f0b004c3c28787861e0bda3c2c5f9073a0f3c3ad87408e0314a429182710ab519861e78752846f07e40ff8237011905ae279816a870b004c17c4379870a198432e83790de119861b683730cc10e1638083850dd905ae3c284070f0e074c1798253049e02dc27c845d0236011c0b581b28f0f0f5400982f506520e72210c40700260bd4194832f07420d4c12980330842046a3c2c4f908b1001e0298007057d1e0e05b80db04b51e0602383170af51dfe233847b0a3a1936101864c81e7072c15c406f81e601bc0504655801619523bec32f066a0fda140c281092214923bcc1d30f820e8a3bbc3b70b3a148c23f85a101a2036c3b6c1d307461f041b4472189da13a40df819f08a6079a38cc57b0a3a17ea1f1c3e306c51c5e18f84648e1f00342c1438b87160e1c32d468f86ba0fda32ac009001a16da0d5c4ef09d206ac0f3464f801a002400586108beb011c17983628be704c40fe45ed807602b22ecc3d30c9d0b0e1cf839d016e0c5c02341ed858617640f644c78782131a2f4c3f710de0fb2247c4d1091e149429183c900bd17962938523091f123c02f418b895e002a0abc18b001505460ab815108b917861f784e307e109be137826d008d172e29485c184f616fe13c80468b4714f42b3419b8a9a168a0cbc19b032d012e02585f28b63012c2f445ab809617b22d4c04b0be9168e02585e48acf012c2b3440f8096103a0dac04b0369000e025800280fb012c03e408b8096022a02fc04b00bd168602585ca82cb012c0b2459f809616fa091c04b024516460258590856b)) (q (ReplayFast.packedGroup 6 0x58a0a9c2330f8e03d43bc80bd017e160c22f81d30842054c1e7800b046206240b6816a846308c40aa800a84671f1c20382890ef20bcc05e80bf016e011c20f82330307060c08d423380a608ca144c7c7080e0acc0308839073a1984119c41f0462160a0fac6f702571c1c1b986628107063c12e40078f8e03d40038083066a0d841a080a584061f741644083800e0d9404181f50f8e029409581d309e60b9c05287c7000e04ac0fa85ff109e17e41c741f5800e02943438083011203d427985ff0f8e04ac3ca884f05ee074c41c832f079e21fc005818904aa09ac28285e88257101c17985090b51029600380a50bfe18aa052c00706ca020c04485ff0f8e03d414481f50256213c17b81d310720cbc05283cf0466002c27281dd0bd104ae07a87c7000e07d41b282890106213c22f81d310720f3c11e812b02a608c20fac3650512020c2ff8343109e116c01481d310720f3c11e812b001606240a781db04aa07d40b9434388b20a26041808905e6080c023853704a9001e183800705f108ce0058155031205ae20d81d0828702f41e983a0800f1f1c07a828900c2101c003845108921154423804303fe07a403084f3110213dc1d1825102d6050c08d858282d7108c3a287cd0da61b8c39a867d0e0e1aa417f821910f1001e20387c701ea0a24030879502d60bd4021832f046613e43a98407104a15643e3806107da21341e7841f04621604028800684631eac005416b88421f1c07a82890f2a08c417a804302d60cbc02286ad00c21e043dc883b0bf212ac42685fd0a1e16da0b5c2f5065e05ac3a9423384d608cc1a1416b87a205aa11bc4a90f0108c63e3879501ea0a2422e82f504620cbc11b8869084122062fc80530f3d21a62ac83ed079e1ab43cfc4651076130211bc7c705ea010c3a980f50512018422e8407046e0f441d0825108d61ab229bc1870a6d0a2619482890406101c12a8257059202fc25e818703061e7a3e3c7c7050e21a243fc05100a6013c41a426384c61d423e3c2f9050f0a1c3e3887f0a0a1dda43fc7c7050e0c1c291854905ad21ee35983750d7521e614c85b48f8f1f1c3f648778bf61de43e0887380ae1d0a3dec83b00421ef2131c6c90e7a1d2c34086d704c61aba434c84f05ee0cd440847fb8b2e1dc420c47c789e60a1a0ffc1ff03f208ec0464785876e17421c9c3930d690a1e14384208833052c3e342878ff6106414387850a2e1acc1bd86b687270dc435b42d589ce0b52145c28b072621a2437c031005e08320ddc1bb0d9121ae14c86b090cb002442cc0070b01215628b850f0d8d1fb631f87ec909b0f4c1d080eb07e51996373870906fa19923ebc08506c9008618e80208f67055c36a4017863a005a3c7c31d079e0e7236ac467097e1ecc260438b8f1e0e2c3eb44198daa0f5c1cf841906522134075805706ba0fbc210484d87ae015c20c839f06521f0425482fa8dab213421083d10daa0e7a419c009016a20cc023484d8ea60f44159839c81ab036c06a43118622140a41dc465039211aa41bc837093e145c36148378a2e1afa41ac59d0bf906060c08051029e046a1dac0090bfa182c0058441002a11c41da41298252046a419c4bb0302119a416c0bb009d20a635882990d3120864278838903b055c23348118bf60d9217dc0b101760bec02347fd87ba1002311c315106d17ee1ce80f707450bee0c2804e81ef03dc3a1428b8cbe0dec32d41e5815e188c0f280aa83a7213c17b8335073906ce0ee84ec82bb0f4421040f582ba074c3fe82fb0bf603d4145840709ee13cc40881b305721e8431c41b3836609e431c4811817218e2145c15d0516074c3fe82fb0bf6204240bc3cf06a50bee3fe81d302ba0cd4406881705f6101c2248847068213cc1bc481782ba0cd43fe82fb080e211c408c3b709e618e2406c45105ed06ce0e381c303651ff60e987fd0bf6057430886ac8bf70b7423587990ec6094c1d280fd0bf520260c3846a9007114c17b40f581fa03d23ffc46b063a167628786548a6f060c2c143798f32061c233846b063a130215dc0b904f216720e9c15d066a0aec20383790f3214dc0e98847075a09fe42586bb0d660dd435b41d38026074c13f80fd00191ff60ae8611060e05721a8c39508ca0d44260453786f2057429b84f30ff914de1ca853708c91ff61bc815d03a610843fdc3ad060d1fde28986c48f47002401a83730c05074e008831f03a50de615d87a305e20de43d747d98766011a1bcc53502ba0de43d147af8f5e0adc3ec836f0a2e1aca3f9c36f0d111fc637c870906de1b9a3f7c6b50d660dbc35b47d58df61f16374836f0e151ede06e80df03fd1e8e0ae87a3075a19fc3d184f30c2205723d1c2bb080e1e8c0ae47b3823601423d7c6b50a2e1bf23d1c335108d1e3e3d186f88bf70d4400644d980e2013a15dc15d05160eb42fd84d901fa1e3c1ed805909ee0aea3c7c15d051618461d684208aab155443045fb8a6a1362299c00d00161eba26cc15d05f60de600882dd03a50bee0ae833505ed03d602b80f50f820e92145c15d04130cd417e41d383a60e920efc6fb0e160dc43a641d381a603d4060415d82ba077c0e98209080e1e6414582f10f160bcc17d83790696014c2c0800708a211241ae84c108ce061c023850507b621541b2437985f61e642b482c3073e014c0c3824f08ce) (ReplayFast.packedGroup 6 0x3041e9842081830dcc1c4865506860dcc1c48655017a056404180c082b30a3c15487928183104430b80c10275039e11382ed0712114c00383a9082204c40ac83ab01fa03ec07381f3041a13fa1d5c38906e6003443243a987120dcc312846b073605ac07e825c844f0bb41c4837308a6001c113838f07520d0e20881390685037607c80dc87530dcc1c4838f082202f430b846b07520c5c16186170752011c06f825a875306b412d438f80120afa113c2ed000e089c208813907120dcc1178343817a0b0c1d284ff062e0aa42d5431586820e1c3aa40dd81ba01c2113c2ed08a6001c2118226845f002c0068009045e193a113c411062a0d0c113438d870e0b0a1a1c61708ce12742ee81110a1e0d0a1c4c4ad07550e1e1d787d886e70c742558464865f1efc18ac2e70eb5089e42f8503070e089c34542ed8e820c54356800705cf0eb41b142878632014a12cc0450c1908863e787208413095c12d81c70325077e4308046830706b414641638bc615942dc813f01eb088421a40c1835a0962003c01109ea001a033c00d017a0e92003c0070f0a001c19a80670c220bf2033c00701ea03041a082f10f8e0bb400380c100220bc43e38341080e019c1d28809017e107c0c185828183019c003833505660e94069832f03bd00460b180110412001a008c38909e6001c19a806702c60dcc14382dd07120b9c00883a501a6030402b879f0f11081e28282068713058c00385d107110a4e14981ba87130dcc0b181df83be1fc4289839286e7058c0338007066a0acc1d280d3008e20243e9436d840607fa1b0c67302961a7a197c04710121ab214ac357102d058e0b184f300ce001c1b083b707720cbc3e3801105ba0e94060805705290cbe00383b701ea0cbc31c4361800e0edc31c816308a2213c00383ad076e0d04404863f0f0d0d0e38586e90f361cea197c34106530bb440443158dc60e3438f42ed873221d2173c45105f90b8e0d1846a81e309bc12c406780ce13cc07842c98e3e1bdc1b6870681e3001c07883b707620b5a078c007066a0b2417e806709ea0b8c003834101e21fe408c8007072a1d8c23481870f8d0b8e1648007066a0eb417e42c985920b5c003839701ea0bc41a088750f8d0b26033844901e2001c1ca83cf052b1e7c31c40f180ce13cc003806708a20cd417e83ad072e03d407885ab0cfd03c6003806708a20cd417e83ad06820d8422b803b101a1dec00b818707b603ec07880a910961f2a033c16300ce1ab20b1c611000d019e0b18007072a20ec033842082c7001c07a87c7066a0e5c2d5400782c6001c282852280cf0f3c1e9800c800f001c16e816309e6019a0c0c18104e30dbc1b9865a83031b6c1c4865e82c7001c16e839d000e0b74008818102c60e8c41c82e284db1a2c0928672848f14a417685be8303001c16e805d0302001c16e83a3016e058c2df852882c705740b1417f82fe0952118c75d0d2106063a082ed10b5058e00382dd00cf18e402ec839004220ec006400780ba001c033852302a7152408cc6e30e0e0dd438f4067800e13cc31c805d800e1f1c02e81190ad20e741cf82c3017a09440d684f30652203418e87c700ce08c43d940678652203418e805100ce119a08cc18100bb1f1c07a852900ba1fa4161406789821124427405d800e13cc07a87c70fb60174427816280bb017407a87c7000e112412387bc80bb03d43e387db0a52001c22887c7109e01842e9805300a220e44068045008609b2003c2130f8e03d4003815300ba019c07a87c70426001c14a802104e2018408c879e84e303d43e38247000d04661e883a880cf03d43e38213000e0a54138811910060ca403083a304a211a425484d50b6e148c03342958bf20e6c041428984fa178a138c2130f8e03d43ed81191006010c022832900c220e429480510ba6014c136c2370b39046602e811908b5054e0a983290b820574094c1530736020c12e8187031a011c06d887f02520d2a115c2470f3d0466203800704261f1c07a822b0eea09b40c78119023509b60ae8163048f0e6c12b422b800e084c0c0c7c701ea054c19482b302a60e6c12e81871046011a0a9c3a304a211aa094c0fb00e1001e109805d0f8e001c07a82e1073a0e7c161815306520c740c381290302200c12a8187017a15a413681ad0daa02f42f8800b057e182c32184fb002a18a41da83150ec10606094800704261f1c1618187073e02f41ce831d00ba03d4170842304aa15a413681ad0302161c400800a830316e42bc84410aca04fc11581250c4504a610987c7080e091c1ce831d073e02f4161818708ce12fc2b4818102522162123c2130f8e0e7418e839f017a0b0c0c38467097e101c0a9856900ba060c2e9805108ce117425487fe847b053c0e841b3896215140d9423383361082109c74102db215c38341538f8e0b0c0a0c2790a5101760a0805d109e106c232405d82821f1c07a805d0836161a02ec1410f8e017427e84f9089600ec22384b5000e054c3ba85230e0209c413c827b048e0b0c02383e907a60bcc1a5864f00d60a54301415382821f1c02e84f9096a03d40a9816306520e6c12b825d0346011c06d883501f613620b5c50f0bf9058e030887e82a71f1c2b4823c828308cc3e3815303a6213c41c8007089e01842c182f7008a050411883cf084100de1098037012a)))) (q (q (q (ReplayFast.packedGroup 6 0x9cc00880b9033203d406e845309f608dc0b4801701ea12a423b824c82d303740b48010846f004407a84db09aa08dc129824d8be20c54233838f031e061211bc4db002203d41b9825283330374008819901ba08da094c419049a194207ac4890251005e00b848b099e192c07a853884a7136c00b4185855e089c02741298a7a04a2075c0eb0e8502e600882530172094c0c28011055a09ce13987410712147405b82ce855b06140088253055a089c15884db09aa0bb43a042ad830a004412982ad055e0e3c0b4c741063a0d0c0b4876a868f0c741a34253830a094c00881998e8211e40cc43438a3a0dca158c53909521d02129c185046f1b14289874c81bb03740b6420d801600342204185830a037442d40b98b4602e424882790f590616008842107a20eb41a140dd830a11f400880dd08420f441c6418b855a161c02840dd830a136c00880dd07a2083206ec75301ba061428e801102ba0e7c05882ee81bb061423e80dd0a3906160c287bf000e062c1b141df873e1d0c1b4418b8022151411b84a9075a0ee41d581de830b1efc00884a9030a057432482be830b00440ae8011031608dc25487bf0a7213ec3cc865708ce0ac4307831f04a60bec1d68341030a013c30486308317062c00843ab87560f541ad42378086011411b43ab895214e432b8373106106660cc83aa80bb0c7c02e43ab817216ca0ccc041095206640d187ac82b701040ad42538a6a13ec1cf82fb04a60ac200ec075003900e60728038875317ec1b44397882e0ef41ff8526872b0ff400e83fa8717156c2914063830e018a1c2c3bb0b8214921aac3bb0a450d4e04286868697105c29443478c320afa08ac21704090046008811508b10d1628786fa834f143c38540118022069a18cc47b06310cee0e3825685a70c3c19d84cf06a503461db84d1009a148c21f84d301a21db215dc00d0b8d08ae13782a105a500461158741045600443c487bf076e159c26d82ba868721441ce422b802208ac210401180221d040b6801180221e7219ec5170d0900462108329022a0eb41b18011109e176c28e43318a1e1ba2105c20b05cd0cbe137825886531efc3f8426586b20992106c4dd04190c9e1a080c1073a0c5c25e836886330c5c2fc4315863e0dcc1c4806686271934023423386b208ca176c5870e2e16e2166c5f90fb60c5c13742c5822a116a15fc34105850aee0038362829300240a442ab867a104a152c05f0a51077e28e81de8513080c12cc25704aa02dc12c42878a2e1e5a132c47b000e08ca12cc187008d08ce23d8317075e0cea115c3b104431534026420d87da11f41c3420b88460b843da8010827b068409e41d184ca0b12087c0eb019a043a0d9c3d3073d069e3758193870a1d3a08ac1930dce039c38481150841064e073832e82d3034c1d241638d12085c34e415b81120d0a08ac36f05ce1be2073c403002103761dc80e681830d041cf40178182005c003841101ba04c408a82ad055e056c1a5856882b7069c3874115800e104406e81310272030400b8115040609ac0b184e30676056c297839e82b7080c1878131017e02f4128815a82c7005c0b1825d04420c9c1d14163817e02f412881a702b713ec229815b0e1e12c402881d10626139c20241158412095405f80b70326069c0238051062605a206ec0070822030422980170c2e06cc09d8163031604ec007861701ba0ab415582a5049e03d40f3820b095e0d1427640dd822a097405b80bd0306083400583d501b9083625881dd03a1058e0b1853104a906ce2298617002e06b4097806310da069c2bf80f5851e0ab415780f4834f0a1c3b440f58802182c15f80f50291030600b80c10317150c210416f86fa00d20b4c30905bd0306060874081bb12bc29c40c1800e104406081390629030622980170c2e030406e813b0682058c06f87f5008e0a94198825d03660e5c05e818b0a71058e12d8255016e0ab415287a7008e079c257835509d903762298617002e069c0d6812f04b2018c436857f051e0ab41578163001a12bc18c84ed068e203a060c4530c2e0e1c0d381ad00c621b43368255051e0ab4157878d0292182c21a8400802f001c00b80dd082203040948169075205bc05c877504f6011c18b8061110105be0d6837906521dd20b4c45309aa185c23341298576148a06ec741002e001c20880c1023a03742118129025a04d40b4816f0172148c380852904be09ec023822b041a093c1cf83e310b50836119856907c613fc1c5820c8467014c02780510af221bc144422b85520c4c1f384048253117406ec233002d03063ca81390171005e00380c10c720b3411580dd002e04a43cc80fd071d0b362fc818f039a0c5c18e8467025e011c26080b70f32020a06ec3a901ba16e2115c63901820b3400b879f072a0c7c094879901fa0d2c00588588253005c3cf831f072a0c5c094822a859b030431c800707520374440831d08220b3409782ed05850b3602782cc81bb02fc1138569074a0de43cc8317063a011c06e800887530c7c16f8465069e1e7a0e6c5f9031e046c18e8467039a13021c5c09d07150d0e1a0836885db0d0407342cd80a208ba154c39f073a02dc1898046844f02fc2b4887504ae0e941a0838701be0cac1e641f3800e10420acc3ed059a0fba073c3870ea50306003845305da0dcc1c480e70caa) (ReplayFast.packedGroup 6 0x6da0b7c64f02de0eea0b8c06f02b311442a9824480df00ec228819b0aa60d0c16f80b700de1f7c2b584270152102c0c18617056609541ce82970572070c1f584ee81eb0b5c228855305de00a409b80f103b61e4407a83b3016e0e7a07ac1db08a215ac02383b5026a12fc0ba40f18bce17f432783b90caa100401a821b0c85035e2a9818b08ee0c54183886305e902e622882d7017a0b7a025c2d70a02012c030c0d70171012e16b804b079e0f4c030855701e20f941d783b1070e20d40ec822a81e30b5c03085570c0e03c2035c20b04820434035845500750246120810d00d501e62ab82410559018616b8061076203c2030c0f50e8a056402580f50e8a13dc03c82d7079e0c241e985490a4e148c13d82770b820cb40308637012207d434183a3049e09440dc858300160e14121823d0a1a05c405540f585ae03d40784159849a069a07ac549063101e616b807901e30adc28787d480f3152403c852680970b5c0c2863900960b5c0c280f102b20d143e283af070e09bc0ee82a3054220d41a28379039a03d20eec38700c61f6c129415985ae061407883450f8a012c2b4860110fe056415182a1106a0c744408577039b11bc24e850f07b905662b4860110fe0b5c19782cd0fb60ccc0ac40f185ae012c2ab81dd01e2073418e8644839b18042b48881059e0e82078c1dd07660e1c0b2818706f220241cc80f080970b5c0c283d709ee0bf41a287c5083a012c1d78387030e073414b82b906f20f441bb8626839b09642d58355073211aa025c569073a1e3c16182530016012c2f781ad03990bf616b818509ee0f5c17e863887cf04e41b642fd85ae0bf415c8799071b120c1c642fd83ba0b5c113825905120bf443f8083016e05940c1884685fb0c7c300838706aa2022129c87f063e18041d782fd0c4e186c129830887bb1cf438686eb0c5e1cca1ebc2d7030a02f41cf83af070e16ac31c83d186f2061c1aa825a879b02f40d943a580ce02f41138083009d019e02a805700cd06162a483b10f6206142e0833307d90cee35d86cf0d4a106433c42e983fe02dc19d825a81971bec39886e905d2032a14dc205053621aa1cbc8370a2e20a4296413788aa08e409b43858da61cac3e686a90e6a0f7433e421984220864335435184220812146c1b105190c661cb8184861b04f412a42cf816e0592157c18f04fe1dfc255800b017a096c18c820284ff12b40c6877e842b01842db41dd89020c5c41d879f0f7a0d4418683a5017e22020e0c411000e10320c5c451108501e603c85c0830b0e142914177855e05da0afc15f017e0b3a0bbc0bd010601541eb818500cf0c7c033415f897606340c5831f08d902e63f780b904fe0f440af83b10a920a0c3c4415f83ba09fa09bc137042a05ec0bb81c102bd0eae40d8732854f115c17740d78fde0eac16b83cf054e035c2a587d281af15241d885230a4e06c40f587c9050a035c1e6868e848b143427b8244879b15241d8852308f21f4a153c3ab05ae07761e883cc813b155c105810d0482115c01d806b015e02b404e802f0122077415380d4868b0d1437e43e3803214321e6c5130fd50ed60ed83b4822f045c23343b9801200341dc43bd8ff618721ddc009001a002c2c043b98016180a158c6db04c20ac21dac45709d50eae13f87f0870310a43cd42818eee163a0dec54d050215442f2401f803e06f201bc429006d0106020838c81f303e4105437788c618d2025c18f0095029602280a486e70ee43eb418b8976062a149c24905250d860f586aa85171404145435b85ba0dda1aac1b10b610ad623f840c800b128c002841484ff09fc16b854907620ad21a7c4f106920d6a10ac131081d01de03b82150a7503ae00680ea868708ec286433988ee102c20682b310790bbe121850c85bf0e7c1d283870566123420542d59076045c235427f85be1f52105c5571025039e392850f0e4d033e0d6804680db01b4067808c8023039c00883b706ca0e7c1b180cf000e105c43b40b98d161fcc34640118022039c05c82d70a920ec43d885230362082c14280d707e1082e3d883b1085a0c6c1ce40b981ce004416b854907621ec4291805f065a02e2073c01109e6039c35f85170e79039e00884f301cd03ae327800b0f45039e07580e70f5e0b9c13f40eb802213cc16a80eb05de1d2439886e90ea21c2c17f85eb0b8a0dd42de820b0e490bbe16a82ef0a1e2062177c3ad05ce208417743278dfa0e0438642ed80161d5a16fc4f30c7d0836004820c84db0024005864f001a16041b7860281d70044279826d05aa03ac3e142d5802213cc13682b683cb021c11d81e4858b1b84379836f0e050ac633a86cd0d1a088c03d426d802213cc3ce40378ce61a7c1b0868b04da00dc32e40f98aa6115c01d8241021a02b41fa806b01f20b52156c10d015a01ac07c82d081d70eb43b285e101d60d92126c7e10ded05a607783f4819b0edc15a407989260d52008c0110e8205a407382c5049a00443f8401d80f20072008c0cd00221d6c1d8853f056909ce152831708c9094e1a7834d05be014a066c69b002e033422e4237870e17641ce40cd8eb605a40738237070e005c3c7839d073e0c5c1ae80cd008d09361938237826a209a0ccc81d106601420b4c01708b103d618e862681bb0eb417740cd819a0fba05cc3390739005e00880dd0332)) (q (ReplayFast.packedGroup 6 0x2e608b840c814b0edc2438140813f036c046409d89e6084a04ac12f081902362d080470a5206b4206407d892e217203dc08b0a4d01e622186e080ef10ec39740078806001a037c53f019901b6279842080d713cc0ae406787aa12e41a3406380fe0d9a030c3bb06ea0aea02cc84f08d9015603e884880970bfc0a5821f012a0e9c3284041896e11b201bc4f5004d00ce0c3847d08cd009e27980268053154c153402785ae140403082d70096154c014802703d209ac11a81fb00660a7c01b804100da096c11f813c8083082c03c8457007500de2a9823500660a7c151826b03d201ac098813900da0e1c10483a30566062a019c26b0ece0b44086806c804f00a402582d70aa60154151829f0542009c11f803b013e03ac03d8037025612ac020803300b1009e16b855308a201ac07583cf00b20d340468349091a15ac1c3810b004d01661ab83cf09de078c165838707e5015602582d70336018c037804b0052018c16b805900aa027403381f480c7012c16b819b00c600a411f84f70076027c03d807701d612ac0fa408d83c60e1c1ce406380960b5c014823f0076018c27b808d013e07d201bc6ed0dea1b6401b86f280670d5c2a98555000e0e1c15483f30066042c1698046813f03e41e98090811b0994197406385ae018c0cd8553041613dc03d8227011a027c08480eb06ae13bc27481e3070e1264154830f0171023603d83a501d60d5c02084e880f70f3c1e980ea80c70b5c2a98451047e018c1ac826f00f615fc40a407b86b209bc246856b09c20e1c08580b701aa0382031c4ef09d2078c2b5838702160fda014c04b00c600a413f87d280df12b431c4067831a119c28e80b704b900a6014804b05ae066c037824909ee032c287807a80c700a4037804b05ae066c2a9808d00ce029427b80d709ae018c15c822707da0ebc1d98203061a0db2031c4cf000e135c02b80770612130c07782af04ca186c1f78203009e018c1c340d785ae012c0378029014a13dc04680d706b20d5c07882b90012003400582890b0503c610180bd079a096c1d98387027a061c32581fe81af066c2a980d70572089c07883ed09da0ebc1d98387035e0db206bc55302d202f4078825710ea09742768275070e10ac0a140a585ae012c04680670aa6029406b84d709ee05a415c40d7814a0b5c025808d0aa613dc15c80ef07ea012c16b819b011a019c27b80a5057213741e683870c9218e2052c2d70096066c0378029011a0924052849d00ee13dc065807b01ae12ac3e940a585ae012c0cd806f0052029407880f280f71bf437586d70e661abc34b868104ce086403d40f385ae03cc1ab826c81e70b5c046855309da010408f828d04aa1f9c2158013001602e601982948083010428e40a580960b5c0cd808d09ee089c03380bd01720b5c05e81070bc20ebc2d5408d879e0f4c1364067805201bc02582d70336154c07984f7011a0ae402b80bd014a130c03382af05f21e2c0278233070e080c03140a583560d64101825b0c82069409b408d85ae012c2a980f3068600a4037819b044e03c407f807702de0d5c1a484ab01ea047c1c3808d014903fe3f284eb04060a2424c811f035e07fa079c02900960b5c0cd806f0492154c27b850d0196143c00c40f182e2079a06bc1490bce08343fe860a80ef015c1d284c28053012c16b855308ae03c402582d70336154c0ce845705de035c1e783d301d6076c014806f01fe0a3c14b80f3038e0ed43f28175035e011c05b825b04be01dc19340ff8336154c0ed845701fe0ed43f2810f10fa09740c6811e81af0b5c025855308ae0bbc014819d0336035c02a81db020a08e40bc817b01e6053c099822700a20e1c15441058096035c0ed805505ae154c22b82ef00520674037819b020a0a5c07983b50fca05d40d78137870e0b0c24c41058096035c16b855308ae0bbc014819b03b6115c07f83b50fca0414087c0b7008e0a340bf41058b560e7a07fc05500b2072425f825d04aa05d405b818281af0b5c025855308ae035c078c2390a19035e16b804b0aa6115c177819d0336035c15c80f106ae03d41d9838703c20d240d2828d04a9035e02582d700ae035c26180bd08ae066c2a983cd07660e1c0f084eb034a0a3412d40d785ae012c06b828f017a154c22b82ef033a066c11b818704b6097c28680770033006434b407781fe143c03b40ff8d4209c434f40778e161bec34a80770ccd035e05e855308ae0bbc0ce819b044e02e604f80ff020a21f2037c2d70096154c22884f700de0f3c1e980b901ae05bc0ac810f052e070c0e3879109d61234189410f821e02dc036856b014a011c1ac81c50f21043e12b825d040606fc3c840d781720b5c03783d3079e13dc02584510aa60d0c19c853301ae0a5c0e184ef0f2213ac1f0856b016e0e8c159832300261e9206bc19b01ae02dc21381830afd035e43e825d076606241d182b30f4902e602582d7033613dc037855308a20bbc014813707a60f3c078863908ee0e22037c4f70096114416b85530172035c02c83570572043c03780f507660e1c2b5834902e3067c0d48254821f0d5c228855305de03d41d983870ad607841a440f587e6043c1cf40d785ae012c05c80d709ee066c07a806f02e205bc0c283af07660e1c32583e6830b154c2b4818505d204c409c82a900a10616101827506b2) (ReplayFast.packedGroup 6 0x13d401383530d0e0244008847f011e001c42a809f0d2d024604880a1006d02460488165002202ac1e983cf001206343c180af0e9e1c341b886870df902be04880ab07a60f3c0b28009031a1e0c23f850f0e9a1c2c1b886870df502ae3a980a182ca02dc24183410746118c12d87830b2102460b280b70906030401b838d0ea5015e120810d012203d402b4063810e08ec01d80af00c60794179814d019e07f2031c0ab04761eec076806301410366427822906fe1192068c0d104f20ffc2ba852281a3149c1e5859e81870dd419840b381b606b40fb8284809f054c027404b8096019e00886390f12013c2a480b2809f015401b404b89e603ac3a2401989ee013c033804b0031019e02780c301ba006422b86d90ce61a7c36586ed05fe04a435a819b0fc5013e06e80d108621b6437683750de2066c06c404b8096115c01d804f03ca019a025c04b0187006422685470186037424786f48097030c2a3848f01ba006422b86d90ce61a7c32e804b0dd903760c086df09ee037400c84570076090404880f901f604ca06ec0dd037a1b7a06ec4f700cd030e033843109e6019c06880c305ae03660da813e8187034400c87a108f2137c06c8241028101de0d180c280cf034403380dd00ee053c359407780ce037400c844d08ae013c03b867b0d7a1c0c35386d10e520bfc094407780ce037400c844d08ae01dc35b868d0d9a1a8433a83bd0e0901de03380dd00321134068807702921afa03bc06701ba034403b86990a321a8a03bc5470032115c22680d100ce037403b82ff0ca219dc28c866e80ef17242d2837500ee0f04026813e80cf037c068801908ae013c3f7814b00ce053e28c86dc829714643774067858a0dbc03386cc8293146438840d1803211342a380d1004d037e0cd82d681bb151c06e84d08033006423c854701be159c279878880e301c4017414181d60c9a09fc6c10a321c4a06fc019092215d40278479099a0b2200cc5470a4600641e283c905ad006627985470a46149406f804700be17040d4813f076214344028018827f151c1a7404f891211442a3804e8093191c30f8048826704342f640fd850600f41aa80b8802b005409940a581fa032a014c55103a9000e014847f05061c6c00180df014904f62928527092a154209bc477102904ce23f871b0a46037c02381ad0212211a00ac4850a460c6c19a801481ab154c1f1409f8d920fe409b80d503d6102c179813d0ea204cc1db881f013e1dd209ec5130d9103561af813d0816103417982f1026a04b4023802f010203541b2413d8d920fe409bc3ab0a261d42099c40b081a0b5430b835b069a119a095c4ab095a0022091c5d91071047e2a48522822f109425082ab0995043e2b082e50ac503be04280df06c903762e085470792159a055c23b010e02aa06ac6fd07862062069c0a706ca20bc058c081005d02b61458664814f16b42fa407d881a102c09c82f3008d019604483c306c9018605883a280a7021c02d405186820ea2027c52308160cd4091403d8a4e0f1c2cf4035866e0d8a018c36306ca0cdc25e402f80a601440278008805309dc29285270e36168424a80d30f6e04c4104401588fe20fa006c0d507fe0372004c029001213cc32a40098c9e0184014800900160034136801500fa154c387850f0ba600b61e0804c802b00a432783bb002a0dd415d84f30a9220d200ac0a707761314014826d002a00340058009005a00bc018850d09ee13d427984010c161954260864f05fe127c1ba837d057600d405680ab0122021c08080730bce0ae43218299042216d40a5853301de04fc0328455007a153a053c3bb098a00a4136810f09e61954327837506fa0aec01a816b0782016c1b180a70efa1a3a087c5070051042e26383c10362075202dc3c106c900a6117838e802b016c3058015071e10cc1dd401580b6182c005800d001200a400a842f077500a61dd805b0c1600340058009086e04fc327837506fa0aec014803480b7002c0068009045e13d42dc403d80b600f40b9405789ee082c08680f90122015c103410986aa037c208833505ba0b8c023410580ba085207fc3370859001e00382e681eb03ec05640f383760a4c41440f1878201ea077c261105609a2075c5150e250386239860481bb149c243855081af02ec33440d58a4a148c13c8550819b03ec065c3d900220f6a05ec1a70e1902be044823b05b602ba05dc37d0e1902e62a485250a460f1402f40a582ca104409c813103220cac023409d81b61682008c4f3013a00443f8409d80221efa03ec00d05d901e6130824a80ef0cec38e406f8d42085c346406d80da1d1c396843d0dc901b603680770dcd01b621c807880d711fc0f982b480cf0ac434640338a4e01f4291401786c21d64349401189e60044036806b00de1d343fb801100d6027427982bf02be019c0528177071d0046035809d09f213cc03683ad0eca1dac300839d062e00442548017019a00cc0658477033202e2019c033057d004606a809d00d601b41d686010eca13e405e801101ae08dc05d8483012a013a06bc06b017a037403640bd80d601b404e83ad0ed61d940af80bd045d035604e806d075a1dac035839d062e0d743b2887100d601b41d680d50196027206ac06d013a0eb43b5815f045d0336300839d073e0c5c058851d05f5032e30081d303bd))) (q (q (ReplayFast.packedGroup 6 0x4b4066839b008e02c4038403b89ea01242338055025600ec04a8050809b13d40958553003213cc083804d07e20e0c02ac3ad004d01361e98382807f14fc08583c1098e014c1b180ef01160a12019c549006500f60208070807720b40d940058dd6064c000c2b71032000400287448013102c20682f3025a04d404880468003206400487330002003c3a24001800220641d681c1025a04d4069400990320b9c1d683f900ce213c3c7881110720024386805508de17e405540378142096a006c00d0381008e41c80cb0739004e0d680db008d00360968135008e0104060400386ca0d8c0428417048d000640c86eb056e000427b806301ad0006375868100021d2c27a873d086e00643a8803b0d2e03542288733024a1c3417f80bb0cd213dc35780570f521b5c2e285990b190006262874500021ccc001800d0aae004c01b84f5011e008c30b803d09ee098a01ec5f908ce0d3426081cf0bde00fc041402380021ccc011800c802700dc00685570e8a000439980030dd600f4098840d0a1617cc0fc8013010e035a009c4110026211c15985f9039500f63a28001011e1cca01bc74500021ccc047874500021ccc0018103007a0e0c01b83ad00ba00ba01ec09f0705008e282840c801b13dc37580010e660adc3a28003017619a4031869707c6001c1c140038a920a0400140018e8a1bac340844500760f7c309863d009a1d442a4800d036a00f407e801f0dae097c34b81d7024a088c30e859b0b2e16642a0856d0ee215c42d7802302ce058433484f70d5e03cc3868615028a051c160809301320404054855d0002036c2c28595050a00e40ca80c702fa01e2026c6eb0d021114238804c80ab0b841fc86eb031a016424e84b70c5a1cf2026c51b07f21d14375863f070600dc1d6878f05ce0b84427870d07f6050c2dd80090b86063402c849d096e0e0439e404988ce11ac1a68320800b13cc4038383000a1524068403380aa009a005c3c10a92002c1b1807b006500561e0854906c615cc05c833700bd00362a4800c8007000c00a402d9096007a014c54d00590096206807d027204c4048401f89e618ec363801f0d721adc3f785930a9221ea00fc5150d91002e2a483c106c6149c07f8522800b002c002801d817e04fa005c6c70fda00443194005803e1b2400284f30d89001600f86c90a7e00440da800b004a15441e280050d7a1c6c00e81a3035a12e423581090641001601283c10d6a007c364853f036a013436186b1041e1a1427d8699042217dc323861f00c21d7c2eb85dd0bbe16f42cc81110ade0a4401e801d04be127425984bb097209f418886bf0ce2048403a8413072a001407180e10afa0c042ae4025803e1b2400581d4803f20141d8800b023e1b14012854d003d009600580251009002e0da800b005213dc3624029801613ec3648479003f00ac1c9400b882e031423f86bd08f211bc1ef869900521b1403080dd001614fc024400b8d861ac43af85d70b7a0fec2ef856f0baa1dc42e685dd0b9e0c0c34c86470c3e1b24079802b00160a6c0cb86b501d20cfc175801e809311bc23f86bd00521b14030869901ba11e436186b10ebe175c2de83fb0baa1dc42ee81110b9e0c0c20b80c50c8e187c1078685024e012436484f90d7e1adc08b809b003e0c942d3849d0039012601580488053105c2a4803d01b613cc364809f1009007600886330d8e00f412f804d041e00a4237847f082e0d5406d86bd0d861a14323861f09e613ec27c86c50eb21cdc3af83030622175c2de83fb05c200741b486b4805300f44208028809b12a402683c70aa201dc01e406b81b6105a030c43d0d65012628b83928057145c361852b0f12201442a83b700561aec0da80490a52018403580b300b501861db852904be06d435886bd0872207c2fd8097062e0894030409780e617ec188831700c30a943424049836a1ac42378061082e1af41a984390cb208b43af85d70b7a0fec17088488057201442a85170a561e241db83df0a020e44408881f0cb20c5c04284170ca60e2a005c6bb10aa20141d8852b0f12088414c852d057a002c34286bb10aa20141d8852b0f12037410086c3053a037c35e80af0ebe175c2de80cf0bbe15bc21c84a5053217dc323861f005616242c58049094e025c07281d10169037e0358775023a097c0f684c904f900ae24f829908721d7c2eb85d50bbe16f43b8856f0616129c08983050055002e35d8855100a0ec4295878901ba08042fb86470c3e06f40da86c30d6203cc1cb8521093a1294139846f0016105c35e80c508721d7c18185d70bba17542ef85bd0b9e1dc42b783fb05360c2c0cb82e10226056c35a81ef05d6025c00f40dd843a06d435840cf88ea049c3b740bf80221e2205ac3fd07f6048408740af8eb214ac0798517067a1b0c35e86990ebe1dcc08a40ab8022041203fc0110f7900be03f802e814302fc017408f89e6023a048c3c301a5023e23f83830103004423f80910fd901860b2800f011e0d4c0564051870e048a020c0b5005d002e047805109060e1c0b2878f00160184020400b89060e1c3c780510bb2118c005815506c6102408d4051890602440b2808f00a200bc040868680a30c7c1788050811f0ca4007c483070e023c00780d3006d023e0b2808f09ea009c0448686813f1a1c01b40418012055c020408f82ca) (ReplayFast.packedGroup 5 0x97c003805b002a01cc21183110abd002600780270146005c00383df06be010428185d50bbe1dc42b7800b0d2e1b5c357802101e61b241a8826104d20c44064803903e20022010c3c100460d2c12f880b0621002e007802700560f0401183c106961704010818f001501160228365007717e4017400f804e0f0400787450086145401d404386c6005417984030b95003e00b80070082140c2eb85bd0082005c00383c100b60d8c03982e10d221cac00783fa80770d9400c804706c5006e28a8744802f00440298026801f0f042378529004a097c007854d0e7e0c4422186e2801f0f044334009801e006a003c009000a005c003803a802f0f7c008400980860022003c017036a001a021c37b0085006602480f70031011e3e887c110e6011a00cc3a3003101261ce8018808f0e7c00c4045862e0062021c06f006500260b18034800f001c0044017800e005a020c00700d900f600381508077001c3914037800e1d1a01ac0070dcd00ce00387088063001c37c402d800e1cba013c007015900460038420800b001400c8511004d001600880050a1e009e0038852804b001c3a0401f803e1b12000c0010e9d008601083648047010c042836b00060bda00cc00700321c52010c003005d002e1df804500160b641b140198dba0dec37f401586ca0d8c04282f30119004e0038738801f01a4102400d8a3e1f5c20b400984621d02003c4f3000e002400082870a2a2112004c00709e6000400684f30002001c004800f0a2a1bba007c4f30002001c1b785150db9003628a86fe801313cc003800900320e0a004c00709e600241c1400b8b5a00d402340098012016c2a480150782148c293806b00150026004805b0a920f0409e809d0a4500262798383000f012c27a8027001a0b9c02a8021000e0024427807e8013001c006802109ea01543c7802705ce00cc2798337093606c400484c108c2073c12c88108013003401084f50066001c01380d905cd001e006802109ea01543c7802705ce1a1c01984f3001e001c17980090382009430b801308ce13042f787ec804313d401382e700aa00840078007105e0bcc09b8009004a185c01d402189ea009c173802106e6013438c402189ea009c17380550c42213c0328839025615ea006c119006213d40138081038200dc1a0805d0042008c18b8047001a0224098803d00820334060400d89ea009c0188081006e0d040108023062e01740e0800d008e13cc09d802d057e02dc0528082806f00c404081c109e6068409781ad0ef600dc0164031806213cc07380bd01860002018c4f5004e006402783b71092213c03f83a3090e00c2006c00d026a)) (q (ReplayFast.packedGroup 3 0x4400384fb0002000c24482c6800700040148003004900060058001000e003c1e08009006600dc0008035078200b4013805b06c6021427e82e10026127c316846f004a14542948247008a1702005c003000e0f04013882f00b600541b1802f010a100c203803d014e046c0d185288013010c0134003804e0f0400b805b06c6021442780030032006c20b834b050a068c00440038782009c1b1884f00b603c40b6800d000600ea003c007007e009a003c0070052066c00e4007800e009c00080250016003e28b801e80170f0402183c10006008c1a584170b8214540224009909e11aa003c027001e002400b83c10eea) (ReplayFast.packedGroup 1 0x5002200040da80250eb605b40da800180060004018803506de00ca001c7bf0003)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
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
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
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
  intro h44 h53 h58 h59 h61 h64 h100 h107 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1322,(R Z2567 u58 58),(R Z3920 u107 107)⟩,⟨Z454,Z1525,Z2785,Z4047⟩,⟨Z739,Z1758,Z3052,(R Z4124 u107 107)⟩,⟨Z1034,(R u44 Z2234 44),Z3388,Z1034⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),Z1384,Z2630,Z3952⟩,⟨(R Z526 u107 107),Z1562,Z2812,(R Z4067 u107 107)⟩,⟨Z854,(R Z1900 u69 69),Z3204,Z4143⟩,⟨(R u70 Z1089 70),(R Z2326 u125 125),Z3574,(R u70 Z1089 70)⟩⟩,⟨⟨(R u70 Z277 70),Z1420,Z2663,Z3980⟩,⟨(R Z627 u69 69),Z1608,Z2857,(R Z4085 u53 53)⟩,⟨Z897,(R u7 Z1977 7),Z3294,(R Z4159 u53 53)⟩,⟨(R u71 Z1142 71),Z2367,Z3783,(R u71 Z1142 71)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1482,Z2729,Z4024⟩,⟨Z682,Z1693,Z2901,(R Z4106 u100 100)⟩,⟨Z973,Z2161,Z3319,Z973⟩,⟨Z1202,Z2463,Z3866,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u123 Z1355 123),Z2586,Z3928⟩,⟨Z466,Z1530,Z2790,(R Z4051 u100 100)⟩,⟨Z775,(R (R Z1797 u100 100) u107 107),(R u123 Z3087 123),(R Z4129 u107 107)⟩,⟨Z1041,(R u44 Z2238 44),Z3500,Z1041⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1392,Z2650,(R Z3960 u107 107)⟩,⟨(R Z575 u108 108),Z1572,Z2834,(R Z4072 u53 53)⟩,⟨Z872,(R u70 Z1938 70),(R (R Z3209 u122 122) u125 125),Z4147⟩,⟨(R u70 Z1097 70),Z2335,Z3598,(R u70 Z1097 70)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1428,Z2675,(R Z3992 u100 100)⟩,⟨(R u6 Z644 6),Z1617,Z2866,Z4089⟩,⟨Z905,(R u71 Z1994 71),Z3302,Z4163⟩,⟨(R u71 Z1152 71),Z2372,Z3792,(R u71 Z1152 71)⟩⟩,⟨⟨(R u1 Z370 1),Z1505,(R Z2750 u125 125),Z4031⟩,⟨(R u7 Z704 7),Z1707,Z2906,(R Z4111 u100 100)⟩,⟨Z981,(R (R Z2168 u105 105) u122 122),Z3331,Z981⟩,⟨Z1213,Z2471,Z3880,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1376,(R (R Z2592 u113 113) u122 122),Z3936⟩,⟨Z472,Z1535,Z2794,(R Z4058 u53 53)⟩,⟨Z791,Z1881,(R u61 (R u57 Z3111 57) 61),Z4134⟩,⟨(R Z1051 u69 69),(R u44 Z2242 44),Z3512,(R Z1051 u69 69)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1412,Z2654,Z3968⟩,⟨Z610,Z1581,Z2841,Z4077⟩,⟨Z880,(R u70 Z1946 70),(R u123 Z3244 123),Z4151⟩,⟨(R u70 Z1103 70),Z2358,Z3616,(R u70 Z1103 70)⟩⟩,⟨⟨(R u71 Z309 71),Z1462,Z2684,Z4010⟩,⟨(R u70 Z667 70),Z1636,Z2887,Z4095⟩,⟨Z926,(R u71 Z2004 71),Z3306,Z4167⟩,⟨Z1158,Z2411,Z3830,Z1158⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1511,Z2764,Z4035⟩,⟨(R u71 Z721 71),Z1727,Z2911,Z4115⟩,⟨Z996,(R u44 Z2226 44),Z3341,Z996⟩,⟨(R (R Z1293 u25 25) u58 58),(R Z2484 u108 108),Z3906,(R (R Z1293 u25 25) u58 58)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1380,(R Z2619 u59 59),Z3946⟩,⟨Z490,Z1541,Z2804,Z4063⟩,⟨(R u65 Z830 65),Z1889,(R u61 (R u57 Z3124 57) 61),Z4139⟩,⟨(R u6 Z1071 6),Z2311,Z3564,(R u6 Z1071 6)⟩⟩,⟨⟨Z163,Z1416,Z2658,Z3975⟩,⟨Z618,Z1585,Z2846,Z4081⟩,⟨Z889,(R u70 Z1951 70),(R Z3261 u125 125),Z4155⟩,⟨(R u7 Z1127 7),Z2362,Z3756,(R u7 Z1127 7)⟩⟩,⟨⟨(R u71 Z313 71),(R Z1478 u125 125),(R Z2694 u100 100),Z4018⟩,⟨(R u70 Z674 70),Z1640,Z2892,(R Z4102 u100 100)⟩,⟨Z947,Z2051,Z3312,Z947⟩,⟨Z1191,(R Z2430 u107 107),Z3860,Z1191⟩⟩,⟨⟨Z440,Z1516,Z2781,Z4040⟩,⟨(R u71 Z729 71),(R Z1743 u100 100),(R u123 (R u121 Z3036 121) 123),Z4120⟩,⟨Z1002,(R u44 Z2230 44),Z3375,Z1002⟩,⟨(R (R Z1317 u89 89) u122 122),Z2541,Z3912,(R (R Z1317 u89 89) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1344 u25 25) u59 59),Z2579,Z3922⟩,⟨Z457,Z1526,Z2786,Z4048⟩,⟨Z761,Z1760,(R (R (R Z3074 u58 58) u59 59) u64 64),(R Z4125 u107 107)⟩,⟨Z1035,(R u44 Z2235 44),Z3413,Z1035⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1386,Z2647,Z3954⟩,⟨Z527,Z1563,Z2813,Z4068⟩,⟨Z856,(R Z1901 u69 69),(R (R Z3205 u122 122) u125 125),Z4144⟩,⟨(R u70 Z1091 70),(R (R Z2327 u105 105) u125 125),Z3577,(R u70 Z1091 70)⟩⟩,⟨⟨(R u70 Z278 70),Z1421,Z2664,Z3984⟩,⟨(R Z628 u69 69),(R Z1609 u64 64),Z2858,Z4086⟩,⟨Z898,(R u7 Z1978 7),Z3298,(R Z4160 u53 53)⟩,⟨(R u71 Z1144 71),Z2368,Z3784,(R u71 Z1144 71)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1485,Z2736,(R Z4027 u53 53)⟩,⟨Z686,Z1696,Z2902,(R (R Z4108 u53 53) u100 100)⟩,⟨Z975,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3320,Z975⟩,⟨Z1204,Z2464,Z3868,Z1204⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u123 Z1366 123),(R (R Z2588 u113 113) u122 122),(R Z3930 u53 53)⟩,⟨Z468,Z1531,Z2791,Z4052⟩,⟨Z781,Z1852,Z3096,(R Z4130 u107 107)⟩,⟨Z1043,(R u44 Z2239 44),Z3505,Z1043⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1393,Z2651,Z3962⟩,⟨(R Z577 u108 108),Z1573,Z2835,Z4074⟩,⟨Z873,(R u70 Z1940 70),Z3211,(R Z4148 u53 53)⟩,⟨(R u70 Z1099 70),Z2346,Z3603,(R u70 Z1099 70)⟩⟩,⟨⟨(R u71 Z301 71),(R Z1449 u25 25),Z2677,Z3994⟩,⟨(R u6 Z650 6),Z1621,(R Z2880 u64 64),Z4091⟩,⟨Z907,(R u71 Z1999 71),Z3303,Z4164⟩,⟨(R u71 Z1153 71),Z2374,Z3827,(R u71 Z1153 71)⟩⟩,⟨⟨(R u65 Z396 65),Z1508,(R (R Z2751 u113 113) u125 125),Z4032⟩,⟨(R u71 Z714 71),Z1710,Z2907,(R Z4112 u100 100)⟩,⟨Z984,(R (R Z2169 u108 108) u122 122),Z3333,Z984⟩,⟨Z1269,Z2476,Z3881,Z1269⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1377,(R (R Z2615 u49 49) u59 59),Z3937⟩,⟨Z474,Z1538,Z2796,Z4060⟩,⟨(R u1 Z795 1),Z1883,(R u61 (R u57 Z3112 57) 61),(R Z4135 u53 53)⟩,⟨(R Z1053 u69 69),(R u44 Z2243 44),Z3515,(R Z1053 u69 69)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1413,Z2655,(R Z3970 u53 53)⟩,⟨Z612,Z1582,Z2843,(R Z4078 u100 100)⟩,⟨Z882,(R u70 Z1947 70),(R u123 Z3255 123),Z4152⟩,⟨Z1105,Z2359,Z3619,Z1105⟩⟩,⟨⟨(R u71 Z310 71),Z1468,Z2686,Z4011⟩,⟨(R u70 Z668 70),Z1637,Z2888,(R Z4097 u53 53)⟩,⟨Z928,Z2005,Z3307,Z928⟩,⟨Z1163,Z2412,Z3854,Z1163⟩⟩,⟨⟨Z421,Z1512,Z2765,Z4037⟩,⟨(R u71 Z723 71),Z1736,(R u123 (R u121 Z3026 121) 123),Z4116⟩,⟨Z998,(R u44 Z2227 44),Z3351,Z998⟩,⟨Z1306,Z2485,Z3908,Z1306⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1381,(R u123 Z2625 123),Z3948⟩,⟨Z493,Z1547,Z2805,Z4064⟩,⟨(R (R Z840 u89 89) u113 113),Z1890,Z3158,Z4140⟩,⟨(R u6 Z1074 6),Z2317,Z3568,(R u6 Z1074 6)⟩⟩,⟨⟨(R Z189 u100 100),Z1417,Z2659,Z3976⟩,⟨Z619,Z1586,Z2847,Z4082⟩,⟨Z892,Z1952,Z3291,Z4156⟩,⟨(R u7 Z1129 7),Z2363,Z3775,(R u7 Z1129 7)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z1479 u89 89) u125 125),(R Z2697 u100 100),(R Z4020 u100 100)⟩,⟨(R u70 Z676 70),(R (R Z1661 u41 41) u49 49),Z2896,(R (R Z4103 u100 100) u107 107)⟩,⟨Z948,(R Z2059 u100 100),Z3315,Z948⟩,⟨Z1196,(R Z2433 u107 107),Z3861,Z1196⟩⟩,⟨⟨Z443,Z1517,Z2782,Z4041⟩,⟨(R u71 Z730 71),Z1744,(R u123 (R u121 Z3038 121) 123),Z4121⟩,⟨Z1003,(R u44 Z2231 44),Z3378,Z1003⟩,⟨(R (R Z1318 u89 89) u122 122),(R (R Z2562 u49 49) u58 58),Z3914,(R (R Z1318 u89 89) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1345 u25 25) u59 59),Z2580,Z3924⟩,⟨Z460,Z1528,Z2787,Z4049⟩,⟨Z769,Z1763,(R u123 Z3083 123),(R Z4126 u107 107)⟩,⟨Z1037,(R u44 Z2236 44),Z3469,Z1037⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1388,Z2648,(R Z3956 u100 100)⟩,⟨(R u44 Z534 44),Z1564,Z2814,Z4069⟩,⟨Z860,(R u6 Z1918 6),(R (R Z3206 u122 122) u125 125),Z4145⟩,⟨(R u70 Z1093 70),(R (R Z2328 u105 105) u125 125),Z3579,(R u70 Z1093 70)⟩⟩,⟨⟨(R u70 Z279 70),Z1422,Z2666,Z3986⟩,⟨Z633,(R Z1610 u64 64),Z2859,Z4087⟩,⟨Z900,(R u71 Z1988 71),Z3299,(R Z4161 u53 53)⟩,⟨(R u71 Z1146 71),Z2369,Z3786,(R u71 Z1146 71)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1493,(R (R Z2747 u113 113) u125 125),Z4029⟩,⟨(R u7 Z691 7),Z1699,Z2903,(R Z4109 u100 100)⟩,⟨Z976,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3321,Z976⟩,⟨Z1207,Z2465,Z3874,Z1207⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1369 u89 89),(R (R Z2589 u113 113) u122 122),Z3932⟩,⟨Z469,Z1533,Z2792,(R Z4053 u107 107)⟩,⟨Z784,Z1879,(R (R Z3104 u108 108) u122 122),(R Z4131 u107 107)⟩,⟨Z1045,(R u44 Z2240 44),Z3508,Z1045⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1394,Z2652,Z3964⟩,⟨(R Z578 u108 108),Z1575,Z2836,Z4075⟩,⟨Z875,(R u70 Z1941 70),(R (R Z3236 u59 59) u64 64),Z4149⟩,⟨(R u70 Z1100 70),Z2356,Z3614,(R u70 Z1100 70)⟩⟩,⟨⟨(R u71 Z303 71),Z1456,Z2678,(R Z3996 u107 107)⟩,⟨(R u70 Z661 70),Z1629,(R Z2881 u64 64),(R Z4092 u107 107)⟩,⟨Z921,(R u71 Z2000 71),Z3304,Z4165⟩,⟨(R u71 Z1155 71),Z2381,Z3828,(R u71 Z1155 71)⟩⟩,⟨⟨(R u65 Z399 65),Z1509,(R (R Z2752 u113 113) u125 125),Z4033⟩,⟨(R u71 Z717 71),Z1724,Z2909,(R Z4113 u107 107)⟩,⟨Z990,(R u44 Z2224 44),Z3335,Z990⟩,⟨(R (R Z1291 u25 25) u58 58),(R Z2482 u108 108),Z3901,(R (R Z1291 u25 25) u58 58)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1378,(R (R Z2616 u49 49) u59 59),Z3938⟩,⟨Z484,Z1539,Z2797,Z4061⟩,⟨(R u65 Z821 65),Z1884,(R u61 (R u57 Z3117 57) 61),Z4137⟩,⟨Z1057,Z2304,Z3524,Z1057⟩⟩,⟨⟨Z141,Z1414,Z2656,Z3972⟩,⟨Z613,Z1583,Z2844,Z4079⟩,⟨Z884,(R u70 Z1949 70),(R u123 Z3256 123),(R Z4153 u53 53)⟩,⟨(R u7 Z1116 7),Z2360,Z3620,(R u7 Z1116 7)⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1476 u89 89) u125 125),Z2688,Z4013⟩,⟨(R u70 Z670 70),Z1638,Z2890,Z4099⟩,⟨Z937,Z2040,Z3308,Z937⟩,⟨Z1172,Z2422,Z3858,Z1172⟩⟩,⟨⟨Z431,Z1513,Z2766,(R Z4038 u107 107)⟩,⟨(R u71 Z726 71),(R Z1741 u100 100),(R u123 (R u121 Z3027 121) 123),Z4117⟩,⟨Z1000,(R u44 Z2228 44),Z3372,Z1000⟩,⟨Z1307,(R Z2486 u108 108),Z3910,Z1307⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1382,Z2627,Z3950⟩,⟨Z503,Z1552,Z2806,(R Z4065 u100 100)⟩,⟨Z845,Z1892,(R (R Z3184 u58 58) u64 64),Z4141⟩,⟨(R u6 Z1077 6),(R (R Z2323 u105 105) u125 125),Z3570,(R u6 Z1077 6)⟩⟩,⟨⟨(R Z190 u100 100),Z1418,Z2661,Z3977⟩,⟨Z622,Z1587,Z2853,Z4083⟩,⟨Z894,(R u7 Z1965 7),Z3292,Z4157⟩,⟨(R u7 Z1130 7),Z2365,Z3776,(R u7 Z1130 7)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z1480 u89 89) u125 125),(R Z2698 u100 100),Z4021⟩,⟨(R u70 Z677 70),(R u65 Z1673 65),Z2897,(R Z4104 u100 100)⟩,⟨Z949,(R Z2060 u100 100),Z3317,Z949⟩,⟨Z1198,(R Z2434 u107 107),Z3862,Z1198⟩⟩,⟨⟨Z448,Z1522,Z2783,(R Z4043 u53 53)⟩,⟨(R u71 Z732 71),(R Z1745 u100 100),(R u123 (R u121 Z3040 121) 123),Z4122⟩,⟨(R (R Z1027 u5 5) u53 53),(R u44 Z2232 44),Z3382,(R (R Z1027 u5 5) u53 53)⟩,⟨(R (R Z1319 u89 89) u122 122),(R (R Z2563 u49 49) u58 58),(R Z3916 u100 100),(R (R Z1319 u89 89) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z1346 u25 25) u59 59),Z2583,Z3926⟩,⟨Z463,Z1529,Z2788,Z4050⟩,⟨Z772,(R (R Z1796 u100 100) u107 107),(R u123 Z3085 123),(R (R Z4127 u53 53) u107 107)⟩,⟨Z1039,(R u44 Z2237 44),Z3470,Z1039⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1390,Z2649,Z3958⟩,⟨Z565,Z1565,Z2815,Z4070⟩,⟨Z863,(R u70 Z1935 70),(R (R Z3207 u122 122) u125 125),Z4146⟩,⟨(R u70 Z1095 70),Z2329,Z3589,(R u70 Z1095 70)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1423,Z2674,Z3987⟩,⟨(R u6 Z635 6),(R Z1613 u64 64),Z2863,Z4088⟩,⟨Z903,(R u71 Z1991 71),Z3301,Z4162⟩,⟨(R u71 Z1150 71),Z2371,Z3789,(R u71 Z1150 71)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1494,(R (R Z2748 u113 113) u125 125),Z4030⟩,⟨(R u7 Z703 7),Z1701,Z2904,(R Z4110 u100 100)⟩,⟨Z977,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3325,Z977⟩,⟨Z1210,Z2469,Z3875,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1375,(R (R Z2591 u113 113) u122 122),Z3934⟩,⟨Z471,Z1534,Z2793,Z4055⟩,⟨Z786,Z1880,(R u61 (R u57 Z3106 57) 61),Z4132⟩,⟨Z1048,(R u44 Z2241 44),Z3509,Z1048⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1410,Z2653,Z3966⟩,⟨(R Z579 u108 108),Z1576,Z2840,Z4076⟩,⟨Z878,(R u70 Z1944 70),(R u123 Z3243 123),Z4150⟩,⟨(R u70 Z1102 70),Z2357,Z3615,(R u70 Z1102 70)⟩⟩,⟨⟨(R u71 Z308 71),Z1457,Z2680,Z4000⟩,⟨(R u70 Z664 70),Z1635,Z2886,Z4094⟩,⟨Z925,(R u71 Z2003 71),Z3305,Z4166⟩,⟨(R u71 Z1156 71),Z2410,Z3829,(R u71 Z1156 71)⟩⟩,⟨⟨(R u65 Z405 65),Z1510,Z2753,Z4034⟩,⟨(R u71 Z720 71),Z1725,Z2910,Z4114⟩,⟨Z992,(R u44 Z2225 44),Z3339,Z992⟩,⟨(R (R Z1292 u25 25) u58 58),(R Z2483 u108 108),Z3904,(R (R Z1292 u25 25) u58 58)⟩⟩⟩,⟨⟨⟨Z35,Z1379,(R (R Z2618 u49 49) u59 59),Z3944⟩,⟨Z486,Z1540,Z2802,Z4062⟩,⟨(R u65 Z824 65),Z1886,(R u61 (R u57 Z3118 57) 61),Z4138⟩,⟨(R u6 Z1069 6),Z2306,Z3563,(R u6 Z1069 6)⟩⟩,⟨⟨Z161,Z1415,Z2657,Z3974⟩,⟨Z616,Z1584,Z2845,(R Z4080 u107 107)⟩,⟨Z886,(R u70 Z1950 70),Z3257,Z4154⟩,⟨(R u7 Z1120 7),Z2361,Z3623,(R u7 Z1120 7)⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1477 u89 89) u125 125),Z2691,Z4014⟩,⟨(R u70 Z673 70),Z1639,Z2891,Z4101⟩,⟨Z939,Z2045,Z3309,Z939⟩,⟨Z1181,Z2424,Z3859,Z1181⟩⟩,⟨⟨Z437,Z1514,Z2780,Z4039⟩,⟨(R u71 Z727 71),(R Z1742 u100 100),(R u123 (R u121 Z3029 121) 123),(R Z4118 u53 53)⟩,⟨Z1001,(R u44 Z2229 44),Z3373,Z1001⟩,⟨Z1312,(R Z2487 u108 108),Z3911,Z1312⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1383,(R u123 Z2629 123),Z3951⟩,⟨(R Z524 u107 107),Z1561,Z2811,Z4066⟩,⟨Z847,Z1895,Z3198,(R Z4142 u53 53)⟩,⟨(R u70 Z1086 70),(R (R Z2325 u105 105) u125 125),Z3572,(R u70 Z1086 70)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1419,Z2662,Z3978⟩,⟨Z625,Z1589,Z2854,Z4084⟩,⟨Z896,(R u7 Z1967 7),Z3293,(R Z4158 u53 53)⟩,⟨(R u71 Z1139 71),Z2366,Z3780,(R u71 Z1139 71)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1481,(R Z2699 u100 100),(R Z4022 u107 107)⟩,⟨(R u70 Z679 70),(R (R Z1687 u105 105) u113 113),Z2898,(R Z4105 u100 100)⟩,⟨Z950,Z2117,Z3318,Z950⟩,⟨Z1200,Z2435,Z3864,Z1200⟩⟩,⟨⟨Z451,Z1523,Z2784,Z4046⟩,⟨Z735,Z1754,(R u123 (R Z3050 u107 107) 123),(R Z4123 u107 107)⟩,⟨Z1032,(R u44 Z2233 44),Z3384,Z1032⟩,⟨(R (R Z1320 u89 89) u122 122),(R (R Z2565 u49 49) u58 58),Z3918,(R (R Z1320 u89 89) u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
