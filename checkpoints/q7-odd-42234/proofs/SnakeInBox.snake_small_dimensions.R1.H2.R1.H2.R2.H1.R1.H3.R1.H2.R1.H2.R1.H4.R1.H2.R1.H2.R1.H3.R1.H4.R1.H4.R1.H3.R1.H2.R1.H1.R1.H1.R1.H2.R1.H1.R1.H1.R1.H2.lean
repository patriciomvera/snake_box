import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3391797) (lf 286739) (lf 286739)) (node (lf 10920724719606218145800) (lf 128655075131446) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1630279) (lf 1612349146650951718)) (node (node (lf 1319057) (lf 3514795) (lf 1319057) (lf 1319057)) (node (lf 62125695672361) (lf 128657893703776) (lf 62125695672361) (lf 62125695672361)) (lf 1695823) (lf 132507057823917)) (node (node (lf 119307817394327) (lf 14228168788) (lf 119307817394327) (lf 119307817394327)) (lf 106115288719541) (lf 119311441764553) (lf 3080313)) (node (node (lf 35736342749209) (lf 15301640209) (lf 35736342749209) (lf 35736342749209)) (lf 35738356211743) (lf 53332690001951) (lf 3350935))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 12483264570) (lf 1400875) (lf 1400875)) (lf 44535120453701) (lf 132506789388489)) (node (node (lf 46732801122323) (lf 3342701) (lf 46732801122323) (lf 46732801122323)) (node (lf 8855234388183685070992) (lf 136355146301546) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8781650092566125297862) (lf 110620845065368920025317422)) (node (node (lf 120407194837147) (lf 1187847) (lf 120407194837147) (lf 120407194837147)) (lf 136901614182553) (lf 136903761928345) (lf 1040491)) (node (node (lf 8264866511433774596240) (lf 102264782405656) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200686117039) (lf 140202833862863) (lf 3293453))) (node (node (node (lf 7379382255801213173892) (lf 3457353) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879686315) (lf 136352864600136) (lf 11879686315) (lf 11879686315)) (lf 8560262142083443769540) (lf 7449960491)) (node (node (lf 117110136348821) (lf 3473785) (lf 117110136348821) (lf 117110136348821)) (lf 846777897163456660) (lf 123709085556937) (lf 9372026984762097385646)) (node (node (lf 6241361941) (lf 14630838362) (lf 6241361941) (lf 6241361941)) (lf 1548349) (lf 120960977551514) (lf 2089183)) (node (node (lf 88253503491431971867082756) (lf 117659019165736) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12953575613) (lf 12986944728738600452128) (lf 3408153))) (node (node (node (lf 1302673) (lf 3473751) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 126458199326806) (lf 7449468967) (lf 7449468967)) (lf 6241787981) (lf 68726792478797)) (node (node (lf 118208171548823) (lf 1106053) (lf 118208171548823) (lf 118208171548823)) (lf 66524279136309) (lf 121510330671253) (lf 16175145169)) (node (node (lf 2080595991) (lf 12214255633) (lf 2080595991) (lf 2080595991)) (lf 95509714816837451367415836) (lf 105180088500219139439820828) (lf 16712081601)) (node (node (lf 56628003266595) (lf 125356405981236) (lf 56628003266595) (lf 56628003266595)) (lf 55531042021443) (lf 195719848296484) (lf 3227941)))) (node (node (node (node (lf 1204357) (lf 3522869) (lf 1204357) (lf 1204357)) (node (lf 128104447402149) (lf 139650191573046) (lf 128104447402149) (lf 128104447402149)) (lf 56630687899719) (lf 15503777959)) (node (node (lf 1543675923) (lf 3457381) (lf 1543675923) (lf 1543675923)) (node (lf 91882494582086001678942224) (lf 139653010145376) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 6375989319) (lf 1957999)) (node (node (lf 119307280490633) (lf 14630821978) (lf 119307280490633) (lf 119307280490633)) (lf 101717107875993) (lf 123709622509721) (lf 25233924152)) (node (node (lf 53328528777241) (lf 15704342545) (lf 53328528777241) (lf 53328528777241)) (lf 34638576148527) (lf 69825364451415) (lf 3514795))) (node (node (node (lf 581639) (lf 3522881) (lf 581639) (lf 581639)) (node (lf 129205167038635) (lf 119859653066816) (lf 129205167038635) (lf 129205167038635)) (lf 1477224663142137864) (lf 128108474212521)) (node (node (lf 46732801187861) (lf 3342703) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638464533) (lf 16107143280) (lf 31339638464533) (lf 31339638464533)) (lf 62128917192783) (lf 140203907735787)) (node (node (lf 102815008776339) (lf 11275395112) (lf 102815008776339) (lf 102815008776339)) (lf 1531963) (lf 9150562459341049888920) (lf 876603)) (node (node (lf 1306066984232058915) (lf 125354526933016) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 140200551866551) (lf 122610245099679) (lf 3244303))) (node (node (node (lf 9887797121271134814212) (lf 3178833) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11879686309) (lf 119860995244116) (lf 11879686309) (lf 11879686309)) (lf 8560262142083443769480) (lf 131407411765419)) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (lf 1396149973103861782) (lf 8265082710607389065360) (lf 62129856716849)) (node (node (lf 12684861595) (lf 15704342535) (lf 12684861595) (lf 12684861595)) (lf 33539064504365) (lf 68725987057755) (lf 17114587327)) (node (node (lf 125906229469349) (lf 128654135607336) (lf 125906229469349) (lf 125906229469349)) (lf 106115557105825) (lf 15101321433) (lf 3195163))) (node (node (node (lf 1433735) (lf 3195229) (lf 1433735) (lf 1433735)) (node (lf 12819243183) (lf 14362312790) (lf 12819243183) (lf 12819243183)) (lf 7315628109) (lf 68727060930637)) (node (node (lf 7896026202252887867526) (lf 10200743941) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 31339772715033) (lf 118761551593620) (lf 2089209)) (node (node (lf 10805829787) (lf 12885426193) (lf 10805829787) (lf 10805829787)) (lf 103916399665325) (lf 123709890977949) (lf 139654621692096)) (node (node (lf 88859811084653856798556166) (lf 136351522422836) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 55531042086981) (lf 128108474179749) (lf 3227943)))) (node (node (node (node (lf 73733) (lf 3473719) (lf 73733) (lf 73733)) (node (lf 128104984289445) (lf 117660227125306) (lf 128104984289445) (lf 128104984289445)) (lf 98530627489893313900199942) (lf 128108608659657)) (node (node (lf 10403094675) (lf 3408231) (lf 10403094675) (lf 10403094675)) (node (lf 132503030849709) (lf 136354743648356) (lf 132503030849709) (lf 132503030849709)) (lf 14027448519) (lf 62129856897071)) (node (node (lf 7969822190145161576596) (lf 15704342533) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288703129) (lf 136904298930389) (lf 16712016089)) (node (node (lf 87046200935750735069642768) (lf 16644186232) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 69823216672799) (lf 105784551419033653416149022) (lf 3211529))) (node (node (node (lf 1630343) (lf 3195205) (lf 1630343) (lf 1630343)) (node (lf 1417261) (lf 128655746220096) (lf 1417261) (lf 1417261)) (lf 119311039013063) (lf 136904835670185)) (node (node (lf 99516071190675) (lf 3482023) (lf 99516071190675) (lf 99516071190675)) (node (lf 1387139475112755220) (lf 17046683772) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 62128917192777) (lf 140203907735759)) (node (node (lf 837756402579759250) (lf 12483354682) (lf 837756402579759250) (lf 837756402579759250)) (lf 105016045559979) (lf 12765570287955624935450) (lf 8389369917)) (node (node (lf 55528088969251) (lf 136349643374616) (lf 55528088969251) (lf 55528088969251)) (lf 1581121) (lf 8265145767599913156766) (lf 3391763))) (node (node (node (lf 1286277) (lf 3391829) (lf 1286277) (lf 1286277)) (node (lf 15906218149) (lf 128657088397396) (lf 15906218149) (lf 15906218149)) (lf 120410416455883) (lf 129758144315562)) (node (node (lf 47830836387863) (lf 3539325) (lf 47830836387863) (lf 47830836387863)) (lf 105015642742935) (lf 51132995510293) (lf 1657386792661942320)) (node (node (lf 14832378013) (lf 1015815) (lf 14832378013) (lf 14832378013)) (lf 35738221977629) (lf 68725718605901) (lf 140203773386943)) (node (node (lf 1026919682362613892) (lf 139649252048936) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 7121298999747529801888) (lf 15101272273) (lf 3244321))) (node (node (node (lf 1695919) (lf 3277151) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 126458467762266) (lf 12819226791) (lf 12819226791)) (lf 15906480331) (lf 110016382146554406048989228)) (node (node (lf 18143619768341) (lf 12214255621) (lf 18143619768341) (lf 18143619768341)) (lf 35737953542169) (lf 52232641372183) (lf 2089191)) (node (node (lf 10671579287) (lf 14227767313) (lf 10671579287) (lf 10671579287)) (lf 864795044787683500) (lf 123709890928797) (lf 136355549806784)) (node (node (lf 819750800968704134) (lf 105565330604086) (lf 819750800968704134) (lf 819750800968704134)) (lf 125907840344261) (lf 129757741613220) (lf 3457321)))) (node (node (node (node (lf 1122437) (lf 3178813) (lf 1122437) (lf 1122437)) (node (lf 8560081976655523119240) (lf 126456320278586) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 963883583378350214) (lf 136904835915977)) (node (node (lf 29138736029715) (lf 3539303) (lf 29138736029715) (lf 29138736029715)) (node (lf 132503030833321) (lf 136354877866086) (lf 132503030833321) (lf 132503030833321)) (lf 16040714443) (lf 61030076833871)) (node (node (lf 1269787) (lf 1015813) (lf 1269787) (lf 1269787)) (lf 136901614280857) (lf 136903762026649) (lf 1040509)) (node (node (lf 106113677893785) (lf 17046839422) (lf 106113677893785) (lf 106113677893785)) (lf 106115691405487) (lf 123710025195727) (lf 3178765))) (node (node (node (lf 79791760533807327459983364) (lf 3227975) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7315267629) (lf 139650862661696) (lf 7315267629) (lf 7315267629)) (lf 128107668906181) (lf 9150666052579047833768)) (node (node (lf 117110136283283) (lf 3375481) (lf 117110136283283) (lf 117110136283283)) (lf 103366442524836) (lf 114912858317001) (lf 131407411994799)) (node (node (lf 2214830101) (lf 14228185172) (lf 2214830101) (lf 2214830101)) (lf 104466222637210) (lf 122610245001371) (lf 8523604031)) (node (node (lf 29140078370853) (lf 100066832859176) (lf 29140078370853) (lf 29140078370853)) (lf 11806208975238779568176) (lf 53332690051105) (lf 3227925))) (node (node (node (lf 1679517) (lf 3539285) (lf 1679517) (lf 1679517)) (node (lf 3288719399) (lf 139652204838996) (lf 3288719399) (lf 3288719399)) (lf 119860593524939) (lf 68727060930667)) (node (node (lf 84022336846697872777953286) (lf 3473791) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1515577) (lf 1531274456545656852) (lf 16175194321)) (node (node (lf 1302559) (lf 10201735192) (lf 1302559) (lf 1302559)) (lf 68723570810925) (lf 68725987057741) (lf 17114734817)) (node (node (lf 56627600613411) (lf 109963242962996) (lf 56627600613411) (lf 56627600613411)) (lf 46734143692867) (lf 1876069) (lf 3457315))) (node (node (node (lf 270353) (lf 3408225) (lf 270353) (lf 270353)) (node (lf 1450033) (lf 14630748250) (lf 1450033) (lf 1450033)) (lf 14832738501) (lf 132507057873069)) (node (node (lf 10330428896601853558792) (lf 12885426181) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 35737953443865) (lf 1540282755446259734) (lf 1892535)) (node (node (lf 14966579351) (lf 14630469649) (lf 14966579351) (lf 14966579351)) (lf 1564735) (lf 53332690034775) (lf 3219847)) (node (node (lf 22542605918217) (lf 119858981978166) (lf 22542605918217) (lf 22542605918217)) (lf 1026932878649892996) (lf 196819964190790) (lf 3211569))))) (node (node (node (node (node (lf 548883) (lf 3424565) (lf 548883) (lf 548883)) (node (lf 10920724719606218129416) (lf 131953610063926) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 47833655337027) (lf 16040927463)) (node (node (lf 1450129) (lf 3375461) (lf 1450129) (lf 1450129)) (node (lf 62126769446957) (lf 131956428636256) (lf 62126769446957) (lf 62126769446957)) (lf 5436465223) (lf 1080994218402152652)) (node (node (lf 119307280507017) (lf 14362001413) (lf 119307280507017) (lf 119307280507017)) (lf 101717107974313) (lf 136903762043093) (lf 25233924152)) (node (node (lf 53328528793625) (lf 15302008932) (lf 53328528793625) (lf 53328528793625)) (lf 69823350956087) (lf 69825498701903) (lf 3416479))) (node (node (node (lf 73735) (lf 3375425) (lf 73735) (lf 73735)) (node (lf 10994736881380318609451) (lf 139650460008506) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1477224663142154308) (lf 132506789388457)) (node (node (lf 29139004497941) (lf 3162479) (lf 29139004497941) (lf 29139004497941)) (node (lf 8855301943827497320592) (lf 15704490090) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1712209) (lf 110621361578709332567638062)) (node (node (lf 102814874558611) (lf 1105937) (lf 102814874558611) (lf 102814874558611)) (lf 9150449853405433594024) (lf 9150593986187843240136) (lf 1040475)) (node (node (lf 8265006124671624773776) (lf 105563317338136) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200686117023) (lf 140202833862815) (lf 3326221))) (node (node (node (lf 7379454313395251101828) (lf 3490121) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11611234469) (lf 13422788680) (lf 11611234469) (lf 11611234469)) (lf 7969930299079227113608) (lf 131407546245323)) (node (node (lf 6641530511650192507012) (lf 3506553) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1499191) (lf 132505178579145) (lf 1974385)) (node (node (lf 6241624093) (lf 15033491552) (lf 6241624093) (lf 6241624093)) (lf 35738222026805) (lf 122060489179290) (lf 2089151)) (node (node (lf 88255274378863047984037892) (lf 119858042454056) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12953575609) (lf 1585320401457250336) (lf 3490073))) (node (node (node (lf 1433745) (lf 3490135) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 128657222615126) (lf 7449600047) (lf 7449600047)) (lf 7315529805) (lf 68727060930661)) (node (node (lf 118209782161559) (lf 1187845) (lf 118209782161559) (lf 118209782161559)) (lf 35737953558569) (lf 120960776315076) (lf 16175145137)) (node (node (lf 4228112407) (lf 12215001142) (lf 4228112407) (lf 4228112407)) (lf 106115557187765) (lf 105181121531399715726917660) (lf 16711950529)) (node (node (lf 56628540137507) (lf 126455917625396) (lf 56628540137507) (lf 56628540137507)) (lf 46734412161093) (lf 1603340847750348836) (lf 3326245)))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 1204359) (lf 1204359)) (node (lf 128105521160359) (lf 105565599039546) (lf 128105521160359) (lf 128105521160359)) (lf 47834057990211) (lf 1071984270166769830)) (node (node (lf 1812127763) (lf 3506533) (lf 1812127763) (lf 1812127763)) (node (lf 91882494649641645491191824) (lf 126459138850916) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 7449731143) (lf 62129856929895)) (node (node (lf 119309428007061) (lf 15033475168) (lf 119309428007061) (lf 119309428007061)) (lf 136901614297257) (lf 119311441666201) (lf 2040041)) (node (node (lf 53330676293661) (lf 15704662122) (lf 53330676293661) (lf 53330676293661)) (lf 34638576148511) (lf 52232909938719) (lf 3547567))) (node (node (node (lf 1122439) (lf 3547567) (lf 1122439) (lf 1122439)) (node (lf 129205167055019) (lf 123158187999296) (lf 129205167055019) (lf 129205167055019)) (lf 114912455614661) (lf 136905372803273)) (node (node (lf 83417800140907063963435012) (lf 3375473) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538661720085) (lf 139654083887216) (lf 33538661720085) (lf 33538661720085)) (lf 53331750395977) (lf 132507192090831)) (node (node (lf 120407194820755) (lf 12080701492) (lf 120407194820755) (lf 120407194820755)) (lf 4228358203) (lf 9150593986187843141784) (lf 745531)) (node (node (lf 1351717) (lf 126454038577176) (lf 1351717) (lf 1351717)) (lf 140200551866543) (lf 140202699612367) (lf 3260687))) (node (node (node (lf 1286289) (lf 3211601) (lf 1286289) (lf 1286289)) (node (lf 12685025453) (lf 123159530176596) (lf 12685025453) (lf 12685025453)) (lf 8560262142083443753096) (lf 130857723322570)) (node (node (lf 30238247673875) (lf 3391869) (lf 30238247673875) (lf 30238247673875)) (lf 1396146674501730326) (lf 8855446076609906966672) (lf 62129722499121)) (node (node (lf 14832345243) (lf 15704580202) (lf 14832345243) (lf 14832345243)) (lf 33539064504349) (lf 53332555816989) (lf 17114718431)) (node (node (lf 125906229502117) (lf 131952670539816) (lf 125906229502117) (lf 125906229502117)) (lf 12953559217) (lf 15101321425) (lf 3277083))) (node (node (node (lf 1695879) (lf 3277149) (lf 1695879) (lf 1695879)) (node (lf 11745452199) (lf 139652339056726) (lf 11745452199) (lf 11745452199)) (lf 14027432139) (lf 68727060930605)) (node (node (lf 7896026205551489900678) (lf 10201636888) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 66524279136297) (lf 120960574849172) (lf 2040039)) (node (node (lf 10805829783) (lf 12886089792) (lf 10805829783) (lf 10805829783)) (lf 103916399665309) (lf 121510733455565) (lf 139654621561024)) (node (node (lf 100617059377319) (lf 12080611380) (lf 100617059377319) (lf 100617059377319)) (lf 97926090784102505085681668) (lf 129757943210180) (lf 3309863)))) (node (node (node (node (lf 172037) (lf 3506487) (lf 172037) (lf 172037)) (node (lf 128105521160357) (lf 119859250413626) (lf 128105521160357) (lf 128105521160357)) (lf 98531217785703672605851654) (lf 128108608659625)) (node (node (lf 10403111059) (lf 3424615) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783081) (lf 15301836900) (lf 106114751783081) (lf 106114751783081)) (lf 14966989007) (lf 69826572574799)) (node (node (lf 7969822186296669536392) (lf 15704563818) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136902151184565) (lf 123709622493337) (lf 16712016089)) (node (node (lf 87046201075363972919820304) (lf 1015825) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 96114251527134608856825886) (lf 105785658228184424664121374) (lf 3227913))) (node (node (node (lf 1122313) (lf 3227973) (lf 1122313) (lf 1122313)) (node (lf 3288703019) (lf 131954281152576) (lf 3288703019) (lf 3288703019)) (lf 114912455614601) (lf 9150666052579048063176)) (node (node (lf 117108257235091) (lf 3506545) (lf 117108257235091) (lf 117108257235091)) (lf 1387141674136010772) (lf 101553310987325458780586000) (lf 140203907735727)) (node (node (lf 981871590655615122) (lf 12886007872) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399583387) (lf 122610379350219) (lf 1711436585126035516)) (node (node (lf 29140078338083) (lf 10201563160) (lf 29140078338083) (lf 29140078338083)) (lf 35738356260913) (lf 9371954918370892693662) (lf 3522835))) (node (node (node (lf 1417349) (lf 3424597) (lf 1417349) (lf 1417349)) (node (lf 15906349229) (lf 131955623329876) (lf 15906349229) (lf 15906349229)) (lf 129206509478091) (lf 130857655943338)) (node (node (lf 47832447000599) (lf 3359103) (lf 47832447000599) (lf 47832447000599)) (lf 12819292311) (lf 186923151433796) (lf 1657386792527724592)) (node (node (lf 12684861589) (lf 1106044) (lf 12684861589) (lf 12684861589)) (lf 68723839311925) (lf 53332555767885) (lf 17114800369)) (node (node (lf 1026919682631049348) (lf 100067638165556) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 4765294659) (lf 15101272225) (lf 3277089))) (node (node (node (lf 927837191354318982) (lf 3318163) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16040452263) (lf 128657491050586) (lf 16040452263) (lf 16040452263)) (lf 14027432133) (lf 110016824881924623630434348)) (node (node (lf 18143619768329) (lf 12214902838) (lf 18143619768329) (lf 18143619768329)) (lf 66524816023605) (lf 188022797295686) (lf 2089175)) (node (node (lf 12819095707) (lf 14228267092) (lf 12819095707) (lf 12819095707)) (lf 864795044787683484) (lf 1008927827197264028) (lf 3162371)) (node (node (lf 1035927981531652230) (lf 109963377180726) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 125908377215173) (lf 1062977070777794724) (lf 3522857)))) (node (node (node (node (lf 1220741) (lf 3277117) (lf 1220741) (lf 1220741)) (node (lf 8560118005452542083208) (lf 128655343566906) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1035945575462789254) (lf 136904835915945)) (node (node (lf 46730922074131) (lf 3178861) (lf 46730922074131) (lf 46730922074131)) (node (lf 132504104607917) (lf 15436054630) (lf 132504104607917) (lf 132504104607917)) (lf 14966972615) (lf 61030076833839)) (node (node (lf 10404224882845128286226) (lf 1089660) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115288604825) (lf 136904298930377) (lf 1024107)) (node (node (lf 123705863938201) (lf 92369177608216) (lf 123705863938201) (lf 123705863938201)) (lf 106115691405471) (lf 140202833862875) (lf 3195149))) (node (node (node (lf 79791760605864921497911300) (lf 3375433) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4094009381) (lf 116561655005256) (lf 4094009381) (lf 4094009381)) (lf 119310502109321) (lf 9150666052578913616040)) (node (node (lf 99516339658901) (lf 3408249) (lf 99516339658901) (lf 99516339658901)) (lf 103366442524820) (lf 123709085573321) (lf 140203773485263)) (node (node (lf 4093911069) (lf 14362001415) (lf 4093911069) (lf 4093911069)) (lf 855787295844155546) (lf 122060556427466) (lf 69826438225983)) (node (node (lf 55528357437477) (lf 102265856147496) (lf 55528357437477) (lf 55528357437477)) (lf 11806208975238779568160) (lf 53332555735073) (lf 3277077))) (node (node (node (lf 1679533) (lf 3359063) (lf 1679533) (lf 1679533)) (node (lf 4228259887) (lf 119861129461846) (lf 4228259887) (lf 4228259887)) (lf 128656686547147) (lf 68726792478821)) (node (node (lf 87421443301523) (lf 3506559) (lf 87421443301523) (lf 87421443301523)) (lf 35737953558581) (lf 121510599237829) (lf 16175177961)) (node (node (lf 2214846487) (lf 11275477032) (lf 2214846487) (lf 2214846487)) (lf 68723570810909) (lf 68725987057693) (lf 17114734785)) (node (node (lf 30239724216359) (lf 116560312827956) (lf 30239724216359) (lf 30239724216359)) (lf 55530236715075) (lf 59930162274341) (lf 3522851))) (node (node (node (lf 401425) (lf 3440993) (lf 401425) (lf 401425)) (node (lf 35737416622121) (lf 139652607492186) (lf 35737416622121) (lf 35737416622121)) (lf 15906480325) (lf 130307900350669)) (node (node (lf 10330428900450345598984) (lf 12885991488) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 66524816023593) (lf 14967054551) (lf 1761463)) (node (node (lf 14966841503) (lf 14630920282) (lf 14966841503) (lf 14966841503)) (lf 35738356244535) (lf 69825498701915) (lf 3227907)) (node (node (lf 26940786663433) (lf 123157516910646) (lf 26940786663433) (lf 26940786663433)) (lf 1026937276696404100) (lf 196819964190758) (lf 3309873))))) (node (node (node (node (node (lf 548899) (lf 3473717) (lf 548899) (lf 548899)) (node (lf 97318121824421) (lf 136351656640566) (lf 97318121824421) (lf 97318121824421)) (lf 47834058006599) (lf 16040911015)) (node (node (lf 1712273) (lf 3391845) (lf 1712273) (lf 1712273)) (node (lf 62126769446953) (lf 136354475212896) (lf 62126769446953) (lf 62126769446953)) (lf 6376005711) (lf 1080994218402152620)) (node (node (lf 119309428007063) (lf 14362386518) (lf 119309428007063) (lf 119309428007063)) (lf 101717107974297) (lf 119311441764505) (lf 25233924152)) (node (node (lf 53330676293663) (lf 15435874321) (lf 53330676293663) (lf 53330676293663)) (lf 69823350956079) (lf 69825498701855) (lf 3449251))) (node (node (node (lf 188423) (lf 3408193) (lf 188423) (lf 188423)) (node (lf 102816082665643) (lf 109964048269376) (lf 102816082665643) (lf 102816082665643)) (lf 1477220814650114056) (lf 136904835899593)) (node (node (lf 46731190542357) (lf 3285391) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482805) (lf 139653681234026) (lf 1482805) (lf 1482805)) (lf 53331750412361) (lf 110621361574202983892762670)) (node (node (lf 120407060603027) (lf 1187975) (lf 120407060603027) (lf 120407060603027)) (lf 9150449853405433594008) (lf 8265118743802991411352) (lf 1040443)) (node (node (lf 8265006124671490523280) (lf 116558433779736) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 105015911309487) (lf 122610245099727) (lf 3162383))) (node (node (node (lf 368669) (lf 3195211) (lf 368669) (lf 368669)) (node (lf 12684992683) (lf 139651399532616) (lf 12684992683) (lf 12684992683)) (lf 8560226109437932765320) (lf 131407546245291)) (node (node (lf 7822122132367603810436) (lf 3539321) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 34638307581975) (lf 132506252353741) (lf 62129856946257)) (node (node (lf 10805813403) (lf 15301927012) (lf 10805813403) (lf 10805813403)) (lf 35738222026797) (lf 1810525) (lf 17114718431)) (node (node (lf 99517413531813) (lf 123156577386536) (lf 99517413531813) (lf 99517413531813)) (lf 12953575601) (lf 1585320401323032608) (lf 3522841))) (node (node (node (lf 1695889) (lf 3539287) (lf 1695889) (lf 1695889)) (node (lf 11879702699) (lf 131955757547606) (lf 11879702699) (lf 11879702699)) (lf 6241755205) (lf 62129722662989)) (node (node (lf 100615985488019) (lf 1089553) (lf 100615985488019) (lf 100615985488019)) (lf 35737953558553) (lf 990910679573102740) (lf 16174948529)) (node (node (lf 6375596055) (lf 12482723857) (lf 6375596055) (lf 6375596055)) (lf 106115557187757) (lf 123709890978005) (lf 16175079617)) (node (node (lf 56628540203047) (lf 128654940913716) (lf 56628540203047) (lf 56628540203047)) (lf 55530505183301) (lf 130307766132933) (lf 3162407)))) (node (node (node (node (lf 9798992004) (lf 3408183) (lf 9798992004) (lf 9798992004)) (node (lf 128104447402121) (lf 109963645616186) (lf 128104447402121) (lf 128104447402121)) (lf 56630687883331) (lf 132506789404901)) (node (node (lf 1234000593027235859) (lf 3539301) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 97318524526761) (lf 128658162139236) (lf 97318524526761) (lf 97318524526761)) (lf 7449862223) (lf 69826572574823)) (node (node (lf 6789122479188201341064) (lf 15301910628) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614297241) (lf 136903762043033) (lf 2040025)) (node (node (lf 53330676293657) (lf 16107044881) (lf 53330676293657) (lf 53330676293657)) (lf 69823216705591) (lf 69825364418639) (lf 3383707))) (node (node (node (lf 1237127) (lf 3490115) (lf 1237127) (lf 1237127)) (node (lf 102266259734699) (lf 125357211287616) (lf 102266259734699) (lf 102266259734699)) (lf 119310502125765) (lf 136905372803241)) (node (node (lf 83418980732527781374738436) (lf 3441009) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1387141674337476644) (lf 16644014200) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 62127843418185) (lf 132507192090799)) (node (node (lf 120409073901723) (lf 12214919222) (lf 120409073901723) (lf 120409073901723)) (lf 4228341803) (lf 1794139) (lf 8389501021)) (node (node (lf 24741763391523) (lf 128653061865496) (lf 24741763391523) (lf 24741763391523)) (lf 140200551866527) (lf 140202699612319) (lf 3293455))) (node (node (node (lf 1417361) (lf 3342673) (lf 1417361) (lf 1417361)) (node (lf 15906250925) (lf 125358553464916) (lf 15906250925) (lf 15906250925)) (lf 12175328513094859710530) (lf 130857723322538)) (node (node (lf 47830433718291) (lf 3416479) (lf 47830433718291) (lf 47830433718291)) (lf 11437260579666835849238) (lf 8855446076609772716176) (lf 1657386792662171728)) (node (node (lf 10805813397) (lf 16107233392) (lf 10805813397) (lf 10805813397)) (lf 68723570860085) (lf 51133398294605) (lf 17114718399)) (node (node (lf 810742502202318980) (lf 136350717116456) (lf 810742502202318980) (lf 810742502202318980)) (lf 12953559201) (lf 15101305049) (lf 3178785))) (node (node (node (lf 1433759) (lf 3342685) (lf 1433759) (lf 1433759)) (node (lf 12819226795) (lf 123159932829786) (lf 12819226795) (lf 12819226795)) (lf 13758980293) (lf 68726792429645)) (node (node (lf 7896026205551422750854) (lf 11275378728) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524279136281) (lf 990910679573102740) (lf 2040023)) (node (node (lf 12819112095) (lf 13422362641) (lf 12819112095) (lf 12819112095)) (lf 106115557138605) (lf 121510733455517) (lf 139654084690112)) (node (node (lf 127005338443943) (lf 139650057355316) (lf 127005338443943) (lf 127005338443943)) (lf 97926681079912863791333380) (lf 129757943210148) (lf 3408169)))) (node (node (node (node (lf 303109) (lf 3522871) (lf 303109) (lf 303109)) (node (lf 6789194545579406164104) (lf 123157785346106) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 118211393167559) (lf 132506789404873)) (node (node (lf 84672462880915) (lf 3457383) (lf 84672462880915) (lf 84672462880915)) (node (lf 132503030849705) (lf 139653278580836) (lf 132503030849705) (lf 132503030849705)) (lf 13893198023) (lf 69826572574767)) (node (node (lf 7969822190145161576584) (lf 16107217008) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101716973658265) (lf 136903762026697) (lf 16711884985)) (node (node (lf 106113677910173) (lf 1187964) (lf 106113677910173) (lf 106113677910173)) (lf 96114251522628260181950494) (lf 105785658223678075989245982) (lf 3260681))) (node (node (node (lf 40134926082057) (lf 3342661) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288703013) (lf 136352327729216) (lf 3288703013) (lf 3288703013)) (lf 119311039013061) (lf 9150666052579048063144)) (node (node (lf 99516339626131) (lf 3539313) (lf 99516339626131) (lf 99516339626131)) (lf 103916265447589) (lf 101553901283135817486237712) (lf 140203773485287)) (node (node (lf 1286173) (lf 13422878792) (lf 1286173) (lf 1286173)) (lf 105015911211163) (lf 122610379350171) (lf 2089087)) (node (node (lf 55528357404707) (lf 139648178307096) (lf 55528357404707) (lf 55528357404707)) (lf 35738356260897) (lf 1843297) (lf 3178773))) (node (node (node (lf 1679493) (lf 3473749) (lf 1679493) (lf 1679493)) (node (lf 8707709976289488486564) (lf 136353669906516) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 129207314784459) (lf 1941613)) (node (node (lf 47832446984211) (lf 3383707) (lf 47832446984211) (lf 47832446984211)) (lf 12282290327) (lf 186923151433748) (lf 16175194349)) (node (node (lf 14832345237) (lf 17046683655) (lf 14832345237) (lf 14832345237)) (lf 68723839311917) (lf 68725987057749) (lf 17114800353)) (node (node (lf 1368103) (lf 102266661453876) (lf 1368103) (lf 1368103)) (lf 1450199766641705027) (lf 15101206689) (lf 3359011))) (node (node (node (lf 1187857) (lf 3342687) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 131956025983066) (lf 16040583343) (lf 16040583343)) (lf 14832771277) (lf 132507057873125)) (node (node (lf 18143619751945) (lf 12482723845) (lf 18143619751945) (lf 18143619751945)) (lf 66524279119913) (lf 188022797295638) (lf 2089143)) (node (node (lf 14966579355) (lf 14362001425) (lf 14966579355) (lf 14966579355)) (lf 864795044787617948) (lf 1008927826794610844) (lf 3187075)) (node (node (lf 1384489) (lf 116560447045686) (lf 1384489) (lf 1384489)) (lf 125908377247941) (lf 1892455) (lf 3309867)))) (node (node (node (node (lf 1351813) (lf 3277119) (lf 1351813) (lf 1351813)) (node (lf 8560118009301034123400) (lf 131953878499386) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1035945575865442438) (lf 128108608430249)) (node (node (lf 29139004465171) (lf 3195245) (lf 29139004465171) (lf 29139004465171)) (node (lf 132504104607913) (lf 139653412798566) (lf 132504104607913) (lf 132504104607913)) (lf 16040714439) (lf 69826438291535)) (node (node (lf 10404368998033204142098) (lf 17046683653) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136902151184553) (lf 123709622395033) (lf 1024091)) (node (node (lf 123708011454617) (lf 98966247473176) (lf 123708011454617) (lf 123708011454617)) (lf 140200686117051) (lf 123710025195679) (lf 3244301))) (node (node (node (lf 110512261243017) (lf 3408201) (lf 110512261243017) (lf 110512261243017)) (node (lf 7315234853) (lf 119860189937736) (lf 7315234853) (lf 7315234853)) (lf 128106595131529) (lf 1925227)) (node (node (lf 117108525703317) (lf 3424633) (lf 117108525703317) (lf 117108525703317)) (lf 101167217803412) (lf 132505178595529) (lf 140203773485231)) (node (node (lf 6241394717) (lf 14362402902) (lf 6241394717) (lf 6241394717)) (lf 103366643761306) (lf 122060556427418) (lf 1720444884026638398)) (node (node (lf 55528894308389) (lf 105564391079976) (lf 55528894308389) (lf 55528894308389)) (lf 11806208975238511067168) (lf 1585320401457348688) (lf 3277079))) (node (node (node (lf 918828892453732484) (lf 3408215) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7449485359) (lf 123159664394326) (lf 7449485359) (lf 7449485359)) (lf 1679437) (lf 59930565189709)) (node (node (lf 100615582834835) (lf 1105925) (lf 100615582834835) (lf 100615582834835)) (lf 31339772813353) (lf 121510599237781) (lf 16175177937)) (node (node (lf 4228128799) (lf 12080021521) (lf 4228128799) (lf 4228128799)) (lf 95507501207548606221221916) (lf 68725718556749) (lf 17114603713)) (node (node (lf 56628003282983) (lf 119858847760436) (lf 56628003282983) (lf 56628003282983)) (lf 46734412128323) (lf 195720318328900) (lf 3178789))) (node (node (node (lf 663569) (lf 3473761) (lf 663569) (lf 663569)) (node (lf 62125695688745) (lf 125359358771296) (lf 62125695688745) (lf 62125695688745)) (lf 15906611405) (lf 130307900350637)) (node (node (lf 10330428900450345582600) (lf 13422862408) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 66524816023577) (lf 999917878962077846) (lf 1144050660230742198)) (node (node (lf 8191210140627843104918) (lf 15033171985) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823350956091) (lf 53332690001999) (lf 3260675)) (node (node (lf 10920724719606218145828) (lf 125356540198966) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1026937276964839556) (lf 196819494158374) (lf 3326257))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506485) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 101716168335525) (lf 12214829110) (lf 101716168335525) (lf 101716168335525)) (lf 56630151028807) (lf 131407143297191)) (node (node (lf 1204243) (lf 3424613) (lf 1204243) (lf 1204243)) (node (lf 91880723694654925561987088) (lf 15033401440) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 7449747535) (lf 1080994217999302828)) (node (node (lf 88520954912905) (lf 14630469637) (lf 88520954912905) (lf 88520954912905)) (lf 106115288719529) (lf 123709622509769) (lf 25233924152)) (node (node (lf 35736342732825) (lf 15436226662) (lf 35736342732825) (lf 35736342732825)) (lf 69823350956063) (lf 52232909938767) (lf 3482023))) (node (node (node (lf 319495) (lf 3440961) (lf 319495) (lf 319495)) (node (lf 129204361732267) (lf 116561118134336) (lf 129204361732267) (lf 129204361732267)) (lf 1477224663142154248) (lf 136904835899561)) (node (node (lf 46732801155093) (lf 3309935) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538930286629) (lf 136355548954736) (lf 33538930286629) (lf 33538930286629)) (lf 62127843434569) (lf 132507192090855)) (node (node (lf 120409073885339) (lf 10201653272) (lf 120409073885339) (lf 120409073885339)) (lf 9150449853405433495704) (lf 9150593986187843240088) (lf 876635)) (node (node (lf 2617548835) (lf 119856968712216) (lf 2617548835) (lf 2617548835)) (lf 105015911309471) (lf 140202699612375) (lf 3211535))) (node (node (node (lf 630829) (lf 3342667) (lf 630829) (lf 630829)) (node (lf 15906218155) (lf 117661971955796) (lf 15906218155) (lf 15906218155)) (lf 8560262138234951729288) (lf 130307900137643)) (node (node (lf 7822230220957683957892) (lf 3187075) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1396149973103861798) (lf 132506252353737) (lf 62129856946225)) (node (node (lf 10537361557) (lf 15436144742) (lf 10537361557) (lf 10537361557)) (lf 68723839311931) (lf 53332555817045) (lf 17114718399)) (node (node (lf 125905692598437) (lf 125355600674856) (lf 125905692598437) (lf 125905692598437)) (lf 12953559225) (lf 15101321437) (lf 3162395))) (node (node (node (lf 1302663) (lf 3391835) (lf 1302663) (lf 1302663)) (node (lf 11879702695) (lf 136353804124246) (lf 11879702695) (lf 11879702695)) (lf 7315497029) (lf 62129722662957)) (node (node (lf 118208171532435) (lf 1187973) (lf 118208171532435) (lf 118208171532435)) (lf 66524816023607) (lf 120960776315028) (lf 8892402629997261095088)) (node (node (lf 6375858207) (lf 12483436602) (lf 6375858207) (lf 6375858207)) (lf 106115557187741) (lf 123709890977997) (lf 139654621692128)) (node (node (lf 88858040197222780681601030) (lf 131953475846196) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 55531042054213) (lf 130307766132901) (lf 3211559)))) (node (node (node (node (lf 1089541) (lf 3424567) (lf 1089541) (lf 1089541)) (node (lf 97318121808009) (lf 116560715481146) (lf 97318121808009) (lf 97318121808009)) (lf 56630687948871) (lf 136904835916005)) (node (node (lf 10134659219) (lf 3359079) (lf 10134659219) (lf 10134659219)) (node (lf 106114751783085) (lf 131956697071716) (lf 106114751783085) (lf 106114751783085)) (lf 14027448523) (lf 62129856897103)) (node (node (lf 7969714099905612644488) (lf 15436128358) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288703145) (lf 123709622493385) (lf 2039993)) (node (node (lf 87045020344130017658339344) (lf 16107315312) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 69823216672815) (lf 69825364418591) (lf 3178761))) (node (node (node (lf 1368199) (lf 3178821) (lf 1368199) (lf 1368199)) (node (lf 128654538801323) (lf 126456722931776) (lf 128654538801323) (lf 128654538801323)) (lf 128106595147973) (lf 132506789159081)) (node (node (lf 86321931657363) (lf 3457393) (lf 86321931657363) (lf 86321931657363)) (node (lf 1387141674337476628) (lf 139654620758136) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 62128917192781) (lf 140203907735783)) (node (node (lf 120409073868947) (lf 12482723847) (lf 120409073868947) (lf 120409073868947)) (lf 11584834534455803985946) (lf 6376104027) (lf 8389500989)) (node (node (lf 29139809902627) (lf 131951596797976) (lf 29139809902627) (lf 29139809902627)) (lf 9371810785588483047582) (lf 140202699579551) (lf 3326223))) (node (node (node (lf 1679505) (lf 3375445) (lf 1679505) (lf 1679505)) (node (lf 12684992677) (lf 126458065109076) (lf 12684992677) (lf 12684992677)) (lf 12175328519692063703115) (lf 1071986469458493610)) (node (node (lf 30238650343447) (lf 3441021) (lf 30238650343447) (lf 30238650343447)) (lf 12819308727) (lf 1744981) (lf 1657386792662171696)) (node (node (lf 12684894365) (lf 16644104312) (lf 12684894365) (lf 12684894365)) (lf 35738221977645) (lf 68725718605909) (lf 17114587327)) (node (node (lf 1026915284316102788) (lf 11275305000) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 12953460897) (lf 15101305041) (lf 3211553))) (node (node (node (lf 1695903) (lf 3211615) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 125358956118106) (lf 16040452267) (lf 16040452267)) (lf 14832738507) (lf 68726792429613)) (node (node (lf 1253401) (lf 12080685108) (lf 1253401) (lf 1253401)) (lf 35737953542185) (lf 1761367) (lf 2039991)) (node (node (lf 14966595743) (lf 13422960712) (lf 14966595743) (lf 14966595743)) (lf 106115557138589) (lf 123709890928845) (lf 1144050660901912768)) (node (node (lf 127005875314855) (lf 102266795671606) (lf 127005875314855) (lf 127005875314855)) (lf 117111747322053) (lf 127558718357668) (lf 3424553)))) (node (node (node (node (lf 565253) (lf 3391803) (lf 565253) (lf 565253)) (node (lf 8560118009301034123428) (lf 125356808634426) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 127007486189767) (lf 132506789404841)) (node (node (lf 1220629) (lf 3506535) (lf 1220629) (lf 1220629)) (node (lf 106114751766697) (lf 128658296356966) (lf 106114751766697) (lf 106114751766697)) (lf 14966972619) (lf 69826438324327)) (node (node (lf 7969822190145161560200) (lf 16644087928) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614280873) (lf 119311307448473) (lf 136904835801273)) (node (node (lf 106113677910169) (lf 17046683665) (lf 106113677910169) (lf 106113677910169)) (lf 106115691405495) (lf 123710025195735) (lf 3326217))) (node (node (node (lf 79790579942186610048679940) (lf 3162439) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4094042157) (lf 12885917760) (lf 4094042157) (lf 4094042157)) (lf 128107132035269) (lf 9150634525732254580904)) (node (node (lf 117108525670547) (lf 3252619) (lf 117108525670547) (lf 117108525670547)) (lf 103915996881045) (lf 101553901350691461298487312) (lf 131407411994831)) (node (node (lf 2214830107) (lf 14227767303) (lf 2214830107) (lf 2214830107)) (lf 104466222637226) (lf 121510733373595) (lf 8523735135)) (node (node (lf 55528894275619) (lf 98967321215016) (lf 55528894275619) (lf 55528894275619)) (lf 35738356162593) (lf 53332690051153) (lf 3195157))) (node (node (node (lf 1417373) (lf 3490133) (lf 1417373) (lf 1417373)) (node (lf 1433647) (lf 14228095060) (lf 1433647) (lf 1433647)) (lf 129207314800843) (lf 62129722712165)) (node (node (lf 47832447049751) (lf 3441023) (lf 47832447049751) (lf 47832447049751)) (lf 855785096552431766) (lf 186922681532436) (lf 16175194345)) (node (node (lf 14832607389) (lf 17046757502) (lf 14832607389) (lf 14832607389)) (lf 68723839311901) (lf 53332555767837) (lf 17114800321)) (node (node (lf 30239321546787) (lf 105565196386356) (lf 30239321546787) (lf 30239321546787)) (lf 1613893) (lf 8302034753247350751392) (lf 3391779))) (node (node (node (lf 139273) (lf 3375457) (lf 139273) (lf 139273)) (node (lf 8781505959783715651750) (lf 136354072559706) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15906513101) (lf 132507057873101)) (node (node (lf 10330428900450345598996) (lf 12483338298) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 66524279119897) (lf 188022327394326) (lf 1892567)) (node (node (lf 12819095703) (lf 14362484822) (lf 12819095703) (lf 12819095703)) (lf 864795044384964764) (lf 1826911) (lf 3195139)) (node (node (lf 26940786663461) (lf 117659958689846) (lf 26940786663461) (lf 26940786663461)) (lf 954875284611965060) (lf 61029808136231) (lf 3178801)))) (node (node (node (node (lf 1613957) (lf 3309887) (lf 1613957) (lf 1613957)) (node (lf 8560118009301034107016) (lf 136351925076026) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1646665) (lf 136905372803301)) (node (node (lf 46731190509587) (lf 3309933) (lf 46731190509587) (lf 46731190509587)) (node (lf 7084346957107568115856) (lf 131957099724906) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 16040845519) (lf 69826438291503)) (node (node (lf 10404369013426501156891) (lf 17046741118) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 136902151184537) (lf 136904298930329) (lf 1024059)) (node (node (lf 7084274890716363292816) (lf 100065759117336) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115691372703) (lf 140202833862871) (lf 3260685))) (node (node (node (lf 6198790635083801870468) (lf 3424585) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7315365933) (lf 128656283091016) (lf 7315365933) (lf 7315365933)) (lf 119311039013001) (lf 7449976939)) (node (node (lf 117110136316053) (lf 3449251) (lf 117110136316053) (lf 117110136316053)) (lf 103366241058964) (lf 132506252353743) (lf 140203773452463)) (node (node (lf 4093878293) (lf 14630469639) (lf 4093878293) (lf 4093878293)) (lf 104466155389082) (lf 999920078253801626) (lf 2089199)) (node (node (lf 55528894341157) (lf 116559507521576) (lf 55528894341157) (lf 55528894341157)) (lf 11806208974138999439392) (lf 1585320401457348640) (lf 3375385))) (node (node (node (lf 9961593105864873607174) (lf 3424599) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4228243495) (lf 125358687682646) (lf 4228243495) (lf 4228243495)) (lf 5436448837) (lf 59930565189677)) (node (node (lf 118207768879251) (lf 1089543) (lf 118207768879251) (lf 118207768879251)) (lf 31339772813337) (lf 119311307415701) (lf 16175177905)) (node (node (lf 6375612447) (lf 12080783412) (lf 6375612447) (lf 6375612447)) (lf 95509714830349899919622172) (lf 68725718556701) (lf 16712081633)) (node (node (lf 56628540153895) (lf 123157382692916) (lf 56628540153895) (lf 56628540153895)) (lf 55530505150531) (lf 195720318328868) (lf 3195173))) (node (node (node (lf 1187977) (lf 3490145) (lf 1187977) (lf 1187977)) (node (lf 62126769446959) (lf 126458870415456) (lf 62126769446959) (lf 62126769446959)) (lf 8707854109071898132676) (lf 132507057823949)) (node (node (lf 119307280507029) (lf 14227767301) (lf 119307280507029) (lf 119307280507029)) (lf 66524279021593) (lf 123709622509781) (lf 2039929)) (node (node (lf 1318945) (lf 15033573472) (lf 1318945) (lf 1318945)) (lf 35738356211759) (lf 69825498701911) (lf 3326211)) (node (node (lf 10920724715757726105608) (lf 126456051843126) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 8412670172896167501956) (lf 1612349146650951718) (lf 3375413))))))
set_option maxRecDepth 524288 in
private def p1846902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x77c1654c6591aa22aa631c6c10c95318638c899898bf0de41a083d098bb020403f82d905c20bb44af89590a0a316e05f811698b3266462bc719132921e63828990861b2d7443c40e3810201fc071830d0229315634585f89897025c6254c5381720afa628c3270579313e0e48638989b0c8c05f832698970f5c2744c49837a177a5d3cba71015311e32a85dc96472c8c02f4c45987e1e163c287009887029c1584c4183be17ea61fc4b10b79203e45f880e987b235c449c8bf112530ee5a684d29873029c5e64c37810201fc16c82f712b2038c08a4c35827216fa619c1e30bf52eae2008baa8217218c4408812820b042c0828094986310241f384f315ea134a617c925185b239c0064c2b812e2f365e6870498530bf40c687050b7e1e163c288bc984f0a141004c258802110a611c4f518432e9445c4c1f81a613d260ecc1d055d2f1e14286ce8617020c03f830b178d30765d287fe98372ee458c4c199662261a60bc71b131530565dc85de98271c2458685de9823116c2a1482985fa1c1a3c5c78b1051303e3778962981b116c2a04c0b8eae2662604c4b10da5301e041807f03de0852602c3e50bb9300e1ed840308493006069837b05912ffe1eb84ea97fb077c2fe465d8cba0fa42ee4bfb8cae17725fcc187014603da5fbc0070fce1dde464877697eb062c3d3c7a700bd2fce17682ca97e308d43694bef81a613da5f6c23b046a0efa5f5c0d305952fa620484b10d9a22ac565c8d515952f9e1c080d705912f960c2838107792f8e18b821e97c3028c1574bdf814e135a5eec34307752f6e179834305591e663cc804897b3020c04082d905c20f441cb896297af2d7c3824bd5814e13525e9c3e70bb92f465dc85dc96970bdc3824775969617723b9c7750ee52f3e20484f2979b230c5a684d49797029c1574bc987ce177444484d286e711b41fe437186e6015c1b84bc783de08725e2c47708e617aa5e1c47907ed2f0623c83fc977f29ac2818a58977b0c6c0ce811497770bcc3824bb9961a1c025dbc8510f062ed645d870097672dc43804bb1916221025d7c8c10e012eb65a088ba97571e3442d84f2975309ac0f94ba791aa220a42fc8bf10bd2e9646a885a9747093c15e4b2f850a080a481cb1b110523c648180d311e22cbc37a891c97431eac452881c973f072431185ec966310242fc490392061bcc5984b61802e004c5b04b9d86c60ae23d7c8750f03017c3c087ae9737223c46a883a9733115c5cbc12f0a852e5642888cd10f12e4e097833e8cff19fc02e47f38f161fca3f7c8bf0fdd2e465a58b18971f005c00a85e0971b0fcc2f54abd957a200a5c5c68d0bf12e2620485fc970f1a342fd4b8587520ce25c1cb790fd92e0613880728f0b1e1443d482596f6209240cc81906bd2dfe3e1878916fb230c3824b7b919a20025bcc8cd11092dde44087c296eb0fbc2714b73901623544114b718f0a22f23e3c8c70f8d2dbe45e88bf104d2db60bd83ae8f9323243e44b6b8cc6177a5b4c8c115da17ea5b3c3f500b91fc63c387f096cb16945b1c4570a852d862aa84d896bf22ec5aec8cd11952d6e00b801309ad2d6656a87fe96af0e745624b2b965607fa5a9cb5310152d5659082ac96a71e3445c870496a3159429e48098f1620225a7c8510f0622ec3824b4d8f12215a5a5c4d711132224458885496930ac45a3c857168b22044034b43907a2d064668850967f2c044024b3d9172234e46a88d2967717e459ccb1b11712cde5868706966b22f445f88ac9667210445888c096632474597c71912311fa645b87e896572cac3f84b2d87e6112a421c78910852cae3c38b2991821c22593c40f09e612342fc4b2590be22fc46b4b238f5220e645b88388b0f161c20784f296431c1c585cb0b10012c7e1a682ac963b0b740ef82b10bfa1ffc58dc8d5111d2c661f385e0962f0db402e4b158bde17b423d868100b92c4e238854096230f5c269494392862a04587c71b150d2c364428b0b919a22ea57bc0d701aa2b0a576c8b11129250e4a18a8695c706ac2f8494395da2b8c115822912fe250c48587190e3a2a24536845708aa0034039805d15ee04bc1d68b0982ae0ce2583c33902f614f257bcae3045625fc4a1890b0e321c745448a6d15ee0034582c12f0a792c0e1cd833896031e1c4444aff81a60b2257ec3e709a52be60ef82c695eb2bd442d4aed95da2be257dc47d0c952be657c854315cd2be6571822b15f629b43918a890e922be419c4afb92fe250c57b8aea95f32b8c115897f12860ccc5748a89150e1c74536854315ef16b42d5807295eb1e344274af18be217ac31381cc95b7001c0df8ada95c7250c4bf8ae915122bc4571865315da2a1c38e8a6d08ae01cc579c3ab067d2bc65748a8915da0eb419f4aef8c9a194c129847100b92bb6567812f15cd2bae5448ae98e322a1a573ca6d15cb1c745434ae38d7a1aec03947a78f4e2b8602487798ef21e6a56fc68b0bf51dce3b9800695bb001c56dc0490ee6231c3cc4ad98e0e2b5e16388b915ab23544054ad389e62b4642d878d11721c02567c94312160032566c78d08122b2e44785f89593115c563c5ab0a752b161b183389587078c0f28ac1800e017c3bb88c90f4d2afe3d3805e957b1e144674abb817e13a255cc2e70e092ade17989f0956b2acc4f882f313a52ace17082e713ad) (ReplayFast.packedGroup 6 0x24dc4808a4d11960aec4ed82e11752269406982c90596097c0ea8cf514b21bf41c8861d03a6086c0198cab01f2028c68e85b50326295c3e68663118e1b3c3d2869300bd342e27c8d078802182a67ac3b112e224dc39a86f114ae293c3318d230d9d2ea601e810c919722141e589391202344a442ccff13ea34246938a5517e61c0446188810f8622e446a880b1176233440089731202221452686291a1a276c17088cb134a034c16581d5043a342c655817f07a1232e314803d043e08740d581c705620ab404b8341021a0cdc0cc826b045e017433d8cf4910b339467f89f51a122ea44d280d31a4e295438088c311021f0c45c88d510b622ec46688cb12e61d6c3ae888514a6295c5258d051956198c1a087330b7213d25d4cd2714aa1c0401e8ce5110b22ec466888519fe24e44b989010eb61bc439f8a5314ae293c33185df1a0e06ac345821514a22ea46784d278dd23392692cd230da217e425184010891348e68c85f702ce13e2689cd130019348601e85210229343e16581ab03aa085a592cb25183d32ae019803d134a034c17680fa97e724e44808bf3079632ac0064bf399fe27d45f98d0d13b618a40648d0909de24e46738a5505c21c0c45d88b9119a2354400880b0596075410e8d0b007a0f440b580ea97e734242778cff1272343c5f98ce49a3f0f44655816b01d933be121833697e7293467780c919fe27d43ab875b14aa294c52b86630e0222ec45c88cd11aa221440585df0356085c10f81d5007a2fcc4d24cef99fe3424277893919de343e1e58cab1a1e03b2677c63114aa1874527862f14a6032467f89f51a1213bc1d8832903ea24e44b8893719e629643ae8a571496198c38088bb118222e446688b111aa2214457880b0bbe06ac5ce89db05c20b2c16481d503ca085401e80eb02b234646774d1d94aa292c2bf8c2398461c0268dc72114a1346634786911743017c5d083929a2f115429d4d158486074a682c3391a0a0f42689c091067134460d582ac9a1f05c419c4d0b86820f2c6854d0d83922e72684cd0919c9342e15681ab042d34263798a469a0f22ec46088cd1162221445788950bbe1b3c2fd81ab04f2075410a4cfb927233ea682c169028a0682681cb390e01340638d8a5099ff1bd46724cfd87ae128c2214c658d9a223e632888e99f724040064cf991621a2444a85fe99ef15fc27a4cf587e217aa679c71914ad33c619f833702922bba342c36307a119fe340867e8d071a0c02d868499df198c36686cf0bbe12a411a8ced850e33ae02f8ccd0fed20de463883699d307dc2ef4ce78eae339652b8ce38e322962670c4090e02308427c4cdf8afa170c66ec48309e5336e258868b0cb21b3266cc703167217f266bc2bd0572054c0624cd586f60b1a5c0c02f1701334e00d801f09d1332e0de8ccb189133464a78072999f1ba43798a66999b231c3d24ccb967e0ab2481c5f912061772664c01b003e13aa663c39d0ee1228e46388a2998b06e41a782ac96870f9c2118b4309a5330e4ca8cc18ea6318265fc1d50bf932f614286d298171c646054ca58e323292640c08500fe10042048c809817302c4b54cbb8dd22662596c5151659214e45f8852911322242ee4887917e221a65cc75518c132de3ab8c60907f22fc41f4ca3994631622e6c3790b992056415881496770b9c59d8704996b2cec3804ca399462652659c1c904292cce59984229963198c5e94caf86360f42656c6f318c132ae0498338995312c40c685c4994f102462ec4f30bf22bb44304c3798ba30dc4b14ca59332328e2b98c6a965b18945964ca187ae324a64fc4f3193b30843844b2d810a01fc5964c9b916222ba64cc409192f12c42114c9588b2192a649c70119232eb42694c8f881231a661f8c6909e52d160e486130bdd215e42b8b45055d323606982e5183e0e0c08582c899170b2457b82c68f531ea402f46af8d121abc60c4c8981a6321e20484f696bf2d7c3804c8581920432641c5c510ff220443f45738e8615ca608c12f18213206221896e90a3214419c4c2d87ae1772492c6570bbd15ce4928573067232040978c2c990325ec627c71d132921460978c2e8f072d7c39945cd81920b222b9c04f009a012c2b9895f06ee1d6c3ab875d078e263c4c88575132a0d042a2808100fe018449288e70dea1cfc379896305c21c0c45d87831002232c15782ad0e66025c0d5871b0caa198c4c589830c9a17c4199800d09b6025408b80ea8ae726541a08545010a01fc032892506c625ac2b985cd0eaa1d644c8898f0dea1bcc378896305ce1c0c45d878310a2232c399871d0caa198c4bd89830aca25cc20e84d307ae17c42f58443189d1e364ca85650e3a25ea3c4c6630bb915ce37486f512c6012c02785750ae625fc1b1896b132a0d044c8877105ce1e3404b80bf12b2063438288c30f121f0c07b80d3182f1bcc4bb478d85ce151449088e300ea24944738c170de61bc44bb89870e0a22e445d878d0f06202c42d888f11961ccc38d86551316192c29b800d164e021c04a80c9059213dc27a82cb02ce10345614c178d52305a63fc08100fe0c6428c8c5a98fb06ac2ef478790c21e1c44a85fc98f7063460f8c7998d216fa63bc757132131d632a85ec98e70b84638c6f512c51d2e3a5864a98df032404a4c6d8e823162635c71f12cd31a65d2887698cf)) (q (ReplayFast.packedGroup 6 0x2c7a49ac5330ada24a402e4933817224c615e82bb125b093c0e7492b837a0ab2494c64b048e194a493c18d05f20efa491c2430399246e5b983b892130fd464a48e78376177a006c9150019235648288d4919b23ec46648c991e62322463c91b118d22de48b88b69163247c45848a59226229244ec8fd11392206477888090e723ac4394869921e21a2433c90d10cd218e4768862908b23dc422482d921220b2039c8e700e520ae472882a80570064015402191be0082410c00f1041238600e8d1491bb09945b440438032010a01fc019007d010600c8040807301dc01c403780ee00da01dc077007500e60118038806f008c01b403b804600ea039c8e100e5002e0058072801b253400648d5927a0032466c93300192326496800c918f254c00648b7929e0032458c957001922964a5800c913b24d4006488192560032439c927001921a64a3800c90cf2514006486392520032422c931001920b64a0800c9057248c006406980d20032033c067001900c6018800c805f00bc006402b80560032010c0210019208646e800c80d701ac006402d805a0032024c8210091001e41080068ffb20843fe47e390421f8a3cbc8210f2d017e439805e8f3f22943cf477f914a1dfa3bec8a50ef91e5645287948ef722dc3bd47e1916e1f823dcc8b70f711e4e45b8792902f232444e47e5919221a23efc8c910891f6e46487de8f6f23243db47d9918e1f923d6c8cd0f591f5e46688668fab233440b47a391aa1e8a3d5c82b0f550236415808c8f8b20ac3e243d591020f523d9c88110c506a645881a887ab20b41ea41a98fb206a23d6c7d703511eae3ed81a88f471f540d4408d8f66023202fc7ad00bd1e7e3d5805e80931e8c024479d8f3a01223bfc79f0091001e3bf80068efb1df4003477b8ef6001a671c68d1a312bde0128af69587009c5614ccd85ee30e25fcc2f117f132ae3458b3097e70c84690428b80f60a2a144c07b0511063e03c818e832301e40c840ad802602b2143c07b050d070600a81c0838700540e140d9804a03620f4c02703d1079e01381e6882300a420844138052104a1f6c01707d90fae00b83ea896701f42594039802200e201bc011006d12de03e84b6896b01f425a403b802200ea055c01301552f0e1898b9c96d3020c5b4450d861e3432071c50d01c5186e00f8bc28617186c1854bc1803e2f0220ec031083910660188418883700c420d43fb803e0fea021c02b0085133604284cc8993021426444cb810a132a061c01b0185031600d80c4818f006c06342a181060a8214fc083053d067e040819e807f00ac01f41a581020692020c02b0081068604081a081d700b407540e9805a03a20f8c02f03e103b601680ec87ef007c1fb42a381060a8a0d1c081034507ce01781f287fb007c1fe43f9803e0fe21ffc01f07fd074e00e81d2839f00740e741d1803a07420e6c01d03990e4600d8390974311b422d4373803e0dca5b4c241054528ee0c682f10775276e0ab8575134b016c1bb4971807a045249cc4570a7524de22b864a8d6f115c35b864a917f115c250419383260e7467248bd9a02295a457c03d022d22563238540900722fc401485b8be621060d58b54906719ec325846d0bd5202e0ba8338900319dc33c805c84c7333402f4193832620ca108c26304c20b1a0c9ccf30325028e051835b055d064e6738a55032628ec108831b134a33fc4fa830f13b62d2c45c88d510b6202c45e88bf10f60b641d8832912e224dc52c875d149612c43798a4701a60b24165825f100216042be8ba09003170c27c8183080a2e82108ca5719c608446738a5519fe064c51d893912e624043ae8a5714961bcc2588a470e02230445888af108222545b486f1149e102466d84270846294401983d719e208ac0f9821d04f2302432a86630bd62932108ca570422338a3d0c04910e61e82108cce714aa1b0c67f89f5032628ec49c897312021d7452b8a4b09621c0445d88c1119a22c440088af108222543798a470a462da43788a4f0c66102466d8d0d0846109c52889db07ae00cc67882e1045607cc5f982790422302432a85f097e708540d582ad05620d0404b8d1f022634125b4c4b10d121b3432c8a510d6a2cc452748cb827217123d8c54914911dde06482ca8d271ddc003419399ca064c16c8cff13ea0c7452a830f13b61c0c45c88d510160c6c4d288cb01a60b24165885b118222c444a88bb119a1ec41e3832912e223fc49b875d14961a4c3788339149e04642fc840d081e034c27a85811586026404648cb83260f1c52386f3067229643918a49025e33ea442cb690e051a4e0ea84ef110a296437e861d0d2522161d88971126e1cd43ad86f114a6348c5274779850e01243bc87f89067294c3ad8ce4906301241f5879d0f8722dc419479b80921e6c46487f9050e1e9612d8259058d1cee1158336841f2324418419399fe27d4684832912022fcc6938a550e02230445c88b111aa22bc44a880b10b622141e783cb0672064c68689db05c20e445d489a501a60b24165820f19c91a4e344873b1a15083e314829d14a609e427783b112e224dc39a875d0de2149c5278d251a46083c63a86ce872302440a380c6832722141e5829d14a60f3c14b827919fe27d46848d2714aa13bc5f98701118622043e188b911aa216c40588c1116222bc1d8832912e2) (ReplayFast.packedGroup 6 0xeec09e813909a939de0a1813f09a939d6344873c9ce709fc10886ce9ce315e461f4e6f89621712736c82d1cd71c744634e39803e007471c4e6984561932733c0090a8a15546648cfa9ccb0e0c1634e6389a20ac2730c705116d397e0de8c129cbb05ec0ba833a9cb703240bf810c9cb319d42f84e57831a0eec4138b71105139560048e538e3e231a728c719118d393e14281fc9c9b077c0fe492b86a624aa725c8c70eaa38ea60ec0a7183a307a724cb950b7d391e0ef8862861b06341a985c5061a1cca722c71b1225390e331800c9c831c7c47b4e3f9b1a06fc0db80a91c7b0fa41f08adc9c771c6448f4e398caa198c71bc5f112192bd660f8af517a938d60868715021d38ce24b85409c6319bc1aa87329c5f06fc2ef4e2d8cfa19ec02e4e2b817e0aea714c341057d1e1e3c384f6876f077c0698409006a2fbc43088650fe21f1440a820101f60edc1664e278c56112a560c40d081e2b02712c1270a81388e2be8d329c43034c4da4e1f86720cfc12283769c3b0ce4122833e9c37312466581df11060d4c58d8ad50bf60b2c163816319c538663668b350e05385e0e485ec9c2b0d5c0c383be9c270b24701838104c538461d483369c1f072433e867b05720af40a9805c9c1b1c7c4a18a149c1725fc0058ace95b706dc56d4e0980522b847024e0786222e72702c48902ce2afa701c2c904be0b2a700c40309ed37fe04c82ae96cf139c274815716cd2c5e69a8b169bfb18a401e84469abf0bd46af4dfb8036007c2764df98eca28da585c0a716962c2c1574df7819237d664e84f498eb06ac63a4df381421dea5e5c2f1179537c621783f89bdf159427345918f5e1642492c1bd124937b60de81fe9afb01f403d86d0930335f40de89809bd70f8c2114de98052009427b4de7809221326f2c50f0aca36526f1c25d04c208026f0c1d90bf5377e23683f89bbb0ca467387251561376e20484229bb31e4c3ce4dd7896210242798dbd9b7a108a6eac5bd02be17126e9c4af08ce1b326e8c6510c9609bc1164dcf880613ca6e6c18b028216fa6e5c729154937261f98dc78a02138a6e2c50509cd370e33486cc9b8317b42f8862507ed2af655e82ae9b7f0fcc2744d3980fa34e26decba5107536b66d6853a9b7719d42f54db9848a19326dbc5571b6b02a426a4d438b7e16f40ad818f095e350a6d9c343147536c62588c3f027a170a6d7c035084936b60ba85409b57063c3cf87d29b53170c23085be9b4f051c04880c295b3077c56c4be19ab62afa1a5c34b17c136962528405084d368e33788e69b0f118c3d34d6988d613223d8c347031a0eea350c3e3085119864af800b11010a2e38288c310fe23043f888bb1682155455f826300be361c57087f7114e000400286690cc2118c233828b0d42171426c8d571ad105862aa87b081170584045811c9b4303246334d9f82ce15f455f486b8ac21dfc4354b2196420aba6cec08909e9366e3e78abf031e366625285c291e3004c00888f101f1365e1f985f29b2b0fcc2714d93835e2b726c8c15d0b7d363e0c78cde9b1b028426a4d8b891613ca6c2c2631b0a2afa6c4c263157e356c5e684d307d20f843cc809f0d25361e1318abf1ab62f34052809b1b0b1e641ee86929b07098c55f87a90ef61e646ad83dc8fdb1fb40fe4d81807207fa6bfca3906f6282242bc85709a907e60fc85fc9afb01dc03d82029af7097413081fc9af31c1445d8b4104c61ea455f87991ab60f743bd8d7781422f321eec3dd09a5038e4b1895901c625da6bac3e70bc535ce0538a3b104b20941574d71830a0eea6b7c34b1adb02a41574d6b801600ba6b4c0f50401359e33e85f09acb00d42144d638c1a17b26b0c665095e1b326afc1bd16a9357624b8ba08a9b153469f4d5b8aae154c5704b49814e2d245ea4d598ce601244504c4b837a2de45bd85e118960ac26abc1dd03b22b026aac263105d354e17a87049aa317bc2f5825103992f165e284c89a9f0a141dc4d4d953e12c451f4bab8e0a2eac45c4d4b8c3e17b26a4c7b50159351e234879892f701f403c85c2826f25ec005882c800f0fb400388348237056c0458137023535160c78d438efe1f4a6a0c5531a7f0fa42694d3d949215e452349b79a7a0bec17989b69a7b26f417a89d68b13162417582f513a516264db82e1137115ee69e857b14da162452e457b8af615fc52d4d3d951229ac2bc8a7a9a77089c32744938926126c2244d39895e12a43d34435886a10e43734d378e36229269ac0c106de0aea699c0d309f134c669889b905fe267a698c2ed05d6266a697ca010cb627f2696c175026534ae544854914f534a633f805d07ea17c2692c8010c95348e03884970ca624a41164d218e3e1c6c50d4d1f82f203aa68ec71d0e3629ca1c6c37d071a27c268acd151a332a9432d8a949a2b177454a4d1380ca01842d94d0d8cb617725b4cb69153e196c5474d0b93a22a745fe8a089a13127c3608d0580da16ca680c01d00360af267fc06b00ce16ca67ac6d70db6192a673c71f0e32288a085c4f502160b2a64ac3ef0885010e03f804298db31b44dc82e5133531b617c82e3133d2da632c86631519255e135822d009a002a4a9c9fd127a274a4a7c9a701a627e24a6c4e902aa138a49acc6d0ad624d24a5c71d128f1c7c5094945905a152456749418c9624a4343493d837a))) (q (q (ReplayFast.packedGroup 6 0x6c00c8e9d01920434751c1a31b0f05a46c34e9d801223cc45b83c711f60b6c38288b915aa0b2c0ef8e958de2243a3cac8f30806242c00488b7078e23ec16d8705118a1e2c45c8ad511ee23ac15280510036006416480c91d2a1e540fa8323021a37ee0bf81a302da05a46fd4e9586a2062c5b74795878e23ec26780091d3238ec48288f3078e23ec16d840312161c1445c8ad5059203545f388c50f1623045d888bb16f623dc47288df055e0ee43d280ad0f6a1eec1318795006e3692741c05300a2361a6fdc3c711f623cc16d800907762f741a08dfa9c9714142744e3b8012231c6c9c6f31c75361e1bb83389ae708ac19f4d2d8a0a334a201ce83123e002420186f311a91fa63f481e88807392c2014af380a200242d085a30b3634b4039882d0e4e1cac45288450d4308ac57944039b0e240447985b511ee23ac1e388fb05b6002445b8d730a3a23f438388bb117223145bd8ad50f1611845f386a106fe1e941de81910f9e1f443c9840297cf0b6c5f346a1878e23ec47982db001222dc47b88eb1ae6147438388b9174a23045d888fd054a239446f801b00321a843c88abf080a13cc27b84850192109c01b81f50646174c0864d6d8372364a350c3c711f623cc16d8d871202002445b88f711d635cc28e870711762dec23088b9174a23045d888fd11ca237c00784030f1e1e4c131840509e613dc24280d508460f8c1ec879d0d260d3c0d982ac88c30d446b644038e0e22ec5a080091d321c1c45d88c116f62ec415782ad0142239446f800f08061a4c0d781b3006e1a82201c8e5001e0f6420184d3084610942308e95006d2dbe3828b6f077539ae20284f28d432b8473d86a09ae70a941e388f711d613bc6b98323001222dc0fa8e6a97bb0b6c1bd8bdc9cd70f1c47d88f305b6361c4808705118a1e2c45c8ba515aa230457688bb16f62d7447b88eb054a239446f805300a2006c00c800f0012231c1bb8353055e0ab40548e05021e05fc1dd83bf17da0e0c1bf8381123e1bc44348b27157e098c57087f70aba0a2433487329c0b23cc27783c711f60b6c00480c901da05c4164817706f637ee19c88449b0f23dc47580090a26231c6fd85651d0d35ce00d80190012044c08b8c3982d603b247bc8f311ee242c61c854500120f1c47d82db1ae622dc4638e6b19f6361c48280d306a6239446f800f169622ec45c8b7b15aa2e946ff82ad0592380c16581a71bf613dc60f850f1c0a23f470086929b0f007c00d84ff09c930e600483c711f623cc16d8d73116e361c61c89009cd70d4c5854d8791ee242c004801f0036361c416856509d5361e0048e6a91ef002447b88c6928b15e460f48f7801235cc45b88f3078e23ec5a588c50f16230c43f88bb16f62d740c685b505b60a9447288df00a60144007835301460ddc1568a3b17da0de41bd837f0702211419b83391b0e15644a28ae1025a2afc47b8d369b0f063447288df001e30a439985c5090a361a6b9c8f3078e23ec16d80091c96242c4638d731d3e0e0c67d8e9d123d3a7e1a980a70aaa215a74ec8f3078e23ec6b9838106fe002446383531c96242c0c682db19a63a7428a890511fa3a7c43d8e670b8a12c4750c7531229399e733890a9b3315f46cc4e9f81a6239446f800f1006203c42f8dff055a0b2c70081a70d26367c55f84051a6535ce1e388fb0012231c1a98e4b1216063447982db1ae60eec67d88271d3a203c57f89049d3b140c6694e9b87061d5448f4e9986a6231a725c0091c953a5e33187329d2b06e457043c7878e3a4648f8e838e323a0a47bc48111ed3a263828c21984213da742c01f003a188c2f94e838012231a1afc35f1cff1dfc40d4e479682135a5accb59055d23de11580728b5f205416543c78b5e23cc00483c711021cd41d888e511be006c00c875d0eae1d6c48588c7116e003473f87031176230445c88c316ba2bb456a887f11ee1c7c42286f10de621a44828e670e362294720822b1d12334c74180c901ae034c475851711fa12c42e28e8502fe338c08682c70636391a741c8e511be0b246c88e8319c6103c2fc4d918b023642744c009118e014402a85751d2201cc5648e889d27035c27a4e41866e19341a086550e6523de004839d1ca623da2d7c5af1c813a2e56a82ca9c830f1c47749138efe206c1ae43c78036007415e83c7057d16be00489130746390446a85af118e391474380090e3e21140968e8b0a8539064798e4112253a46004871f108a3a242d68e8f825a14f2746c12d0a7e3a2e324833e9d0b002445b82e10e0e23045768c331d0a23ac28b8b3111f93a164618b7711722e9456a8009116e13bc48582e111ca237c00780ef01a6307c2958e03059613dc2be841f03be2b0413180990f1e00ec07c4e4180121d5c45b82e116a600243ab88b71d0a39044754e8980123a1a720c19705c20e8c39a80090eba1d1448588c70e0a22e45d28e4109ea03240be871f108a04b4743c71d105939060cb82e102b20ec400485790afa20b474180c902fa04b47204e8391ca237c7018e8305913a160048757116e0b840ac87350762239446f80d31c060b243ae87051216231c45c8ba5183e15f4741c79f103a1c7c1c94e7d95da2ca2489ce7d0d7a244a740c1df05d6221273fc2d905c234044774e7d80e61aec489c91300121c6c4634e7b88be11842694e799cee) (ReplayFast.packedGroup 6 0x22dc1e388fb0e1222ec5a08055121623cc0ed88ef00a622e456a82c90036007415e82bf068223143c583b9050a23b418a887301a6235427f8901077603c428388fd0196061c14182c703c6002420588b70806239446f800f179a135c23283d915b90156004840b116e0f1c47d805311e6100c0ed88ef0036006400e8ab91172231456a878b00aa0d041dc83bb04f20a140bf818d11da23ac18a810d042a03240ea82cc80ab076c477801b003a0afa029c1db11de006c00e8e2911e60f1c47d8383123e014c48a875900120f1c47d88f30706247c378886900a624544638e4500aa243431e86f3120a102c45b8ab9118621fc45c8ba511822bb445d8b5d07020dfc47288df001e242c73387331c6219b4593826300be21243cc88a703161a8c2e285f9081212d202ac01f003a3962029c6c30012102c45b83c711f623cc02881db11de231c55c88bb16ba2de41c1891f003e006c00e82bd11ee38e40298e6711d61474289831511fa24045e986f1121a18e42f740538012076c47788f3078e23ec1bd8845118e102c45b871d105a1c6c4528ab911762d7447b85450036007415f86c30706247c1bc805300aa03bc38a8af3122e1a1c03987e90c9901ce35d86bd1d1a01ca48bc40b003600740ed88ef057a0f1c19388fb11e60e0c48f801f0bde18a420580510de6332429448f79c721cca38ac009081622dc1e388fb11e62ae4462878b118621fc45d8b5d0806242c733818d0e66171436583be881701440ed88ef0036007438a82bc876b21cc06982cc80a3076c47783c711f623cc028801f00360154004801d076a0de41bd8383108a247c20582bf0682231c66985751cce245c39988f70caa38da48bc40b03b623bc00488f3078e23ec1da801b003a0afc4858341057a0e0c48f8403119e23445b8878b0e0a245c18b831910c621cc49382851d4123de1a080090e663a5c38d871d0caa2454452882d0d5223dc2d685ab00e61a8411585390c9d23de72087e9866614f2205c3c711f623cc1da8383123e00243ac88c7001a16d4004840b116e100c38288bb16ba230457688b9174a23143c581db11de006c00e82bf06820f1c47d88f30706247c1c0837f0806239446f801f001e002437986f11c7213a448288690e66240438e855f0aba2c9c55f82630f3e2b843e688710506164c1df8c1f0321102e47983c71d3623ea1dac3b50807076c47782d91a010ed60ed88ef078e23ec00d8009003a0ed44078815104e23143828917057a0afc18b83190682218c43983bb07720a140c689150ebe242a1dac009076a209c5b88e6111e60b1c0ed88ef0036002400e82bd062e218c0ef86eb121d0ed647982c90192076c47783c711f6006c00c8009003a0afc1a083bb02fe043c43980d3118e00246c988d483b73a4471d840311ee23ac15283c7003600640048e55108a076c1da87e9075a102a675c28517ef12c436847e9878e0a9420180091caa21140ed83b511ee23ac00d80191c6a1fa40048e55108a0f1c15281711d051fa61e382a50806002472a884503b60ed471d88f711d6006c00c840b81da38d21dac05300a2068c0b68d8683b7002472a884511e6100c47b88eb078e23ec16d82a500a6014400d8019116e1c1445c88c515aa1e2c0ed83b506f2102c751810e881700241e388fb116e23cc71d890505b61c1445c8ad5054a014c02883771c090ed6479840311ee23ac1e388fb05b6014400d8019059203246fd810e83b723cc71d89050806242c00488b7078e23ec16d8705118621fc45c8ba515aa23dc47582a5076a240420581f506461fa45fb837f03b60b1a5fbc3c711f623cc16d8e3b120a100c485870511762dec662846111722b545f388c310fe2d0447288df001e2afc6bc8d5b15c2075c73d82cb19d616f23f4c01b003215f466f8e5b09e9102e4798009116e0f1c47d82db0e0a23143c588b915aa102c1bf87a51d320ee2205c8ed078e23ec47982db1c762414201890b001222dc38288bb16f60ed4480846111722b545f388c50f161fa416482c701aa39ac20581a71d320ab2205c70511722e9447288df001e35e42be84f31582102c5fb81e89cd70d3c1568817846a0ee23f4ce3b08060ed4291841f078e23ec47982db120a002445b8705120222e456a8be7118621fc5d28e5511ca237c00787e901aa0b1467584f3080239ac4348ac1081e2afc40b890b001222dc47d870511762dec5ae8b41118e1dc41a985550e361b0c156873309a606dc0d984670ce139ae485801f0032002430e8445094616f42aa88c699d71c144608aed09e217f474a47e9878e23ec47982db1c762414201890b0e0a22ec5bd846111722b545f388c50f162e945a088e511be003c16584f509ee15e46cf857d0f921ea408f88390f2a1fa426983d31586104a3f4c8e5001e16e46ad834f17da0ab23cac0a101190ed647983c711f638ec48284031216002445b82db0e0a22e456a8be7174a23dc47588e511be145c47e879506fe3a741da800101aa0b2c27a84f70afa10243f487a8876b1c14462878b118621fc45c8ba511762dec47288df076a367c7358abe876b133c47288df0f6e0ed46cc8ceb1cdd0ed60c583b5015a0aba737c7b7099e002473780ad1d320aba737c04506a20abc1df81411cde0a2274ec2a5078e07d419180091caa21143ca8379080623dc475805300a2)) (q (ReplayFast.packedGroup 6 0x91402e4b35850a1c0c59a86ce9c3716a4095853c9c1f1c645044e0588fa055c02e4c058cda30126fdc963001623226c9ca37144233545034017802e00542f148a196f62d745a082f306a623ec6c6871b16aa061c2308671847a23dc2338049114219c26c3c703161a2fea099c0b9018204ca6bdce330a792e560548d47172a13526bac959001621ca6b5c2db058d23f6257855311f9351e0c585570b7d2c5e34589e494c32be453048df8872186a2a5c2830f4d0ed60df83b488270f5c38288c310fe2ddc45c8ba511822bb43f888bb16f213bc0c680ef099e16d437f892100ea018c03088e300ca13ac27180970a5603dc07e841f01a2033458b81370af213cc66f8c291a5a11942a583eb105e20d441b87970826237c01d4b1787ae138c275818d0e0a230c5bb809701ee033427786ff01de16d4295841f11722e9445d8b7b099e24844718b170aee30a42328d2d07d620bc3b987e712be02e46174d2d87a613ca58bc53d09d60244617400980122c5a694c0091c5934960048e0e96cf00245b34d01801235aa67fc0091a5101a6004806899e3002467f4ce98012349249ac0091269019e0048066805b0024016406b801201aa017c009005d00c600480308cff002433f4cd7801233c2400c0091001334e0048cd6962b002458a4af180122bc202ec00900b92bbe0048aee99930b7470d4cb39c7e1352642c2e101a6028c60f82c91c063a241658e090bee374a628c47b07f12c2e28b80c295e72de42ee4add9ac21e6256dc517021d249e2368458923f0bf472b4917829204c248ac2430459243e12182be834305440d0490d85c22d52485c30f196524162bf8c8c9203163c1c3873c91fb15fc2de48fb86a61cca47bc3e907c22b6a477c6a70c15237e47288df11da23ba479c4f7091213d246fc5df11ce237a477cd57157e07f411c8ae091db07746bd85fa91d7034427a815f01ed23960dd88df83622b723f4c2f716151f9e0db82b0896f0c1c16b442981a603da205cbad09ad100e35c8e68878f2de45e943b586b22d5213dc40903ff15e427941db86a62d520ebc18d01ed061e3968c92830315e427a40cb8aaa134a02ac4570d56192a029c53b00a3127c325401f990a13da00ec3030579006e3f381e6801f097c0074019834e0ab2007c2590771002600488c7001e1c6437a891e801f002402a8915001e243400c88ed1d0a19d472288c68033002400c886900a623cc20588b708062b6200cc00f121a015448a801f003a18342f7400f8012102c45b8055122a014c479840303b623bc1e388fb0032007438288b9118a2b543c587e907720eec13c8187113a23f4482800f0c5e10a410f81d5062a0ed2007c3c711f6100c0298009081622dc0288705118a1e2c3f483bb030e227447e890511722b5406583b9096e08e4461887f174a22ec5a088e511be003c431801b04f6240447b818111d61474485818503ae1ea43ce857d08c611a42de41d78012102c45b88f308061c1445d8b4111722b545d283c711f6014c462878b0fd20eec25b83b90472061c44e80cb11fa2414431827b0036240447b818111821fc40ed88df001e1e4c3dc80390156135c2ed83e103fe075c3bd418180a623cc20183c711f6239446f800f01a6060460f82cd09ee12240eb82631a8e361247ec051078e23ec004850b0a0e21cc0c6890a8197014c479800900a2100c16480cb01aa23ac28588d491ef002420588b708061c14462878b11762d0402983c71cf223ea25bc009030e227420183c711f6014c20588b70e0a23143c587e9077209e445d8b7900aa245447e81d5085233a4431401b881601440ed88ef078e006c00e851718a110a600c801d0c5e08620c3c4030012102c45b870511762de421484b7180a061a25bc009081622dc3f4842908060f1c47d80530e0a23143c583b911762de411a85de830f100c1e388fb00a6002420588b70e0a23143c587e9077210a447e8259077623045d888bb16f20154472800f11ee04f457087f9030e0a2448081f71ae910a6004840b116e100c02988f30e0a22e456a82c711ca243c234800f08060f1c47d80530012102c45b8705118a1e2c3f483b904720eec09e8ae110961fe44608bb100aa09640c38289120207ec1f38429084a16ec24184b6921f100c1e388fb00a623cc004840b116e1c14462878b0fd20ee411c83bb11722b544608bb103b623bc00d801d11fa23dc1f28463085207ec47682bd062a21cc07982c891ef002420588b70fd223f41e388fb0806014c38288c50f160eec1dc88c1176223dc0c38cfa91fb23cc004840b116e100c38288b915aa014c163418791ca003c0c38ae10ff2006c00e81db11de0af402a840b00a20f1c47d8259051207d4193851311fa0614485418780a20f1c47d818b030e242c28988ea91fb006c00e81db11de0af402a840b078e239446f800f0f322b8413187cf0ff20a240fa81fb064e03bc69681911b4a241247bc009081622dc2018705117620b65a08afc8fd3076c477801b003a38a238ac18d185201ce2e284850969015602a890b0012102c45b83c711f6014c47980510806076c477801f0036007415e82bf0e120d0445d88c1117223145bc8bb115aa1e2c16483b907760a14476831510e6034c07988d509fe141c48088fd00e6243c5a2890d07ce2f4c365842880e7014420180090816) (q (ReplayFast.packedGroup 6 0xf5c74684ea92bf315c4cc875b12d62644173870111760d4c4af8c7d12b6321475d4c7d96f20d744ac808300fe0c5463e821e990b077c66c8c1783be230457685fb0916315c4cc892100ea238c0d88c1686bb0d7458088c118ae266438087478dd22642209c7470c990d7662b899900c60134642898f132a39843a98991182a195432d898b0d521934116835d18ae26647308c85131e1d6c3a989910a1225fc4b58ea705fa15cc2098c169cc332144c78c5713323a540d58c851d8e261c0778c57133214244bf892100ea0ec40c686f30dea1ba44bb896313220b9406987011172230c4628ba516ee1e2c07b8bed012e39844af82bd057e0c9c1a081f516de0efc76a825b07021fdc76bc263081e388a730c50912fe265462b89990de61ba44c8870111762d7437a896305ca25dc1ae8e6111f617742a284129cc332144c78c57133226543a989910a1225fc38088c50f1622ec5bd82fd0cda19bc0c6807511c606f41a980a31cc13b561dd83bf04b60a22730c3bb077e2b8412d87f905111c5638f896700ca018c0308661012e369c157834106a60ce41ce896a86bb32144c78c57133226543a989730a1225fc2aa8c85131e315c4cc807511c6264438088bb11862d0443f835d0cde19b43ad896b10362b844258afd0e29206e17e80a5814a2f321aec50912fe1c04461887f11762d745a08555190a01d44718e610bbe177439983e904761c7c26a8bd5014a2b843bf884b10361c541ae4c858a121b0c62b8999190a3b4e3748770990b265433185dd16d6315c4cc875713221c0445d8b5d1da61ccc38f83410476259c37980810106315c4cc839d07a23b1c4c389910e0222e45d28ad51182326c45d8b7b07ae1b0c2ec808500fe25dc7678c8512b618d40de844512be25bc6ab840917de258a642c50912fe01d4031806111c601941878ec30cc232144b14ed398ae26643ab8991132a198c2ee83d70a1225fc2a2855512e613ac04b86f31da60bb46384ed38a1225fc38088c316ee22e45d289770dea258c06980f70b72307a768c691050d3b3e032841c9d9b2d4c1654ecb834e177a764ce330d493b1e62b8ec58de2266263bcc7712d53b0e0418081060e0e5c1e845cd8106020403f890d05620d0404b83d10b9a043262fc083010201fc08a811701923a3462f82c89aaf0c046ab4eb587d2324a74fc7450a7939960de8ea68817102c3804cb985e23a7a60cc2fb0e052eae33387988f1b0b8c0ef85fb11322054732474580c60134617812f0459167e0f982148a13265465c8c5901021e34042850912e630644b7850f0bae15dc3ae859f12d63ad45d5875d12d63ad43ac898f01021e34042850912e630644b7850f0bae166c3a2807f00ca013c22183d707e611644c189411b0e262a760c13d07753a3604b82af017e257a60cce8d18ae26643aa859f13221c044608aed0de2306275ac50912e6020403f82d905fa0bcc4ac895f0a26316a746ce8d132a1d646304e8d9d6a0ec47468ec11331167e284897312ee13fc2cf4ec1982e1d544c8870111722e943c6850912e6021404086f10dea1d044c389630bae10242898bef12b13a364c787350d1a1da437589868f1b14243c689729aaf0e5c3424509932a142463043e38aba0f8c2694c81810201fc0258117022a023c06345098a123aea2a5c27f0a951ebe33582830d9d14264ca87af0a121d544c88759131e02046408545010a3a342eb851d12de1c0445c8ba511822bb42a787350b6a10245e784f702ca17e4490807510521a446274c819aae320475dc6f1130d14264bb85090b3d355e3aa8c93132132063aa89910f5e0f5c6ab859f19021c022cfc085010225dc651859f0bad320645c8ba511762d04040807f1902135427b80970192043a6abc75513221ebc490808100fe01d447185090a3a1c044bb896f1176230445c840907b22d045768ba509e613dc26a80c902ca022404b810d164e17f46ab8ac312b60c244b14d8b8bd617c41098638989f1e0443a859281a303442c784f4905312346c547af9d7625644ca85b5124201d4627871913321d743aa896b13220bf441488b915aa2e9437a896301a6307c7018aff11e6059c39cc7af0e712cbe01a82f9165d3afe1eb85ea997332e44c84eb59d6a25aa75ec54f09a53aee4bb8eb9995a265275bc0c5057d3ad64ca875d18c11216242848d0d993ace11686529d630a141df4eaf814e2562756c65718293aae0438c2e9d5308e41dc4ea78e023a9658685e09a07340c6554ea395da23044144ea1825e0cf25dbcbb709a9242e041808100fe018c16c810d01ba258c0f982eb05ce0b844ad896b1216257a74ec35b16a93a6e38089909d330d4c1574e958eb625aa6f3cde709693a4642584b49d1b018c03080650aaa153c4bf859b026d3a160598c2e9d07198c5e84e6f825e1502733c1f3043139862aa8bc89cb71aa44c54e5996f2217234ac38f0d2a1cf272ac117022a023c0764e45974a2f3a720c0bf09cd38fe20e84488d0b020c04086849c770e5c6c081471589360618082ba836322e456a82cb01aa034c163816311822bb43f885fb08120844560826303621e3c6c047398e72164a338c71b16ba2d042aa84d31b1a02a433887329c6b0af415c81531c6938e615c8e3786d20dac02e4e3584a60172719c781115138b611586bd0c9938a619c833f02ae) (ReplayFast.packedGroup 6 0x17aa13ec4b10d16319465541fb8096260c75c89770b9a264430f86270c1e263c4ad898719761024284897f0962248403a88e30afe1a345658877115620ec6d885c30da21b34213842304fa0a141408467006a07ec57085ff1b362bb40ae88d90e79173676385cc81c7038c32c89948b9b012c4c185cd0a1225fc5ec86ff083e18e44c38eb912ee012c4c181c90e0222e44858b1f133215fc7224b1f80ca018c0308c730cc1242e75c8977130e2f6402589830dfe107c31c81c9042606ac485899918e2019403180610cc21c0445d8b7b010602044868341132a2c7c1a9896712d60e741e84bd99d7225dc4c384090096260c3118c7d12c6256c1758bd78e0e2cb64608b1195da2ff2485c50912fe15fc38488799c8a22e2428c69117c11d163ab8c588b9b17c4282c9950caa007a185c7770229097e361877081c7265400fc25f12e614244bf855500c60184032801f01c614144c88bb3119e1c74399871f026e0d044b38c61073a0cdc3a28ac485f32c4422240e381c60be44678b710a0a21e217cc0e30a1225fc4b5801f04be25cc2aa87190e6626643a383410a1225fc2aa804b13061c145e688c11172025c3f88ad5057e06ac0e4895b0de21bd44c3896303be07f41d982c681c714244bf896b003e097c4b985550096260c16c80e30e660d0415c81c912b60bec1718c0f1321038e4678b711d3625ac17c895b05c6303a00fc25f12e614244bf8555010201fc031806100ca19842e682d910a2242c4b582ef05b623ec178895b12c6233c4ac80e30616214c42f8c810a4213544c3896f012e102400f490b996e2146032806300c219844c88b5f05e625ac284897f04be25cc2aa871f0e66259c1a08bd88b9b1734635806500c60184330850912fe097c4b9855500c6018403287190e3a1c144cc813711762d7447d873312d60d041ce88508e2b1d0429d425f84be17364c885058e3232ea17cc04b1306189c041807f1659097e031806100ca2f8c330825f12b22d2c17b88bb16f60be438c871513310be6284825f0096260c65284eb07e61bfc2738cad0a55097e17c825f0096260c61780b312162f5c025898317fe30bc17c80b3121606ac032806300c22f8c330808100fe043406e870512c622ec45c850516f62b542e6896a97ff3a1412f8bff05b22f5e18d896b0a0b2f5c032806300c22f8c330850912fe0be44c3804b1306329447d84eb09ce0f5c1f9850512de1c144bb88c1117210245d88ba5084616dc5e74bff85f2261c284897f04be012c4c18083010201fc08b821f0a0a145c311897712de1c044c78409118212c45d88423194a2ffa5f1c25f0096260c0e48be3181702fc603c31505792f8e025898304be072417c898712b21c0445c8ba5180e17bc3148be2980f012c4c182f9130e256438088b9174a0fcc5f1c96f0e32266437a86f312c632244bb4b2d83922f8a342c30f0571097e4ad825f13220be44c3868512c60bac38188c115da2ff4342896305d61c0c45c8ad503be2cb46568976965b10040258983010a01fc204896f07e6110c28b88b597d62562342c6f518c10be638c8ec484bf256c0258983165a25bc342895918c21d4c3ab898f12d60be412f45af8b5e226212fc50912fe12c401a807511c606341428cbd115a22cc45a87ef107e21fc3c582010406359421385c50b860efc1de8e1504be08ec2328e088d0b1a14660898e8d0b0194031806118fe198428c804b13062cb44b78ca30a1225fc2588c0b06a60bbc65e88ad10063a34273404b80960d8662b8cba86bb39fc1b0404b93220d744ac850900c60184032899500961b0c33187710d0a198460382d90636397c4ad4c0780ca018c03086850cc2142402586c30ee22654331899106ba256462b89990bb225fc0428083010201fc03a88e312be0e741e883411d3622ec45c8b7916ba2dec56a87330bbe15542ac855b035606f40df85dd12e61dfc4ad83d70f76087c10a81d5182e30dc4b18c070c663b3c62fc517088530de17082cb055e02240564c1786ba256437d850512c630dc62f495f98d62652342c50900961b0c3b8899506ba256462b8999062231ac2b9c39d0d09012e4c88c571332263c3ad896b00960bec4ad8e5b1769012e1ae89591322012c4c7899512be1b5c642865b13161b6c326806300c2019438488bb11822d045768e5b12b61c742b981370c2a261c3a28c2f0162025406e8963182e2ff2730c51709cd396e5a08995131e257c317857298df0f9c0d584d9012e0b022b9cc57133226544c78c850cb6262c2ec895f19ea377c4b7804b06ba2564396871f15fa259c4b980bf0ae613aa025c98f132a257c36b8c571332321432d898b0db619343ad896b1322018c030804d00960194330837705e60d4c38488bb11722dec56a871d0e3e0abc09b89670e8a30bc5c2896306720de4164809718dd321662b89990eb625ac4c8870111762d745bd835d0a1225fc03a806300c2238c0328c850cc20bcc1a983b511f615542ac855b055e1dfc3dd8eab0159321662b89990eb625ac4c8870111762de41ae8959010601fc0318c7d12c63b1c17389870bbe32140d5895b062a167a63ecc570dea26624afc95f18ae266404280830caa196c72d86e692bf315c4cc8c711322315c4cc875b12d61c0445d8b7b16ba2de41ae89590a1225fc173895f0e6615142aa85dd12e6))))) (q (q (q (ReplayFast.packedGroup 6 0x2b543f988090bf617f416382cb11da07f415682b10916058c11b83b3027e098c40c4cc987fa016c0e94cc5803e15bc2b8805c99871cf461e85fa998315ac2a04cbb87061cf265bc8c7195b1c644584ca59922328e5588c978e3a29ea648c7190e4629e2642caa919031c645554c7f803e002c4224c7d86f631de1738c8a98e7007c1f98d950bd617bc4a6847d04a20172638c757169d31ae44b87b30afe2f3a630c49508b1316600f845500ba15a462bc1210a7930ee093833c986f08a432648418c5e2102617cb271915305e60b89d4983b077c0f181c0982f1c7c4f54c0f86aa0a0c1dc4bff918a1e2c45d8b5d06ae3b0439944ad895a0f942114bf58f3239cc1314be38e3627925f0c17701292f6619088ae9703123c6b44b5981b6019a5a7c9eb0e3227b258fc12f00d1240e2048902962f1d4c4f34ac188de116a4dcca1d142e26ec50c896513de24bc3a3499d942e06f44dd495392a626e24cac5430a76052c098499180ae15d24c7c71f131728743318a16930f1c7c505498393ae274c4ce89d512ff0b941bd87b092ef0f9c64b4973803e002c016496f93ce2c5c4f1496b82c2292c2a78a6c92cf258c2a1853b029611d42ba4963891e11ac265495f86e6150c29d814b08f215d20ebc0a705e2075a4adc15306ed256620483e7096224866de8bce92132d6457f48f7803e002c46348e5888e112423983fc91c706ac5b548b5807a087a420c03d0439201e1398777803e3402284c2ab0a111d1e3318cc88e8b0b7c57f46718cbe38ba2b9c01f028e0172284c0130ce114164bd8d4289b3005447243b7802a23da1b0c2e3076d0c1e0148ac085170bd472f41ef85be3072042c0791b55020e1778cc48103127c691407f84d608b203ac01f001621a2032c71f141d018e00f800b119901860598094809f007c5c0404d8aaa2dfa025cab119ee29a200fc07507620134027896f0096260c00f86250c521884308899112b626dc4c78987050a1c0c46087f10a0a31f44b181df03fa06ac2f883d707e610e4030401f803e2652030c07500ca018c030804d0cc2258c16d899112e61c1445d83b10646391c6408eae803f01d4032806300c20134330804b130614244bf801f06a6195414585ed0bd625cc0d583d70aaa01fc4b181fb1876201a03fc01f0caa012c4c185ed035601940318061009a198403a86ef03b6264203acc5918ee013c4b7804b130601d44ad862900fe25cc282828a80ff01d44ad896b132a14244bf804b1306013c4b7862900ca018c030804d0cc2020c040807f003e155432a8701117622e45a08b7b15aa02140f78963060e256418d821f043a06ac0ea82b1012e1ddc5d4430780ca018c030804d0cc2012c4c180a7188613640d583d70be50be60f9821c83df01940318061009a198438f89670096260c027896f0c52020c03f83071d86087c1a08840810b14244bf855500ca018c030804d0cc21c0445d8b41099e012c4c1804f12de18a4042808300fe0b6417082f7043a258c4ac81ef1902142c76782f880eb01d44ca850912fe007c32a828b12e6155402589830bd60f5c648806500c601840268d530cc10a2e027896f00962e344c1407598b226540258983009e25bc310898f00ca018c030804d0cc20bd430889870e0622e456a86f512c6077c16582c702c6248403a871f05150c2e1f984ea8517338c740404d809a0d844c8830b12b60a2c17d896a85170d844c8804d05160c2e02682d9009e25bc0258983010601fc0e48629043d0a2e4ad82eb12be258a026c90912d61d14484896b0096260c027896f010201fc4c887470c521884308895b131e261c38488b915aa013458f8973132a257c4b181df05162564285831106150a2e38488c310fe3a0400f866b0a1225fc2aa892100ea238c34786910d8a16f42e2815f03120a2a026c977169e1a24484896b0e8e26440258983009e25bc310898f0e1222e462c8611130e1a2c4c585050c9a2b54314895b12be258c0ef804d062222d2026c063009a15cc1164b4f921225ac3a389910096260c027896f0c22261c314895b12be3a044b1495f9aae257a3a3c991132a2d3c3a34b7f969e134a58fcca3009e25bc0258dc91305266604b82ba921324244b18361132214244bf804b1306013c4b78995003e1c643828655133222ec46086f116821fc44c387470c5218844ad898f050a077c0fe81ab0be20f5c1f980cb12e5242e0c680d316fe03da3a3c01f0caa013c4b7804b130617ac3a383f312e5242637783b10a121bd43b547478096260c284897f003e155432a8ebf09a51abe1a981fb85b60ab2027c04f1322330c0fd404f8d5e25dc379804f0a121bfc3b546af8dfe1424027876b03f614140258983010a020c38088c115da1abc373860d130e10242fe870111822bb4025898303f6020c28280850d5e1b9c311895b0c1a261c0ef8c708d5f1abc0fd45cd8706077c6b541fb83f61424027876c83f71d1c3788987131e14244bf84b103f60f5c379897708122ccc38040e3830a2fd2027c5050b9a1d844c7804f01c6262a027c1fb0b9a242c027841f07ee01940318b1f0d82328c02589830a120194376864d1212344c74f4b1f8dd61732485c7570b9b07ec1eb850912fe264462c85cd131e12c438088c11762108c379897708123aea2e6c75b18b1076e17981da83f707ec02589830a0a) (ReplayFast.packedGroup 6 0x29346498a90969b222c5808b4d11821c042698a548e9f295c6498aac88271d3c2094fab960a32da7d2c2e715b132b66b282be958f3eac7af8fa5195a2b1c7c78cb69f571d246564ac79ea62b1a7d4c7191f4f3cac5554cad9ebe3e94582806900d623dc6568ac71f4a104e742822908253e967af8ac71ea63e940408f9e9f4b3d4c49c8e539ca621127c2c00b116e33ec2cd8f84927324e40054fa39f1237441fb4fa195923e7e63f871f11ed3e7629d853d1bbe3d347a34f9b964227b27cccaaf1f2f1c645564dd180b637427caceed1f2704bc7c14f91960a3de429d4f8f8016125c7374e9b91622354452889d1d3621a2547c8f71c162a3c67d4f8d943e1c7c5564f8b9d1a314a6d7ca3f13922a5c5318daf13593c7e78f8ab08207040c10a4f8988da0fda530ca1f0e4a2aba4e0c9f714c227027c3ce8d057d3e165478e0a9b5f10246d748e991e223a27c1cd37118d3e065088c1f13413dfe4638cfb159e2a3c45b4f7d9bba288a563c7291dda04bc7bc8f5f1eb20eac5638f7b9a6e23da7bcc06b17413dde4ce89d49eeb282417089ec9ee71c7c50e469795461a5c54d4f71862a0aea7b7c1d104a93cfe51f8f3f152d3db6005800c9ed71c045868d0c9ed311846ac4f67956e281416d8a34956f2acc55b4dcb9b961c943908a1a9b97372c5114f65835608527a6c0911e99024e049802c9a2b345455843ff886e11cc1ff4f63945a0d4c4f04ccb86a6332a7b0ca4315462a6c5348d0315513d7e0bd81730a793d761708d8696d32da45498aa30cae2aa27adce7f0e053d667908f129eaf274460c8a389eab339c3928a209337266c56c899e9ea709d4136864c9ea3274455789ed05ea274454e8aaf15b228227a7cce71e953d360a381309e9737745104f4994d62a745c48a449e8f10e42734f459956223c66d47299a4228843948aa2945f287c3948aa0935729fc50c8a2f13c636cc4d54f438d163a02647cc8f14d53d0618082b89e7f2f3c5314f3d8bc234344f281bd13913cee2c487029e231c647884f39862238aa79bcf211e213cd64db870896df0d4c5b74e659cca27b2799c7191535346668c8ab09e633a9c5494e65955e27447328a949a332abc4e88a951a320a2c4f64f2594863c945544f2f862e0ae240cca9312a2264c54d89cf140e20644f54f2d956229a42bf8a869e57265c4aa89d1152a2a744f6874714113ca65558a650afe2a0a793c40914c53c965588a6915462a1c54d8c6b1955323e5448a4514b22a742aa8c8e9e471c845464f218e323c7e38d8aa49e3b2a240658a58951f155464949e793962a3c553828b13cd3c6e5508721155d3c665518ead15253c5e38c8a949e2b0ae415f831501893c4e5588f118e422a8a68dcd1b14b13c3e38d8aa09e173c2c4f44f0d955228dc5518a9305e6361a785c9d313ce27944f08ab31b0d3c26550871b15593c1e093815306793c0678086f51df93c067808f0580161c7c4224f01801637ec0aa81571e021c14462878b11722e9456a88bb16f62d040a581510a8a04d402c80211056208401589731c520de438c8ec30de21bcc1ce807511aa018c743856d0ad233ec70582c9058e2bfc56c80d501ae078c0f2887310c60c1c08684f3062a15f43308e6b1b093c0e56182c69e030b6417082bb11013bfe093853d0b523bea77ec7191d853bee7618ef98e3223da77bcb65025e01aa674c05d08aa33a277ac64d0cee200461dcd65187505c60bb8171067d3bce0b8809301d93bc61c4838b157d060e0e4830f058103ee0c185bf02ca03ea777c66318292c8e14e8617043906c60ef88c115da17ec24588b915aa06c416582c7042210440b18b229ddb35ec5d085409dd713ac774c09716413b9e6ef8ce89db3143c76c4ee5838a0b02771c7f7050d3b8640f83949dbf04e40424e4b817e392a6a7c2fb1a9d3b761b984449db7037c04a4ed98c2231ca76ac1b70ee5030e274894d01853b3e1a983ba9d8f0e5c19c4ec582f6127c13a8ec3801622c2760c7e10f393afe00588d49d7701741fa84e29657290c38d8a3e806b0bfc01a8b2a9d7317242734eaf8a2633142734415882a13f22e9c043022604342e9852298b3167462c4eab8d5a0a543734ea995ea034c62181ef0aaa155c2a981d7037e0d7a74fc2e10e0d37ae73d8dea9d371a5c6534c2198421c0274ac6e30db60952746c36f06da0172742c53d0a76049c22a805c9cff39fc4d182e7133d39fe17e82ed13e12f965f28d389cb700fc2214e4782fe0eea722c36706ca017271cc71d14b5313615c8c4d057d38de11f8ea8902f08ec40b4e3581663982702ca850a8e29da00fc01f1c0938a600f8e289c13007c71c4d29803e34a2692c01f1a492d9e00f8b6699ff007c67f4ce9803e33a2005c01f001519fe00f867e99af007c66b4801803e200258ac01f162900fe00f803e8083007c020405d803e0172577c01f15dd37fe15682b10bc204fc233879c9bcf06fc2ef823f0559373600f856d0ad601726e4c14f1c55002605f80089b7b0bc46ff4dab84a20afa668c01f0b5616b46684d9b803e072470b85ef08f638d26b2c01f1c6d002600f8e2b057a00246abc24f02ae0dd23e7c4d50b7e367409c80f1031e02ac3db87ce9a8716f46e68de69a471c6c54b4d1383920af2405c17b1015340620384a5084d206616e81df037a1784441888d1636)) (q (ReplayFast.packedGroup 6 0x180c319895f07de10dc217843d07ae1bcc31d854509c237347c686f51e6227040ac80150d1229847118a931232264c5348a9b140e27ac74f82e11d4e230444281b715da07942fc8307010e019a711cf8d0f131c0445d8b790f1129860e282bf057a3e1c1a082d9062a3d6c45d8b5d131e288451b8a87140e26cc1bd8e56931f263c399401582b23e34118864d1be20914121824103e6019c04a82bf042a021c06480db05b21c0c53088bb117200545bc8b7b15aa2e943c48a21152625444c98aa914d22a6c5438a0713d626cc2ee8e03036e0d2c33283070f32388c13147899ee61c7c3c48a169e631af4113864c94c33cc47538fb8921f1c7c50c463b8e52178c301893d0c6610e47f7895e8c07187435b8dd11bbe0fe47f2864b1982016435c81751f5d178e394893d07ae18d46e8863b09c2373437886350bc6180c3268245121d18ee394893d0c7618d421c8dd10dee0f5c7f886f10bc6139c05c8cf08bc73d2c6ee8a61142e26ec7bb89d51316178c17a8b369fe31ca449e863b087237447f7cfef09cd37461fe83731ba13fb60e282b89fcf13d40698a069f7f282c1c189ee927b24f47a74d5f9be2357c29e4df18256019a6afc59d0ed534560ef8884945b017411680b700d126ae29d8d150a81266e6ef86370d4e192a49ec75b0e523fb423c8fe716de1bd47b7872908f237c41fc84371fc63f9c37986a9178237345b78fad09c20f5c67a864d0a6e089c1218245057e254c03380950192036c49e89ab1336287c502837b1469254e005886318fe22dc33088671f7e357a49ec5891e7622ec45c8b7916f62b5449e8a171eee178249ec95305920dec51689bd127a275a7f6cfed08721ca4354864b06e6139c3a08fef8a7a3e740488066908b21a44668863108a22dc46482e706f62b627f6c7291fce3f942bb85a71f1a1c0445c8ba51fd21c7c7f5ca0d14222f3c50c4fe994d22a6c5e78a429fcf18546ef8cf49a2b05d47a64ab395663d9c4e94c39822e24cc61c811296532abc5048d15136a2c041768b289a5f27f469785dc9fcb377c1fc84790a753f6e510837d146d3ef60de89ea9f5f002c0984fad8aca2f027b7ca21155a273c5038a3705d60dec7de4f3d86f628b24c1c98313bd2fee2bb8542969b0e9c1d28efa954f2e5c03542d38e160b4a526cb4d154e29345298bfb14a12a9e5a68fad19262a845fd8aa6958f2aa446fc71b153d2066114865085a72b1c23c82d30aca237c40c8b6f0ecd3c8e54a8aab0f122ac25b7c6230c5e0fe240cc2d311be3f6c40c8b6f07320e6c79e83f30c723d6435b8efa96df206446f8ac705a637342b28fdb08f22dbc79e83f30c721bdc7918f6f075e05ec7d74f6f80e201b42d98c1100d13cf65638fdb05a6373446f88190c6a3d64791c2290c0619325b7cb6f07e61be431c4b6f8df218d240ccac705a6237c6e68fdb103217a45b783650536095478dc2291eb1206656382d311be37342708fdb08f20f5c1fc861516de0e5c1b2829b103232b40d58243067a04bc6d7c8671d4e22da40cc329103236bc785c2291edd36be78d8d191e763c8c45d8b791e792dbe56388df1f8e0b4a48fc65108ae3bf246fcac705a615947ed839d123e237c311877091bf0b4c48f83f311be1bc431c48df958e0b4c7ed8dcd1fc23f6c1d48ac711be0b4c1d6891f07e6010c2b2839d0ada068c27084790bd232b419181170de63c243068fdb07520de41eb8f3b118222e45d88ad51b5e1c6c4e3ca6913d6281c3a289b2923f2b1c16985651fb60e742b683ad03460ea41d58dcd09c2237c23c837907ae37c41fc843d086e1bcc48f824f0486271c7f281d104263c2c08b8fe31aea002c0318e0b0cc223dc6fd82df031a2dbc45b4fe58486093c0e28fe4938f18bc4e38fe585760cf41938ef315b5247e656891e9fc716ac35d88be9e1b219c3c4800c938f0ca430a862f10320c8c08b89ab138e08a4354864f08ae002c03a88631bf62b6445b491f875a0e741d483ab06f23f8c78582290c9a1aec00580631c1625cc33088f7116e0d4c087891e9e173c2c7b38f0916d23c343818af38e3622ec5798a8c9fc70ca430a862f10320c8c08b89c71fc308a4545c6a90c99271e4d58f0f0e0222ec5bc8f3d13fa2a2c56c89c685a72b1c46f8fdb08f22f0430d842f0c2218843a182d30ad201747ac8d1b9ea608a4326865108ae1b02169c47907ae346c7a98fdd05a63f8422b8651066b0cd42a14fe19ea61bf427e8fdf82ee25ca169c3a705a615d409381550a86025422b88b71e0223da68dc5451e36324c68d4fdd8a66192c24f86c091bf136c46f4fdb8e863d3a7e2c3d71f893f6667d8c93116d3f5e38f8fc2923f247c6ba4fd5848a0afa7e9c869116e218c4648fd185d62b627e7c56900b93e160348f849f9b0afc15c830501893f2e6498a569f9305540ab82be9f8f15943b54cab9546290c5348a9b19562aa20c1ce8d03053f165308ddd1f87324c5074fc1860a0af27dfc34d068e275a5b8c09500cd27064e086bb1f3d270645f8f9e935726dc6368a3493372dc441389ab1f723eec3818ea7133622ec45c8f7716f62b544a98aff13813ef65038a9b155a2b644e74fbb8e3e287a7dcc71f142d2dc64078b710e06273454c8af914093ede74682ba9f6b0f0c15d4fb391ee33447d8c00b114a3dac4334faf80de05cc5d085429f5b) (q (ReplayFast.packedGroup 6 0x3e4437c859b0e422ca2181c4e70a4602e472085291bbe18dc7f28dad204215dc2cc88b7113a01a4439886911aa338406988c906064062294c4e70a5203041f787591aca017478d83368a53148c05c80c10c660fbc6b2805d066e08a465b859b1f21148e05c80c107ea359402e83ff866e08a47c143fb802a0b4c1eb83fb0a8a11e45e0861b1aca189419c812f1fb10fee16980151bb639bc1ff843907f60fdc2f480591c0e148c307860d0de21da2291c01505a6376c1ff84390e2a14a438885228e2b13ec29d452987fe10e41fd85e9002a0b4c6ed8e6f0a521c5c28f8cd28a530b4c00a8ddb07fe10e41fd83f700b217a402d83d70a521c547ac859b0a751c5629f8e6f1e8601ac5474529a04214a47378e070c720c54603809702123e8c137802f054608521ffc01505a6376c73783d70e2a0fec1ff862b1f8622227e6c55514a1222667d8867001a231c56786631112032a7e1ce6f1d6f1d5465b43ff9d6e0ffa7bfc3371ed701a41174eb7802a0b4c6ed8e6f0de232da1ffc01505a6376c73783d707fe3dfa217c8b700d201ac033842e87ff00541698ddb1cde0ffc3ac8cb6887b22947b588c687ff00541698ddb0e2a0fec21e83fd00b20ffc73783d70c6a3adc65b453f825a167429f4eb79cde166c29f85d7025a1d740cf8315005a22dc67d811319eb025c2054715802a0b4c6ed85e90e2a187c3078bc319ea3a6e374876c9a9b1c6c6a64cf59cde1d5478a8f588e2b17a400a82d31bb639bc38a861107ee016470386f10bd2358c3b44a8f84de3bea38ac5e9002a0b4c6ed8e6f151e18841fb80591c0e1c543b5801505a6376c5478e6f0c421c548108cf50a7615dc74d4e0786c6381c75b4f438d5233a2547c01505a6376c7378f430c72143454787689e2b01ac360c64b04de1b02547c01505a6376c7378f4307ee016423983d70de6106c78a8a8f1e121c0445d88c116822ec480d871b1f952a3e7f1826f00ce2a3a78ac2d31bb639bc31c85e91e2a14341eb859b0a7e175c0968333033e194460380971f473e8c38d8aad0816295a7d1caa1081629424abc95714093d0e2f4862907e2359465683370672049c2b98fcd045222dc43188a510d200347a188c89bb711b41b98d650bd20cdc19c8cad025e15cc1148f789a0b01c468249ab9356139a631ca9b1552273c51b8a070d1a1e3200ac0151e9d278e4d58eed174201bc7a649d984de014c63149b99372275200ac6e9002910967f78a6883f32aa42aa8a8283070afc15c8319018900567a786f1002a3d3a081c5650ecd00567c68103002a3f0c1f986f31b9a13842f483d70306188c3ad81f90dea3dba0fcc70111822bb45d89029057e1c7c50689bb143227545058a110812076c0fc84248307040c00a90271f860fcc37984e108f20f5c31c85450ee2060c38088bb11822d745d88aed1f963dcc6ed8faf13b20d344f14ddb9f461ccc362871f141a28646ed8a10a05309147d186890c9a34827e5ca9b14d22aa45438c9914853f0e1eb8f8d0a8a3f0c38f8fcaa04f040c00a85650c3618a47c683d70aca1d742a286f51fae3dba812c0671f3d408e38f89bb14323a044f750218b2e14ea59ccb391661407e2898e40a03b04f41df501b95462a040658a50a0331ddc4b982d68d0b3a343424d7f9afe288a80bca21142a155450750158e4a1c64510405388ae014a809c28f04a9014622b8050a02327b41798a38a01f0c0c15c500d941e1c7c52b4d099a1214ea081c1031e9d402e22b85990a754026326900780d21b02793ca27146e032c5154d4d952e28fc6a68f270845278e5068a15193228624ecc9d913be32644f1500580820c9410a500394c6307c4d650018da208e43664fff95363ff65348b3114853fee090805c9f5f1c7c5084103820616b45994fa38e3e283450c8dd196622842599cdf10a79040e00a8fa307ea040c2cd853d0e522b247f949ff801604944fbcf3100b9255e4f98a0313fe280468189f6820700547d183f307ea17a43948ac91f5e1bc437986390ee22ccc00586bd1e623744149864d00ba139c4ab812502052cce00a8fa307e63ebc37986f107ae04160068acf11aa22dc44e88690e0212c42048b32820714ac082810301293fe60348f9e9f5f3e8c3948ac9002a17a47d78ff78e8214f27d7c6a90c9a08b47d78cfe965b10245964ff588122ff2547ca8f116d3e8e00a87290e822b247d183f10a7a3fce39f864d045a01747d7cf311f5d08b602b812500d208b27f8c97b12f93fbe52e8555148d3e162d58f85118d3eb675385dd0cce3b0676081c09f03102c0a08c929e1b282460f89b4927b3e044f74789811e00b2301c30f0579005649e80150f123e641eb86030e01374613784550c9a089c516426f8c9609bc3284bb585c20bdc4cf47899f5a166c7f2853b0a7a10e421b83730bae05a47ce4015927a00543b3460391762de47aa8f228bc710bc6684015802a3e32217cbb914c1005649e87290bc6180c3198015085e10dc7f18dd10b5a0f5c5da8dcd0a66388c3c488f69c471af469d4bb5927a1ca42f186030c6610e421784371fc600542d68dd107de0f5c2738e2300ba2ed41eb8b791e62298272bc9fd13c20b841574a6180162982711c0b70e0222ec5bc806914c33c3447b49c194ae27ac5ef89b2802b24f400a87668c772b6c089831b0345005649e87290bc6) (ReplayFast.packedGroup 6 0x186200ac3030de20052081ca4515122fdc5554015860604142a280151612372c43981031f89005608282d307fa373400a8daf020a0ff400a8dcd166e150c40c8f9287fb0c0c308861a8607041423c830307fa17a400a438d871a35fa594cfd70e9d17a62f48303020a11e46e08303020a11e416983d716522dbc2ba81271c512dbe2b48ea500b92ca62a2874f0e361c4a588cd6503052c26082847905a62c4402e812716112c461698eb102091c4e5508c9314a10c0e6a686e9020a373416983d70e260c0c00a8e1d025e10ba181cd4d05a6041423c871307ae00541818b6f1c5204bc58847139a9a04142b2847905a60f5c1f986f3002a354c75b87131e121c044608bb116513ade2b28dcd0452206429b8c6b0ee1354e082830307e60b4c6a686f3002a11e431186f51c5204bc43188c911aa227445b886911022cb46a94eb19eb23a966d788189baf00c401684fc9abf08a40e88d5e9a9b041416980151a9a3d646e686511b5f14dc70e4d5f8536391412a4d4d9e36373230dc61b020933be7b98aa898d7391419d4c078e3628c230cc61907f12dc60878326966f0414169801508f214d47144b299a9a250a48fcfcd1501223638c8c6289bf391426f805c911328fc4e4803513591d2e37085d68e233cf450b420b85260f4410582768a5322e45d28fe889bf089480941eb83d609da201c2e705d626f2082c015020a100c7c8443998d62cc2201c01516520416082801508062c1426f4403802a1d2c2bb84030682041418183d70e221d5437885a7156e2b3c43488d5001a220446385291112219c33185dd110622345d28809179e227421c863109ce218c04b81bd05651c4600a8a530e220b4c00a830308da14e41b98ddf1c8a10e427381531c3d1c461698015020a0c0c3128cff1f1211b429c833f1c8a08a43888e1f02a62d9a3a5c403020a005430f862b1bbe301a201c01505a6100c7428229066d100e08286e9080514a61eb86251bae2272201c2d31d4a0052082cb71002a0b4c48f81050a52100c1eb8cff08da334c55b842e8807100c2948b71123e014c59b874b0d812cde16980151b5e247a294c01516e214a459b8b6f08da301e2a083330dae193a59bc52905a600545b8891f020a0c0c1eb8cff08da2cdc3548ab70c9a301c114836700b92cde67f8539067e08a4115805d06ce301c6af8f8e8a532dc400a8b3716de016402d846d1cde36b403488c700d614a259bc105123e2dc400a830305a60f5c7528ab716231d6c6034105923e2dc4201801505a60f5c0298b110c4618a459b8cff08da0414669ccff0a720cfc114822b00ba054c65b8cd31f1d2cde6ed81058b4e166c55b81049623247c5b88403002a0b4c6778b370c422c44752cdaf14a52c4635485a7156e192c46a88b710d2218c44e853908121c045c288c11622232259bcb7119de014c48f8403002a0b4c1eb863907e62cdc6edc6c11b5f14e419c4cef923e2dc400a82d319de18843a08cff08da3e2467f8539067e36bc114817900ce01740a980949b5f33fc29c8053067e08a4115805d1f1e3bfc0a98eb919e133fe2a083330ca133be48f8b710806005416983d70c720fcc1f88053166e1b0429c833f045201741b3876899a705e404a4b378b5a3e1455bc5ad025e1a847c7491f96e2005418182d307ae14ec29e8e8508da115c114891f19a62dbc19b8b0506ca32dc0968e2d116e198437a8ab7166e2982669c91f06062dc400a8e8504520b4c1eb8337160a0d94603c8b71102219c4318f35037a3a9248fc30316e20054742822908060b4c48f86230c520cdc29d84570a7a04b474282290c9a1a24582836500d2402446688b700ea198444e86f305e61c0c59c88d4923f2dc400a853b08ae14f40968e85045219345828403118e247c310873f2011247e034864d0c721aa448f4b9b979e29aa5b8cf9500292ca66ae8e6f1f05266e096833e90e7185430b899a88071c5c00a84030de21adc169887314a611b429c8339067e091402e81531df62a3e0bc8b7094a739bc65b4873802a1bc47d5472195422a344f289c9140206f448647178de23d6238aca9d13a229145358a0914720d844da47139f962e6c6554209841209da301cfbd139d172654989cf051627aa0fcc1f914a50fee54f8a311d622722181c01505a60fec181847909c23734291cd6519de32b2181c3030e260fec27383030172137e3748cb687ff14446f780b91d6d0c0e00a83fb07ae0c0c21c84df07fe377c7f28e6f0a4617243018f828cb30d8c79c46039b5a1adc37887150b6517262e481ab1b5d172631b8603180e14ac2d3876a8a470fec1818439002a137c1ff85c91fc90ffe2f483f519590c0e1fd84e701820c0c169801507fe148c05c86591fca377c6d6806b0dee1bc42d9465987ae0fbc6b2805d066e0ce41148225025a22dc463806b1f61148e306843d8de21d9a1ffc30307f6139c05c80c1002a0b4c1eb852307fe10f402d846d1b5a22dc0348867118e01ac38088bb16f2343445285299e863bf221ecd6500ba0cdc11488b7087a219a1ffc5230bd20fd467f8d6507fd148e1eb842f0bd20fcc1fa8e091aca017416c8337045222dc44e88c7159e21a400688a509621a2c32c8e1886070b4c00a83fb09ce148c05c83031fca166c65b43038606139c29180b9018239041eb83ef1aca017419b8229114a)))) (q (q (ReplayFast.packedGroup 6 0x11fc2a281cf179a324c04b83e105820c045038f1b83622ff2339c91913d6180c6248de70ce537fe1c38e3b06f22b64503495d86ba25726fcc8b911a61c94462878b0e7a37fc34e8d7086bb0d7417d8df8870f3a341c38ac486fb1c644c9435d806a1c0c462878b1eb218dc0ec837d06ba37e638c8df89b130ce41c3c337024e3cf21aeccf307621c0c4608aed130222ec5bc8b8f098e163431e86c306ba368c6c48dfe86bb1c0c45c88d30e4a0ec44608aed03ba260445d8b79171e23143c58ba51682131c2c6863d0d861c641c389eb1be61cf456c869d140e1bec5348f6b09ea39e41ae8ae10776056c55f4d899be60e1c4f5483988be17720ecc1d91e65163633b80151e3507660ec85858e32273a0ecc7010b1a20e401a863703b20bac38c85838b063cb211cc4b50b89076646088bb16f21fc420f871913263cb452b8a8703b2239c0dd823903fa077c2c1c6fb140d07664608aed03ba260445d8b79171e2d042bf85830b0a36240ec87a892bb0ec43b5458d8e0200d431b84c710723d6445d88c1118a2de4576878b188e257478d8f510e3207743b28a371be60bec2c641dd83ba1a7c2fd4df386f23f6c6b28337067208a40e78573057d16364608aed130222ec5bc8b8f118a1e2c5a085771bfe163428386fb1be6281a2c6ca690b1a295c5348f6b0b1e39e43d34dff918a1e2c45d8b791bfd3dae52b83e90e9e3da623485dc9ea30df417d8f5086fb0df47a8c76512d10df603d807906fa0ef271dce8d072e38ec19b8f3d8452017278dc67708aa159c23f437d80f601e41bc837d077e25941a08339025e20aa4aec8c115da260445d8b79171e1fc431e86c312ba1c644f58a57070e37e24c0c029004e17f24aec95d05ea260241cc0350f291f1e22a847e8f2b1c64549411f8f8e1dcc08f879483b320e40ec4b6f8a1e2dba623c3d7188e0c0a6b8cae106ba35c455f4e378486073a6ffce3711cd37ce45c8ad511822bb40ef85fd059a100406484fc9b1316146c441d9800a076420885fc913f0fa433685dc9137062c2e2467385ea19cc44f87a101520ac21c3c1bd05ea1c0c45d8b790bc20a2c23388c115da1fc447688c50f162dec6f9869d11360e1c71b8f6891370bd4131889b1bce19ca6f9c1bd05ea1c0c45d8b790bc20f844608aed16f60a2c6f080831bfe37cc1584eff96a2131c28785650e961b6c0b48145002a067c221810709c913fe27f84e29d731c7c51b4eb7817213aa758cc4113753a962cb850709f92aee28b8aba9a4b072469285f09cbb03740164c6b8caa2b8a01ac03518d63df26edc71f1445333e0608eb098d700d47aa4a998aca407a520c9bb05d627ba2f2c5e50605183e7228ec6806b00d47ac8d290cfa19ec30781270ed239147528e850a82191c22b8c6b1cba0e6477d49cd990a1c6454d8a07146e1a3465d460f8db600d22e9cdcd0a790d861d683a90756002c1b043fd88b639ba15ac2b50c42188c01a83fd07560ea41ce83ad0ba617a67c78b048ba701ac2f443fd802a17c41fe81cb056a00d42e98d650dc211fc7fb8d6508a20d8c097812d0dea188431180690bd337ec03a88b710c6018c44e86f315722cb446a45d38bd20cdc0978f6a87fb00542f88623039a188c4918035049e3a84708806b066e0d861bc83ab075a37ec03a88b71fa2218a15ac6210c4600d400a85f103561d6c6ed81cb1b9a3adc15b82b50c1e1d0c19f86f50de63bcc2e983fd153227345208a35140a333c1b089b087fb1c041fe871b1d722a6c77cca43081229a21fec3fd152d3ae64608aed0e362a6c4e78bfd140d183e19987410c1d3ade2f4812f0e863dfa6edc623039a188c491824f1bb63a8470883791fa5376e49183369b5f188c36b89230c99334e75088b0806b00d47ac8ddb116236bc0288cd31ea605ec7614ddb9eb200d475b805119a63d4c0bd8ef899a70144360853308aa334c6ed4eb79eb200d438c88c71b5f04bc43c8b050a86346c7a9845508ae01746d7800a9d6337342754ea58b121d9a62acaa318aa2aa243cc12f160a387419c85431b9a16240ab80e188de15d201ac0150c4618847ac80551aa600d47618a9d155e291407085770b5229ac082c8790e01038602a8d531d8604b407085f1039614f42a1845500ba38a46d788b081c301546a98ec3025a041407085f0820b0de41d38f50806b00d47cb40e1924604140e64035806a3d64310857701c216a4734c70111722e946e5c7191fd100d601a8f969b5f05dc6d7433b801622da01acf590c42188c00a833b0be206ac0e5803501c204b474285430dfa11541d38e2881c3354c02a8ef8806b354c02a86fb1d0a1c6454d89cf148623dc503812d03be150c01a84551366017403380e11b5f055404a433b9eb21884311801506761c046d785f09b8316247424daf9246193434488c115da1c647ff4d538d5a39a26a6cf530e7516262b38fce86773ccc38088b915aa188c00a80550df617c42c481ab12461c6432689cf13d6281c35681df121a23dc1638341025a0de419d4b6f8aca138a59bc2ff13652c2627184eb017e14aa4c8c12f160a02e4307856b039632b2444ce1d1b9921ce1278dcc8f4706bc0ec87a28c37016c4c8461991aa15fc567460f8a8611bc6b285e986720cf4136822e87fb272450081df11110b4e1278376820b093c19d40158606005408284790c1e) (ReplayFast.packedGroup 6 0x2a74522870111722e942bb8b9b156216942d48ec307323c841af88b08cdf1dac2c6808301c218bc5228a9d0b2e29ac5578577020916360418ab119ce00d431b841f0106274455880e10aee2a54557891d132e16344258a89105a133c5cb89ed1a3206f417a828b070e1c0c336866f1c8a22ec45c8b79174a17845cc8a6b1a5a3a744184b998b4a16a47a84b97952a0d8c3808c1b11762de46238eb7116120b60708577006a020c54e8aaf14b2155438088c310fe16fc5cb89ed05ea20b25cbc701118621fc45c8ba515aa22ec5a08f1f06c6202c15283b10aee3b1c19c8a0906f20e6417581df1d860b342d2815b0f9e29aa425c7650b1b00d431b841f0106274455880e10aee2a5454e8aaf123a265c3618a3917323d5c17d887b117623045bc8b7b15da311c6d1858d15122e5c42589b5157624ac4f6484b985206342ac855b1096170a5cbc577123a265c52c889f0aaa351c2de884b95c2212c25a84870ce516365578f57117628e45588b6f0b32167476186c314b23c842c68b971aca2eca5cbca9516f6274455782fb12aa24744cb89ed1cca2e5c4504bb38b1a08ac19e8b370a72049c5dc4b0d8a2e3902070c08301c23df2180cb0d1d3d03860418bb301062ac4070830114b23734637cf2106ca334a180c54501060c044f68ab1006a2a545578701105a22ec17a8b4113a218bc57e8a44905b2a545578701117627b44168a450c5e274414581bd0e5e2d52180c083156203841b183011766306e6e6871b19a62a92180c0831766020c52c80e106c62ac401a8a95155e15143b28a890c361c0445d8b411cc6282418082d905d627443178a4518de306a180c083006a2a5455783010c5e29141f3804c8603038401a8083155e18dc20f83009cc70d8c78f8ec686032a7454a8701117627442a288c115da2d041b18955123a265c02683e109aa025c0e782c1060228240d88d0a84731e6457082631096061411c4b97837a398a070c083006a2a5455880e119ce2e5c7e38bb29e3f04bc4584b97955e29645d983410a8a3c7c6b2846f172e22c278fc9ed20221c0c45d8b4116f62bf41568a45037a18bc4e840e181062ac4673808301c22ece58288b081c32ac478f871f01c2288a5ccc08317662aba070cf4701c23d445cc88b081c304b40708cd30ba50386096833902ee22c404a854302aa03827a8cec3116208ac7504f478b12334e1148cd29cd3178459f81fa9c4b09b419c4e1b844a0cda5dcc8010d5a34ea39bc2f31dd513fe5e7889c80fb01f403c85c481073d647cb80831ea90f062b290211bbe13fa041c737010618bc38c870111722e947f483c106be231a1e0ce250e321cdc38088b9174a020c3178bb91fd20f044638b051c363e3c1cc876a8783373411488c70ed60f04750447f88aa11fa712cbb90e6e00d4041862f0aca389473484ff8aca13fa4bac07d00ee25d420484269a6710246994e258606377c71288009e171c645214eff872e3b6e7228d8897732ee47cb4d599f722a4a2c6c4c50b192ee631e8035010618bc36187191232264c5498a4314ae2ee41f38c1b0e0208f445d8b4115fa3e042348d589ca302cc76d45838cf2160a0eec1dd0a851cde39b8f5898330da47f6447f8dc211fa5dccbb9183116460b385909bff01ac22d421382aa3f2410982ba8e6f1cdc7aa4df98e3e2852506c71f141937ce04882be8e6f1b6c39b4da9952630665218bd314ad257622a874b82aa017239bc74b0e6e15dc0ec82291ca23a841b2876a8e6f15dc2b287368e9715dc3a5895d18323a126afccfb0aaa2b3a60cc577183208ac6af857508aa150c0978e509abf0554093854308ae39445f0c87917c2002a60ccd5f183215d26afc12702ae0cf261dcb37183311543284b37987601724aec61b0e6d160e1b482990b051d2e2bb86d7186e162439bcb051ca1160e11481c504a90d7e097887916ca0cfc2d4822b0015020e0418f96853734b41f541dd825e22da041c03501061e520eccdcd1d09020e36d80828287373466780c11e8d020e7998f5903b2160c00a829b006a18dc1c386c301060ec47aa87250e3224644c989cf028627ac30182f505161c0c45d8b7916f617846f382b1055a119c09f835e82872aec59b8dfe810718f438c8ae91232264c4e78a371832230457681dd028627ac30180828287273c51b8c19118a1e2c461887f05f6264c4a88919054a37cc55d89b3185206346d483bb028637e22c2cd651b11160e00a803516de18da14dc0350c6e3d640ec838705363cca1c3c67708aa130c1f7856b08fd0a6e36d80350c6e3d640ec85770e9600547aa87190e6e273c2c18a3705361aac35688f7073604b41c38d5f0ba5160e3c68582853739142bb858512ba3a1414d8f0a92bb357c6e6461980f201ec1de45858aee35942c28b051b8e18622c2cdcd04521614327474b8a1e15945a8874b0db61d940a28169002a3bfc0cf84e5016600c20ecc1d91e651e16005886281070a2c17d8c1911762de45bd82ad010617841a884671ab119ce24185f88b0b14dc19e435d88aa130c23f41d9806a1e542c281d906ba19cc3c28ff08ce733cc4ae835d006a3d6431b8f550e322ba43808a3711762de45a08c471a8219cc16c82eb05ea281c4f58e3b00b6073c5ce467391822bb445d8b7b16f2254448c863d083e1b0c33983631bfe016c33b84550986)) (q (ReplayFast.packedGroup 6 0x28dc51089eb06860bcc5ed82af0356394c6f88b8e88ff00d40a1835d06c218dc4db8a8b0e0222ec5bd86e30e3e11fc4ea8a0b03560d4c1798e531be20abc5c7c0970dea02540f980db20092a2e02a8f9e88ff1c7c23f49b783a2373401a8227151524ae1138e94919b14f46f8884b9e9a13aa1b0c1430c5e0d7401a86f510950d7601a81d10d520d7431783610aee169c38088b9174a233455b889d10d22f3c46a48cd986e37321b0c6a9186e07621aec1d1028600d479a89b706ba22ec6e68e8516f62adc466888110ce218c49588c683a30d840e8862f006a1d6438088b9174a21bc5c785770b4e22545cd8bb3979e2a6a5cdcbcf121d2e3e35486f300aa192c44a8455171e14f46f88ff2971f115429b857502aa2e3c06480951ca52e3e5948c8715352ca6643890e92a71c7c4f74361806a1d6c0a180350d521b0c3ac870111763f843a189530c9a08ac74285ab0b5a2adc1b088f692a71b0c2a289db066e08ac59485ab0b5a002c4a94b298d8621e44a943619abe0d824a9c8c706c320ac4408cfb119a008441088a083a300d43ad8035028618dc0e8836090973dbc38f8f7708ff27540ed8a0a86c3107c3ac86f51ede2e2c79a88bb16f626dc37a8f6f10962ca47dc85db0e5e1c7c15689d483a3050c0e8803506c211fc0938ff686c316244ed80350d520154325836108de36220e8c0350eb2186c1ae837103a23a5411386f50e8201547b7853d1be2254a1aecfe10069050e36d835d002a050c5c78b9980ae333a5c7c035171e016c2b5847e971f01742c186a9171e09145774b8f838a0afc05c8e5282870d7401a8637070e050c3ad8b8e8287050c02e4b8f806a0d743548db9171d2e5e2998e231f3d2e3e37a864d048631321aec6db06b92e2e38f901690971c0c4608aed11762de47b7890f1f722e3c2ee871f1302259450789bb13de20b61f08f1a86bb00d43ad884b006a1aa4416835d0c9a1c0445c8ba51ca602d41168e530a7a02542bb85a7019213d444acfaf14d10d76416884b006a0d747a186a9038a01543268f31048a22521aec0350d520054425863706ba017441680550c9a3cc41228243112b394c6f9800b0b5a14f2416c84b105a00d444a805906d6049c2c286a1170a0de41d685e9118e33ec4348021104220ac46688671192357c38086f305ce230445c88d51fb22bb456a8ba507c230ba44ac84b08fe160c44a447f802a11fc02e48959096005431b835d00ba00d402d822906d2163c6c48e1110d2233443188c906f23e9243ac3ad10d7002c67d484b905a00d4425886b0c6d21be5068a4290d721ac109c1570425037e06f802c90db2b644f7486b8c363d0a425c62f105a186c0e780351f923d0a416c7590069206e05e8e608ffb2bb464d86910bf6096436747e786961e620f0c1e10bf51e5e34886c51baa2afa1dbc0a1076d1e560ad81908c1f08d415645938f2e20d22c8c9d505ee26822c7c2291d41163646b873c8ac7145c271411f8afe32ea063c127112a2cda047c51d062a02ec0cd88ae8107132c2214035806a020c31a8f99023e2a545558ab1011e2a2441680c713da04f452c84e58e3e288c7ac88b1025e13947228455198113960978ea1067209b4114839b1b9a17a21afc8b1025e0d7c5b2839b07323b0a268ce89081a0e4656182ca837f22c40978e50827b198c2aa87011dde22ec5a08b5d09aa0aac39940c795562a545588f99061e3bbc0d58562814700ec07d408f9f321c042da8083023e2aac01a8a951562198c54e891d132e3e6431a81f50c6614b445d88c11172230c5bc8b4116ba2dec64d8aed174a2ddc7918b6b188e04f4535858d13da1c7c0df8a2309a20ec404789b505ee028c3f38b270f2a29642b2850f09ca025c6d38b2111d60d042c98ec7183e2822047cab10636067428e803d022e045404780c716de2962063c09713da133c26a8391018e1cc402c8b210c1e3dd22c6c11f156200d454a80831556163445d45078abe206a09ec035023e2a5445d8b79188e2ac40418aab16d63c8c5ae85b50cc63e6431986350a5a165c283858f13da06fc2688591136a1f9c52c8565027a2d423f3c7e90e6233323cac86f10ea2b843fe845f0d9a3b4436945918a0e0c6c0ce803d022e1e2408a44d193da24744cb8a3920220d4c47d8b2108ca0504268886a8b1f00d4041811f15622a54555858d96f22dac0d58635105a0c3c2b1cb9d19cd12de25b873c823f020c3b38035023e1e5209ecda709c9047e799882d010600d47cc86350e32047c3808aa90d1a230445c8aed11a62e1c39e8f111eaa0de409e80e1184612de1bc81d501920b1425b8a06827b0d7c65b411f810600d47cc8633023e1c0445d8b79188e2dba08fcf990e02020c679871915521a344c98951123220b401a8f990c66107c31a81f50a5a22ec46088b9118623145bc8b4116f6326c5768ad516ee311c5c58b87080212242c689eb0b2203847b5858f09e210342b189b3014e0bdc5ea80f701f21f9c09e803b0e4a047c3c745638b6a0c6c0ce851d007a045c08a8443012e023c06384a309aa04d48008049809221b42b14591932625442da852d09de3a9437d80c9140e20c40f285908b1b15dc1878725144216345ce483185c20b22416c0830ed119be4d0871f136516360e285891f55038638c8a68810703840418ab10b1a18bc3378ce7155e) (q (ReplayFast.packedGroup 6 0x25945078a0b131628444f787fd113e177459382e707c231dc1c08781109a12cc369828307662fd42af898e822b05b40bb811484271ca401a873f04250c060058e4310cd084e0a1877102d213fc31a803506022a6c5498a2114ae1c0445d88c111721bcc5bc8b7b15da2b545d28a690dea3dac5938a07042614f429d84551be228844c98951123223dc7a68257069627ac1708de71ade1e6457082631de2035c418434b861e3eda109c70111822bb452b8a6911722e945938ad511762d044c989511232151430d81a10e9e01741f0821313d632cc1708b550656322a180c1430ee205a438088bb07622de45a08b5d0e3e285c47a8a1d12ca285450790171dde04f444f84d5131e083611d813f1225068622a8afa82d31ca40a186330342143c5a88565041a05a42eb843716dd08362b28300834313fc0a186330c6a00d43b8820d034214f46f8830083432a4c379870111762de462388c310fe22e45d28ad511822dec554856b09961cfc6e68297046215ac2a283c314d22a1c5108a9b12a2246437a8a07083a06840ac89b70caa094c12887fd0d0a27ac170888907a205fc0cb85c513660d2c69c48899326246418d89b31112021c46349b782b201b46e689290a6e15ac4c989190c9a231c48a80871f1627ac17088891366261606d80609113034c1658e0303c60c1c27b41a19b9a0a5c1e188f71e62089c13b82530342082a1e1c3a1074623da106c035028618d431984ff0ee20f0c106890e86070a5c1e8420d8de61cfc37a820d166615146e6856b16be08c40ac83b103ea263c181865504a21a1438f8e0d1ee623d44978965142227bc4ea8e9f06b6230445c8c9b15da1ff45d28d39164e33b43694303931e08c40ac806d076219340338915010e3e2c6fc8f730e3e285c47a892f12ca28444f7898b13aa3a7c1ad8c15118222e446181b715da1ff45d2887f060e34e459384f70b8a034c042420d8dea0834180cf9d0f8d08366e6856b083a083418184e104a23e1c38f8a1713de27541808c46841b2d7c2b584cb1b9a0a5c2a2898f068222241238f9f041609dc0d0c1a1041a317a444cf311e090f0e3b883a107460f141e1800b0eee219c015800d1eca3bba27fc4ff0e51218e01e8c248db73c6455444ff828600d435d845709fe188c4a046d7921e2a6a311c47d0a7513fe22b80350d76192a15aca5717aa27aa0a1c03509fe188c556814319a2222478741438286188c27f80350db61b5c15a8e2d12ea0cea36bc6db00aa0ad2311cf8d09ff050c01a86d70c4615dc2d585ad0b4e1c0445c8ba5056a18844448ebf001613fc03a452b929a13ac05e852a8c4700d40a186230c421b5c37a8863056b1b6c15a48638cea38b402a86f312ea3afc00580751bf61c0444e8b2d10c525d61d6896d90f2019a498c6810cfe049c2e946d78dae1ca2495c1cb1b9a2c2236bc1430bca00d436d85f10dae1d6c37986f50c42188c3268daf122a090c7a18069045a02d404a8f6f0e02032445c8ba5123f21bc594889491cf059462748b788a20172425c46f0a851f1e425853c8dc3193448a85f08287050c01a86e10f8e334478488898db6354a416ccd1075622dc1b88ab68f8f050c37087c710f222da3e3c03502861b841d583ad06762ab436d80551e1d1c4e40080548dc33e340a1c0350eb6050a31fc98512ea25b231bc71b14d114a632f88e686e314d4444420984121c6c294435d95ee17f2104c8b9174a3cfa0a1c0350eb2050c37a835d083e18bc1b882090e021bcc31b86e1006a2304576862f083e1bd438d891912a2264c54d8a3714d2281c4e782e703be17f420681b08c6f23045768a8d152e26244a48911146229444e48a010e921c4c173882c841318bc37a86db002a1d643808abb11860c9c6988b770de608244984371806a050c1ae862f0dea0dc479a88c115da1b8438d8a9b13d6281c4e78c410c7e0a2a1b8caa313ca0d8651883530e410d7601a86db002a1d640a1836106e2247c38088bb118222e45bc8b4115da2e9437986370dc21f1c212871b06ba2a1a31bc7490c6d247e01a86f316111d2648f8aa286e300d437a8ab302861bcc1b886e10e921c0a1b8ca8d1546279451882f30e020ed41b84361828615141b0870111762d0431b86e10f8f1c6c52b8a4307ce1d3a31bca8d14a22bf451f43618c6e00d43ac8361028637342b5823108fe1c044618b7706e207146b28c19195a403c16c83150413025c0e8c2090e3628dc5438a0714d207444d942098412298a1b8c8c50f1622e45d28ad511822bb445d8b790eb21bd455983710dc21d2638d891913262a6c5218a0714d21a664608aed081217f4598869911722e9445d8b790c7e321c2ee83db15ed0dc654b8a63147e28041b884090bfa0b1464346e18e362a4a1b8ca9714c62c9c1b8447f8de600d21b8ca8d152e2a8c4f28989129224445188a81147e28047678c051ad60794071436182861ca21aeca9b14ae2c9c549865d1326254448c8a431b523fa42048b3107ce197c2c085fd04c23e043d3420994622a044d68a0103a3063421441438db600d43ad81d1002a050c01a86a90dc20d741b883610c6e11fc2d585ad0e9226dc3e38f9f00d2082402e86e3816e13aa104c6e31256089c10449b78b5a16ac5cb8dcc88ff0d740e88015119a0d741b08143006a1c0445d8b7b0c6e1b8c4db8a8b08fe) (ReplayFast.packedGroup 6 0x1b0c377869d140d05d637f8c2f0ea630c42d9817502f205ec678880b1c3a256c04a4c318ea62d3c3a986ff185e0edc5348ab1150e2a6c52b8a3715263cb46188cfb8dde281a618c99312a22464361869d0a8a2c14463469d85b60e0c6188cfb10f6235c2de8c05070a1cf434e8263109212d473d884f15aa345c0018bf499f7214c407885f1b1a2f9c6b584f303ca33ea1dbc7530e321b0c54e8a39152a0edc401c6ef14110ede52c8a8906a615544cb8955123a29ac16d885718360edc43d88cf180a1ccc71888030cda1e642be826303ca0dfc6b5880d16f614241564803986216f42318013090e120c62e43b794b22a242aa8857132e255442988031e3a0edc1564d1980da04b429e854308de15d40aa8be100cd099e38c8a0681c30384535421b8392087c10d826703e5323e6478aaa991b32344d9488f978e223c6204d1795aa2e945f38d6b09e633ee0f1830699db24543264bf397aa26d20b7c521007a18c424985b302f205bc5f94ccf80162272159c7990f3a1dcc3f080a1055e0acc17781c297832f04225418f8ee61f34417818f08be12c41f64cb39a823194645cae11ab636d2632c6671c5d30be5458f8c8027004c617463b807a18ea62fc2ef1cbd27fe09589fe966b0bec59a4bf58592035c06a8f02802f005c5fa4c578c3235c261cc2df1d5130be4bd8d42818f031c02e4be1825e2f8231dc5170c75246e16d891a810700ac04149ff89fe27fa342c8f50d092e562ab8b948a47016c29149e389c2278a40dc56d10352ade55b8b04845b049c116438d86520e32612c2a51ecd1d463a88ec4803f094c00f4c2395c21e6455f81e10ee522d618d88b4831f2f542de85c50b02063a03dcdd307d901e603c807b077d306e054855710ad30162c081850b7d078634881e08d3f1a4400785fa889f1a3c55f43d58f660f54279857d089d0e161c2869f0e791a6e34d8c0183ca17ea5ecc50903b52ee633a80549687148429d896316852b6652c8aab152a29ac54e8a8915b229125d9cdb316e61d125cdc1c9043e086c14981f2972f0f1410e404988ca0122484c0a705be24225c8c52117b12e3e3488084958314f456085428f631ec45c5cb7316bf0b946004b4386e6110424a841c91a323443c5897e965b093c02e40c58122051c0624b299c1a2a1a58cc36f02aa0aea57dcf2d1fd12b6620484b116851f3e3e785429237246c6b54a8b8dd23d3a520cc651661023e0478f4e908b24644c98aa91526290c5348845141f2aa43468ab0856b0ad44d9493788fa1a1a041c03100d6020a48fc56512071444271408f8dd2023a428c3e7148921161f38b31120622443338665108920f65438a691552264c4a8891914860f9c20484b112b23f2c5a1857d0b0220f441d8b7916362c642ee8b31047a2142466c00b10cd222605f83190a3230e2436c3e705760ae404b81ab172121165a084d309ae050402443b781520eda047c08f1f191f3e24c845a8e7f298c57f89ac8dc3072400e45e594620b9c500448989aa283a0d6ca19143a26ec50582850359052e25484890b7905262328f68811f1ca401a873f0292023c0a585e500da1b8433e847e829700d40a4808f02961f3c2f286f510da34a42b4853d024a1d74422486d8be2192c32686e108aa090c55985890a791f3e35d845706ea162429d44ff8d7624da23fc58918b214ea0a5c149011e17940a58589201614ec29e845518b201740928ff88717149c72d414982921cfc01a432d9182082e5768c40835b26ec72689ee8297071c6b341498e52023c2f2814b029200d437a8a070416273c1758a9b03be2884543899312a2246452b870108fe3dbc56c88bb118222e446188c514d20ec41c5838916822bb456a8ba510fe0b2c06a8b270bfa3bc4183832d09fe1eac0d68d5a89ff077c1758ad5059603545d2838907162ff4196830709e21e8c3e7420b829200d40a186f5140e023c2f2862908fe052c5218a9b14d2102454389931232295c3808c21118222e406b80d517622bb45d28fcb17660f642be8ac30bf9052e21b88cc829300d404781430dea13fc0a4862908fe1c04461887f04162e2c1d890230e3e38340a5892f143228744b28a111b22338a105c1430ee1052e38f8a191376290443641498e5200d40a188890ee205241d183a11e09052604785e5028611fc27f87710e0222e45d2814900da1b840a58c571a51052e30d81a100ba05440a5817d0192247a0a4c1430c7200d44448f05151614ec29e8455156634a432381450292082a559c9ff00d12a2e31c82930bca06842ba81510296055c10583d10a86191c6c549b7861e3492444c0710e9f115c1ba8eb289ff023c2f284ff0f8e10dc39444ff8bca13fc394468592ca244a27fcb33086f15b46e68d291ace090c326437588ae24a2109c457128105a62068af6811f1c040478a9b152600d4109875d146e05a452b8a211326254448c8143155216d431a81f50a5a22ec46088b9118a2de45a08b7b15da2b545d2878b0de629a47b58b270dea281c173837b18fa39e400283e119263eb46f38048811f243c39480350e7e023a0b6cdfb1572018a047c03504261d742da8169028618cc20f86350dea1bcc0b687031eb60b64559808f048a0ae40e285891a2e0172122caef048a0dd20b6c8b9174a2b544608aed193622ec5ae8b790e3e260450b88f5143a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15dc29d8543024e15d22c1c31d0c4e15546478af5136a00f45cb4281950e1bbc5038a0f155225444c98f2d156224644f581b90b06273a0dcc2dd03be042c2fd8ca718ba034c06b8891112e2264576840f168221fc3f988d91b6e23f434a826303720a043cc458380ee3cb455886ff185e189c2c18d290cf60d9c0938d89067a0de4323873d0a82235c2a2815502a2214c42f82b517222bea2c1c5ed038e164c722805d1b123534093839b11ee115c028854280ef1ba403b41cf8c6e298a03bc0e11d3601dc3a98f58819b2c1445240779d361d4c03b40b58e32033203bc0771d3617fc37f8c2f0dde160c65b81cf0e1e20242f4806f025e205442c80b5012e382402d845519d239bc2a186890a8a15dc4278a4f144e29644fa878d137d160e37f8c2f00ee3a6c40486ef062e160c65b812f0bd201bc40a874b10b23cbc704809702a619dc22a8ce919fe150c34485450aee3394427c4d5109e234c5d280cd0e323c322f4c12f075e002c2f48339003e01523a5c12f00de205442c82b71d42202c3a54859825e025468f8be0902b02c406d809490131ab41158ef4819b28dc0668a06839f38dc0e7824f1d41200e6318ab08fc71a1c49b8b128e9704bc74288790a860cc422a874b057517fe37485fe8f7b281c38d8a008f0f2a5c38d8a9a8d2f015c0e58b148bff17fc7ac461f9cde22c22ffc6ff185e01dc377876d0c3e2ee46c586751aa617b40e585ff0b0a359402e83af1016019c05a8be08bff115423c8a528b2719ec22a826f13b23f742a1812f1e2910e631383171b350fde6b28e090576072c05d805c870b19ec59b42f18be200542f640778dd201da101c8751d7d01de07080770dd2047e7998a9c80ef1bfc6178943023e1ba403b417592f616f424381039c661a8a03bcd2702ea35bc03b871913da2aac30f88030206233c4298b170195040e2aa88fb0caa040a03bc6ff185e05d403b8689141e2ac4796861f0d2e20cc6c586751772354c2f6864d11ee0fdc49186ef1a32281c0b78c8c80ef01dc08fca370e321ba451c407780ee080a06cce1d045d01de374889311ae01dc4f6811f0dde274a03bc17500ee349c44988cf115a21ec178841f081210e455889d110060d4c2aa88fb05de077c60286550bfe306c4488ca71682040c2be83e30c3e0362178cd271126235c467817505e2033408f855511f6291432a862502050bc6401871919f501de3748077169d040e1a985ed020617aa0ebc2671411040e1eb81ab01962d1c0fd40779a4e224c46b88ad00ee1ba408140d189620342081c103159a213a081cdb70872265c4aa8409083e1bbc50482db1662224444b889916f6210c3d988151bd62f3c5f3857d01b21b0c06683530aaa215c28481fa81b3265c4aa891d1556152c08140779a4e05d431381f51126235c46788ad10f601dc07786e903ae213c42c8b1b174a202406c8803019a0d4c2aa88fb18ea07ea06ccde90afe33dc48084f312f60e1439e840f070603620ebc1751a4e224c43d88ad11ae01dc37481d7100615fc480838512f631743c3840f0f521f0c17884d309ae151404b86ef190627ca178c8930afe31742068719115a05d42ec83d700f625a455441d7823e291455880cb07ae36a206cc05f0f3e17ec3f587bd03ce000406c40d18a961b42066cab11e5a32ea03bc1f50dd2034405382f1031a01dc427885916362e943e288091ace37a447881d701fa033401d878f0ee617ec0d38c4280ef03440c682f1014e07d42ec807710c2219457687c51ace35c2068c9b50afe1cf41c186ef133d01de65c8b5b03ea17644d980a705e206345ea8bdf0aa60f5c4b48cdf01a2225c5bb80fd00ee00ec2c987911a5a356c2db90011e5103460c682f1014e07d42ec8d670b260fb407e88350f821f8c5bd88f90dde37a450489610afe03441c2878092d3362c78948f985e230cc5e58c43069e070a449c17510a6203c42f8893131a28ac4b488f913ae1ba451c857f19ee2f3c2798401134626f46f086ef13e20b7406b81df01aa0b1c1c78306934728946c889a30a4237f41eb8f269b23034c37789f09ae32f545ef80fd0aa6164a101c6ff128630ba0dcc78f0f3200e40dc8202931b35c44c64c83864200f40b785210a7a3bcc08945938076164c1f648b38ee620bc003807b095e320c4594d67881a17e24c6c98d169e1bfc61789431a4e2634429817516b6364442f880f1acd364642980cb07ae3c846428d8b8c3e36ea58bc61f1b45263658b8daf1a4e362c6c8885316c2214c2aa8d8d0ea626344e58db30dde280a6d9c8931bc2203c0ef8be70bfe35ac1bf83069b5f1ba45a786e902ea349c575885316b6217c4078daf1acf264c5588f2d09e61bbc207840d1ace281a6d7c62710a6032c1eb8f591b7632126d4c6270a4200f43b6844b0dba17aa6d1c3d71b763d6265cccb90e3226d26c8c7531505362e3a98aa89ae31ba46b7c6c30ed92f065ae88fa968718c401e852117822d0a44dc89b15c125de204897699672de45a08cb29acf0e0c16d8bf49a8709fc367478780520094013878682eb05d474d4d3190ea23da692c875119a1a86034812f0d4133c6750806890eb16b44ba469d87560eb403143b7875621d20bac753169e05d4038806f0ea61bfc61783b71536295c549869d186315142f4806a8d3b3cb44c98951123228dc5438ab114d2) (ReplayFast.packedGroup 6 0x2c14096898d80d63dea4bfc12d158125ee0cb8cae8cb72a84548865b155925d65498f631cad25a61a98b2092c32a845408c45147d20364068a3692b315ac041491b83da182a484c18b07752406656836904860cf2425caa9109628ca47ec12f12ea03ac58288f989ba0252074c3ad025a03a2432c35310c905360a68e5491e3138c061837110f1236620e826691331a8443a889311ed225e04b854509cd224e2d5888188ae2a9a0a8c00b005505360d1814d02a2139a432cabd11f51e36350887511021984097878c851b089c146827690b302cc27448559d72282a406ca21140e0dec406484b935e280c5418a65143a21165c5897e901b288451b8a87140e26cc4f58bb314d1202638f88fb13a9200e18b8c188f8b0b245b98ece8f1b16ac5b146c18812077c17480d30b5e2ff235cc6b90ca5175638d88f68b8f11d426543fd84e2276c1fe45938c1601a41358b9281b301b406c458f946e0e0c50340d981b20cfa2c6c9e10a7f297c4fe8745135111fe53589ed14121d144da434f97e62962199c2290cf21932136c12f04da2c1215ac6070dcd09c602c89a484db212c60841a58b9a2f82074c0e9034a05f2134c6eb00ad07be582853b1f2200c401589630889060e582806a80af015c3aa8076818b125422040578dda012654580770ec601dc3af80490dde03147ac807703060ad41348d650d0e015c2c787c48307164c15a867d0b122cdc11586470a7e0eba062c0c5009201dc0f781831aca3d64134c56708aa294a0f7c0491eb2164c2c240c5809201dc06286310dde0c5c21c81ef1eb20ad4199827504d209c413682170ca6071422a868686670ebc2ce812d1ebe1e3423f42b59ea6346c1d785890417167474241ef809203143778f5900ee146c31881ef0b0a211402d856709821154742900b0d8215dc77d847b0fe6110434484010e322a7462e8a6a83df3d645348ab103ae1614422805b0ace3a1480585770baa273459289b2809301dc06283331012012442a81ef0652200a024c80906660de403b85b50a5a012438c82b483df2024199837903de082c38c8a9d155628e450489ed13a20d4c14281df1235082e54d8ab1140e16344e78a0f041620420f7c1ef1eb10ad652c8a6b147228244f689b506a624220f7c52d00ee16d419983791012031442a8049056a09b47a9867d1a521624093853d0aee33c41a0871903dd0ad603b833310120ebc2ce82b50cfa370215ac59d1a361624747404994d224645588993146e281c4f589b30b8e1d141a8834f101a2d0415a80491381215628d803d064204541d780710ba9214e0058d36901301dc19983a5074e3bec2cc88091eb1175628d8631007a0c8471f85d51ca9171e51b83830b8d200e7d48802866701dc429807110aa01a409785cd1c3a0cfc1bb80590b12116c199485584562e4c0344853908a3bec2cc884f90f201aa422c59d12d9031603b875f01890cce199854083070ce419b8127025e38dc0c147f38456335a3e2c25116210a7e14f824104960cda3a5c24702de0cf22e3ca6914ae27ac48489b283df29645358a0913da07bc4da451f8cea354a0fdcb0500d1031654580770ec601dc06285c70fe5053e1148d290ca103163f98577018a01dc29685b519ca1d2c38c8a9d14d629145558a95179e396465840c59eb21bbc03b87f30b3a15dc2c980c51f1214e43e28379075e09b412b8f530b9a34a41a08d651e0e053c4228a9d14b229ac48e8997147228244f681fb121226d20fdc6ef0a3e1c3c38581110bde03b40d580871a2e1ffc0fd4845939a235c42f8dca8fe701dc3f9852d0b6a33943a58cb7160a151438c8a4515562a543318bc8901332dc09788790a86115c5a647f39eb201dc7d585690b1234a440c82291a36115c3268879200d1f162c28e1d067e191c578478d9a3608a400f833c8eeb17bc12885ea8e97211454d469580b2015c3434637922225244c487a68bff2dac54a45cd9c4a0cf22c6ca9b13d628dc4e785cd140d160e42684b480ef1bb403b42818e3226ca133c449088e11cc265421b8c4e0c5c10d41b985b60b220b7c25306ed03164ec85830a8101de03b875701c201dc3b080770eae047c377828100ee06e46728aeb06261bfc61783630576025c5e181ab018a155426a885516023c5c5b58c84818b01dc0dc828119ca0c4c37f8c2f06c60aec5e18a9315623cb45038a0f107a03140b78e37139e0cdc0ef83791985031606289b3158a307c1bc885f0b1906e603b875705022bac67281b90aaa1bfc61783290dde1c644f68a9d152a3e9c48e8955132e2aac56c8a090cc605bc4da80a705be2bd45ea877510ae15f42c0885507d20d6c1ac87fd0f4d06e61408ce515d61bfc6178329153627ac549891915623cb44c989511552283c4ac8a430dde099c2ff89b3037205bc4e745ff983e21744328b7b0f8a30e20b7c16f12ce2d0a140c0770ec201dc3ab80770dfe30bc1408bc303960c4c1b182bb1eb20d8c2c98d8900ba15cc1cd839902aa3bec2f4c4570a810a0603b876100ee1d5c7ac80770eae3394140811e8b07049c694428185021bfc61780770dde383438c89ed1412160c4e881df0e3227b43778a0913a20b742c98e451b120de4163880d10222d0457680cb1e920f5c3128d508b071bfc61780770dde1c645048e0d0b2639146c4839b07323b0c0f984570b06)) (q (ReplayFast.packedGroup 6 0x9840378b330ada37342b5880109920e44326441b8cea2ee45e285ed0c9a1b9c48a8295124509861308061031212b437884cd0e0222ec4608b5d1762243c564854508363f8c3ad84a310de3ee438f89d51422282c20481db1012176c211490f831212b403081050f8e15b46e688011f3e3cc403047c79fca1f1a266c261031212b4378890e84c31ba40308189095a1bc40a186a91536290c53484090e022304576826100da133439bc67519da17b2266c1890de22a6c37481430bfa1cdc0378061020a1bc454d86a9099a273c0ef88998dea281a39bc189095a0184354812110023b9c3ad864b0a6e1cda266c5430ba635a433c82990dcd0986374806103121bc454d8701118621fc45c8ad511822bb45d888bb16f612b45108a8702861aa41308a930cea2ee45e285ed0c9a23dc755892284c3290c204895113261b0c31e8735166217f40ea8261099a23dc2408ac90d461514453805f0eb6301451b44cd948625444c9891913d61d6c51b8bdb0356180c14a8219042e00cc02083091806369463e8a06895b018408284378d520f9619981d8851f226403041898de60f94374810513721bc4047828f099a062478286f502b210dc2568a0c8c7f034c1768e031dad12b6256863f07ae24ac2f7463f9ee61c044608bb113e912b638088c1176218fc7b9871f0e0223045768bb1193622ec5bc82a5142a24bc50889571316285c4f784090afa30243fe85df0bfa1ea411a87e1183910de37889b9121e0626374806107ca1bc4266828f153623dc48c899312a22a1c5218a691552056425884090e0223044618bb115da275c43f8fcb084e1a24347869107ae1bd43d482631612281c3c985451b9a10dc2e28231152612b45fe8799031200da4dcc3e5020a018437481d900b60da46638d8887cb1bcc1f2482d8a7a369c27543e5905a0f9434489b90e0223044eb8a0d0e022304576871f0d1237424ebcaed1ff926e6378882d0dad0f9641684cd1da61bc4082828f00c21bd436b8f9f13ae283438f870111822ec431f8c9b11762d741d88a1511ea284450e89d5081212c421183d7166615146e684370462263c4dc898b142e0d6c0fa8c090ffa0f943bc49d78dae1c047cf88c1176218fc45c8ba515da24645438a4314d22aa47e58a0708120f5c5998545086e3114549857d07b617f457b8c86899b01843788ac90ad6106c2668fe2905b041403081d900b63b4c1ce83651b110a3e37980610d4221bc08280610d7a3b4c1d086f1105a1c044608bb115da1a844eb8f7300c21af41d086a114063734147822704ee1c7c0ea8b891421280e03086a100da04143e383d713eb37e4258842308123eba4ebc06d14d23f2c20483d70f8e37341478227197e09da4cfc465084520b6378882d00c1255e50a8a11143a10242588c45084615141eb8b0881e71c04461887f11822bb45d88951150e290c5348aa9166210246708db109621a3c21385c302b603cc042482d8d421b5a082c6e900c204144168f8c820b267c03085770b4e1bc44eb8957020a28324cfc5a70aee018437889d712ae04144cf49d78de22a6c030890f020b16b42d585a70aee1a846678075020a3afa4d7c6f51bf5267e0828fae92af290c0828a68913b193c1c8c2410dcd018637980610eba1ba47848729072201843a0856501990e4637880610eb20e4454c871b146e32ac75189b287231ba403086f5156a22743788957133e2a5c488898914c628fc54f89e514622eec1a988bb118222e45908b7b15da2b545d2809717ce37bc28989ad1662034c6de868f1c020e424cfc71b113b018437887591ec101863748f090de6018234cc75b1551148e14c81c5043d018639486f10e8201843ad839d10f22272030c99f0ad637342b686e9135e136c27080611aca148c4808cad05760eb41d48ef3038a068c0218b7080c3267c374856b1b9a1d0437887351da61b0c0a189d706f20ea455a86990e0a24c445c8ad500c234dc3e7c12f04da1f3c2a1848f0dce09041258ea080c329a451b8a0713d6231c3a281b9025e26cc064806093af1d0443c8f82935f1ba44cf856b1b9a15b43788ed30286275c1bc83a913ea35944d787051eb60b6471549af91822bb45128d230e36298c51f85e5140210244d78a0319b1289654d8a69148628dc503840905ce2ff466c89cf1407075414c8fed038a086418a804093eb1bc437481430d861d0439a8699126217cc16981c704863a847e94699956a1c144608bb10d31275e37886e902861bd44eb8d650a460cdc05f8225048609040208e671899275e55a870511822ec436187350eea1a664eb86991a4618fc6038ab50e0a2304576898111722e9456a871b14c627945008be7164e084408149f391521a8a34cca9b1232264c5348a431546281c34c8a9293af23045768fff1a461c6c5318b31147d267e4cf87288e6f28dc4f587371441267e4eb8741133e14f24f8c1251ef1275e3a081fb0e51274e05f82c093830a6410f82510dcd26be54b8a63147e3fd44e4499d862a366a44ec8a5001a2b3c46a889d10d23d14463473786861cda4c1caf30e0109564d789830e3e1cbc4ce8b54840f0a5c1e8820704a926fe03387c6937b29a451b8b5f140d26be38f8a0b142e26ec62f89d4935302e4480436186c22f8a4d2c7210e36281c54989eb0c0624324d1c3ab06e10d8638d8360933f) (q (ReplayFast.packedGroup 6 0x32b2061c7410262067c00a86f11b9a030c341808f0eea1bcc03080150e8204c437880c30c6a067c341808f020e12a43cd410789ba369c2a1845712c6041a254c6e9002a1d0409886f100c2030c31a819f0d06373411885450d121aec254800b0052056437a87468f371ba400a874102621bc403080c30c6a067c3418dcd046215143c6815902563e343c2c6f50e0216443c288b9004e2e9431f86d70ee202541d880c90f363dcc38f896519c51e6e2fb84f714d11e3600a837500151e1638088b915aa1e1438f89d5142226843a289ee8f0b29a44d989eb140e0bdc57f4683912621d400546358a2e2162061c6350186018428086828e8f3e3431fc7011176230445c8b5d16f6326c56a8ba50dae1d1c6fc8f73131e1c7c6be88f513aa28444d089ef142e18fc1ad8adc8e8f2aa448c8993150e2a4c5108a69136627ac503863f1ac20bdc3f347118e3e2a4a341c1310e82067c34180150ac640922c8c70111722b54388871f142226844f7859117d51c4653489b313d6281c17b8bea8d071ba400a87410262067c6e6889310ea08a46ba878d067626bc75f8b4b05ee22e456a8aff06f221ba31ac1310ad6018428b80828ac701bc22b899489533e3438088c115da17e436b4083810601820cfc0150de215ac6e6806100e201b435086bd0996023c37a819f00d21bcc49480eb083a14dc47c844088230c9410b419f811e018428b84410de61072098c741002a0184564853b0a7a11540cf8b0d17323adc6e384eb012e04c44df80150dd204b42c2833b073a18d2098c06d0d4204c20cfc741028b10440304107883a1102066cc25156a27a200ac061019a15942cd850f16a2379429d868309522e8400a806f097612542eb84490eba05140cf81071bdd12a60308b6f019b03343944443863625c2208c563105903363a086e90822110c4c881ef019a3c220f7c06107e637342b581cb0e2232b2066c7410886104403083f30dea1bc44c8853b0a7a13ac254812d0ae6114406688c900d221a400681ef0d1618a4740878488871ba478484110e82018422183ef16d23e446e684e1120232b409781ab182a219a221c411088637342b58747025e26a23a3c411088637341b484df0836263226fc3ab1c35110e3a08443082112a602d8dfe88873adc463871b0199104637a8741082201841f984df09d212a4035812f0166150c4b184950882110c314803e89531d0413684df082201841f989590951137e3a0859f00d6137a2cfc0610a02145c47e44df8e8209b47c144118dd2104478444a98a7a2c14093824a88370eb40968e1c88232da420883d70dea260c5518aa9152627ac7ae8a0688231bd426f86f10e8e2da46e682310a8a1d04030841f099e104420d80c30e8621e220dc3290a021c042cf88bb118222e44b78b5d15da2b545d28bb51a4623ec4c0871b13122a7c500873f2006059c671441196d22a8c5548919132625445438a9313d626cc54d8a070d162ed45a588851c32361c46088b91186079425484af15da2e945bb8c5507a60fac41788370836098c208809911d5167e38088bb118222e44618b5d19362b545bb873317c623ec1ad8bb512861c6c4748989153e2a3450086cf1ac20a2c3cd44df8de2137c37a80610a2e167c431486f866e0d943b8459f8e8e2da46e6854500c21c0445d8b5d17c623ec38d8a9f151a28c4777828b0356272401e82970636167a431c6f515522a6c551868b13d62da44318a0709460b8470c44df8de201843a385450ada15ac28b80710996137a431c9eb140e218c1708e7c89bf2da43418701117623045ae8aed10c62f8c47d871b153e2a345188eef0356137a431cb690b922a6c4318c548f8f27ac4868a068e8f1d0429e8127160a01847c8824a8853063417284288e23137404146db985228da31ace0b1d7e35d403189af0c670bb448545db8016268c394446588ca117c2de453f9a4216f454344cd93fa1c4429f441b8db625445498ed513d5104e31a803f08890f0602c83ef0497138c58584ea820b1a2c56f86cf046a3072030c6e9020a3e3408280610dd21a84449818990ea0cea082c1890eb204140c48b5104960f046f8856508260184082853b08aa2b245a884cd00c215947d0441380c2041429d845503b2161433e8412878304140c48b511be2062408285650a760f045a8824b00c22b2422a841b1e0a13365598d29095b0494034441b91ee2acc6948125118d0f06082818900c2092c2b28ac916a21bc40ec86a1025a26bc114867d00ea333c33082e10c9a1bcc381868916723afa125c189020a2d446f8824a851f290c5c48a688497041403081890aca1bc41e08ac904962a643e387010d4226bc45c8075199e3afc6ba8261974a3222125c105031215943e386e90de218cc0c483c100c204142b28ac906520764350828f156e1e3469289af04521ddc03a8ccf02a23afc180882b10420084006870105c21d1c60988bb118222e43c281ab16f22bb456a821914c22cc412583db0d1e0cdc1bc8bf48313041403086f10dd206243548143095a0984266841b0cea2ee434b88330bda19342e98ab3122913360378b330ada37342b5880109921b9c125824918a6019a20dc261031212b403086a9020a1f1c2b68dcd1002243c1c8c07108ae01ac32780b9122a3f52130c6f300c2062435486f10dd2050c256841b020a) (ReplayFast.packedGroup 6 0x28ba004c061003a2aec073856b1b9a0024374801503d6359437a841b09be03143798f7b0d62359426f8f7b097a009c656819f04921b9a013c09709ba009c22540e7803a00243748061002a07ac29d853d161a039c09589e309ce10ec37889e3174201bc03083ef07e6005437486f502620c9c15d8933122d04c65d0807113e201740e282991ccd04ae0048f9101cf1ca400486f5003a13ac04b80611b8e2e64586853b0dd200540f580e7097a114424a844500ba3594013c03f1fda0b6401340e78dea14f409684eb012e01846e38b0d0dd207ec6ba80630676382c75f86331bf5007600a875b0039030e01e8ada803b1ca4030801d07de0fcc1eb86e9002a00240f586f501ce15b46e684e1028a04c409586f3028e0de40618f08828f01841f7814510f201a44c641318dea00543798ef301da1d2c3e740e98dea21e437980ec81cf00247c8801c81872ad47ad88bb11722de456a858d138e34bc686873e803b1ca4004801501861d6c00e40c38dd2005403081eb12622e3200ec0c300121ba4030801503d6039c00e856d0dea1bcc06281310d6203a47bd41318dd2018400a81eb0012007437a80c501ce15ac06181450261031600a80610b3e0312098c3251b9a07ac7bd84bd026200fc0188444826312f414c86e704a200bc10b40e7818600243748061002a07ac28b81310ad603140a280e6818b09b409780c50a85039e004801500c21ba40f580c30a2e04c437a856d0a8a039a0a2c12d075a38a2073c51703463dec25e844b088200f4200841701ce1bcc191809701da0442073c0e7156a1c1445d8b7b12ea0d844f58a9b0c06273c58e8a06826314ec29e8b05025a031422d803102a2130c64a40c5897a0312061c0c30e5104ae0d185170255041e7ad88b915aa19bc69081ee8187005400e8dcd052215b42a2875b0d661ba403081eb0de20eac37a822504ee07543ba84df0682007c16986e70946030c19288f1087e087c4d28a8513d22ab432d8a35061a26c2061c51709d2025c06180e793d22ab432d8a35184a2192061cab501ce00f42238401020d00760a28009802a1d6c3748061002a00742d585ad001604c43598d5d018607444d185450aee00240a341d187de3bb473789ab024a0174148842f0869002600e80c301721ba400a806102620fbc2d585ad00161acc2bb81eb161a15146e689a30522067c00486e705b20742123c2470dcd092e01e821883d718540a14131803a169c03080c31d6e02e455d8535012a1bd468f40c3803a030c2d585ad0bb5030e2d5801d0b5a002c3948015025e39bc1d5833908b61d6c138401d8b5a16ac03086e90262007445285ab0b5a175200ec0c300c22aec3748577002a00742a289a30eb6051a0e8c4a303a21c1451741d1918621fc29f4147945e19bc69086db150d007600a875b018613ac0308abb0b4e1ba404b86f51e123d6c73f801c818716b42d580610dd2030c098c3d707e601a47d940c38b5a16ac7bd80c30e5104ae31d83230221030e4d180c2820f33643c340e79e6a22ec5bd872112ea1c6c30187c6818716ac030824b078213ac0a38c0c81070a540f540279e123d6c00ec8c316ee074200ac0150b3601845a8850f003a02446f7401d802a01846f286e9026200545b78060802b005403086e901060fcc1f7802701861bc420980b90996023c08384cd072201bc09584a90a7a205404a854509b6039c46c801d007d0e4600589390d760e446e644cd80c2020c1f983ef004e104c00a80c3099a041e21786868187009c030808307de00542d385ab0b5a030c05c800b0d7a1bd40838e351a3e025429c812500ba34ec217c25304a2314a083cdcd0a66067c69d40c38b5a16ac030808307e60f5c37480690bc5009e37986f5020e1ba404180c30de20f5c03083f3002a104c2658f8d011e0fbc2b186890d76002c0ac812b095214f4118854509b62364217803d0b22009c31f4563820e020c0618413002a158c31a89390f1a373231ac6e9010601841f980c30de2005420984cb1f1a0fbc0ac812b095214f4118854509c21e122b1c06107de206c71a805d00c20fbc1f9801506ea250400585371309041e374808307ae01841f980c3002a104c2658f8d07de041c266865517a21c42266c9ff1e62174a265c6a10d05030e37a808307ae01841f980150b56104c2d6800b0d421ba42d384cd0de23e34380810711722b5435e80c307421c445e884cb0caa37342998e2289970f5c1f9870111722b5406188bb16f2311c1eb8bd11d4e06ac60b81bd0ac60a4c26581d50b21132e1f7828d04ee086451684ca8ac7273c33189ca820f28745108e83142d030e42581070186198c40644cd80c200542d584130b5a002c35e89351c69132e21d84e689533fec2e9442f9e7622ec5bc8d590bc23ddc38f860288271ba4030808307e604c61eb842e820f1c0445d88b916f22b542ee80c3899a2782041c01500c21ba43a081310a8a37342b586f101862aec04180b909d21404083808f0eea067c00e84130d760e42209c4cb083a104a00ec0b9038a0d2c629801d068212a43808a85143e2ab44d88a05146a23444c744a9917622e45ae8ad5131e19bc0f7c9bd1441067e00f8daa820f1a844498be08107030c00a87410262020c2b180692049020e2b580150dd21a844498875010607bc466833b11ee13740068eef0356)))) (q (q (ReplayFast.packedGroup 6 0x24644a88a871442281c51b857d0b02040c0d1425584921bc400a81ef011e002412b852d0e0222ec5a08b5d16b61b5c394863d0dea259c4af80e71c1a15544c78e771f72155438088b9174a37a4461887f11822bb445d8b5d16f2227c59382551ee609b644f8b6b027a08ec38f868484ab0d1c7188c0512ca1e9a073c4ef0e0222e45d28de911761b5c5a08b5b11822bb45d888c31552264c5438a21152620f450389771a82085c5938781157e211c073801d03f63084200840d088a1104293803d139e0bac0d840e791762d045ad82e701cd09260f780f0848b1c0445d8b79152619744c98b4116b6230c43f8c9309aa0f9c04b8b2b096a17140bf818b031a1e644d98529139e0c545d4423f8cba19c464542338e0222ec5a08b5b1cee1e6411f823b1829087e1d88770842f160474941fb8b0213c406a85fd03f62b0a104c7db038107ee1f083d4828b1c0445c8ba51bd222ec5a08b5b15aa23045768a7f12fa28540a284f318422c9c47340e786f6039a03dc5810f022afc41a807b192616dc8008d5a83df00540e8c6a100e209b403441a385ce1c2446088b915da2b546b38c7c833f258c76e4169881a103c57b84f481cf22ec4628b410f16350473c80e6820f0d141dc8233065d03ce3cf87bb0e0a22ec5bd8b41008e154c5e68d850156069c5ed40e78c32152c57083450771005600480150de2015a00ac5ad0b5600540058e0b0b4e3afc004857719a21bc447b8d5f135e00ae03a800910d6002c4158821004200ac03180c50eb60032062c701188a22ec46088b91186324c5a08aed174a21fc696846509aa13d42798c1f1b3a16fc06b840f0272021406281e1000d00ae03a800b006220ac410802100560b9c55c8bcd1176230445c88c316822bb45d2887f019613d45e784f31b3a351c2de8c0507ae34b42328ccf081e128c2228143001a031400383ed03c23552062c0d5081e103406b8ac30e02230457688bb1682350406286910bf5005637486f5002a1a842d3889502d2005435085a70de230bc0cf857716521d6c1d88257003a155438f892f143227bc38088bb1172230c5a08ba510fe135427984f5183e16fc20780d71dbd00765548993153624644a88a21140e1c0445d88c11172230c0798b4115da2b545d2887f083e13cc27a8b27081a2bdc06a80d701ce0c1c13184af03460a9400e870111722e94279840d11822bb459384f5018a041a0d1ca071232264c4f582e11b6e0b1c3cc832b03661f1a0cfc0090aee169c00a86a10de230bc3b886f5028d05a600480150d4240320a3d00d112a21543618257028e1b5c0958029081e103438088bb1172230c5a08ad510fe2d6c7f88168828f285449789651432288480b89ef157222ec4618147168221fc2078409019630142de878108ca160a0b4cc7d02a31c7c5034145805229fc4fd840f081a31f2095c1470e0103c6004900c802b04ac3ab8f090b4e073c095875b0029039e54d8a87140e103c2de85c3183e035c2ab8084802b0054004812b04ae15dc0988ac70762039c4a48a81152e1d2438088bb1172230c5a08ba510fe135427a84f30b7e03c4207815b1dbd039e38088bb118222e44618aed174a21fc27a84f31fe22d045ad871b0dea2a6c0738a06803b155c61a84d4802b169c0e787291e121c04098800902561afc3ad85a707420ec42bb88b9174a13cc20081450b2615dc45c8ba509e6100400e84f511762d045ad88c310fe0ec43088b6902a2279c2e4871b13ca00542aa8a8d139236dc17a83b5199a14120a8cb1f158905160a28a9f0e9225820a2cb0f0e3622e45d284f31bd213d4461887f04ae2aa45218db1096210142e1815b0df23f9c0424131801222f2095c12b0ea61ca409581510de2050c098814500d104c62d5813082a33c242d386f10aee08243804131826201a20a3c8b9174a13cc44a41458d660eac0978b93067209946b284c30dce007c2388e6e8263002409783fd0b9904ae3b8800904d1041e38088c310fe22e45d28c1f01ae035455f87b7041e02ac205846507d9039e593816915bd031620680d701aa308c1838667036a3052030c40f16822e545f380d5060e2afc3d681b31ab62b8473d85bc804f0d04774401d8c3a246a00ac8b9174a22ec5bc8a5d002a18740f68d0709e500565408a7d13be24944e24009802a1d6400a875b01ce005400486a90ada200400e80c5004e018403382450c9a24546294061804e018400a80090d521ba40f580e71b9a15b44008107003a3e7a013c0c500c2005400486a90dd207ac0738dcd0ada2004083801d070e21d4341802702a200c427084dd088d03160738dcd002a0024354856d100200743a086e900c207ac062812b00ce37c43788f8d0dea2e3432681f3156a24541208705118a1e2c4c28325042e09547b7412b80121ba4030801503d61d0400e80e7018a1aa46e6856d10023e7c083c4bd08ae2272073c009159200743a08b3311ee3c140048741018b10dc00a401d80c200540048387003a15b4062401d80c2007400a87410a7a002435486a100da3d341c384e7095a200402e82910869007600a806100120e1c00e80c5900227da00ec6e300d1002600a875b003a039c2b68dcd0ad600242708729004f01843748d650dea32b4480841b0576071409781a3064e00ac0168ada80131bd4374800900c2007455d86f3020e) (ReplayFast.packedGroup 6 0x18407980150006062422b81dc8007018407980150dea000c10184570a8604bc46a400380c2005403e874d0006115c19a8652800701f41d6839d06f2002407980610de20edc47b8dfb0016382c03a869d1abe00ac41080211056034455c82e70afa051c46088b9179a2bb456a82490d22000a068c3ad11ee00241db839d0d3a2ae445d8b4101960f5c1738379118a1e2c73c88b915aa2f34005882b00422084361814317b2095c6dd8d2480fb018403e86bb09fe2b2400f81a11b1101f600a887900c225b400480f30de221ac47b8dfb1c1601d420e88210042357c415802b0b0215f408286890d52259c0068701117623046498b4115da0f5c26a8d671866025c03e85d901a2018c0748edb0cc219ec4db8363057617ac31c83110715034638088c115da30cc6b388bb1682135464980d10316027c59888b281a31c044608aed1ace326c6e988b915aa15f42c080d104920dfc03d407d801221ac64987011182326c6e988bb168213545ae88f71a4a0c0403e8e9706ae00a2082c96d11ee335c1148e851e0206842ba40e985c203a203ec00910d61c0445d8b5d11ee0ca469283011dde04f4106873280c33c2437a8729039e002403086f1117a041403e875b11bd01f600480610de2005445e8105073a21e41d880f31286063c03e8363158a0cdc0938e07039608ba03ec5550e0222ec46088b911862d045ae8aed15aa2e9443f871b16c213543c38be3004a07bc03e8a010152028406282e1042e134427885f90bfa1a440f18d830cd60d64399418f8aaa1b0c5b48701149a22ec46088b916f22d045ae8ba509aa1c6c691873303de2804546813f042e1ff45b583e9047618da082c951150e2a8c54d81050d3104c63ce87990ef6087c06a8e0281d31c1445d8b411b6e230c43f8d77031e134a030cf090dea1ca40e787bd04be1bc409881a301d21cd41738705117622e44618b41174a21fc012806112861554065821700fa1c6c54b81ef05ce2f3404b870511762d045ad88b915aa230457688a113ca08e417385d9157e1ea43c0820f11521a8c6b38c330ef6035459882cb07da077c22e89c9039232b2030caa315360184146418383ca0b1a001c2e70e0a22ec5a088c50f1639e445c8ba5042e07bc5ad8ad516f62afc3db8c7715fe000c00280ab1cd6360a030c2e70e0a22e45d28a871326009445d8b41002a213c1bc806103061352030c2e70e0a22ec5a088c50f1639e445c8ba503de085c4608aed0d362afc3db8b5b15aa31dc57f80031ace018405540e9834603a43de41a3980e28da074c7870a5a0b9c38288b9174a009407482e70e0a22ec5a08b5b118a1e2c461887f11722e9456a88c115da2d7459389430aaa032c5e6871b13122a344508d411c620f9c00981a3047f39e412b41a385ce1c1445d8b4116ba15547188d4113122f3445c8ba5042e2b544608aed11860dfc6cf86370fbe027c0d140e985ce1c1445c8ba5004a22ec5a08b5b118a1e2c4608aed16f21e1c194801513262a1c5518a9303de085c32e869b157e098c11f823313d60a3407483791cf20ee462b82350cbe3052074c06f10922a8c4c980e9048a15146ad853d0a7608c409388b6851b03cc698425796ba2d046a08e310efe1eec1648aff01aa02aa124cd6718ed041638d8105140d018638288b9174a07bc10b88bb16822d6c462878b118621fc56a88c115da2dec6db82550c8201840f182c51cd635e2030cb4116b617f4278806083df103c0f7423983ca0dfc16341058e02230464d868b1afa22e45d28aed164e359c56f8d0311762d045ad821703ca2bdc55f84f50fb601ec32b8ead196604120c1c545030500a66be8b5b0d9e1b3473d854a804b00a401284f71275087e131877301aa23ca0f7c57d09e5051e1d68f6c81e71ba40f780f30de62252095c0710839040e50a89fb06f628aa079c0f3185e1a8478440f38de2002400a852d03de023c081900d028e1d6c37a86d701e6383438f875b0dea27bc5058ab911762d0406583d70e3636ec50d40f389de095c4c9891912a22a1c5108a07146e0b9c1bd8705117622e44628b410faa2b545d2878b16be335416482171cf2078c06a8307025615f4131879f01e61f2c3cc808b8116041a0a3c009002a1bc40f7900d0206023c36b81470d7a1bd4419821f04ae1c0445d88c111722d045ae87f115da2b545d28de91c1a155406584d50e3e0f5c04b8b2712ca27bc2f787750bd6085c02e865500be1ccc40f834104720b6417082bb13a908e6399834113de095c39a81ad14160e4c1d08aff1fa226844dd8199052632ba0d6c1ab076220240e481ac843f1af42ec84ef04ae2aa44c9891912a22a1c5108a070e02230445c8c9b15da2b545d28217043e28dc00e83a10afa2afc12482770472359c598807a84ef0bac17082ed139e27ac4ce89b2847315f450389511232264c12b825509e2034c2fe8bfd136607544e7828d133a01744f587c7026a08e212acc210bee0b2a124c1ab0bde17b41eb8655192616dc5f88d5a84730cac1a482c703c635e20a3c1ef0e51040e37881ef09de002412b87350a5a092412a86c30eb61bd4394863d028e1b5c08181fb9c1a3ee44c3870111762d0406583e907ce155426a88b9174a37a42c0857d16b6230c43f8ad511822bb45ae871f1c6225944f782390f020b9c04f8847034707ec26841039326)) (q (ReplayFast.packedGroup 6 0xa7431788b5023a3a3401681c90356142c28b80ff0a3a1484064831b007a037409c862f098603cc095413981c22bac7cc8701117622e45bc8ba509ea012c67b85ff1e5104ae0e4844507ae0dcc23d847902560a74373821d04e607ca095cce515d63e647ac8c9313b204864b5854714f1047608e821d07a20b440f9411d80e201b4149821d009e0f4208bc31b007a22bc2248447033211cc083ce8d1dca0172079c0df063600f4079821d1cba04ac0f940f3880203241e78b911f323084070407f863600f415d807f0796087203fc31b057a0aec1a5803d040a041c5c888af0a3a01fc37881ed0c0a182407980db0eee12e43b3844508f610d2083c31b020b0f3415d407f86360aec1b6836300fe0dbc01e810d05aa07cc1398aef0e5103ce18d803d005a00bc5d483c9043903c618d82bb15620d8c67340db81b6065c5d440e987e62532030c0611561039e312808f8a2a31ca03ec0c1063214646e4811680f71bac376871480eb09a465240638dda29aa030c5b509de29ec2bd854918f500ae4f6847f136a203c4138a3a804305740ad82c8803b000c7ac40158c262672006ca5910a22a52004cab9167a32ea001c0030eaa0054004800d11263e32006c009155a3eec00480150d420622004c015001201c4449801c80131bd4001875d0eb2005400686f119de002400187590eba0034296859b011e1bcc2da87350042254c4c3871f05ce1c1445c8ba515aa230457685b50e6a23d4497896514222864593802b058e0b245fa81e501ae103462784f28057286403282e70e0a23045768a1111722e944b288f5125e2c9c3f888bb16f62d745bc85b50e6a0e041bf8abf04c6313c3c784f5179e13cc7f5893d183e00e406a82c508021474183802b1f72309c4dd8dfd133a0f5c4ea818706a62d5423088fb036601ea015cb6b113e08cc74b81b50abe1e62010ca07153629a451b8a57132624644a88a210e020dec17388bb118222e44628b410faa326c5768ad5174a1e2c73c8d93059207940f180d701aa0c1c2798c4f105212146b3802b08ce11a45bf400d80121a84378887511ee21ac005807500c637ec41588210042003417386f302da3afc46088b9118a2bb456a8ba50f162c9c03e86630cd2061c397869f01160de41c08061157e1a241078b3101e1022e5fa83b90d8e359a03ec8c115da22e45d28b2715aa326c45d8b4105ce000c2da8e7300fa0de41c0806104c61a244248e19166239ec259407d918a1e2c45c8ad511762d045ff82c7181e0b240f180d701aa2afc6c2807b8aba2b82030c0030b3637041148cd6802b00547844025838e2c5200ac6f30e52000c3ae8025002a0184378807b152e01f437a85e480fb00245288a6300061d6454f8701118a1e2c45c8ad511822bb445d8b7b0eba28c4240808b16d219ac334872d0e5e2f3434f80e900fa039a078cd6707d903a604b8a310a0e118409c89ad13ca0fec18a8d128117298c04580e78dea2802045c00914a21c0445c8ad51182326c45d8b5d168212040378c311ce62624488873306ae0d5403e8e7b07ba1b4c1d98bf480fb26244a489110f3218dc06b8e1280f71c6c0124061804a005443a8852804b000c3ac875d0de21bcc5548aa315361a2c38088c115da28dc45c8ba515aa29a465a89511232264c00185b50a5a22642fd840d081e1a6c0b48c7707021ce200ac7290006166c0e840038dd21bcc0018f8d000601840798015003b1aec3a740158dea000c44a80f30006009403e801d002a0e8c782401580120184001807d004a007400a80f30de2403436b8e0d0e3e15543ad86f1011e0ec4004892f12ca27bc63f8a1d0e02056445d88c11172324c5a08aed15aa0f5c244809700f61a2467185eb106634a47e88121032a26ec0be834b019220c44ea407b8aaa324c1eb892f11ea17646198d6701d227542f781c91d61007600a80f30de2023c004900d0dae0ec42ec8a0711ee0f0c3ad827700f62a1c38088b9174a07bc56a88c115da281c48c89931ace00745fa407b8dae1c0445c8ad5140e095406480d31366065c6f8817c803b2aa438088c115da359c54388b9174a07bc64d8a071442254448c899307122cc403d801c804b018403e8009000600542968895201a022c04786d701ce2a1c51b8a21140e0b9c01240e78e3e285480b8a0b13de0b9c55c88bb11822d045ae87f101960f5c2f58dbb0bde19540d6408b80c2000c03e80f30d6a1dc4306873680fb1bd400188950de20024030852d0e6a03cc31e800300fa1d6c38088bb168203c41d88b2901161c7c00480030e021b5c4608aed002a023c030863d0a5a2aa4503810312be259c07341038d223002045ca21202e135450b870111762d745bc898f143a04fc136407d912a1b5c806807d10aa4034081802505ce0542012c705117622e44628b410faa2b545d2878b16b6054401281ef042e0dec66a86191cf20b240f281e3157e03543e4808b1b0501f603e89fa8207285447a892f12ca288480b89ef18fe285c1738ab902b22f3445d88b91186324c5ae8ba510fe0fa471881ef020a040c1bf8abf04c62b841198d471d2e07ea082c13d17b1040e50a88f512ca288480b89ef142e2ae417388bb117223145e68b4115aa1e2c11f40d18a8a328203ec70111722b5453f8a2b02060514173818280570b2406a877d02621f2c08e81068007) (q (ReplayFast.packedGroup 6 0x19dc26286e683db1be45048aaf0eca28e41738ab10c2e1a9c0f685cf0b96174436e84bf098e1934325870511762d040fc8b330a7a08b40ba822700b907e653d89271b76138c52c800d1d7907b61028ab10c2e1a9c373867904061c7c51181ed041632920f6cab1155e081435386170dce1d9451c86f914120b9c37b86790e0a22ec38f8a2304062dec103817503da065411586b918c2031c20c89ed03f20d4c68842078cf2080c8058ca4840b1b7c14c86a7040a192c62c8ca4840b0a540ba86b71949080e2c48ca483f7067428e8442806300c453a41f9849610420fbc241054107762878d9483a7373458641d18c522e320e7cb3f0bb906b603883ae82371a4408d41a3993a321a0cfc24d0545065e2a38b48832b185c47741759df6000c09b871d11ed046e461887f0b7a16fc45d87d702ea2afc25787c90fbe046c2268530832719f461b418f87060b2439e80c90aee2cec20084fc83132a1c376812a829b146401e8321029a01bc0368e3f0dca07cc4204187994a3d646e686a7066504ae0958a68815f02bc52c4183929629e20bec7830e0105b60018a2902bb1d6c53a415192f2000c4cb41478a2237ba0a2c87b10be307a095c9b3146e04ac5034117822e2a2451c8a09156229ac4da8a2318da1ec20a1cd2b156104ae4828ab0823f1c6453d41179afe0e347df4115929e296a086ca4307ce2a4a083c9f9070628a2080ce1d12b60ce207fc719146d03ce51c89ed1d322ac2078c343104a2f7206ecfed00b9036e1eb88b10197146442c40bb8cca2eaa057c555156101fe26785191c422efa03bc5df0d9e3b2c11a81f71d8101964b58a79150e151c52b40318e3a2aa2017c179027d005601e831b01e2002c14e8b23116a1ddc0cb801504a2090c12781c7040e04541d18517199200bc3038431138100be22286d90c9a3d6200ac03d00160a7418d8b23116a005402e802f063602bc06d401580b2016c26181d307e219fc15a84448017037418d800b01622ea41e6831b001602c415d400b80160c6c01e861d01e201ac03388c71cda000c77e400b8636002c04b82bb0016025c06e831b079a2ea2005c0dd007a0c6c005817f021a02c400a85170a42142c28e8065006233947cc8aeb0e02047c45d88c111722d0457688d3174a13540fc85550b722ac4507804b096e2e1a032c0150a2e14742908003165201945568a570e022eb40904065965201dc38088bb168204840c9806480ef1c7453b400b802a142c28b851d0a42002c20080cb000633947cc80e115d61c0445d88b916822e9426a84f30aaa3cb2005c01500fe02c405d80ff001601c428585170a3a148401e80f300ee013c37a80310ecd01fe00a850b0a2e147429080f300fd02ee06e831b017606645d440ff81ba00f418d8197021a01b400a850b0a2e147429080f300ee22d402782b7073e25ea03bc0f304f20a74065800319ca3e645758701023e22ec460840b1682326c1eb84d5088a07e42aa84a3141e1b42027c31b007a0be2005c0150a16145c28e8521063600f403b80b1001604040838293009e03ce01a80ca809f002c09f821d009e201c13580f309861b9c23d844481e7032c0cf88790e52188c3274077802a142c28b851d0a4201dc065cb2902861c0445d81451682048469e4077800632da018c31b053a00bc420401581ba0c6c01e8113177a04ac2218097017e02c40bf80f301fe375c0188015019601dc01a8116802b00c406e803d0636044c05f861d002a2392065c0cb022f38fc223826708e6148c02e403181ba00f418d8113016200c2065c631019503fe07980dd082a051c01e831b01ba044c05f809702562ef408b800300ee00d40a8829700ba12e422583d701fd05460a380dd007a2ef418d8113017e01dc01a80b1005e08720a3c12b007a187420b8449097201740e282971169045e03880dd08860c6c01e81470c621bbc08b414781ba110c0bf803d0636044c05f8097177a032e0658b2902861c0445d88b9028a2d045d28121148e292427881fe8287295453b8a671c0a04842bc8e4881e70374221817f007a0c6c08980bf012e2ef42bb8143092618743188035165203cc0a2c8bb11862d0443f81210b7e25ac52b414381ba00f418d8113016200c401e80dd0886065c5de813f007a0c6c06e8113016202fc46386f70df6050c31880351d0d050e5cd88e4827f16c400185b282570c6c05d8199115d037606f80dc81ff33942058f9881bb1e240a180ff025618c401a80dd01920c6c01e813f115d050e06e80bf09d22c3423c834a827f05fc0ce80cb9652032c5238a5514922b440c040cb9652032c53b8a671c0a15e463c81808197032c71c8a6881971c04461887f11722e9445d8b41184206042008a7912d6032c67e85c4806b000c01a41218242135209cc701155904ae3c4807e822f07cc1e7821c81ff037418d803d0c3a03c45ac8973082e1e2408b40f183da0a4c10e40dd81fe0374078831b057604761b1901481bb1bc407f831b05760374001803d063603fc080850b0a2e147429080c906820d8c3ad80f3117622e45ae8ba5023a29a4543818114f104764b5898e81e71c0453b871d1559037618d80ff0a16147429080c901ba0b041b180f282031b843148b9a81e72bac7cc870111722e94673804a81bb0324290851d0a1603740d581c902710376080831b007a) (ReplayFast.packedGroup 6 0x5363b0814c8243133c09040b58e6a02d209cc00306bd04a6001861e8247000c669411b80062762078c2db01e1043e2aa817c81d3061c7a740d9818a0362024c0030091019e0918066818b04a403340b38166019a048c09100cd021e0438066805300a402880bd8de63292014c0c514d2049455680bd1366014453c867515522a6c6948655027222ec46088b91682326c56a872315622e942c3811b140e0bb460f80d30346162c27b8a4301d226cc0698951026a043c1658a570bee00a208dc05114f21c8c37a8ab0821f15c40ee40e98eba28da062c051034a049453480bd136604e445c8ba5194a307c44c40bd94d219d45548125155a2a6c0288a791a52043c54381a503e203a41d88199018a1c045348a9b1326246445c8ba503fe161c0c08fe9081a032457b80bc818b2a1c4c989511232295c03280c4817b230c43f88c10fe202f428b83f301862b6c08884ed139e00cc16c8545065a080436485bc81d307c40928aad021e01440d28a870cea29e45348aa91536264c4a889191a5204d432a863d146e0b9c38488b915aa2e9439181ff0b0e06047f48217081a31f408d851701d1046e5438a7911722e940ff840d0b0e230464d88bb1682264c4a88a5700ca046c01441f1940e01440cdc6f51949043e0288a79024a2ab433a867d1a52043c0288a790e461d74558410f833604d432a810f017a3aba087ca3715521c8c558889914d22a6c38088b9174a161c462878b15aa23045768c9b11762d0452b85b501de264c4a8891905ce07c401486910f52098c3c987cd0322043c12a8ba50b0e0354278835d000a17f4162852f07760ef411b8d84821f0b9c54d870111722e9446087f114ae03bc5348993123213d45e78fe909e6032401c851d080205a461389cf007a37f408783d719e907c62c58e92834b29e4543857914d1023e313808e82d7163c558412f979e28f2092c6e900a23292057c0af151103b62aa8bd4818f0494033405180a2081204ac67d0b12089c13440518cfa01441348dcd044e03b2028c0c70aee01446948127000604bc2cb859d0b3205d411581131e0e05ac5578a6b1eea019c6fb809482d7031c097859d0b3234a40938175045619ec2e68e451e0e044c2cb80510aee1c644f58aad184a03946fb8a68825f000c33a876681db031c69481270cfa37342a08d7b0c8e0cfc19e8f0702f62d9c27d813e818f34a409382191102019c00f81550349014669481270cfa031c32385430cfa031c3228d29024e19ec6b285cd0006202c0ba8b6500a217a424d850d1c762c647e481f10626179c30586fc818f0e1461d40518006014433d8d291aca1614063815505760b3c0d640db825e019a065c38f04221cf203ec0030ed9010e05f8319008601f406586ed11120fd47158b2d0579032e06d83190a32316c0b580cb1c9603b2150c0bf1f810a766ef8c510c950a5616e8c4a8527077c16e8dec80632aa4640800300610a466e684e309ce3bb41f78572851b0c5c28c80bf1c823dc443982bc84fb2da438c8aa504fa2aaa095c12b150d09f6522827d15390a0600e826c828b05142e1426d9a3a09b455142778e3a281a0cbca8914b229ec0cb89b484e70a044da426d8e4e29e2135c6bb0d7a05d2072c09500cd00b6072802c84cf0f2c373425f80061c644e8425787a2095c120833684af0a841328336849b168412642518cea352a126c5a302e9092635586ad02e9091634786730d9906b603781ac837f0b740df423f8d260f7c57041bf98922e9c57c413b96d62e0c7274113874a35ca06dc519063202fc089405b94b21d8c3b08a8915561bac37680e714d6296428c8a4501b6016c2a284e7016622c206dca9d081212c441f80db0845016e52c831f01de291454e88cf115a21ec1d884b10d86255466d8aa500b606fc5358e71187e171453d85770b0215f40bf813b152a1c7c51181d906ca0c0c33e8d1a8277198c3998be902762e3a0dfc71d14f606fc673405b94b21bb40218a9d148a22b466d8aa50a320c7c43d84b114d639c461f85c514f615dc0bf8f7d03b2016c77f8e55073625b2119cceb147101de632866700ed08be3aa8ca482e70cf419b8173075d08b62e38e3e844f144410584e7016f02dc033421f89c6139c1f78da71c8a0ce210ccb0500cd083602b8ca48417331475d4207818215c4273420580063d2c0018ce68407292438e8a5683f3153c52d41ed873605d2058c0b100cd03764da8a0914d60bb40698df4817301ac23d847d1d6e019a034c0b900cf019c034406b861e34d474680dc80d301ac0348174832b1d74652401583da2a2437c8a09155e2ac43b580150caa19d440086790dee080c0ca88bb0e0a0bb47ba800b1369065630b829d03f22ac45a08b5d0e3a29ec0ca8a59015e1354399809719ce0d041a58127067a27b447088b5069d06565358617053a07e437c8a091b9a206c4da82ed01a61c1445c8ad5040a081c273842d059607540ca4207816e22c2102cb9908fe1c7c1bc820484072a54557870111762de45a0871d14f6080c6e685dd07ae14aa101c00d1e3900560f6820303aa0a7435386170dce1be45048aaf0dee192c535848f1ad200544da82ed01a63b32102cedb1445080e14e86a70c2e1b9c0fc819509221324326843308562c8c10c8dbb061e23820fcc6a70cee1b9c235864a83db185c353820503da))))) (q (q (q (ReplayFast.packedGroup 6 0x1e0018015004a001c5584025800600d41288032800f001c00a802500f2015c14082911b9901e6001807d0ecd009600180330ece162438d8247154a0bc412781231bb5001e001801501a20094557800713da1a5c2c4823e800f000c00a8025000e2aba012c0030066009402b400780f2000c0038a59052a3df2003c00300f21d9454483b11412005454e80d10bb2151448e89550a5a0544267871f0e0a35dc51188bb118222e44618b41027e2e9443f8247056a147c5dc817502b20e6c4b685770a6609ec2de85bf01ba19445358f1d1cf603bc11081ef179e34b40038d45158606cc0d4407980060a94361801501a21514296815114720d4c03c8a5900ae2abc0d78a890b121a041594079800628242b68025162a00cc0d5890d155d005600180d10a5a054400a8079155e045c544876f0d860a7c0d780e914b106be4f68ab11472255438288bb16f62f6407941178006282400a80790a5a05444aa891d0a8a17640688a39155e16241188ab10aca29640e589ed04de27440d78a45022e0d4c12382b396fe0f5c42d41af86a61c1c45d8969121a2d045bd80a9035e0f8c64983d9056509be001856514b2005403c8aaf0b1203442a28613038e091c2f983d716fd01e6001803300f201f62c481c704de0a0203cc0030066189c03e8075004b37342b68024802b000c00a829f0066189c03c8074853f000c55781cb01a22ac43b3860d0d2e08fe6e6870511762d0412385eb07ae3c720e5c0030b12072c11f82f0802b000c00a8033053e1d9c0018589156231bc6ed429f802a1d940018033046e3df414a861b039a08fc6b142959b9a15b41b28b1504860a4e06d833c802b000c30980151b9a15b42b286eb038e2c543b34291838e09be02882f0802b09a4001861314b209bc00a8f5884df000c55785450ece324c2c483d70ee90946313803481a30344123c003047f01447ac40d18006091c4f6825105e2071c6e68269155e08fc06885ea84a300cc4e882f5155d091e16c8003052209bc0e581c90b1200cc3b38237048e094400f84790bd509be13782c08523000c1488aaf087200ca148c003052207244e882ff016226d2148c2d9057209be00f82f084a3091c6b2801f1d1a355c178424785b20aea068c6ff00060bd44e880d114b237342b281c70ece1a0417842378c1a00d2119c12d1605089630b8034841b36dc71e41dd86b6156c39941bd873209bc0b9c4551db504fe5a08db6807f00fc178413b9b5a04fc29d41398a8a13b208bc611006901ee0a980e480c31594096859d0a79010e05984e8807f071c02e80c70ba500ce021820d008600fc4f686eb00ea14540308a3900f618ac55886ef0065042e08983a702e900ce1a98a95153a27440de8a090d5e39a440283d70fe22bb41498d0b00661004223407b80c200fc11b89ec80c32ac401f876115561bac38f86ef1e5500fe37586ed008600fc652805b8632015c0e980bf174638aa01fca6b00b628e44e886ef14120b8c54e81df152a010c03d8a89123a255401f89b5031a034c03080570a2a2ac408b810b155604e425184c3097a359409d8379059a204c5bb887f0852225c2e2413b9b120cdc19c8291044a04b40ba41398c56015c28a8e271c7e11241f78071035a0b3c24e8d65053e05cc1238dcc8217034c17181df050a198c745813b111e22ac41181bb0d220772030c9b514d6282451c80611511016e02d8ab10502329409c8ce680b7016c5588ce70cb201d202dca6b06262a5454e89d1008601ec4da86ef14120ba406981df00b614543b08aab1562325c3318e8b11062dac2ee81ab07ae0ae4271856b1d19016e53580d300ae15ec0854043948a274402189b50dda1bac54e86ef0649010e37689d10dde282403a8519008627b402d8ab1046606f43b08a3906a61abc4028aed1cd20f5c27180e9153a077c7a44233850201d402d8a950ec228e43778a09008627b44e886ed156229ac52286eb0cea094454e81ab1246077c20482ef0d5d016e03d86ef141201d402189ed13a20b7428c86ed151229145358aab050212c402d8a39050a1bac54e81df08120a5454a8125046617c417883d70af62482119c9d114720a140d5892303fa19343f78689115a08ca02dc6ef00ea133c0218aab15623df419486eb00b63caa177c64d19f2201212ec0bf04b90a560ef82dd037a0a543f6407b8e1a01ec1778ca5016609a2177cca51bde09a203dc76305de1bbc03d432b84d2325a192ca6b0d822822177c6eb041a1d8c3af823713da32941ff8056846f274451c82ef15562a545588663199508363758281024a08dc10643238c9a194424c8458864302c4072414594d615ec0a2431f941e2a6a18dc31b0b9a14f42a0849702e90c6e0968b0684bb0af40e58b67057508d636686d3046a09743bc430d8b0a11542b5830381b61502180c6670bbd0be61fc84e885ab1a4422742d384ea3f7a168c3051c550b3e24d84950a750ad60018f20854701ac1a581550ae909ee2d485a502e9038e2de85bf08c6038a12ac68f0d8a226c3cb423f8c2600d211bc625171908462a4857918f209ea05cca2101723d3a102c1491d69063e346818e84032e9410b41f1891a097413141dd997a38545f2419992962882052c55f0149061e04b80e48173000c4a5408b8bbe17740db823e80f302e470b407780f2022a023c04700ed) (ReplayFast.packedGroup 6 0x3a3409181750976175c2a2831107ee049404b8bcd19c9049616081111c6e3bcc19e41239d1a08cc7a740f5803a0c440ce851d01e23a3408b8f4e803b16642ce817501ea0074558872514420d8c1cc873a822f0e6419b826507a1042e0798a0681d303a4175810b13f20bac00181d6821703a4175827681eb1c6400640f38e3a27e40018e0e81e313042b385d681d3002c4e7825f00161c744e140dd92a2037438c895481bb000c38e893e81a3253410540af818e039204ac0b912961cac53c408f8e3a17e4538407f818a0ce203ec55d1a7d004603a80111bb200ea011c0750022008c3d3407580ea0df40a8407980ce017203ac71d132501ce2008c2080c702fc60581c51d5d015e38c8014808706ac777403380e616fa015c39b133500366738f21194a00340198043025200ac2c4404180a21f8c01ac229067900ce6528569024e0d9c18d402b86ca048a006c02b14b237746528f2119ce0ec400a8aaf15121d9c0578033006a01043808c93117600345a081eb09aa025c00a8767194a010c09485750986015c124839b025a2a3c4b640578dce099c1e280db0671010e22a8e4502460172020c0071772147c0948ec308aa0e6c76d403587623c846528ddd0056296454480150ece02bc0198aaf19260f5c01a82370bd500d601580af14b200545578a890e0222ec5a084d5012e3c846738ca500b23bfc50483670ece1b0c4aa8997152a00d44f68fb50b0900d638088bb16f214242ef872f121900ce00a8aaf123a25544cb865500a2200454a8135182a324c08783e90476244c0db8042805713946524025861e2e7200ac01506562ac200ac033004a2ac40158aab011e2a5433180150ec628e401a86ef14120b6c152851b194a37bc48f809707ae073c07940358066009400a851b13da0c5c03a8207006a30647a74035998a01741f78902804b01d4012822f002900ae3af8014804b00540128a9500560254140402b806600542b282f1038e089a012c015123e159428885d91bbe04a44d540158dd601d400a8281155600ac5448033153a1bb45358025152a189c092808f0bda17ac52281c707ae0fd402e8c99016e2ec4273887d000e01e2012cca5002a2aac5588663153a1bb4535807500562a2401284e309ce0f5c2ee888311162b545bb884319322914059803300ea1bbc504802b09c60fbc273809714d62a244da8429147201ac23f871f06f2087c511401580ea3d64652803300561d8451c8a89004a139c04b8041144626ac22a80b3136a063401a89ed0182005402e40358dde03c450440158dd60c5c377803500290106015802509ce010405989b4808300943778a090056139c04b80330ec228e45588a8905ca1bb453584290f822dec74c89ed0182200c18681d90ea233a2015c6eb00ae1d8402b83b100ea133c5df8515148a2a742048519008226d4544803303ea24744cb8aab050212c455886ef141200ac4f6821b152a198c651802500c615dc6998c6910ba21842ac855b16f2326c11a8b6a80c714ec22a806a80af01d428c805713da1bbc01540578eda2ac437780330c5a01d428a851900820c5c2918a89099e2efc52289b51472063454e821114f600942818a09050221145118e85061a34145b6402b953a26d450484cf0a06145403f8bbf148a098443b88230ffe1efc41d802b00ae28e43578ab08057102450489b505be2a24152803303ea24744aa899700c628e40c6842917f22fb46cc82ab00560efc1bf838100be2afc3fd8ae1051212ac4cf8ca880c710244da82df15120a943b08aab00c612c42118ab107ae0abc1a0834d144601e401284eb1b4e0c6a03cca8914f6050c73840579412015c2678515177e01e45224057941226d416f8057032d01e62778a9d136a0b7c20f84090a4a09843ff883b05621d84031c09715122aac2588423084e0f5c07a8145004a13aa021c70111762d046c6820d192500960038003004a09a403c851915562a54558866300c6221c2ee83d70085018e0018007152a0094555803304d201e4375828d13da146455886630aca373411886ef0a8a14b40a8887b115a233c47d8a39052e018c51c8a9d15122aac01981f50a8a2554277804f148a12c4068404f8c6200f40278071045901e600180251556001c54a82691562198c2b28a891b9a08c42b5803305021bbc50481f50a8a24744aa852d02a226d43758a9d0eda0ec418e82970dda29ac0698079148a18c415189ed05be01f443d88ad119e1ccc6ed81dd068208a476d80d1067a0de4257853708fe2b844a088110ff21a243fe82870d9d03462de86cd0da6160434881f11dc501f6443880f1a1e2daa03cc4b114821024348868f18d2160413187f7050e3024456885f17dd009613486eb0ada00943778dcd0aca00d600180330ec228e45448ab10c5a28243768a6b029a26d406982e5108a0634511880313da1f141bc80db1c3d00960018007153a1bbc0198dcd053215ac558862d141229143768a6b0e1e00544f680250a321d8451c82db0e36376c55283330d122cc417c8891012e2dec079402594d626d402082df01a608740ea85af1e910056316828d0082148a003c0070dde000c5578ab1000e03442a280150ece339c790851f17723b0c1d3812d12da0dc413d802f14b2061c5e6401580063d3c00180071eb215a42c4814f045214dc22b810b067d)) (q (ReplayFast.packedGroup 6 0x3b820e2c9c3000627420c8c04f0e3a241a0b0c1610aa2153c47f804e82c3241c524855d009d0546396802b14ee1c0c4608c9b02a223143c588b9174a2bb4524855f0aba241c0b08719194a00840e5804f0f5e0a0c34783bf0102048c3e68191183e1bcc0e241cb8bea050c05a86cd0906023a010c8c50f1622e456a838100420eea0e3c7591949029e0158a771492029c5a082f716f6135439882ae838b07e452341bf86ae40720dec2fb0e0623143c582850e620ee20d9c191077d06760ce830506c60e5c3b282568363016c3fd40b98172193a0d7c089059102e622b8174815317ec3d78c1c8143028405480b883530c444e94199809e04420cbc02b0e0229da0c4c743194905f64a58339068205f2035c9b707ea01aa0bfc6211b2d03660968e1d067201ec1bb4061825a03642e980031c3a0e6c030876b025a03642e980031c3a0e6c03083a702ee005407280b30e32062206cc0d902f605e41b881691b590366037897f02f603620b4c12d0672387422a807b00b905463488d42829f30cc07385f880571ba40158ca4825f04bc538414d86a2242205cc0b90091051e0408048828b30742f0407580ea08d206ec07501ba0952071c0dd00ea038a0a1c0dd00ea0b52045c07501ba022a023c075008d02ee03a80ba827701d406e8d6c826301d406e8ec8825701d41ae412980ea3b02093c07502d1049606e80750261048e06e8075189d047603a8bf4823701d43bc411781ba01d42a5411181ba01d43cb410b80ea244a082c0dd00ea31da07fc0dd00ea06c200bc07501ba005a07ac0dd00ea1362078c07501ba384a073c075060d021606e808481c3037403a8d8481bf037469c40c781ba1a4a05cc0dd0ee502d606e8075157d020603a80dd04c501a606e80750f01017e06e80750f3d016e06e807500bd015e03a877e80a701d43d0405180ea1e72027c07515c1012603a87988083037403a8ce2807f01d457b402b80561ba479b8014805700ac37586ed0092051c034802b0ebe1bac37680df2016012448f81470dd2005439280b900c205d41158f07007e11ec02e8253163e010201fc6eb0dda037c805804900c205d40a38f53037a0244080402b8dda1bac015804f0dd200fc00a86ef00b60142027c03f0dd21db437586ef0dda1ba4024802b007e013c3188015029a0142027c03f0dd61ba400a86ef111a1bb43758049009e373414086e91bba02e4114803f002a1bbc19980f5049214dc0b880e50166014638c812a809f00fc37586e9002a1bbc44686ed0dd60124015851509ce00fc14080e70dd2377405c8105049204b47af8100807f1bb4375804900560a0407386e91bba02e401f8761022100fe14086ed0dd60124015851500a200fc07386e9009e377405c8e45046636241cc817508ae0de402b80151b9a20645a786550e322a6c54981bf139d013e01f86ed0dd60124015851500a20a0402b86e9002a1bbc3b08c7101c22bac2bf80531b9a0a5c02782730e4a02e472282331b120de41cc874502ea203c1ba88d71ce9014e37486eb0dda012401580e705021d8408b403f8dda1bac024802b0a2a0144035803e80a315ac5ba403f8dd200ac7a786ed0dd601240738363178638dc149402b850200ac37686eb009201440408dcd00a604ec22a805d007e030405780c7005e174a01fc6ed0dd60124015805101023734029813b08aa0bc401f81cc810300ac02882f10dd2090c12782931e9d00ae37480ff050203c433c802b10323d3a015c0ff0502020412486890dd2005437686ef0dd61924545802b0e322a6c5348a43016a30f459840f181fe0a0404082490dda1bac02486e91b9a36b422a864901e201747838f4e81030a0407f86ed0dd60124082810b1b9a046c09d80810a75046e14080ff021633a437686eb0092377c386894c821719e4494864d1702090438586e6820b1bb4375804907ca0ccc49a8ce9024e150418d815301e103fe37486ed0dd6038457580ff04fa3c9207fc6eb0dd22bac37680e1002a3c2c02480570216041428c8273120a03fc08bcf4f02231bb4375804902221154660811b08f6024427541118dd21bb43758edb07320e6c0ba821308ae3422085c6e9002a15fc37686eb00921bbc2a2856b02161c9405c89cd1db60de439e8719063d042e46d887f187e00c2082c6ed0dd6012437484e3053a377c68440578dde281c374805681eb194436a865281e313ac27385151bbd00fe01f81c7005e14e402e80b701c9037e2b28048819710242018bd6809718bc220401d8622012c00e850b0162037c088404b81620c44082401d81d20074025800b06221d743ad8705118621fc0018065019603c40cc8363073a0cdc07a83d102fe16fc57340f584ca07da078c003034a38e4001806501e22f3404b80b906c60aea078ca490af2292a065c3290129012e28b80bf1e723a341f784e8803b329400e81d306da3ce200ecca5003a042c074800b062203bc078811d19e6037403a841f07621c14461887f11722e9456a88d311762d045bc82a501ea10945ad871915d2405479689cf0096154c2ab82010196035409180ab09ae34b408b8263010a20bc42487990b860fb40dd83010969045e119848119be05d40bf81168247037403a87b50f72098c3e88d8e81eb26645e640f1801a2ac200ecca51e9e067400e851d01ea002c0748a9901e2) (q (ReplayFast.packedGroup 6 0x34652480d10ade15c404d40d19492034404885f1057e0fd4060809a8123002451e8a49032a28a40d581c913862cbc04840d19aca0fd42f882b709d5018e0ca8a29005629dc1798062801329240778a7101be033c0ca89f90a1e002453d80f7030600ac53b819514520b9c381868b14e61bcc52d850f14f20004537809901a103d62878cd7045203d207bc02b14ee065451482e70e0623045768c4113860654514850f14f2000404c8a6e801300ac53b8a2913f20b9c38188b915aa234c083868d00122cec164818f09e2296a07accc5016d037e06f8a7881df071c07780f10e6a00ac0ca876881e31bd453d40ef832a28a44fc8a49039e29bc53c8001019f071c53a40c78de229c2062cba51b9e102456584f90d1e04aa031c06313b902ae0218a7881373cf4191409384ea05ec24f817480f308ac11480c502ea114c03c407d873207b202bc0570fa5010e0158a7705b2024c04d80ab1492018c514804313860bfc17589a713f202fc289825d054224b46c0404380fa29d4049809b015629240318043145101f6049809b0156292403e8063805629dc17d82fd1386018c4d340ab812a026c04982d9005629dc06380ab14de072428682bd14520bf405889a68157024c04d80c7005629dc06f89f905ce02ac0678a2881bf1bd408f40cf947a1d941f38e8314e9031e0158a7713860bfc17d82eb134e28a40ce89f8813700ac53b809b13860bec5148093018e0d8c4a540c7812600ac53b809b13860bac4fc82ff134e29b416c82bb05a2025c5248121175a065a05dc097176d02ae0158a7705ce0bb4514800b134d02a64718a6e8137329404d816d005629dc17380a38dea27e204dc02b0d861dc4021c94b01260b640158a770a1a2e740218a6e812727740158a7705c2066c4fc408b81aa039a000c02b14ee0b9c48386630126008c00087031602326c576800503c622ec45c85dd0bbe30cc2fe8b5d15aa06d416383810286083c0468e9702a2052404584cf08420faa046c3570766013c22f86d28117198c0158a770126326c65e89c30da62c042ef8ecb011627740d5871914f6065c45c8ad50dea27e417382cb058e0ecc0a88c0b0119024e0158baf14ed024680f89a68117198c17981b7182500060158a770cc62ae445d8b790046177c4608c9b15da09142ee87fd11722b545ae82e70586241c0488cbd0da60a0c04581491d2e23ec00883b313ba070400082c90fba269c06780808117198c55c88bb16f2177c46087fd15da326c5ae82e701261cc401081cb01160822049c6631d2e23ec1ab8128812300ac53b8663157222ec5bc80230bbe230464d8aed048a17743fe88b915aa2d74173890708be024474b8e3111f60d5c094804f15f20e0405a40918cc600ac53b8ab911762de401185dd08be177c46087fd118a1e2c5768c9b05ce1cc401081cb0fb61f9404580a902a21b2426783bf037e16ec2b0408b9572230464d866315da091445c8ad511762de41738c6512d2050400b402383ae29c2000c1ab00560ec41a080011492018c6264011805629dc60a81ab00220d4c4ee834714260d541ab871914f629b40158a770682241c38088bb1182230c5bc8b4119362bb43fe8b7710fe09140118a4900ca32c41f4800107c2135402789a701361e4405a82fd01ea028a011c90705720afc16c8097017e269c0c680fd01ee008c0ac80cf02662e144fc402381be008c0a485c480231c6453d802b14ee0d04514801113ba1c0477788b903562b540458947134e00ac53b8a291e8227e417680251386319c046c6f30229022e0d58341000206a45244011805629dc60a871914f628a41a68a13073a00ac53b8a6d027a292414589c306b20d6c48382a7036e0aac38188bb1182230c4628c9b15da1ff45bb887f048a02ac04586d31812117c06f8a3d0022012402881590e621f643e1817d07d60f4c0498067012217f431d81e7134e033c07c408b96f20a2c143811b0d921fdc3fc81490102022c0be8119011a056c0b285c081571b3c6e9811a813b198c04b82ab05521c0c45d8b7916ba177439983d7027102663148c7280370a1413f802b14ee2eec45c8ad511822bb40d589070036022404e80990346269c51e8285138600f413c88b915aa230457688bb16f200ac53b89070bf617e40ea840f04960854314830914de27e401080f1022e02ec41c8e188037359c2fd85f9034e039c0638be7003501f63b28a28807315741798b7f0e0a119c5e088ba800303bc152823b005629dc48386630e0222ec4608b4103d6326c3f88a3d00fa07bc4fc801d03b228a41ab8049009e228c3c8803900022f1c65e8c270e361c642438de303be1a92000c07d0476015c3dd8129000202ac08541ef805629dc38088bb16820d040d583050582025c085c73109a902960158a77014a2774155873117990296514823b005629dc38188bb03d628f45a082c3120e0a9400e89a7014a01f438f810a83d7198c1e341d985862de40158a7705c20bb417389dd134e28a400e8bd31479071645c8ba51182326c414848519ba38620c9c02b14ee0b9c26781c9057a0ae404b8341179a135c0a883d7168a29c2068c003005629dc39a81c501960cb451e868907e6143c0c980d083af1bc465241cf8c222e3438b8675039d074e3ad8ca4839f31cc28a8ed9087902de27184e707de02dc02e41cd80b6) (ReplayFast.packedGroup 6 0x8c51e803906a62d5411e88c310fe22e456a8ca50e32241c07180110472028a01cc02b14ee010c0008a6d0e0a230c43f8ca5094a16f4379857d14b500660028a2906a6010c0158a77000229b45aa870511762d7447d823d118a1e2c461887f11822bb45bd8ca51a3a1c7c38c89070d121ad4354826b14e229d40ac86630cd21a7c04785fb0032052c040805f0fba012440e81c3029a077c1ca4023800a28a41a98043005629dc0008a6d16aa1c1445d8b5d11f608f432a8b7b055e23143c588b915aa2d041528ca51296241c011803906f20ea41d68ecf029a0ee451d89f9026e06143d28d6b035e120400c80e10102352201ccca500721bcc52d40399a3a252c0028a29005629dc0008a6d00861c1445d8b5d11f61954152864d0c9601e41a98b55047a230c43f88b9174a2b540d58ca5120e301437886f51c3e29c44fc8135047200ec2be80810ee2012401c866d149205fc537403b8b7a13cc24180e28047329468e894b000a008a01bc9f9000a00ac53b82bb057e07244e18327019628f428b8dbe804b19b453c402380e208ac1d583370c9e09c422c4011818e29ea002c02314f2251c0028ca48013145c05b400582ba00ac000804314ee00944ee83b114da1c0c45d88c111862d0464d887f00122924032813f000a12bc03585bd0b8a1a3c348815f01da0212002c02b14ee0004536802513ba0024524803700861c0c45d8b4100ca1c6c09f88c115da1fc445c83290bea241c002805313861fd400884d509a60aac47682230f4602841e9808f17fa015a008c907005629dc0008a6d006e010c38188bb027e013c5a08d8d118621fc4608aed16f617d4026810f055a004409d83d3011d00de1ac866b021d00160158a77004a277402180010e0622ec536800914921c6c539813d14de32941ce80651682134c26a80ed03ea04fc461887f11822bb45d88c9b16f617d41d8890700a21e4c3f08037000a02840e183d3055a023c1a08339066e1a2403c80671a52192a002c0510f86013c00281e107da046c6808bf702223022008c68f0221002601289dd005629dc02180010e0622ec5ae88c310fe00240fa804100c61a443478b7711822bb464d83b114da01d41ac872f0e620044537803b095e1b4c2e285bd050e057c0d8403b83ea00040218a6d120e0144027811b0f26072c604803b147a03ec04c8517134d0046021802b14ee000438188bb16f2004203ac02513ba00ac53b804300021c0c45d8b5d118621fc00481f50082018c26788b9174a230464d8b7b16f20ec4536890716420ab404b808d0e6615142ac8075096216dc51e830b14de31942ee809d00a214043e1829b14b50236347802b14ee010c0008703118621fc53689070cd219ac396819880c700ac000804314ee29b40ee855b06b61b140484041801207d40158a77004a277402180010e06230c43f88c115da326c45d8b7b16ba0ec4536804100d6023403181dd0ab60d6c365809191962c82046c3590c1d01ae2578dc280c7241c08d82590bf501060008a6d0d9e2fdc32a8663147a074453740098652270c020800880af27e434680f0808300ac53b80430e0622e456a83b103be0b1c165816300823a02012c02b14ee29e4021819b0e0a22e40eb8a71012a018c32c8025138602f44fc81df134e2b545f58a5a804b018c0e98a75012a29e40158a7700861c1445d8b7900ae29cc03580a90049018e0e98a75012a0ca40eb8a7114f200ac53b804303361c1445c8ba515aa22ec5bc89f9076200045368a49011a29bc28689c303be32943798a5b00c634544a7821700820b32008c0110bb90236021802b14ee0004536866316d60294087406386c6010c000802b14ee0c4432c82bb1492019461540578c7a09b200dc097017e10a44d340098e3203c44fc4001817a29e400d802b14ee00240ca8a29019e133c2da890700861c1445d88b9118a2d0456a878b1cf2303c0cd89f9000227740dc8039014e3b3c02b8794800300ac53b8009019e010c0ca8a290e0a066c4fc8ca5118a1e2c46087f111762d0400d800113860a140de8d4f09aa0d0404b82bf035607f40ef80c6800300ac53b8009019e010c0ca8a2914b61c140cd89f911722b5445d8b41000229bc00d8193062a2bfc4d3401b819e06545148a79003629bc000c19b000227e200dc02b14ee296c0ca8a29019e02ac38288b9174a018c361876900360dfc051406382c6059c27a401b803629e406786c3005606543b4871f0e6a002453b8a2914b602ac38288c50f1622e45d284cf0b6a241c396855d038a02d40408123039a1f3460f855f022e05841aa81b28037033c361802b032a1da453c800914ee28a4055870511822bb464d88bb16ba241c5bf86f114e2006c32a873303960d54046401b94f2033c361802b032a1da453b8a29001202ac38288bb16ba2dfc1eb801b13ba1bc453888c10fe217c40d581c913860a140fe81df0145006e47d8c6b03b500266488a7b00121d6453a4009992229ec3798a5b018e00ac53b8009147a0654514809113ba29e41a98a4900c61c0c06f89f9004222ec5bd8e99121a22e456a88c115da326c64885b5120e031411c8123094e1a3c00d86d081830fd46b24091812229bc0678c9114f606545148a790002028a048ca4900c600ac53b809504da071c53a870311821fc40688d290ae20dac0608091057d)))) (q (q (ReplayFast.packedGroup 6 0x115c5fd8012801f00ac0018f4f00221c64012800f06d2359422a83030b121daa007c0031e9e00540088719004a09c400d800f043217a400c811302ea05ec0bc80d8803317a410c80030e3227b451c800501e6006402e815301ca03240bc817504560cfc1bc8022803308a4129864c801f000c008871913da3d3c00a8025003600141a0800f003e00641148e1d012e193c1bc80e508ae1c0c0648171117205d456a8113106203ca012c0030019006e00180110e32001400d800d2021006e00180151e9e359422a81a1060500460158aad002228dc00d82fd05e60b9c4d989eb140e0094190401b8056000c0088aad002a3d3c00d8d6508aa33041818a570a8a150c0058bcd02f2061a00dc01500063d3c00d8113004a03940a9810102de0cc41d380b8804b000c7a78015022600b40ba800b0bd1006e51b89eb000605ac503801b00562ab407280c900472d4c0dc401b805627ac0138aac802b00ac0018f4f002a115422b86490c860cfc19e8f5300fa0b4c04983411aca05d403083a7019a14f42a280e5012e006438c89eb10ae295a00cc0031f36001200ac5430056000c7a78015093e0c0c2a285891b9a024c19f8339045609ec7cc802f01ca025c00c8719001a29644ed8a39179a02c417e89b4802b08a419e82530ca1002e0018f4f01b600ac0018f4f0a8a2ab400a805902ae15a40aa856d0b9a362454380af001605d40d68a3716ca39747968c29136500560158545155a004451b801508ae2d942a18a690aee16645438c291366006c07280c91cba13d450387b305ce2df200dc0b3003100560018f4f02ea08ac57785cc8023000c7a7801500360044005401b8bd2150403e8172801700ac52b80c900063d3c5568545003601f41cb839b08ae2d940058a0701d6150c5348aa90aee16646fa8a8705c231144f5801d1485006e01580031e9e03245568ac506720cfc76d89eb068208ac23787e90a8626cc2bb827b1cba29a450382e11be900560018f4f002a00440728545003300ac52b80bb1559005601580031e9e2ab42a0845501ca0c6c04b83411c8a359451b89eb05e62c82005c02b194a2ac478886c3155a246424086ab1772115c2f4800b1526150c2a289cf0aee166454387011176230c5bc887f0b7a1c4c02a8935026a195452b8c1517a608140dd8022801700ac5588f11002a281c6528aad1e9e01c477b84570a861664543806f0aee29a45dc8a930bd21c4c02a81a1126a055c32a8a571b1200645b680c901d633dc6fa885d05c22de44f58bd30016290a00ccca515623c442f4871302aa039200acca51e9e006c124801502ea115c06d80190b32150a00cc02b1e9e329400d8249002a05d406d85e91dee29a455686f915362ee45498f2d004a1c042008ef9117622e425e8b79174a22fc27a80c900aa24d432a8c2d003100960158aad14d23cb4569401b80561be454d8aad00da0e9c030812d12da0ce470e85770b3a05e413d816900f629a46d6880100ba11e423a8019193e13cc16c886105ae2bb40ea864b0d12180200cc02b044a100477c804b088a03940848526802b08ac1d28082802315ac6e68e450069003e0ab8376800b0054557400194f200ac53b80010086252c652800f13ba075c53886f50de6296c38288bb16f200442a280650e5a001427583d70bba29bc0608036800b00040088065005629dc0218a6d000a28a465286f30e0a230c5bb8a5b0dea27e4007801b13b9004601986c3194a1bd44fc86f314b60004536802b14ee010c0028a290e0a22e45d2821703ae29c456a823911822bb445d8b5d16f2003c4ee871b1a3a1c64593808100b61f7441788a70d460cb461985fb1ace2cc44e1801914de38c400881c1028a177c01283ea8067000401580050ee1008e0278e90803319d45cf40118102212405a8005145200045368043005629dc38288c310fe22ec5ae8b4115fa38c46a0803303160642007cca50de2003c000801100ca15140028a2906a6010c0158a7714da1c1445d8b7b055e025c461887f11722e944608aed14e22c9c00c8a5b090e12342e1818d1b8a269a00cca71001e000400880650a8a00145148353008600ac53b870511762dec157809711722e944608aed164e023c52d8407147a1404273400f805629dc021800514521c14462878b06a6329400c8023001e0efc767825b01020084051400f920e000453680110ab2156c00c803900a21ee40118555000a28a41a98043005629dc38288bb16f60abc462878b11722b546528185031a0204056800f01120b2c0514039800200440328545000a28a41a98043005629dc536870511762dec1578097118a1e2c45c8ba516aa32941da8bed14de063418589a71b8a296c378812e8047000453680110ab2156c2aa80650a8a00145148353008600ac53b870511762dec1578097118a1e2c45c8ba516aa241c3da804917da06344d380ad1b8a367452d4019800229b400885590ab600ac53b8043000a28a438288c50f1622e456a835316aa329448385b90dea0efc7678bed13f21e941c08146802300ac53b8043000229b40028a290e0a230c43f88b915aa230457688bb16ba0d4c5aa8ca50e361c6448388fb047a00640118a3d0072004437a89f90042031c11c805f00b621c4453859516621a8c33480dc802300640028a29005629dc0008a6d00861c1445d8b5d11f6) (ReplayFast.packedGroup 5 0xac5768c9b0762000438e8a69155a24643958c910ffa091402f881d07260b1c1648aff1fa2003c06480071366273c0fd8a42800b00ac006801902ea056400180010e3a19540058a07002629a40028aad0d2a00c45498919012a329451b819f0de20b9c55c8a9b03e6304c45d88c111721ff466b8b7916f6326c5768ad5174a08a42ee824500ba24dc1eb80690102004422e884d0fba005416581a3003a307400b846106a23bac52b401d808a0a0c02386d30bee07fc25940198006000438e86550016281c00287f30129004e00180bc801b000c65286f30056195400180010e3a2ab45498bd10056195400180010e3a281c5568a93012a00342ef8b0111821c0c17382e105da28dc4f589b30cb20074009400d8016000c652800d0eba00ac00180010e3a29a45038aad00622a4c04a8ca512861c0446088b915da2e944a281ff042e06044d9801900371bc454d4019805629a45038aad1232040c77c808b003a06dc4f5400d8056000c000871d14d2120403886550016281c0028aad0d2a00c45498095194a28dc0cf82e71572230445c8c9b15aa2e9473986f1153607cc008801519ae08a4323805d08ee00640068942803300ac038800300021c745568ca5049a01cc25040158056230457681ab14d22a4c556891901ae034c4d982c519b20a3c2068409011603fc0db89cf13d600f418a8214800b00ac00180010e3a2ab40188a93012a3294648863d06f20eac1d6839d02ea28dc24082e71572304c00288c11172069c64d8ad51ce60b2405e8a6901ae004402d81310fd62cd40f44013821a080a008c02b155a3f444e782e7157222e456a82c90192304c462878b102e230464d8e7311762de42ee800512322bfc08280d7001e26cc1f083df0102290c52b80170fba02cc60e80c306a2391a007c707117622e45bc8ad50bba0f6c08e400b8006329437a8003194a1bc400180010e3a281c5498a9b001600ac00180010e3a2ab43618ca5192218f43ad8a3705ce2ae41bf838111722e940078cd9110a122c35180691151003e0018095194a1d644a180010e3a0b14379800d830229a2005c02b0006000438e8aad1536281c32a8ca50eb628dc1738ab9000a22ec46088b916f22bb456a8ba50bba0b240018ca50eb21bcc003c0010e3a29a40d28d2d123229a4593803e800b0b9c56b8ab88007000c7a780db00063d3c00a800f06720cf4114831b000e002c38c800d0009001e0bd81770a86257407240058056000c7a7800f067a08a418d8589128637342a283390b9a1c6400280070ece296451c8a950d861c0464988bb11860f9c1f48b4116ba21fc26a8e31012e03940bb81750902)) (q (ReplayFast.packedGroup 4 0x22e456a80950dea281c11c80050c9a192c03c8339068200841d88a6911822bb45d288c50f16002c64d88bb16822de4556822b03e6088448c87590062237400781a30596290c0f180f5040615346fa8c210a5e039c20685f709aa027c0238124801f00ac4628aad14d2246406a8015058a33643d580e68017000438e8919194a0b1c16481e303ca035c06a808b029e07fc57287590eba00c451b868f00ee0042004c02b00021c743828aac800f000c65286f30056000c000871d000e28dc5568ca5012a1bd450382e7000a19343258079045229a400583d7124e11b4037809b001a1bc419c8e291536054c07280c901d6068c521800904062dfc2978df4801b000c0c4400b80060624015800300021c740038a37155a329404a86f5140e0b9c002864d0c9601e43788a9b0be20ce40d58341121a2ae44f588b903920adc56a89cf1b420392003c02b0006000438e8ca5012a0014325864d00f21bd45038b5713d60e74556833906823914486846d15c500160018ca500021c7400286f1005100160018ca50dea00ac00180010e3a2ab400580311526195404a8a07001a004c00c8175000a001c16c82e105da27ac4d9865901d20d8c101886d1485001e015800300021c74556870311762de42ee800300021c7445c8ba515aa23040ac8ca50036) (q (ReplayFast.packedGroup 3 0x3294000871d11310016015800300021c7465280950dea281c0028aad0c9a192c03c800705ce0b8451b8b5713d5001e0158003012a0014326864b00f2003465283390682000438e8aad000e2a4c3788a9b0de629a411586f503e6281c00488c1117223145768ad5174a1e2c005800f146e2d5c3ad875d079627ac01881a5121a040c00a84f4801f00ac00180010e3a329400686f3001222e45d28ad511822bb404a80050c9a192c03c833906822ab43788a9b14d21bd45038919192218f41d880210472003c4a181a50ee207fc59386c3024e01a44f98884801f00ac00180010e3a329400686f11536001c54986f30012) (ReplayFast.packedGroup 2 0xa040018ca5012a001413583ad00fe00ac001809500021c746528aad000e1bd450382e705c228dc1b189ea800f001c0018ca5010e1bcc015800300021c7465280050d6a2a6c55686a9006209ac0ac8689123229a438388c115da040c0a740078006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1846902 : (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) p1846902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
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
  intro h44 h52 h58 h59 h61 h81 h97 h122 h123 h126 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3564,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z976 u52 52),Z4072,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1746,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3763,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1176,Z4142,Z1176,Z1176⟩,Z1958,Z2792⟩,⟨⟨Z560,Z3918,Z560,Z560⟩,Z1402,Z2251,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z745,Z4001,Z745,Z745⟩,Z1540,Z2389,Z3328⟩⟩,⟨⟨⟨Z88,Z3613,Z88,Z88⟩,⟨Z1004,(R Z4088 u126 126),Z1004,Z1004⟩,Z1800,Z2685⟩,⟨⟨Z431,Z3817,Z431,Z431⟩,⟨Z1212,Z4159,Z1212,Z1212⟩,Z2005,Z2829⟩,⟨⟨Z610,Z3940,Z610,Z610⟩,Z1421,Z2269,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z787,Z4018,Z787,Z787⟩,Z1569,Z2416,Z3378⟩⟩,⟨⟨⟨Z189,Z3656,Z189,Z189⟩,⟨(R u70 Z1086 70),Z4110,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1846,(R u61 Z2715 61)⟩,⟨⟨Z466,Z3862,Z466,Z466⟩,(R Z1321 u122 122),Z2048,Z2857⟩,⟨⟨(R u6 Z651 6),Z3962,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1481,(R (R Z2327 u105 105) u125 125),(R u128 (R u123 Z3243 123) 128)⟩,⟨⟨Z866,Z4038,Z866,Z866⟩,(R u128 Z1617 128),(R Z2459 u64 64),Z3433⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3721,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1129 7),Z4126,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1920 6),Z2761⟩,⟨⟨Z507,Z3898,Z507,Z507⟩,Z1379,Z2161,(R u128 Z2902 128)⟩,⟨⟨(R u7 Z697 7),Z3985,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1506,Z2351,(R u128 Z3308 128)⟩,⟨⟨Z911,Z4056,Z911,Z911⟩,Z1701,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3570,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z981,Z4076,Z981,Z981⟩,Z1754,(R u123 Z2640 123)⟩,⟨⟨(R u1 Z370 1),Z3780,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1186,Z4146,Z1186,Z1186⟩,(R u7 Z1976 7),Z2806⟩,⟨⟨Z568,Z3922,Z568,Z568⟩,Z1409,Z2256,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z752,Z4005,Z752,Z752⟩,Z1545,Z2394,Z3337⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3619,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1039,Z4093,Z1039,Z1039⟩,(R (R Z1825 u44 44) u52 52),Z2689⟩,⟨⟨Z440,Z3825,Z440,Z440⟩,⟨Z1283,(R Z4163 u126 126),Z1283,Z1283⟩,Z2019,Z2834⟩,⟨⟨Z618,Z3946,Z618,Z618⟩,Z1428,Z2273,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4025,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1573,Z2421,Z3385⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3689,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1095 70),Z4114,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1850,Z2742⟩,⟨⟨Z474,Z3868,Z474,Z474⟩,(R (R Z1345 u25 25) u59 59),Z2059,Z2869⟩,⟨⟨(R u70 Z667 70),Z3969,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1486,Z2332,(R u128 Z3247 128)⟩,⟨⟨Z886,Z4043,Z886,Z886⟩,Z1627,(R u128 Z2467 128),Z3443⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3743,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1144 71),(R Z4130 u126 126),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1925 6),Z2767⟩,⟨⟨Z524,Z3903,Z524,Z524⟩,Z1383,(R (R Z2167 u105 105) u122 122),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u71 Z714 71),Z3989,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1512,Z2359,(R u128 (R Z3312 u126 126) 128)⟩,⟨⟨Z921,Z4060,Z921,Z921⟩,Z1710,Z2583,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3577,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z990,Z4080,Z990,Z990⟩,Z1768,Z2676⟩,⟨⟨(R u65 Z399 65),Z3786,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1193,Z4150,Z1193,Z1193⟩,(R u71 Z1991 71),Z2813⟩,⟨⟨Z576,Z3929,Z576,Z576⟩,Z1413,Z2261,(R u123 Z3086 123)⟩,⟨⟨Z761,Z4010,Z761,Z761⟩,Z1553,Z2404,Z3352⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3633,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1057,Z4097,Z1057,Z1057⟩,Z1830,Z2693⟩,⟨⟨Z450,Z3830,Z450,Z450⟩,⟨(R (R Z1293 u25 25) u58 58),(R Z4167 u126 126),(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z2028,Z2840⟩,⟨⟨(R Z627 u69 69),Z3952,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1456,(R Z2298 u41 41),(R u61 Z3168 61)⟩,⟨⟨Z849,Z4029,Z849,Z849⟩,Z1587,Z2430,Z3403⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3708,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1102 70),Z4118,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1880,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z481,Z3879,Z481,Z481⟩,Z1365,Z2135,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u70 Z674 70),(R Z3975 u126 126),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1493,Z2337,Z3257⟩,⟨⟨(R Z895 u81 81),Z4047,(R Z895 u81 81),(R Z895 u81 81)⟩,Z1634,(R u128 Z2478 128),Z3471⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3754,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1153 71),Z4134,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1941 70),Z2776⟩,⟨⟨Z528,Z3909,Z528,Z528⟩,Z1387,Z2188,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u71 Z723 71),Z3993,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1529 u126 126),Z2368,(R u128 (R Z3316 u126 126) 128)⟩,⟨⟨(R Z945 u81 81),Z4064,(R Z945 u81 81),(R Z945 u81 81)⟩,Z1731,(R (R Z2592 u113 113) u122 122),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3598,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1000,Z4084,Z1000,Z1000⟩,(R Z1794 u97 97),Z2681⟩,⟨⟨Z424,Z3792,Z424,Z424⟩,⟨Z1202,Z4155,Z1202,Z1202⟩,(R u71 Z2000 71),Z2818⟩,⟨⟨Z580,(R Z3935 u126 126),Z580,Z580⟩,Z1417,Z2265,(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨Z777,Z4014,Z777,Z777⟩,Z1562,Z2410,Z3372⟩⟩,⟨⟨⟨Z163,Z3645,Z163,Z163⟩,⟨(R u6 Z1073 6),Z4101,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1839,Z2698⟩,⟨⟨Z457,Z3858,Z457,Z457⟩,(R (R Z1317 u89 89) u122 122),Z2038,Z2845⟩,⟨⟨(R u6 Z644 6),Z3958,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1477 u89 89) u125 125),Z2317,(R u61 Z3227 61)⟩,⟨⟨Z856,Z4033,Z856,Z856⟩,(R Z1609 u64 64),Z2439,Z3415⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3715,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1116 7),Z4122,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R Z1900 u69 69) u97 97),Z2755⟩,⟨⟨Z495,Z3884,Z495,Z495⟩,Z1375,(R (R Z2143 u44 44) u58 58),(R u128 Z2893 128)⟩,⟨⟨Z686,Z3980,Z686,Z686⟩,Z1499,Z2343,(R u128 Z3298 128)⟩,⟨⟨Z902,Z4051,Z902,Z902⟩,Z1695,Z2541,Z3483⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3759,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1163,(R Z4138 u126 126),Z1163,Z1163⟩,(R u70 Z1949 70),Z2783⟩,⟨⟨(R Z551 u44 44),Z3913,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1392,(R (R Z2195 u44 44) u59 59),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R u71 Z730 71),Z3997,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1534,Z2383,Z3320⟩,⟨⟨Z954,Z4068,Z954,Z954⟩,(R Z1742 u97 97),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3566,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z977 u52 52),Z4073,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1748,(R u123 Z2625 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3775,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1178,Z4143,Z1178,Z1178⟩,(R u7 Z1965 7),(R Z2800 u126 126)⟩,⟨⟨Z562,Z3919,Z562,Z562⟩,Z1403,Z2252,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z746,Z4002,Z746,Z746⟩,Z1541,Z2390,Z3331⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3614,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1028 u5 5),Z4089,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R (R Z1820 u44 44) u52 52),Z2686⟩,⟨⟨Z433,Z3818,Z433,Z433⟩,⟨Z1213,(R Z4160 u126 126),Z1213,Z1213⟩,Z2011,Z2830⟩,⟨⟨Z612,Z3941,Z612,Z612⟩,Z1423,Z2270,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z789,Z4019,Z789,Z789⟩,Z1570,Z2418,Z3380⟩⟩,⟨⟨⟨Z190,Z3658,Z190,Z190⟩,⟨(R u70 Z1089 70),(R Z4111 u126 126),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1847,Z2729⟩,⟨⟨Z468,Z3863,Z468,Z468⟩,Z1322,Z2049,Z2859⟩,⟨⟨(R u6 Z653 6),Z3964,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1482,(R (R Z2328 u105 105) u125 125),(R u128 (R u123 Z3244 123) 128)⟩,⟨⟨Z868,Z4039,Z868,Z868⟩,(R u128 Z1620 128),(R (R Z2460 u44 44) u64 64),Z3437⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3722,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1130 7),Z4127,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1921 6),Z2764⟩,⟨⟨Z510,Z3900,Z510,Z510⟩,Z1380,(R (R Z2164 u105 105) u122 122),(R u128 Z2903 128)⟩,⟨⟨(R u7 Z703 7),Z3986,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1508,Z2353,(R u128 Z3309 128)⟩,⟨⟨Z913,Z4057,Z913,Z913⟩,Z1704,(R (R Z2567 u52 52) u58 58),Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z986,Z4077,Z986,Z986⟩,Z1757,(R Z2643 u113 113)⟩,⟨⟨(R u1 Z379 1),Z3782,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1187,Z4147,Z1187,Z1187⟩,(R u7 Z1977 7),Z2807⟩,⟨⟨Z569,Z3924,Z569,Z569⟩,Z1410,Z2258,(R u128 (R u123 Z3083 123) 128)⟩,⟨⟨Z755,Z4006,Z755,Z755⟩,Z1546,Z2395,Z3339⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3620,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1045,Z4094,Z1045,Z1045⟩,Z1826,Z2690⟩,⟨⟨Z442,Z3826,Z442,Z442⟩,⟨Z1286,Z4164,Z1286,Z1286⟩,Z2022,Z2835⟩,⟨⟨Z619,Z3948,Z619,Z619⟩,(R u61 Z1432 61),Z2274,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z845,Z4026,Z845,Z845⟩,Z1575,Z2422,Z3386⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3690,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1097 70),Z4115,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1851,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z477,Z3874,Z477,Z477⟩,(R (R Z1346 u25 25) u59 59),Z2061,Z2875⟩,⟨⟨(R u70 Z668 70),Z3970,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1487,Z2333,(R u123 Z3254 123)⟩,⟨⟨Z889,Z4044,Z889,Z889⟩,(R u128 Z1628 128),(R u128 Z2469 128),Z3446⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3746,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1148 71),Z4131,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1935 70),Z2768⟩,⟨⟨Z525,Z3904,Z525,Z525⟩,Z1384,(R (R Z2168 u105 105) u122 122),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u71 Z717 71),Z3990,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1513,Z2360,(R u128 (R Z3313 u126 126) 128)⟩,⟨⟨Z929,(R Z4061 u126 126),Z929,Z929⟩,Z1715,(R (R Z2588 u113 113) u122 122),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3578,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z992,Z4081,Z992,Z992⟩,Z1769,Z2677⟩,⟨⟨(R u65 Z405 65),Z3787,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1194,(R Z4151 u126 126),Z1194,Z1194⟩,(R u71 Z1993 71),Z2814⟩,⟨⟨Z577,Z3930,Z577,Z577⟩,Z1414,Z2262,(R u128 Z3095 128)⟩,⟨⟨Z763,(R Z4011 u126 126),Z763,Z763⟩,Z1558,Z2406,Z3353⟩⟩,⟨⟨⟨Z141,Z3635,Z141,Z141⟩,⟨(R u6 Z1060 6),Z4098,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1832,Z2694⟩,⟨⟨Z451,Z3831,Z451,Z451⟩,(R (R Z1294 u25 25) u58 58),Z2033,Z2841⟩,⟨⟨(R Z628 u69 69),Z3954,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1462,Z2304,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z850,(R Z4030 u126 126),Z850,Z850⟩,Z1589,Z2433,Z3410⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3710,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1103 70),Z4119,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1881,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z484,Z3880,Z484,Z484⟩,(R u123 Z1367 123),(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u70 Z676 70),(R Z3976 u126 126),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1494,Z2340,(R u128 Z3295 128)⟩,⟨⟨(R Z896 u81 81),Z4048,(R Z896 u81 81),(R Z896 u81 81)⟩,(R u1 Z1644 1),(R u128 Z2480 128),Z3472⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3756,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1155 71),Z4135,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1944 70),Z2777⟩,⟨⟨Z532,Z3910,Z532,Z532⟩,Z1388,(R (R (R Z2191 u41 41) u44 44) u59 59),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u71 Z726 71),Z3994,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1530 u126 126),(R Z2379 u126 126),Z3317⟩,⟨⟨(R Z950 u81 81),Z4065,(R Z950 u81 81),(R Z950 u81 81)⟩,Z1733,(R Z2593 u122 122),Z3515⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3602,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1001,Z4085,Z1001,Z1001⟩,(R Z1796 u97 97),Z2682⟩,⟨⟨Z425,Z3810,Z425,Z425⟩,⟨Z1204,(R Z4156 u126 126),Z1204,Z1204⟩,(R u71 Z2002 71),Z2819⟩,⟨⟨(R Z601 u5 5),(R Z3936 u126 126),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1418,Z2266,(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨Z778,Z4015,Z778,Z778⟩,Z1563,Z2411,Z3373⟩⟩,⟨⟨⟨Z164,Z3652,Z164,Z164⟩,⟨(R u6 Z1074 6),Z4102,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1840,Z2699⟩,⟨⟨Z459,Z3859,Z459,Z459⟩,(R (R Z1318 u89 89) u122 122),Z2042,Z2846⟩,⟨⟨(R u6 Z647 6),Z3959,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1478 u125 125),(R (R Z2323 u105 105) u125 125),Z3231⟩,⟨⟨Z858,Z4034,Z858,Z858⟩,(R Z1610 u64 64),Z2450,Z3417⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3716,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1118 7),Z4123,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1901 u69 69) u97 97),Z2758⟩,⟨⟨Z501,Z3885,Z501,Z501⟩,Z1376,Z2154,(R u128 Z2896 128)⟩,⟨⟨(R u7 Z691 7),Z3982,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1500,Z2345,(R u128 Z3299 128)⟩,⟨⟨Z903,Z4052,Z903,Z903⟩,Z1696,Z2560,Z3486⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3760,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1168,Z4139,Z1168,Z1168⟩,(R u70 Z1950 70),Z2785⟩,⟨⟨(R Z552 u44 44),Z3914,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1393,(R u123 Z2202 123),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨(R u71 Z732 71),Z3998,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1535,Z2385,Z3321⟩,⟨⟨Z957,Z4069,Z957,Z957⟩,(R Z1743 u97 97),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3568,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z978,Z4074,Z978,Z978⟩,Z1751,(R u123 Z2638 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3776,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1181,Z4144,Z1181,Z1181⟩,(R u7 Z1967 7),(R Z2801 u126 126)⟩,⟨⟨Z563,Z3920,Z563,Z563⟩,Z1404,Z2253,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z749,Z4003,Z749,Z749⟩,Z1543,Z2392,Z3333⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3615,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,Z4090,Z1032,Z1032⟩,(R (R Z1823 u44 44) u52 52),Z2687⟩,⟨⟨Z434,Z3823,Z434,Z434⟩,⟨Z1269,Z4161,Z1269,Z1269⟩,Z2016,Z2832⟩,⟨⟨Z613,Z3942,Z613,Z613⟩,Z1424,Z2271,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z791,Z4021,Z791,Z791⟩,Z1571,Z2419,Z3382⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3663,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1091 70),Z4112,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1848,Z2730⟩,⟨⟨Z469,Z3864,Z469,Z469⟩,Z1339,Z2051,Z2862⟩,⟨⟨(R u70 Z661 70),Z3966,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1483,Z2329,(R u128 Z3245 128)⟩,⟨⟨Z882,Z4040,Z882,Z882⟩,(R u128 Z1622 128),(R (R Z2461 u44 44) u64 64),Z3439⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3724,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1139 71),Z4128,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1923 6),Z2765⟩,⟨⟨Z512,Z3901,Z512,Z512⟩,Z1381,(R Z2165 u105 105),(R u128 Z2905 128)⟩,⟨⟨(R u7 Z704 7),Z3987,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1509,Z2356,(R u128 Z3310 128)⟩,⟨⟨Z916,Z4058,Z916,Z916⟩,Z1705,Z2579,Z3498⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3574,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z987,Z4078,Z987,Z987⟩,Z1760,Z2674⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3783,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1190,Z4148,Z1190,Z1190⟩,(R u7 Z1978 7),Z2811⟩,⟨⟨Z574,Z3926,Z574,Z574⟩,Z1411,Z2259,(R u128 (R u123 Z3084 123) 128)⟩,⟨⟨Z758,Z4007,Z758,Z758⟩,Z1547,Z2399,Z3341⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3629,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1051 u69 69) u81 81),Z4095,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,Z1827,Z2691⟩,⟨⟨Z443,Z3828,Z443,Z443⟩,⟨(R (R Z1291 u25 25) u58 58),(R Z4165 u126 126),(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z2023,Z2836⟩,⟨⟨Z622,Z3950,Z622,Z622⟩,(R u61 Z1443 61),Z2276,(R u61 Z3166 61)⟩,⟨⟨Z846,Z4027,Z846,Z846⟩,Z1576,Z2424,Z3388⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3696,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1099 70),Z4116,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1875 u5 5),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z478,Z3875,Z478,Z478⟩,(R Z1347 u59 59),Z2063,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u70 Z670 70),Z3972,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1488,Z2334,(R u123 Z3255 123)⟩,⟨⟨(R Z892 u81 81),Z4045,(R Z892 u81 81),(R Z892 u81 81)⟩,(R u128 Z1629 128),(R u128 Z2473 128),Z3469⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3749,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1150 71),Z4132,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1938 70),Z2770⟩,⟨⟨Z526,Z3906,Z526,Z526⟩,Z1385,(R Z2169 u122 122),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u71 Z720 71),Z3991,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1518,Z2362,(R u128 (R Z3314 u126 126) 128)⟩,⟨⟨Z931,Z4062,Z931,Z931⟩,Z1716,(R (R Z2589 u113 113) u122 122),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3579,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z998,Z4082,Z998,Z998⟩,Z1777,Z2679⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3789,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1196,Z4152,Z1196,Z1196⟩,(R u71 Z1997 71),Z2815⟩,⟨⟨Z578,Z3932,Z578,Z578⟩,Z1415,Z2263,(R u128 Z3097 128)⟩,⟨⟨Z768,(R Z4012 u126 126),Z768,Z768⟩,Z1560,Z2408,Z3355⟩⟩,⟨⟨⟨Z161,Z3641,Z161,Z161⟩,⟨(R u6 Z1069 6),Z4099,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1836,Z2695⟩,⟨⟨Z453,Z3832,Z453,Z453⟩,Z1306,Z2034,Z2843⟩,⟨⟨Z633,Z3956,Z633,Z633⟩,Z1468,Z2306,Z3211⟩,⟨⟨Z852,Z4031,Z852,Z852⟩,Z1590,Z2435,Z3412⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3712,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1105,Z4120,Z1105,Z1105⟩,Z1886,Z2753⟩,⟨⟨Z490,Z3881,Z490,Z490⟩,(R u123 Z1368 123),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u128 Z2887 128)⟩,⟨⟨(R u70 Z677 70),Z3977,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1496,Z2341,(R u128 Z3296 128)⟩,⟨⟨Z898,Z4049,Z898,Z898⟩,(R (R Z1661 u41 41) u49 49),(R u128 Z2481 128),Z3477⟩⟩,⟨⟨⟨Z315,Z3757,Z315,Z315⟩,⟨(R u71 Z1156 71),Z4136,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1946 70),Z2780⟩,⟨⟨Z538,Z3911,Z538,Z538⟩,Z1390,(R (R (R Z2193 u41 41) u44 44) u59 59),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R u71 Z727 71),Z3995,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1531 u126 126),(R Z2381 u126 126),Z3318⟩,⟨⟨Z951,Z4066,Z951,Z951⟩,Z1736,Z2594,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3610,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1002,Z4086,Z1002,Z1002⟩,(R Z1798 u97 97),Z2683⟩,⟨⟨Z427,Z3811,Z427,Z427⟩,⟨Z1207,Z4157,Z1207,Z1207⟩,(R u71 Z2003 71),Z2823⟩,⟨⟨(R Z602 u5 5),Z3937,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1419,Z2267,(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨Z784,Z4016,Z784,Z784⟩,Z1564,Z2412,Z3375⟩⟩,⟨⟨⟨Z187,Z3653,Z187,Z187⟩,⟨(R u6 Z1076 6),Z4104,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1841,Z2700⟩,⟨⟨Z460,Z3860,Z460,Z460⟩,(R (R Z1319 u89 89) u122 122),Z2043,Z2847⟩,⟨⟨(R u6 Z648 6),Z3960,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2325 u105 105) u125 125),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z860,Z4035,Z860,Z860⟩,(R Z1612 u64 64),(R (R Z2456 u44 44) u64 64),Z3427⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3718,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u7 Z1120 7),Z4124,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1905,Z2759⟩,⟨⟨Z503,Z3896,Z503,Z503⟩,Z1377,Z2156,(R u128 Z2899 128)⟩,⟨⟨(R u7 Z694 7),Z3983,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1502,Z2346,(R u128 Z3300 128)⟩,⟨⟨Z905,Z4054,Z905,Z905⟩,Z1698,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3488⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3761,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1170,Z4140,Z1170,Z1170⟩,(R u70 Z1951 70),Z2786⟩,⟨⟨(R Z553 u44 44),Z3916,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1394,(R Z2218 u105 105),(R u123 Z3050 123)⟩,⟨⟨Z735,Z3999,Z735,Z735⟩,Z1538,Z2387,Z3323⟩,⟨⟨(R Z973 u52 52),Z4070,(R Z973 u52 52),(R Z973 u52 52)⟩,(R Z1744 u97 97),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3551⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3569,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z979,(R Z4075 u126 126),Z979,Z979⟩,Z1752,Z2639⟩,⟨⟨Z368,Z3778,Z368,Z368⟩,⟨Z1184,(R Z4145 u126 126),Z1184,Z1184⟩,(R u7 Z1968 7),(R Z2805 u126 126)⟩,⟨⟨Z564,Z3921,Z564,Z564⟩,Z1406,Z2254,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z751,Z4004,Z751,Z751⟩,Z1544,Z2393,Z3335⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3616,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1034,Z4091,Z1034,Z1034⟩,(R (R Z1824 u44 44) u52 52),Z2688⟩,⟨⟨Z437,Z3824,Z437,Z437⟩,⟨Z1280,Z4162,Z1280,Z1280⟩,Z2017,Z2833⟩,⟨⟨Z616,Z3944,Z616,Z616⟩,Z1426,Z2272,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨(R u1 Z795 1),Z4023,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1572,Z2420,Z3384⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3670,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1093 70),Z4113,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1849,Z2736⟩,⟨⟨Z472,Z3866,Z472,Z472⟩,(R (R Z1344 u25 25) u59 59),Z2054,Z2863⟩,⟨⟨(R u70 Z664 70),Z3968,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1485,Z2330,(R u128 Z3246 128)⟩,⟨⟨Z884,Z4041,Z884,Z884⟩,(R u128 Z1626 128),(R u128 Z2464 128),Z3441⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3735,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1142 71),Z4129,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1924 6),Z2766⟩,⟨⟨Z513,Z3902,Z513,Z513⟩,Z1382,(R (R Z2166 u105 105) u122 122),Z2908⟩,⟨⟨(R u7 Z706 7),Z3988,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1510,Z2357,(R u128 (R Z3311 u126 126) 128)⟩,⟨⟨Z919,Z4059,Z919,Z919⟩,Z1707,Z2580,Z3500⟩⟩⟩,⟨⟨⟨⟨Z35,Z3575,Z35,Z35⟩,⟨Z989,Z4079,Z989,Z989⟩,Z1763,Z2675⟩,⟨⟨(R u65 Z396 65),Z3784,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1191,Z4149,Z1191,Z1191⟩,(R u71 Z1988 71),Z2812⟩,⟨⟨Z575,Z3928,Z575,Z575⟩,Z1412,Z2260,(R u128 (R u123 Z3085 123) 128)⟩,⟨⟨Z760,Z4008,Z760,Z760⟩,Z1552,Z2401,Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3632,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1053 u69 69) u81 81),Z4096,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,Z1828,Z2692⟩,⟨⟨Z448,Z3829,Z448,Z448⟩,⟨(R (R Z1292 u25 25) u58 58),Z4166,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z2025,Z2837⟩,⟨⟨Z625,Z3951,Z625,Z625⟩,(R Z1449 u25 25),(R u61 Z2279 61),(R u61 Z3167 61)⟩,⟨⟨Z847,Z4028,Z847,Z847⟩,Z1585,Z2427,Z3390⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3707,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1100 70),Z4117,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1876 u5 5),(R Z2750 u125 125)⟩,⟨⟨Z480,Z3876,Z480,Z480⟩,(R u123 Z1355 123),Z2117,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u70 Z673 70),Z3974,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1492,Z2335,(R u123 Z3256 123)⟩,⟨⟨(R Z894 u81 81),(R Z4046 u126 126),(R Z894 u81 81),(R Z894 u81 81)⟩,(R u128 Z1633 128),(R u128 Z2475 128),Z3470⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3752,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1152 71),Z4133,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1940 70),Z2771⟩,⟨⟨Z527,Z3908,Z527,Z527⟩,Z1386,Z2170,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R u71 Z721 71),Z3992,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1519,Z2366,(R u128 Z3315 128)⟩,⟨⟨Z933,Z4063,Z933,Z933⟩,Z1730,(R (R Z2591 u113 113) u122 122),Z3510⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3591,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z999,Z4083,Z999,Z999⟩,Z1778,Z2680⟩,⟨⟨Z421,Z3791,Z421,Z421⟩,⟨Z1200,Z4153,Z1200,Z1200⟩,(R u71 Z1999 71),Z2817⟩,⟨⟨Z579,Z3934,Z579,Z579⟩,Z1416,Z2264,Z3098⟩,⟨⟨Z771,Z4013,Z771,Z771⟩,Z1561,Z2409,Z3359⟩⟩,⟨⟨⟨Z162,Z3642,Z162,Z162⟩,⟨(R u6 Z1071 6),(R Z4100 u126 126),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1837,Z2697⟩,⟨⟨Z454,Z3854,Z454,Z454⟩,Z1312,Z2035,Z2844⟩,⟨⟨(R u6 Z635 6),Z3957,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1476 u89 89) u125 125),Z2311,(R u61 Z3225 61)⟩,⟨⟨Z854,Z4032,Z854,Z854⟩,Z1595,Z2437,Z3413⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3713,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1110,(R Z4121 u126 126),Z1110,Z1110⟩,Z1892,Z2754⟩,⟨⟨Z493,Z3883,Z493,Z493⟩,(R Z1369 u89 89),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u128 Z2890 128)⟩,⟨⟨(R u70 Z679 70),Z3978,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1497,Z2342,(R u128 Z3297 128)⟩,⟨⟨Z900,Z4050,Z900,Z900⟩,Z1693,Z2483,Z3479⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3758,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1158,Z4137,Z1158,Z1158⟩,(R u70 Z1947 70),Z2782⟩,⟨⟨(R Z550 u44 44),Z3912,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1391,(R (R (R Z2194 u41 41) u44 44) u59 59),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u71 Z729 71),Z3996,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1533 u126 126),Z2382,Z3319⟩,⟨⟨Z952,Z4067,Z952,Z952⟩,(R Z1741 u97 97),Z2613,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3611,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1003,Z4087,Z1003,Z1003⟩,Z1799,Z2684⟩,⟨⟨Z428,Z3816,Z428,Z428⟩,⟨Z1210,Z4158,Z1210,Z1210⟩,(R u71 Z2004 71),Z2824⟩,⟨⟨(R Z604 u5 5),Z3938,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1420,Z2268,(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨Z786,Z4017,Z786,Z786⟩,Z1566,Z2414,Z3376⟩⟩,⟨⟨⟨Z188,Z3654,Z188,Z188⟩,⟨(R u6 Z1077 6),Z4108,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1843,(R u61 Z2702 61)⟩,⟨⟨Z463,Z3861,Z463,Z463⟩,(R (R Z1320 u89 89) u122 122),Z2045,Z2850⟩,⟨⟨(R u6 Z650 6),Z3961,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1480 u89 89) u125 125),(R Z2326 u125 125),(R u128 (R u123 Z3242 123) 128)⟩,⟨⟨Z863,Z4037,Z863,Z863⟩,(R Z1613 u64 64),(R (R Z2458 u44 44) u64 64),Z3432⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3719,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1127 7),Z4125,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1918 6),Z2760⟩,⟨⟨Z504,Z3897,Z504,Z504⟩,Z1378,Z2158,(R u128 Z2900 128)⟩,⟨⟨(R u7 Z695 7),Z3984,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1505,Z2348,(R u128 Z3307 128)⟩,⟨⟨Z907,Z4055,Z907,Z907⟩,Z1699,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3489⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3762,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1172,Z4141,Z1172,Z1172⟩,Z1952,Z2791⟩,⟨⟨Z557,Z3917,Z557,Z557⟩,Z1395,Z2250,Z3052⟩,⟨⟨Z739,Z4000,Z739,Z739⟩,Z1539,Z2388,Z3327⟩,⟨⟨(R Z975 u52 52),Z4071,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1745,(R (R Z2619 u52 52) u59 59),Z3563⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1846902 ok1846902)
