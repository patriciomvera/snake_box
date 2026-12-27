import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 25233924152) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 11275378728) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738356260897) (lf 14967070875)) (node (node (lf 1695919) (lf 3547567) (lf 1695919) (lf 1695919)) (node (lf 1053944579064430763) (lf 17046683655) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1630279) (lf 141302345490653)) (node (node (lf 10330428896601853558792) (lf 3473717) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8855301943827497320592) (lf 11275305000) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 981897982156300482) (lf 128108474212521)) (node (node (lf 14966595743) (lf 3490145) (lf 14966595743) (lf 14966595743)) (node (lf 103916399583387) (lf 125358687682646) (lf 103916399583387) (lf 103916399583387)) (lf 8855446076609906966672) (lf 69826438324327))) (node (node (node (lf 172037) (lf 876603) (lf 172037) (lf 172037)) (node (lf 127005338427555) (lf 15033475168) (lf 127005338427555) (lf 127005338427555)) (lf 141300197728441) (lf 123709890977949)) (node (node (lf 10403094675) (lf 3260687) (lf 10403094675) (lf 10403094675)) (node (lf 12685025453) (lf 14362484822) (lf 12685025453) (lf 12685025453)) (lf 127007486173379) (lf 9445746397716005126304)) (node (node (lf 7969822186296669536392) (lf 3375425) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3825524759) (lf 105565599039546) (lf 3825524759) (lf 3825524759)) (lf 14832771277) (lf 131407546245323)) (node (node (lf 87045020344130017658339344) (lf 3441003) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 68723839311925) (lf 126458870415456) (lf 68723839311925) (lf 68723839311925)) (lf 186923151433748) (lf 140203907735727))) (node (node (node (lf 1122313) (lf 140754603065566) (lf 1122313) (lf 1122313)) (node (lf 101716705222823) (lf 1105937) (lf 101716705222823) (lf 101716705222823)) (lf 1450199766641705027) (lf 69825364418591)) (node (node (lf 83418980732527781374738436) (lf 3178785) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702699) (lf 1187964) (lf 11879702699) (lf 11879702699)) (lf 1477224663142137864) (lf 129757741613220)) (node (node (lf 981871590655615122) (lf 3424585) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8120639513) (lf 14631305280) (lf 8120639513) (lf 8120639513)) (lf 14027448523) (lf 68726792478797)) (node (node (lf 2617548835) (lf 3539313) (lf 2617548835) (lf 2617548835)) (node (lf 864795044787683484) (lf 139653412798566) (lf 864795044787683484) (lf 864795044787683484)) (lf 14430036119) (lf 62129856946225))) (node (node (node (lf 1417349) (lf 1157564758855909568) (lf 1417349) (lf 1417349)) (node (lf 8560118009301034123400) (lf 14362402902) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55531042086981) (lf 140202699579551)) (node (node (lf 47830836387863) (lf 3326247) (lf 47830836387863) (lf 47830836387863)) (node (lf 62125695672361) (lf 136349643374616) (lf 62125695672361) (lf 62125695672361)) (lf 7969930299079227113608) (lf 130857387475110)) (node (node (lf 14832378013) (lf 3408215) (lf 14832378013) (lf 14832378013)) (node (lf 136901614280857) (lf 131954818023496) (lf 136901614280857) (lf 136901614280857)) (lf 62128917192781) (lf 132507057823949)) (node (node (lf 55528894308389) (lf 3473789) (lf 55528894308389) (lf 55528894308389)) (lf 8523341883) (lf 136903762026649) (lf 132507057856721)))) (node (node (node (node (lf 1204357) (lf 136904835801273) (lf 1204357) (lf 1204357)) (node (lf 2751782947) (lf 12483338298) (lf 2751782947) (lf 2751782947)) (lf 11806208975238779502624) (lf 1810525)) (node (node (lf 270353) (lf 3227913) (lf 270353) (lf 270353)) (node (lf 4094009387) (lf 11275477032) (lf 4094009387) (lf 4094009387)) (lf 56630687899719) (lf 123710025179297)) (node (node (lf 84122774184073) (lf 3408183) (lf 84122774184073) (lf 84122774184073)) (node (lf 33538661720085) (lf 109963242962996) (lf 33538661720085) (lf 33538661720085)) (lf 5167996997) (lf 136904835670185)) (node (node (lf 12819095703) (lf 3391845) (lf 12819095703) (lf 12819095703)) (node (lf 855787295844155546) (lf 136353804124246) (lf 855787295844155546) (lf 855787295844155546)) (lf 1794261) (lf 110621361578709332567834670))) (node (node (node (lf 1220741) (lf 8389369917) (lf 1220741) (lf 1220741)) (node (lf 1035923583015338118) (lf 15436128358) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 106115288670369) (lf 1008927827197329612)) (node (node (lf 1269907) (lf 3178773) (lf 1269907) (lf 1269907)) (node (lf 15906349229) (lf 15033573472) (lf 15906349229) (lf 15906349229)) (lf 8486430125394151096454) (lf 59930162274341)) (node (node (lf 32437539397651) (lf 3506497) (lf 32437539397651) (lf 32437539397651)) (node (lf 170428060712982) (lf 14631256122) (lf 170428060712982) (lf 170428060712982)) (lf 15906611405) (lf 130857723322570)) (node (node (lf 123705863954585) (lf 3342701) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723570810909) (lf 15033401440) (lf 68723570810909) (lf 68723570810909)) (lf 14564368581) (lf 140203773485263))) (node (node (node (lf 79791760605864921497911300) (lf 140203706269886) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716705222821) (lf 11275395112) (lf 101716705222821) (lf 101716705222821)) (lf 13624729795) (lf 123710025195727)) (node (node (lf 99516339658901) (lf 3359011) (lf 99516339658901) (lf 99516339658901)) (node (lf 11745452199) (lf 98966247473176) (lf 11745452199) (lf 11745452199)) (lf 119311039013063) (lf 196819964190790)) (node (node (lf 2214830101) (lf 3342667) (lf 2214830101) (lf 2214830101)) (node (lf 31339638497305) (lf 128655746220096) (lf 31339638497305) (lf 31339638497305)) (lf 13893198023) (lf 68727060930637)) (node (node (lf 11476967587) (lf 3424633) (lf 11476967587) (lf 11476967587)) (node (lf 1564735) (lf 139653681234026) (lf 1564735) (lf 1564735)) (lf 136903762043093) (lf 1657386792662171696))) (node (node (node (lf 1679533) (lf 3162371) (lf 1679533) (lf 1679533)) (node (lf 10994520702001000833058) (lf 15301640199) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125907571876035) (lf 9371954918370892693662)) (node (node (lf 87421443301523) (lf 3457321) (lf 87421443301523) (lf 87421443301523)) (node (lf 91882494582086001678942224) (lf 102265856147496) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8560262142083443753096) (lf 128108608659625)) (node (node (lf 8117414157133615939732) (lf 3539287) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136901614182553) (lf 117661971955796) (lf 136901614182553) (lf 136901614182553)) (lf 101553901350691461298487312) (lf 1080994218401956012)) (node (node (lf 95119098552483) (lf 3383707) (lf 95119098552483) (lf 95119098552483)) (lf 106115691405487) (lf 136903761928345) (lf 132506789224625)))) (node (node (node (node (lf 1335431) (lf 136904768684216) (lf 1335431) (lf 1335431)) (node (lf 6912548903) (lf 13422862408) (lf 6912548903) (lf 6912548903)) (lf 106115691421873) (lf 68725987057741)) (node (node (lf 1319057) (lf 3195149) (lf 1319057) (lf 1319057)) (node (lf 4094009381) (lf 12483436602) (lf 4094009381) (lf 4094009381)) (lf 98530627489893313900199942) (lf 123709890961569)) (node (node (lf 88520954912905) (lf 3522871) (lf 88520954912905) (lf 88520954912905)) (node (lf 11363464596172608667668) (lf 123157382692916) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 6241755205) (lf 9150634525732254580904)) (node (node (lf 1318945) (lf 3539301) (lf 1318945) (lf 1318945)) (node (lf 35738222026805) (lf 15302606948) (lf 35738222026805) (lf 35738222026805)) (lf 1761475) (lf 132507192090855))) (node (node (node (lf 73735) (lf 8523735103) (lf 73735) (lf 73735)) (node (lf 26940786663433) (lf 16107217008) (lf 26940786663433) (lf 26940786663433)) (lf 9445602264933595545776) (lf 1008927826794610844)) (node (node (lf 29139004465171) (lf 3375385) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288719399) (lf 15436226662) (lf 3288719399) (lf 3288719399)) (lf 44535120453701) (lf 1603340847750348836)) (node (node (lf 120407194837147) (lf 3178821) (lf 120407194837147) (lf 120407194837147)) (node (lf 3825639465) (lf 128655343566906) (lf 3825639465) (lf 3825639465)) (lf 6376005711) (lf 130857655943338)) (node (node (lf 123708011454621) (lf 3309935) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557187765) (lf 131956697071716) (lf 106115557187765) (lf 106115557187765)) (lf 52232641372183) (lf 9372026984762366017742))) (node (node (node (lf 7379454313395251101828) (lf 141304358904033) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447385737) (lf 12483354682) (lf 128104447385737) (lf 128104447385737)) (lf 46734143692867) (lf 140202833862871)) (node (node (lf 6641530511650192507012) (lf 3195173) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452263) (lf 116558433779736) (lf 16040452263) (lf 16040452263)) (lf 119311039013061) (lf 1612349146650951718)) (node (node (lf 6241361941) (lf 3342673) (lf 6241361941) (lf 6241361941)) (node (lf 66524816023593) (lf 139650862661696) (lf 66524816023593) (lf 66524816023593)) (lf 16040714439) (lf 110016382146554406048989228)) (node (node (lf 24741763391523) (lf 3539321) (lf 24741763391523) (lf 24741763391523)) (node (lf 69823350956091) (lf 16644014200) (lf 69823350956091) (lf 69823350956091)) (lf 136903762043081) (lf 1657386792527724592))) (node (node (node (lf 1302673) (lf 3227907) (lf 1302673) (lf 1302673)) (node (lf 129204227498147) (lf 15704342535) (lf 129204227498147) (lf 129204227498147)) (lf 125907840344261) (lf 53332689952801)) (node (node (lf 963853893275631750) (lf 3309867) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 132503030849705) (lf 117659019165736) (lf 132503030849705) (lf 132503030849705)) (lf 120410416455883) (lf 136904835915977)) (node (node (lf 6375612447) (lf 3162463) (lf 6375612447) (lf 6375612447)) (node (lf 1116994424494424216) (lf 126458065109076) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 132505178595529) (lf 62129856929895)) (node (node (lf 125905692565667) (lf 1089543) (lf 125905692565667) (lf 125905692565667)) (lf 140200686117023) (lf 9150562459341049888920) (lf 9445818464107209818288)))) (node (node (node (node (lf 1597603) (lf 1024107) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 14362386518) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 141300197744825) (lf 12839366271999003951132)) (node (node (lf 1543675923) (lf 3326221) (lf 1543675923) (lf 1543675923)) (node (lf 11611234469) (lf 13422960712) (lf 11611234469) (lf 11611234469)) (lf 127007083520195) (lf 141302345375905)) (node (node (lf 119309428072601) (lf 3211583) (lf 119309428072601) (lf 119309428072601)) (node (lf 103366442524820) (lf 131953475846196) (lf 103366442524820) (lf 103366442524820)) (lf 13758980293) (lf 7449976939)) (node (node (lf 35736342732825) (lf 3457383) (lf 35736342732825) (lf 35736342732825)) (node (lf 33539064504349) (lf 16644784248) (lf 33539064504349) (lf 33539064504349)) (lf 981902380739608722) (lf 140203907735783))) (node (node (node (lf 1122439) (lf 141304358887647) (lf 1122439) (lf 1122439)) (node (lf 10920724715757726105608) (lf 1089660) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 9445602263833815416992) (lf 53332690001951)) (node (node (lf 46731190542357) (lf 3490073) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243495) (lf 16107315312) (lf 4228243495) (lf 4228243495)) (lf 1477224663142154308) (lf 130307497435301)) (node (node (lf 120407194820755) (lf 3162439) (lf 120407194820755) (lf 120407194820755)) (node (lf 4362543129) (lf 139650460008506) (lf 4362543129) (lf 4362543129)) (lf 6375989319) (lf 62129722712109)) (node (node (lf 8265006124671624773776) (lf 3441009) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 103916399665309) (lf 128658296356966) (lf 103916399665309) (lf 103916399665309)) (lf 1540282755446259734) (lf 9372026984762097385646))) (node (node (node (lf 1286289) (lf 141303956250817) (lf 1286289) (lf 1286289)) (node (lf 6789194545579406164104) (lf 13422878792) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55531042021443) (lf 140202699612375)) (node (node (lf 1237015) (lf 3162407) (lf 1237015) (lf 1237015)) (node (lf 35737416622121) (lf 125354526933016) (lf 35737416622121) (lf 35737416622121)) (lf 128106595131529) (lf 130857454854342)) (node (node (lf 12684861595) (lf 3473749) (lf 12684861595) (lf 12684861595)) (node (lf 106115288703129) (lf 123158724870216) (lf 106115288703129) (lf 106115288703129)) (lf 53331750412361) (lf 132507057873101)) (node (node (lf 55528357404707) (lf 3375485) (lf 55528357404707) (lf 55528357404707)) (lf 69823350956079) (lf 136904298930389) (lf 141303419363561))) (node (node (node (lf 1433735) (lf 3416479) (lf 1433735) (lf 1433735)) (node (lf 129205167055019) (lf 16643981319) (lf 129205167055019) (lf 129205167055019)) (lf 8412634141899923931268) (lf 12986944728738600452128)) (node (node (lf 18143619768341) (lf 3309873) (lf 18143619768341) (lf 18143619768341)) (node (lf 132504104607917) (lf 126455112319016) (lf 132504104607917) (lf 132504104607917)) (lf 129207314784459) (lf 132506789388489)) (node (node (lf 6375858207) (lf 3375457) (lf 6375858207) (lf 6375858207)) (node (lf 4228341803) (lf 14228095060) (lf 4228341803) (lf 4228341803)) (lf 132506252353741) (lf 62129856897103)) (node (node (lf 125906229469349) (lf 1187973) (lf 125906229469349) (lf 125906229469349)) (lf 1144019871287591070) (lf 14832853195) (lf 3080313))))) (node (node (node (node (node (lf 548883) (lf 141303956185305) (lf 548883) (lf 548883)) (node (lf 8412526040113757855876) (lf 12080021509) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35738356162593) (lf 122610245001371)) (node (node (lf 927837191354318982) (lf 3383707) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944579064422562) (lf 17046757502) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 47833655337027) (lf 123710025212065)) (node (node (lf 10330428900450345598984) (lf 3506485) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1482805) (lf 139649252048936) (lf 1482805) (lf 1482805)) (lf 1053955576194228418) (lf 136905372803273)) (node (node (lf 10671579287) (lf 3514795) (lf 10671579287) (lf 10671579287)) (node (lf 105015911211163) (lf 126458199326806) (lf 105015911211163) (lf 105015911211163)) (lf 8855446076609906933904) (lf 61030076833839))) (node (node (node (lf 303109) (lf 1702429936700964922) (lf 303109) (lf 303109)) (node (lf 783718705347707014) (lf 15301640197) (lf 783718705347707014) (lf 783718705347707014)) (lf 106115557105825) (lf 121510733455565)) (node (node (lf 1220755) (lf 3293455) (lf 1220755) (lf 1220755)) (node (lf 15906250925) (lf 1785873) (lf 15906250925) (lf 15906250925)) (lf 127008023044291) (lf 9445746397715736690848)) (node (node (lf 7969822190145161576584) (lf 3408193) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228177943) (lf 109963645616186) (lf 4228177943) (lf 4228177943)) (lf 15906513101) (lf 131407546245291)) (node (node (lf 87046200935750735069642768) (lf 3178861) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 68723839311917) (lf 128657893703776) (lf 68723839311917) (lf 68723839311917)) (lf 186922681532436) (lf 140203773485287))) (node (node (node (lf 40134926082057) (lf 140754603065534) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168335497) (lf 1187975) (lf 101716168335497) (lf 101716168335497)) (lf 13356277955) (lf 12913288357932668928030)) (node (node (lf 99516071190675) (lf 3211553) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702695) (lf 17046683665) (lf 11879702695) (lf 11879702695)) (lf 114912455614661) (lf 1062977070777794724)) (node (node (lf 981886983952629915) (lf 3457353) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 35737953542185) (lf 123158187999296) (lf 35737953542185) (lf 35737953542185)) (lf 14027448519) (lf 68727060930661)) (node (node (lf 2886000675) (lf 3252619) (lf 2886000675) (lf 2886000675)) (node (lf 864795044787617948) (lf 131957099724906) (lf 864795044787617948) (lf 864795044787617948)) (lf 999917878962077846) (lf 62129856716849))) (node (node (node (lf 1679493) (lf 1157564758855778496) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034107016) (lf 1785863) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 97926090784102505085681668) (lf 9371954918371161194702)) (node (node (lf 5838675991) (lf 3375401) (lf 5838675991) (lf 5838675991)) (node (lf 62126769446957) (lf 10201563160) (lf 62126769446957) (lf 62126769446957)) (lf 8560226109437932765320) (lf 132506789404901)) (node (node (lf 12684861589) (lf 3424599) (lf 12684861589) (lf 12684861589)) (node (lf 106115288604825) (lf 136352864600136) (lf 106115288604825) (lf 106115288604825)) (lf 62128917192777) (lf 132507057823917)) (node (node (lf 55528894341157) (lf 3506557) (lf 55528894341157) (lf 55528894341157)) (lf 8523341871) (lf 136904298930377) (lf 132507057856689)))) (node (node (node (node (lf 1335429) (lf 140754200363224) (lf 1335429) (lf 1335429)) (node (lf 56627600613411) (lf 12885426181) (lf 56627600613411) (lf 56627600613411)) (lf 11806208975238511067168) (lf 53332555767885)) (node (node (lf 401425) (lf 3260681) (lf 401425) (lf 401425)) (node (lf 3288703013) (lf 12080021521) (lf 3288703013) (lf 3288703013)) (lf 47834057990211) (lf 141302345490641)) (node (node (lf 119307280507029) (lf 3424567) (lf 119307280507029) (lf 119307280507029)) (node (lf 1387141674337476644) (lf 116560312827956) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 5436448837) (lf 9150666052579048063176)) (node (node (lf 14966579351) (lf 3424613) (lf 14966579351) (lf 14966579351)) (node (lf 103366643761306) (lf 14362312790) (lf 103366643761306) (lf 103366643761306)) (lf 1745091) (lf 110620845065368920025317422))) (node (node (node (lf 1351813) (lf 68726792364093) (lf 1351813) (lf 1351813)) (node (lf 1384489) (lf 15704342533) (lf 1384489) (lf 1384489)) (lf 141300197695665) (lf 1008927827197329564)) (node (node (lf 1220629) (lf 3195157) (lf 1220629) (lf 1220629)) (node (lf 8707709976289488486564) (lf 15301640209) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8486466154191170060422) (lf 195720318328900)) (node (node (lf 1270031589472165906) (lf 3522881) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 1396149973103722518) (lf 123157785346106) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 8707854109071898132676) (lf 130857723322538)) (node (node (lf 123708011454623) (lf 3162479) (lf 123708011454623) (lf 123708011454623)) (node (lf 95507501207548606221221916) (lf 139653010145376) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 121510330671253) (lf 140203773485231))) (node (node (node (lf 110512261243017) (lf 141304358969585) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121808009) (lf 12080021511) (lf 97318121808009) (lf 97318121808009)) (lf 1630403) (lf 140202833862875)) (node (node (lf 117108525703317) (lf 3391779) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226795) (lf 102264782405656) (lf 12819226795) (lf 12819226795)) (lf 128107132035271) (lf 196819964190758)) (node (node (lf 4093911069) (lf 3440975) (lf 4093911069) (lf 4093911069)) (node (lf 66524279119913) (lf 131954281152576) (lf 66524279119913) (lf 66524279119913)) (lf 14966972619) (lf 68727060930605)) (node (node (lf 11476983971) (lf 3449251) (lf 11476983971) (lf 11476983971)) (node (lf 4362592315) (lf 136355548954736) (lf 4362592315) (lf 4362592315)) (lf 123709622509769) (lf 13577312605488510795824))) (node (node (node (lf 918828892453732484) (lf 3187075) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994736881380318609451) (lf 15301927012) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 125907840311491) (lf 1843297)) (node (node (lf 118207768879251) (lf 3506473) (lf 118207768879251) (lf 118207768879251)) (node (lf 91882494649641645491191824) (lf 105564391079976) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1663051) (lf 136905372803303)) (node (node (lf 1302559) (lf 3195229) (lf 1302559) (lf 1302559)) (node (lf 864792845361676440) (lf 14631469140) (lf 864792845361676440) (lf 864792845361676440)) (lf 114912858317001) (lf 1067481769849749676)) (node (node (lf 99517145063587) (lf 3441023) (lf 99517145063587) (lf 99517145063587)) (lf 106115691405471) (lf 9150593986187843240136) (lf 9445818464107210014928)))) (node (node (node (node (lf 1597575) (lf 1153058409375531192) (lf 1597575) (lf 1597575)) (node (lf 56628003266595) (lf 14227767301) (lf 56628003266595) (lf 56628003266595)) (lf 106115691421857) (lf 68725987057693)) (node (node (lf 1450129) (lf 3244301) (lf 1450129) (lf 1450129)) (node (lf 7315234853) (lf 12885426193) (lf 7315234853) (lf 7315234853)) (lf 98531217785703672605851654) (lf 141302345474209)) (node (node (lf 119307817394325) (lf 3391803) (lf 119307817394325) (lf 119307817394325)) (node (lf 103916265447589) (lf 125356405981236) (lf 103916265447589) (lf 103916265447589)) (lf 7315497029) (lf 9150666052579047833768)) (node (node (lf 35736342749209) (lf 3359079) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738222026797) (lf 15436824678) (lf 35738222026797) (lf 35738222026797)) (lf 1761427) (lf 140203907735787))) (node (node (node (lf 188423) (lf 8523604031) (lf 188423) (lf 188423)) (node (lf 31339370061833) (lf 16643981317) (lf 31339370061833) (lf 31339370061833)) (lf 9445602264933595545760) (lf 1826911)) (node (node (lf 46731190509587) (lf 3408153) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228259887) (lf 15704342545) (lf 4228259887) (lf 4228259887)) (lf 40136939708425) (lf 130307766132933)) (node (node (lf 102814874558611) (lf 3195205) (lf 102814874558611) (lf 102814874558611)) (node (lf 3825639449) (lf 131953878499386) (lf 3825639449) (lf 3825639449)) (lf 7449747535) (lf 1941613)) (node (node (lf 123708011454617) (lf 3342703) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557187757) (lf 136354743648356) (lf 106115557187757) (lf 106115557187757)) (lf 188022797295686) (lf 9372026984762366017710))) (node (node (node (lf 368669) (lf 141304358904001) (lf 368669) (lf 368669)) (node (lf 101716705222793) (lf 12885426183) (lf 101716705222793) (lf 101716705222793)) (lf 55530236715075) (lf 140202833862863)) (node (node (lf 7822122132367603810436) (lf 3227941) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040583343) (lf 117657945423896) (lf 16040583343) (lf 16040583343)) (lf 128107132035269) (lf 131407277777063)) (node (node (lf 6241624093) (lf 3375445) (lf 6241624093) (lf 6241624093)) (node (lf 66524816023577) (lf 116561655005256) (lf 66524816023577) (lf 66524816023577)) (lf 16040845519) (lf 110016824881924623630434348)) (node (node (lf 29139809902627) (lf 3187075) (lf 29139809902627) (lf 29139809902627)) (node (lf 4362592303) (lf 139654620758136) (lf 4362592303) (lf 4362592303)) (lf 119311441666201) (lf 132507192107241))) (node (node (node (lf 1433745) (lf 3260675) (lf 1433745) (lf 1433745)) (node (lf 129205167038635) (lf 15704580202) (lf 129205167038635) (lf 129205167038635)) (lf 125908377215173) (lf 53332555735073)) (node (node (lf 963857191877664902) (lf 3440943) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 132504104607919) (lf 14631108648) (lf 132504104607919) (lf 132504104607919)) (lf 129206509478091) (lf 136904835915945)) (node (node (lf 2080595991) (lf 3277151) (lf 2080595991) (lf 2080595991)) (node (lf 1116998273120665752) (lf 128657088397396) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 132506252353743) (lf 69826572574827)) (node (node (lf 125906229436579) (lf 1106053) (lf 125906229436579) (lf 125906229436579)) (lf 140200551866543) (lf 9150593986187708924056) (lf 9445818464106941382832)))) (node (node (node (node (lf 873787397950718084) (lf 1024059) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 96218610196643) (lf 1785861) (lf 96218610196643) (lf 96218610196643)) (lf 106115691323553) (lf 12839492374438441746460)) (node (node (lf 1812127763) (lf 3162383) (lf 1812127763) (lf 1812127763)) (node (lf 12684992683) (lf 14227767313) (lf 12684992683) (lf 12684992683)) (lf 118211393167559) (lf 9445746397716005191888)) (node (node (lf 6789122479188201341064) (lf 3277119) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101167217803412) (lf 136351522422836) (lf 101167217803412) (lf 101167217803412)) (lf 14832738507) (lf 7315742763)) (node (node (lf 53328528777241) (lf 3506535) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723570860085) (lf 1785980) (lf 68723570860085) (lf 68723570860085)) (lf 1744981) (lf 132507192058063))) (node (node (node (lf 1237127) (lf 141304358887615) (lf 1237127) (lf 1237127)) (node (lf 10920724719606218145800) (lf 17046683653) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1597507) (lf 69825498701903)) (node (node (lf 46732801155093) (lf 3522841) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468967) (lf 16643981329) (lf 7449468967) (lf 7449468967)) (lf 12101424440460528091144) (lf 129757943210180)) (node (node (lf 120409073901723) (lf 3227975) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120705081) (lf 109964048269376) (lf 8120705081) (lf 8120705081)) (lf 7449731143) (lf 68726792478821)) (node (node (lf 8265006124671624741008) (lf 3457393) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115557138605) (lf 131956831289446) (lf 106115557138605) (lf 106115557138605)) (lf 14967054551) (lf 9372022478413690945710))) (node (node (node (lf 1417361) (lf 141303956119745) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034123428) (lf 14227767303) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 46734412161093) (lf 140202699612367)) (node (node (lf 1677910035) (lf 3211559) (lf 1677910035) (lf 1677910035)) (node (lf 62125695688745) (lf 126454038577176) (lf 62125695688745) (lf 62125695688745)) (lf 128107668971721) (lf 130857454854310)) (node (node (lf 14832345243) (lf 3490133) (lf 14832345243) (lf 14832345243)) (node (lf 136902151184565) (lf 125357748158536) (lf 136902151184565) (lf 136902151184565)) (lf 62127843434569) (lf 132507057873069)) (node (node (lf 55528894275619) (lf 3391869) (lf 55528894275619) (lf 55528894275619)) (lf 69823350956063) (lf 123709622493337) (lf 132507192074449))) (node (node (node (lf 1695879) (lf 3449251) (lf 1695879) (lf 1695879)) (node (lf 129205167022243) (lf 16644104312) (lf 129205167022243) (lf 129205167022243)) (lf 8412670170696942895236) (lf 1585320401457250336)) (node (node (lf 18143619768329) (lf 3375413) (lf 18143619768329) (lf 18143619768329)) (node (lf 132504104607913) (lf 128654135607336) (lf 132504104607913) (lf 132504104607913)) (lf 129206509461699) (lf 132506789388457)) (node (node (lf 10805829787) (lf 3408225) (lf 10805829787) (lf 10805829787)) (node (lf 11584834534455803985946) (lf 139652204838996) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 132506252353737) (lf 62129856897071)) (node (node (lf 125906229502117) (lf 10200743941) (lf 125906229502117) (lf 125906229502117)) (lf 1144019321196232862) (lf 14832853147) (lf 25233924152))))) (node (node (node (node (node (lf 548899) (lf 141303956185273) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 12080685108) (lf 1368103) (lf 1368103)) (lf 11806208975238779568176) (lf 14698504347)) (node (node (lf 1187857) (lf 3178761) (lf 1187857) (lf 1187857)) (node (lf 1417261) (lf 10200743953) (lf 1417261) (lf 1417261)) (lf 47834058006599) (lf 123710025179345)) (node (node (lf 10330428900450345582600) (lf 3522869) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 33538930286629) (lf 102266661453876) (lf 33538930286629) (lf 33538930286629)) (lf 1053962173398212802) (lf 136905372803241)) (node (node (lf 12819095707) (lf 3539297) (lf 12819095707) (lf 12819095707)) (node (lf 104466222637226) (lf 128657222615126) (lf 104466222637226) (lf 104466222637226)) (lf 8855446076609772716176) (lf 69826438291535))) (node (node (node (lf 565253) (lf 8389501021) (lf 565253) (lf 565253)) (node (lf 1035920284480454790) (lf 15301910628) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 141300197728433) (lf 121510733455517)) (node (node (lf 10403111059) (lf 3326223) (lf 10403111059) (lf 10403111059)) (node (lf 12684992677) (lf 1786001) (lf 12684992677) (lf 12684992677)) (lf 127008023109831) (lf 9445746396616225063072)) (node (node (lf 7969822190145161560200) (lf 3440961) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 170428463513638) (lf 116560715481146) (lf 170428463513638) (lf 170428463513638)) (lf 14832738501) (lf 130307900137643)) (node (node (lf 88521357631641) (lf 3195245) (lf 88521357631641) (lf 88521357631641)) (node (lf 68723839311901) (lf 131956428636256) (lf 68723839311901) (lf 68723839311901)) (lf 1531274456545656852) (lf 131407411994831))) (node (node (node (lf 79790579942186610048679940) (lf 140754602934462) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128105521160359) (lf 10200743943) (lf 128105521160359) (lf 128105521160359)) (lf 13624713411) (lf 12913288357382309134366)) (node (node (lf 99516339626131) (lf 3244321) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819243183) (lf 17046839422) (lf 12819243183) (lf 12819243183)) (lf 119310502125765) (lf 1892455)) (node (node (lf 981886983818403986) (lf 3490121) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35737953542169) (lf 125357211287616) (lf 35737953542169) (lf 35737953542169)) (lf 14966989007) (lf 62129722662989)) (node (node (lf 1306066984232058915) (lf 3375481) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 851282596235411612) (lf 136355146301546) (lf 851282596235411612) (lf 851282596235411612)) (lf 123709622509781) (lf 62129722499121))) (node (node (node (lf 1417373) (lf 1157564758318907584) (lf 1417373) (lf 1417373)) (node (lf 1400875) (lf 1785991) (lf 1400875) (lf 1400875)) (lf 97926681079912863791333380) (lf 8265145767599913156766)) (node (node (lf 5838659603) (lf 3408169) (lf 5838659603) (lf 5838659603)) (node (lf 62126769446953) (lf 139648178307096) (lf 62126769446953) (lf 62126769446953)) (lf 8560262138234951729288) (lf 136904835916005)) (node (node (lf 14832345237) (lf 3473751) (lf 14832345237) (lf 14832345237)) (node (lf 136902151184553) (lf 13422788680) (lf 136902151184553) (lf 136902151184553)) (lf 101553310987325458780586000) (lf 1080994218402152652)) (node (node (lf 88253503491431971867082756) (lf 3539325) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8523341855) (lf 123709622395033) (lf 132507057660081)))) (node (node (node (node (lf 1597573) (lf 140754200363192) (lf 1597573) (lf 1597573)) (node (lf 3154452519) (lf 12885991488) (lf 3154452519) (lf 3154452519)) (lf 11806208974138999439392) (lf 68725987057749)) (node (node (lf 663569) (lf 3326217) (lf 663569) (lf 663569)) (node (lf 4094042157) (lf 12080783412) (lf 4094042157) (lf 4094042157)) (lf 56630687883331) (lf 123710025113761)) (node (node (lf 119307817394327) (lf 3473719) (lf 119307817394327) (lf 119307817394327)) (node (lf 1387141674337476628) (lf 117659824472116) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 6241787981) (lf 9150666052579048063144)) (node (node (lf 14966841503) (lf 3457381) (lf 14966841503) (lf 14966841503)) (node (lf 104466155389082) (lf 139652339056726) (lf 104466155389082) (lf 104466155389082)) (lf 1745043) (lf 110621361578709332567638062))) (node (node (node (lf 1613957) (lf 1711436585126035516) (lf 1613957) (lf 1613957)) (node (lf 26940786663461) (lf 15704563818) (lf 26940786663461) (lf 26940786663461)) (lf 141300197630113) (lf 1008927827197264028)) (node (node (lf 29138736029715) (lf 3227925) (lf 29138736029715) (lf 29138736029715)) (node (lf 1433647) (lf 15302008932) (lf 1433647) (lf 1433647)) (lf 8486466157489704943750) (lf 195720318328868)) (node (node (lf 1270046982769180699) (lf 3547567) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1515577) (lf 125356808634426) (lf 1515577) (lf 1515577)) (lf 1695823) (lf 1071986469458493610)) (node (node (lf 106113677893785) (lf 3211631) (lf 106113677893785) (lf 106113677893785)) (node (lf 95509714830349899919622172) (lf 126459138850916) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 990910679573102740) (lf 140203773452495))) (node (node (node (lf 6198790635083801870468) (lf 141304358969569) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289445) (lf 12080701492) (lf 128104984289445) (lf 128104984289445)) (lf 1663171) (lf 123710025195679)) (node (node (lf 117110136316053) (lf 3522851) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452267) (lf 105563317338136) (lf 16040452267) (lf 16040452267)) (lf 128107668906183) (lf 196819494158374)) (node (node (lf 6241394717) (lf 3178833) (lf 6241394717) (lf 6241394717)) (node (lf 66524279119897) (lf 136352327729216) (lf 66524279119897) (lf 66524279119897)) (lf 16040714443) (lf 68726792429645)) (node (node (lf 93469629776035) (lf 3473785) (lf 93469629776035) (lf 93469629776035)) (node (lf 35738356244527) (lf 16107143280) (lf 35738356244527) (lf 35738356244527)) (lf 136904298930391) (lf 13577312605488510795824))) (node (node (node (lf 647215) (lf 3195139) (lf 647215) (lf 647215)) (node (lf 129204361732267) (lf 15435874311) (lf 129204361732267) (lf 129204361732267)) (lf 125908377182403) (lf 53332690051153)) (node (node (lf 118208171548823) (lf 3522857) (lf 118208171548823) (lf 118208171548823)) (node (lf 106114751783085) (lf 109962437656616) (lf 106114751783085) (lf 106114751783085)) (lf 1486230763086635074) (lf 132506789404873)) (node (node (lf 2214846487) (lf 3277149) (lf 2214846487) (lf 2214846487)) (node (lf 1116998273120764072) (lf 123159530176596) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 132505178595533) (lf 1080994217999302828)) (node (node (lf 125905424130211) (lf 3473791) (lf 125905424130211) (lf 125905424130211)) (lf 140200686117051) (lf 8265118743802991411352) (lf 9445818464107210014896)))) (node (node (node (node (lf 1335443) (lf 1153058409375531192) (lf 1335443) (lf 1335443)) (node (lf 6912532515) (lf 14228168788) (lf 6912532515) (lf 6912532515)) (lf 141300197744829) (lf 68725718556749)) (node (node (lf 1712273) (lf 3260685) (lf 1712273) (lf 1712273)) (node (lf 7315365933) (lf 12886089792) (lf 7315365933) (lf 7315365933)) (lf 113812943986883) (lf 123709622460577)) (node (node (lf 119307280490633) (lf 3178813) (lf 119307280490633) (lf 119307280490633)) (node (lf 103915996881045) (lf 126455917625396) (lf 103915996881045) (lf 103915996881045)) (lf 7315628109) (lf 9150666052578913616040)) (node (node (lf 53328528793625) (lf 3408231) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723839311931) (lf 15705260138) (lf 68723839311931) (lf 68723839311931)) (lf 1794243) (lf 132507192090831))) (node (node (node (lf 319495) (lf 69826438225983) (lf 319495) (lf 319495)) (node (lf 89462576903014139050622984) (lf 16644087928) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9445602264933595480224) (lf 53332690001999)) (node (node (lf 46732801122323) (lf 3424537) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449485359) (lf 15704662122) (lf 7449485359) (lf 7449485359)) (lf 44535120453641) (lf 130307766132901)) (node (node (lf 120409073885339) (lf 3227973) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120639541) (lf 136351925076026) (lf 8120639541) (lf 8120639541)) (lf 5302214727) (lf 62129722712165)) (node (node (lf 7084274890716363292816) (lf 3375473) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115557187741) (lf 15301836900) (lf 106115557187741) (lf 106115557187741)) (lf 188022797295638) (lf 8855513644349823500462))) (node (node (node (lf 630829) (lf 141304358772929) (lf 630829) (lf 630829)) (node (lf 128104984289417) (lf 12886007872) (lf 128104984289417) (lf 128104984289417)) (lf 46734412128323) (lf 140202833862815)) (node (node (lf 7822230218758660702340) (lf 3309861) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8781505959783715651750) (lf 14630977560) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128107668906181) (lf 128108608413863)) (node (node (lf 10805813403) (lf 3391829) (lf 10805813403) (lf 10805813403)) (node (lf 66524279021593) (lf 117661166649416) (lf 66524279021593) (lf 66524279021593)) (lf 8781650092566125297862) (lf 110016824868412175078228012)) (node (node (lf 55528088969251) (lf 3219847) (lf 55528088969251) (lf 55528088969251)) (node (lf 4362592287) (lf 17046683772) (lf 4362592287) (lf 4362592287)) (lf 136903762043033) (lf 141303419363565))) (node (node (node (lf 1695889) (lf 3326211) (lf 1695889) (lf 1695889)) (node (lf 102816082649251) (lf 16107044871) (lf 102816082649251) (lf 102816082649251)) (lf 125908377247941) (lf 1585320401457348688)) (node (node (lf 963857191810515078) (lf 3178801) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106114751766697) (lf 123156577386536) (lf 106114751766697) (lf 106114751766697)) (lf 120410282221763) (lf 128108608430249)) (node (node (lf 4228112407) (lf 3318163) (lf 4228112407) (lf 4228112407)) (node (lf 1531963) (lf 131955623329876) (lf 1531963) (lf 1531963)) (lf 123709085556937) (lf 62129856929871)) (node (node (lf 99517413531813) (lf 1187845) (lf 99517413531813) (lf 99517413531813)) (lf 140200551866527) (lf 122610379350219) (lf 9445818463007429755056)))) (node (node (node (node (lf 1089541) (lf 1040491) (lf 1089541) (lf 1089541)) (node (lf 127004935774371) (lf 1785989) (lf 127004935774371) (lf 127004935774371)) (lf 141300197744817) (lf 123709890978005)) (node (node (lf 1234000593027235859) (lf 3211535) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 15906218155) (lf 14228267092) (lf 15906218155) (lf 15906218155)) (lf 127007486189767) (lf 8302034753247350751392)) (node (node (lf 7969714099905612644488) (lf 3309887) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103366241058964) (lf 12080611380) (lf 103366241058964) (lf 103366241058964)) (lf 15906480331) (lf 7449960491)) (node (node (lf 53330676293661) (lf 3539303) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738221977645) (lf 17047437438) (lf 35738221977645) (lf 35738221977645)) (lf 51132995510293) (lf 132507192058031))) (node (node (node (lf 1368199) (lf 141304358756543) (lf 1368199) (lf 1368199)) (node (lf 10920724719606218129416) (lf 17046741118) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 4765294659) (lf 69825498701855)) (node (node (lf 46732801187861) (lf 3195163) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449600047) (lf 16644186232) (lf 7449600047) (lf 7449600047)) (lf 1477220814650114056) (lf 129757943210148)) (node (node (lf 120409073868947) (lf 3375433) (lf 120409073868947) (lf 120409073868947)) (node (lf 3825541145) (lf 116561118134336) (lf 3825541145) (lf 3825541145)) (lf 7449862223) (lf 59930565189709)) (node (node (lf 8265006124671490523280) (lf 3482023) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115557138589) (lf 136354877866086) (lf 106115557138589) (lf 106115557138589)) (lf 14564384967) (lf 1974385))) (node (node (node (lf 1679505) (lf 141303419248833) (lf 1679505) (lf 1679505)) (node (lf 8560081976655523119240) (lf 14228185172) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55530505183301) (lf 140202699612319)) (node (node (lf 47830433718291) (lf 3227943) (lf 47830433718291) (lf 47830433718291)) (node (lf 62126769446959) (lf 128653061865496) (lf 62126769446959) (lf 62126769446959)) (lf 128107668906121) (lf 127558852591782)) (node (node (lf 10805813397) (lf 3539285) (lf 10805813397) (lf 10805813397)) (node (lf 101716973658265) (lf 126457259802696) (lf 101716973658265) (lf 101716973658265)) (lf 62128917192783) (lf 130307900350669)) (node (node (lf 29140078370853) (lf 3416479) (lf 29140078370853) (lf 29140078370853)) (lf 4228341807) (lf 136903762026697) (lf 141303419363505))) (node (node (node (lf 1433759) (lf 3482023) (lf 1433759) (lf 1433759)) (node (lf 837765199746654370) (lf 1015815) (lf 837765199746654370) (lf 837765199746654370)) (lf 8412670172895966150788) (lf 1585320401323032608)) (node (node (lf 18143619751945) (lf 3391797) (lf 18143619751945) (lf 18143619751945)) (node (lf 7084346957107568115856) (lf 131952670539816) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 129207314800843) (lf 136904835899593)) (node (node (lf 10805829783) (lf 3440993) (lf 10805829783) (lf 10805829783)) (node (lf 105016045559979) (lf 14631485526) (lf 105016045559979) (lf 105016045559979)) (lf 8265082710607389065360) (lf 69826572574799)) (node (node (lf 6641602578041397330052) (lf 10201636888) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1581121) (lf 121510733373595) (lf 25233924152))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 141303956054201) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 25841275035683) (lf 12482723845) (lf 25841275035683) (lf 25841275035683)) (lf 11806208975238779568160) (lf 999920078253801626)) (node (node (lf 139273) (lf 3211529) (lf 139273) (lf 139273)) (node (lf 3288703019) (lf 10201735192) (lf 3288703019) (lf 3288703019)) (lf 56630151028807) (lf 141302345490649)) (node (node (lf 88520954929301) (lf 3359031) (lf 88520954929301) (lf 88520954929301)) (node (lf 31339638464533) (lf 105565196386356) (lf 31339638464533) (lf 31339638464533)) (lf 1679437) (lf 132506789159081)) (node (node (lf 14966579355) (lf 3375461) (lf 14966579355) (lf 14966579355)) (node (lf 104466222637210) (lf 131955757547606) (lf 104466222637210) (lf 104466222637210)) (lf 1761493) (lf 69826438291503))) (node (node (node (lf 1122437) (lf 8389500989) (lf 1122437) (lf 1122437)) (node (lf 1035923583082487942) (lf 15435874309) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 141300197728417) (lf 123709890928797)) (node (node (lf 1237139) (lf 3522835) (lf 1237139) (lf 1237139)) (node (lf 15906218149) (lf 15033171985) (lf 15906218149) (lf 15906218149)) (lf 7896134315035445444742) (lf 1876069)) (node (node (lf 1269787) (lf 3473729) (lf 1269787) (lf 1269787)) (node (lf 170428463513622) (lf 117660227125306) (lf 170428463513622) (lf 170428463513622)) (lf 15906480325) (lf 131407411765419)) (node (node (lf 106113677910169) (lf 3309933) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723570810925) (lf 136354475212896) (lf 68723570810925) (lf 68723570810925)) (lf 1531274456545656852) (lf 131407411994799))) (node (node (node (lf 79791760533807327459983364) (lf 1153061708313116862) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104447402121) (lf 10201653272) (lf 128104447402121) (lf 128104447402121)) (lf 1614019) (lf 123710025195735)) (node (node (lf 117110136283283) (lf 3277089) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040468655) (lf 92369177608216) (lf 16040468655) (lf 16040468655)) (lf 128106595147973) (lf 61029808136231)) (node (node (lf 1286173) (lf 3195211) (lf 1286173) (lf 1286173)) (node (lf 66524816023605) (lf 126456722931776) (lf 66524816023605) (lf 66524816023605)) (lf 16040730831) (lf 62129722662957)) (node (node (lf 11208532131) (lf 3408249) (lf 11208532131) (lf 11208532131)) (node (lf 864795044384964764) (lf 15704490090) (lf 864795044384964764) (lf 864795044384964764)) (lf 119311441764553) (lf 1657386792662171728))) (node (node (node (lf 1679517) (lf 1157561459784024256) (lf 1679517) (lf 1679517)) (node (lf 58826892337187) (lf 15033491552) (lf 58826892337187) (lf 58826892337187)) (lf 112713432342723) (lf 9371954918371161194654)) (node (node (lf 5838725143) (lf 3424553) (lf 5838725143) (lf 5838725143)) (node (lf 91880723694654925561987088) (lf 98967321215016) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8560262142083443769480) (lf 128108608659657)) (node (node (lf 14832607389) (lf 3490135) (lf 14832607389) (lf 14832607389)) (node (lf 136902151184537) (lf 139651399532616) (lf 136902151184537) (lf 136902151184537)) (lf 101553901283135817486237712) (lf 1080994218402152620)) (node (node (lf 88255274378863047984037892) (lf 3359103) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 96114251527134608856825886) (lf 136904298930329) (lf 141303419314385)))) (node (node (node (node (lf 1204359) (lf 140754200232120) (lf 1204359) (lf 1204359)) (node (lf 56628003282983) (lf 13422362629) (lf 56628003282983) (lf 56628003282983)) (lf 106115691421881) (lf 53332555767837)) (node (node (lf 1187977) (lf 3178765) (lf 1187977) (lf 1187977)) (node (lf 7315267629) (lf 12482723857) (lf 7315267629) (lf 7315267629)) (lf 56630687948871) (lf 123709890961617)) (node (node (lf 119309428007063) (lf 3506487) (lf 119309428007063) (lf 119309428007063)) (node (lf 1387139475112755220) (lf 14631206964) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 7315529805) (lf 8855486620552901755048)) (node (node (lf 8191210140627843104918) (lf 3506533) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1548349) (lf 15034171488) (lf 1548349) (lf 1548349)) (lf 1794263) (lf 110621361574202983892762670))) (node (node (node (lf 1105927) (lf 2089087) (lf 1105927) (lf 1105927)) (node (lf 22542605918217) (lf 16107044869) (lf 22542605918217) (lf 22542605918217)) (lf 7121298999747529801888) (lf 995415378645057692)) (node (node (lf 46730922074131) (lf 3277077) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288719403) (lf 15435874321) (lf 3288719403) (lf 3288719403)) (lf 1646665) (lf 195719848296484)) (node (node (lf 102815008792731) (lf 3490115) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543157) (lf 126456320278586) (lf 4362543157) (lf 4362543157)) (lf 5436465223) (lf 129758144315562)) (node (node (lf 123705863938201) (lf 3285391) (lf 123705863938201) (lf 123705863938201)) (node (lf 95509714816837451367415836) (lf 128658162139236) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 1761367) (lf 140203773452463))) (node (node (node (lf 7379382255801213173892) (lf 141304358969537) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160357) (lf 12482723847) (lf 128105521160357) (lf 128105521160357)) (lf 1613893) (lf 123710025162959)) (node (node (lf 117110136348821) (lf 3178789) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226791) (lf 109961363914776) (lf 12819226791) (lf 12819226791)) (lf 119310502125705) (lf 1612349146650951718)) (node (node (lf 4093878293) (lf 3211601) (lf 4093878293) (lf 4093878293)) (node (lf 35737953443865) (lf 12885917760) (lf 35737953443865) (lf 35737953443865)) (lf 14966972615) (lf 68726792429613)) (node (node (lf 1351717) (lf 3506553) (lf 1351717) (lf 1351717)) (node (lf 35738356244511) (lf 139654083887216) (lf 35738356244511) (lf 35738356244511)) (lf 123709622509721) (lf 1657386792661942320))) (node (node (node (lf 9961593105864873607174) (lf 3219847) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102815948431523) (lf 15436144742) (lf 102815948431523) (lf 102815948431523)) (lf 117111747322053) (lf 53332690051105)) (node (node (lf 711652314142883974) (lf 3195179) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106114751783081) (lf 116559507521576) (lf 106114751783081) (lf 106114751783081)) (lf 1486246156383649867) (lf 132506789404841)) (node (node (lf 4228128799) (lf 3342685) (lf 4228128799) (lf 4228128799)) (node (lf 1116998273120764056) (lf 125358553464916) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 123709085573321) (lf 1957999)) (node (node (lf 99517413499043) (lf 1105925) (lf 99517413499043) (lf 99517413499043)) (lf 140200686117039) (lf 9150593986187843240088) (lf 8892402629997261095088)))) (node (node (node (node (lf 1597587) (lf 1040509) (lf 1597587) (lf 1597587)) (node (lf 6912598055) (lf 14362001413) (lf 6912598055) (lf 6912598055)) (lf 106115691389089) (lf 68725718556701)) (node (node (lf 1204243) (lf 3293453) (lf 1204243) (lf 1204243)) (node (lf 11879686315) (lf 13422362641) (lf 11879686315) (lf 11879686315)) (lf 118210990497987) (lf 141302345441441)) (node (node (lf 101715631349897) (lf 3277117) (lf 101715631349897) (lf 101715631349897)) (node (lf 103366442524836) (lf 128654940913716) (lf 103366442524836) (lf 103366442524836)) (lf 14027432139) (lf 1925227)) (node (node (lf 53330676293663) (lf 3424615) (lf 53330676293663) (lf 53330676293663)) (node (lf 33539064504365) (lf 16107913328) (lf 33539064504365) (lf 33539064504365)) (lf 1794195) (lf 132507192090799))) (node (node (node (lf 581639) (lf 1720444884026638398) (lf 581639) (lf 581639)) (node (lf 10920724719606218145828) (lf 1015813) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 9445602264933327044768) (lf 69825498701911)) (node (node (lf 29139004497941) (lf 3473689) (lf 29139004497941) (lf 29139004497941)) (node (lf 3154468903) (lf 16107044881) (lf 3154468903) (lf 3154468903)) (lf 44535120437257) (lf 128108474179749)) (node (node (lf 102815008776339) (lf 3342661) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362543145) (lf 12483264570) (lf 4362543145) (lf 4362543145)) (lf 6375989323) (lf 68727060930667)) (node (node (lf 8264866511433774596240) (lf 3408241) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 103916399665325) (lf 139653278580836) (lf 103916399665325) (lf 103916399665325)) (lf 188022327394326) (lf 9372026984762365821102))) (node (node (node (lf 9887797121271134814212) (lf 141303956250849) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521160329) (lf 13422362631) (lf 128105521160329) (lf 128105521160329)) (lf 55530505150531) (lf 122610245099727)) (node (node (lf 7822230220957683957892) (lf 3326245) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1450033) (lf 123155503644696) (lf 1450033) (lf 1450033)) (lf 119310502109321) (lf 131407143297191)) (node (node (lf 10537361557) (lf 3424597) (lf 10537361557) (lf 10537361557)) (node (lf 106115288703145) (lf 14631370824) (lf 106115288703145) (lf 106115288703145)) (lf 1712209) (lf 132507057873125)) (node (node (lf 29140078338083) (lf 3309947) (lf 29140078338083) (lf 29140078338083)) (lf 8523358271) (lf 123709622493385) (lf 132507192107217))) (node (node (node (lf 1302663) (lf 3350935) (lf 1302663) (lf 1302663)) (node (lf 129204361715875) (lf 16107233392) (lf 129204361715875) (lf 129204361715875)) (lf 7822338331541218279556) (lf 1585320401457348640)) (node (node (lf 1253401) (lf 3211569) (lf 1253401) (lf 1253401)) (node (lf 132503030833321) (lf 125355600674856) (lf 132503030833321) (lf 132503030833321)) (lf 129206375243971) (lf 136905372803301)) (node (node (lf 6375596055) (lf 3342687) (lf 6375596055) (lf 6375596055)) (node (lf 4228358203) (lf 136353669906516) (lf 4228358203) (lf 4228358203)) (lf 132505178579145) (lf 69826572574823)) (node (node (lf 125905692598437) (lf 1089553) (lf 125905692598437) (lf 125905692598437)) (lf 864796144299262110) (lf 122610379350171) (lf 2039929)))) (node (node (node (node (lf 73733) (lf 1040443) (lf 73733) (lf 73733)) (node (lf 127005338443943) (lf 15033171973) (lf 127005338443943) (lf 127005338443943)) (lf 141300197744801) (lf 123709890977997)) (node (node (lf 10134659219) (lf 3244303) (lf 10134659219) (lf 10134659219)) (node (lf 11879686309) (lf 14362001425) (lf 11879686309) (lf 11879686309)) (lf 127008023060679) (lf 9445746397716005191840)) (node (node (lf 7969822190145161576596) (lf 3350935) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 846777897163456660) (lf 139650057355316) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027432133) (lf 13355938164705535279146)) (node (node (lf 53330676293657) (lf 3391851) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738221977629) (lf 125359358771296) (lf 35738221977629) (lf 35738221977629)) (lf 186923151433796) (lf 140203907735759))) (node (node (node (lf 1630343) (lf 140203773386943) (lf 1630343) (lf 1630343)) (node (lf 97318121824421) (lf 1187847) (lf 97318121824421) (lf 97318121824421)) (lf 5033730115) (lf 69825364418639)) (node (node (lf 83417800140907063963435012) (lf 3277083) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 91277957943850287122169894) (lf 1015825) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1477224663142154248) (lf 127558718357668)) (node (node (lf 837756402579759250) (lf 3408201) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8120639529) (lf 117660629778496) (lf 8120639529) (lf 8120639529)) (lf 100949364644900102929465414) (lf 59930565189677)) (node (node (lf 1335331) (lf 3506545) (lf 1335331) (lf 1335331)) (node (lf 864795044787683500) (lf 15436054630) (lf 864795044787683500) (lf 864795044787683500)) (lf 14967038151) (lf 62129856946257))) (node (node (node (lf 1286277) (lf 1157564758855909600) (lf 1286277) (lf 1286277)) (node (lf 8560118005452542083208) (lf 14362001415) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55531042054213) (lf 140202699579599)) (node (node (lf 2080579607) (lf 3309863) (lf 2080579607) (lf 2080579607)) (node (lf 35737416605737) (lf 131951596797976) (lf 35737416605737) (lf 35737416605737)) (lf 8560262142083443769540) (lf 1071984270166769830)) (node (node (lf 12684894365) (lf 3359063) (lf 12684894365) (lf 12684894365)) (node (lf 136901614280873) (lf 128656283091016) (lf 136901614280873) (lf 136901614280873)) (lf 53331750395977) (lf 130307900350637)) (node (node (lf 55528357437477) (lf 3441021) (lf 55528357437477) (lf 55528357437477)) (lf 4228341791) (lf 119311307448473) (lf 141303419347177))) (node (node (node (lf 1695903) (lf 3514795) (lf 1695903) (lf 1695903)) (node (lf 1053937981860438178) (lf 1106044) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8412670172896167501956) (lf 123710025212121)) (node (node (lf 10330428900450345598996) (lf 3424565) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8855234388183685070992) (lf 136350717116456) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 129207314768067) (lf 136904835899561)) (node (node (lf 12819112095) (lf 3473761) (lf 12819112095) (lf 12819112095)) (node (lf 105016045559963) (lf 123159664394326) (lf 105016045559963) (lf 105016045559963)) (lf 8855378520966094717072) (lf 69826572574767)) (node (node (lf 8412490009117514285188) (lf 11274616837) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738356260913) (lf 14967070923) (lf 25233924152))))))
set_option maxRecDepth 524288 in
private def p1846902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x256464ac87910fa23944c68d430d5e28bc51186ff1aae27fa11ac2350975279e2f08ce4897728cc65b8a0b1a8a27ec0128021102217842f485e70baa284c5078a1f142e168c4a9888312be279c25d8a3b07ae18dc2d98837090212243b786d9144d12ee01280211a8a27ec51985e11426168c4aa8879127e175450b85e7143e17a4507801f109628dc5178cfb0ac616c425d4235946632dc5058d4513f6008c010836106d2280c4ff830f11fa21e44728923046a32526b0c025003e17842f485e71426283c50f8d0d19d9357e441895f0b650c86190833713fe1bfc3798cf91446289c50784891a6634f43664d0d92aa256443c887d127e263468684c09abb1e4c62f4cf58046007c67a4d4f93ba239211ac023003e212c51782e5046a0c8c6a784049a1b350c6864c85990a16ca4b1c9cb12c5356e61385b29ab327a44af4cfb8bc217a45098a0f19da18342b189571a2e19d2678c6ff19f2288c5078d331a1633c2670ccf90de233ec6704cf599ea08e26abc023003e3556172823c9a7b31d44c34ce18dfa34f46704d438dee350a69ecd3d1445246e45089af1235354e0fc86fb0d79354624486c89a9f0e8451b4cef86ae33ba663c357198d25c64e9897099b700940108cda9a9b0ec418b48a592ee21de0378877114935160718d449a971f0c33d4d498ac619ea6a3c99313d224f26a2ca170b1e286a6a1cd331445346668c85a699fb25544ee897a99e324fc47280250046007c67e8239098227fc2b18cf09a8319cc2604d3f8c6619ea69ecd231a6534ee09e838c9a731d8403548ed910223b2473c9cb11cd34de65d8c729a6b18ec41b4d33804a008c3574d3188e61aea697c7610fe934b65f488fe9a572fa44ab4d298eee1b22693c4890d9934963bb86ca9a47342c4724d218cbe347e3d688409a3b127c36c4d1b859e020a68cc9570cfa345e43d897c9a2b1bac4054d139a1e248a48ac91507593386011801f0e123382688c35b101d343e4ee88fc99fb009400f8cfd098234362b18a2e9a1727744c44d09939e341e4c188b89a0b19444224d03920e27a44904d0190f6272267fc9c91396249267ec6eb0e0a33ee513821113fd33e63848caa99ef197c04148bd93aa22f267ac023003e084411e8a2705ca1bac5174cf38e861ab2678c705145d33be17d843699db009401085a299d71e7c2b987f099d32734673cc470d9533962d18a1299c7240411c88e990fa23a2670c23913fd337e3798cdd86ca203266dc60d0b4d33663cc884299af271c66ac9dd13b5334e2e6885b101533462e48810999f17244074ccd8ba2202a665cbff11f533261f68bf09917322c11c4cc785f610e2662cc7d0615241644089049987173463d4cc192aa21e465fc9c70ff932f643f895a9977168c65cc98d137a256265bc84f192932d61878cb392b632c64c18902995f24fc656c9dd12a932ae1af881099531abc653cc37120132964f489e69947120436e4ca19002327e3648c9d98ea271264dcc4f0ffd32664e489cb1371325e4268c959476205c51b48dd93862372645cc8b11d1324e037852d010532460118021061d323e23984e8991b1b94405494590fe2512645c87d139a2002644c5dd1015321e24785b30a7a1b22642c963139627aa641c35b10b22032640c49f0db931fe44f893b938624ea63ec7ff189b313447e4c7b90ae202a63cc39b061531de47d8c7593d2264a639c45f0d5d31c642685e7101d31be3a4874b00ad0abe157826898db1afc35e85270ec601aa635c6bf0d7a149c23b4c618aa23182634c7af0aa2020a633c27b0e61319610e86f30db9318e3c8873098c30b4c0414c5f9096210262ec4ff04f6006a62dc51d053a01aa60acc1518b32e8c40c8ba898af08140e64c5584ea0e32629c771174131461fa83f30105313e4c48c4d93ba271a625c0e701ca3112624c90d188f26f44cc4c45842a085c5f6cbed000d310e05585a09883073c3604c3f87ea19844244c3d81560c3a61dcc2b109130e61f58386982b305413d8a671442305c5c74c3790fa263261ac0e3064d30ce22f859e986308441924c2f8b6a1684613cc2712bd30b629487289857197432d8082985321e447e830c984f220c4a94c258d821aec37f81fc980b001c0f18c04982f165c2ca801a982b299c5548c191756305c6098731182a2e3c27e808318430fcc1c64c1798322eac60a83f5071930565548a671442305c0ac8b8f0276305460fc72b0e620aa428e806a982f305c60f4c159752205c60a4c1f9442299c5548385030a307c39587310a3a308400d8b8f026a13f40358083054e308e16781cc984313fc5c74c1f830a2aa453382d301061ea460ecc191755306e10281cf0399306640b8ba8982f04f45c74c159756304e3d587a90105304644e8c0f80ae21be4378890981b1dc43654c0b90d602d4434c869000d302627f872e980f001c602c05710d2274c4474c038ffe0c94600c9c517ff27a44834bf997f2226a5fec95f17f7220c4e287f897f3274c4a64bf7890216ca5fac88309122fce4c986c897e30ec41c34bef88be2d625f6c06f10da275444e4beb913a01ba5f4c87b13bd2f9e222872897cb16442c9801a97c7087436e4be18b161634066801b03d60c6a5efc33b0ff92f76066831a97b707e435f4bd997ae2f6419f833b03f22baa5ecc32d062e2f5e19a833b160d) (q (ReplayFast.packedGroup 6 0x2a3233fc67f1cc716245524e619ab225e272fc99910fa24341924e5d90362a4272dc2110651396655a87930fe1395e3c98e5590322ad2729c61d154939464f489b49c9f205c5624e4d819a0492725ccd512f539263798a889c8f1dc43644e458792210a43fc87f1301390e3e48e418ede210a71fc373063538f61b680cd06e538ee0f086ac9c7317546704cf199e238de1eb88369c6b1bac3f94e338e661aaa718c6c918ea254a63fcc7f00dd38be7118d179a2e1fe2716c095011e127c37885d109cd38ae2e888109c531fec55e4e2781760c3a712c7091bc62a22711c5630ce9242e4e5890a9c4327ac4cbc9cb132d387e0f0830b194e31ca70ec0bb1b0519fe33f805d00b218c4323862e8cff01d40388e1d0cfe19a270ec05d00b218c4325862e9c37052433b4e19842a1b2a70bc4891107158c2d9895f110625e433a487f9bba21fc4df4df792ce260c487487992aa21e44bd8676984f122422f86818b66309c2cf467f8cfe1a02617cdf5150d1a0654e8aa10d022af461786330c12385c54383410ffa37dc4e24e178122023c091811d065a02ac6c1cd830ff935fe1a9819f0ffa19dc68bcd1713911a0602e80591afe1a043184d7f9afe203a708cac51c1f205c5604d7f985e2a8454e86330c120244047832d1c1e1a047088a8d1c2e2a1c08e836901562a244058a9d1542386455681e1061e35fc4814e198dfa1b9454c8ab10912356e6ad85a09c2f38447018a8c9c230cb41b0835f06b62a1c5448a9501c616d44af8965110621f447189531332202c7088a99008638546198aac9c2b1b9437b8ab115720844709c2e50475384604a808f0de22ac4108859f0d9a113c24084e09c1f017402c86309c1b038c0cf85b512be220c4bc86769c0702ec70185a09c13067c33b4c2f80ba016431880d9153a2a8431986090122023c7048a8d1c1e2af42da8c2f12be02ac05d8883150e27147064e0f953a182431986811c122a3406c8aa11c1e2a1c05d8c2e9c1f03645508091011e01c452180f5002a027c0528125065a0da41b38a89152a383c487887f12ce16d2707c07300b60ca4193821107920f5c1e58ab1158a2a44421838d0f4609fa704c091011e01c45218e091c1e2af407983610249383e06c8aa10122023c0388a430b6a257c44189c501e638366ce81249c170d543ff4e0981b22a840558c2e9c0f35644e24e058146035a701cdf712a53806441895f0b6937e66fc830c9bff0b943e44dfd8c961a826fdc76f0d9137e66ac88fa9bef220c4af8df581c616d26f9c6331be31dbc4204def99f631ca6f6c35f101937ae67d86ac9bd3200462786ac9a93067c6a4492b86a61ffa440c8811255379e4ef887b90f6262c3564de58ede378e10886ca9bc308b43e44be997d2262a6efcaa90ac61f1a6eec5630fa1376e22e86aa9bb3038c6ebc3cb064d375610886cc9ba7363c54e4c018ffe3004193473d8e7a11843554dd1920e27a44584dcf947e27d404280af0172301a6e6c5d10b922a6422f8a9c9b971cd43554dc98b6e12cc0804dc7833202dc07f4dc5800e236c436c9d510d9370e0ce8c11982201ba6e0c3a1158136fe1a083289b7b038c2db4dbb85220a2c2064db981c60ca26dbcd47097136d624485630f8e26d45f9c9e917e536ce1ea80e7064d36c66d68ab49b5f065c1ea840a9b5b20645604dab86be098a6d4c59f1539369e05d85a297f72fec4c94da587920c926d1c391080d36861a383910615367e39a8d8e911f223c02b4d9d865a1ffa6cdc6330d4136660f08c729b2f363c54c4d9587da10d26c9ca871b2302ec2d04d8f88be1aaa6c6ccfb0d55362e1a687fc9b1332ec355486b8c962a92434c86b10d1361e24485b29b0b1fe405d8d839afe273a6c0c9e31aff32f42d04d7d81760c32507ca0f13b535ee22f86ab1972167a6bccca70d590f06222851908f90efe1e08065077d34be2bc8d2e9aef148c28f86ba9aeb1e7411086da9ae7149423b4d718a4a11f26b7c79d0fe535b602d805d012a1dac3fa4d6b8692010c0824d69971a17245bd4d678f3e15c43f94d6586c606cc0914d638bca1a8a6b0c49d0db1353e6a788fc9aaf1bb436d4d4383f20c6a686c3470ff933ee62787f899eb0b1c3f54cb783d627fe10d825e846b08d44ff8a13004a00845f0c5a312aa283e43c89c70ff127fe507823513fe283c11a8be1196d33c64f58ce59a021fe25f0ca0f003a27bc1968d4517c227ea4a1c9bd128532de19a8a02992f27343fc49ff867e27fa50fc7330d75283e0128021046a1ff44e3887912aa168c50985891435239624086e0897711cc2d64321995a271a11acd4513f628cc11a832d064220346b0880e864328cc11a8cb714160c841978a02864328cc65b8a0b046a0cb425d880311ca0c8450b48e5946608d465b8a0b065a12ec40188e5141e325c50f80250042007c2c38a131a1a168a472ccf9066e27fa11aca331a8a27ec11a88e493cf1ddc6a848e5804600844f38d6119c2280c18788fd10f2203c472836706d2282c67a89fe99c30d8440749e7804a008c0108c9514060c3c481887f1016256c4f34c9586c2203211aca33196e282c0128023004208d46708a03061e23f464a890099c328cc65b8a0b046a33944028803192e287c6a289fb01b227d44f780250042007467085a3142603340908cf100a13396012802312aa) (ReplayFast.packedGroup 6 0x3d3c585870101b23cf42d78a5d142a03cc17782f5084a3a7407a80f10306062c0258f7916ee0cd461e87fb0bca27144f489070652081412f81ed003611a47bd8849071209fc39186ba81e709547a78b0b0e02036479e85af14ba3df45bb83350ff6271c4e289dd13d223f44838329040a09847a6804b085e05f40794f7d96f23d4e4278f4684ab09542128f3d0b5e3d4a7bdcf7516f53d4e52e8e9d1ea603d212ac2551e913c8e04f8f229ef317a44084dbf85320e1212acb6f04aa0364427885316ee2dd45bc87430ff2271c4e289dd13d2262448386ad039e096c1318205009636fc5684f0b8f46212212acf3d0b5e1bd4384870716e22dd4785842504aa3d9c7bc8b7a9ecf2ddc3bb87f91ece3d027bccb7714ba3a745bc80f50e861fe40c58f411eef1dbc4244f0b8e122ddc37a8b710e0e2dd406c8f3d0b5e0ff41ba822b14ba2a6c52d8f4b16f621545bc8b6d0e861fe44e389cd138a27744de89e9131226ec48386ad039e3534585833506520c9c102821704b2012c079816b1ede3c2a7bacb7716da18dc70087f897cb2f8c5f24f73840a0ca27b8c6cb1edf1de43bd891b80de246c1f34f6d908621142a986610ca231441778431086e0ed40db4f3d9e7a2da27b5c56717f32fe40374f698d5a3d9e3a18b789ecb30fc67b88489ec72f947b0c27b07093d7e2a980829ebb0b241c24f5b81420e1a7acc2fb16e93d5e44888d118de079c05b830e9eab0e3c0e7830a987b0cd43fd89c7138a27744f488fd120e0ca4102826104be10b40e78c3d02493d4e0c183869e9b0e3c2128f4c9ea31cdc5b94f4f83f235327a6c30b039e096a7a5c81716f13d265bc8f47902e2dea7a2cd3910893d064e389cd13ba26f44c489bb13321ab43e486cb039e3d027a1c65910913d0616b8f3f840a096279ec58f16d53cee3b78f0c9e7322c40814f2d89023cb279bc1ab1e6b04ec0c74f33809606cc2f281229e631aac3e38f2f889e3cb62ab84e09e571bfc4064f298f8e394672889929e4f1c244094f258e122042791c3b1076a035a790c843108a154c0c580829e3f1dbc3654f1d8c6e16d2700ce0113893c6e66a89b69e3311c435d4f17871a0e140ac8c1e9e2b0cb419a8b0b1e270ec42174f0f95de087c5b88801139a26f44cc82051e1e34945bd4f0f95de087c5b88801139a26f44cc82051e1e349c5b44f1180de3b5c4424f0f85a20b3c786c8491a7319645b547678ec634e23b2c76500d21d9a62eca5d153a2854416881b103218245b58b2516e6317409d8c1298bb181c2cb8c5d07193c2e3a187c70f921ab42ae828b05ce3c260378ed711e93c1e59e8b7910a62dd43b78b531536296c7838aef0dea1c045b88b6f0e861ab435586c90f8e1f2421e852f05160b9c24888f51273274c49c4f078ede08445b886e716de1d0c3e48f05845a1ab2781c4890ff2381c2dc4f01894e150c2a887ee9dff0b3413f4efd8c6a19ec77dc52f0b653be62b187710e6e1f1a77bc7fb1deb32743664ef386360c5c0b180d298d731ac01686be9de3148c2be4eef866e3bb61e583249dd71c146f64ee99dc21aaa773c1ed0d79346e01e8d1a9dcb1e84771c3f310853b8622f8b569dbf29940414c518106314433088449dab078476a8e3a9dbb29ec0414edb8c0e11342814d239a4608e276ccb9510422ca276bc9d311353b56653830a9da712247664ed1888a140a767cb990bba2d5a766c6c91a7a1aaa765c5f90e513b26424884107da219a4d5c9d313553b1e0ee839d06153b162cf8cb90d5d3b0e74985b29cbf08441988e5f0d9d3b0622f84b9195e167a75fc7470d593af631b8e369d771ddc71b4eb99096202a756c2e50fa139d604a808f0902122473a4955954a16244aa4eab84221b3a4aacac11d523ab4558867f012a024402c805d0c122a743188eab0d46179c2f18a87153212244aa8ab91d721b243b7877710822b1275cc999137a25946de4955956212244aa8aad012a024c37b87f5131b1d5c72a4955812a024c22f859f12a625544ac89e913ba26f44c9893f131a1b2425e8ea30ede010c55c8a890e0a1fca756cac11b6219fc0398071102e2b143d18eac991f177464749579396255a75bc7a310813ad665c86aa9317272c4c548b5939622d2759c84f101d3ac62c78aa09d5f0dac4084ead90922104427862f07ed3aae4268e4e9283272c4a04ea99d3e2a82753c90b064d2446496891099430cec6504ea586760c9a751c7431b1d3a8622f85a69d3f163c5524e9d814a0e1a74dc3c908153a662b1819f0cf93a5e0f0830e9d2b16cc3648e93988e2592748ce89124d3a3e04a80930e661cec3f7879115693a3637286da991f1bf46474e8b9c0e2002647c095011e323a744c9bd13753a1e2448e858ac612e2741c7f906430c842cf4cb183f21ba435f495b92b632c41864e818f4636c273fc0e3067237d41eb8df7064d39f600a80190b3139ee1938c4b0649227e44f806e9cf3038c73bc4890b6d305e64f87f89303260c4c0462f954a18bc41d8ac1148627e42fc8c1718ce395273ac4e1153139c639a86ac99af335c416462f9ce2394c02e80590c5e2b0452189f9182e17ec1c6827b1ca939ce3a186aa9ce3017402c86310c5b16243164e6f8122023c1b085e11c9939b60e786ac9cd70c8c2da4e69842212242d9887d92ca21f44cc86cc9ccf18cc6fa4e65866a))) (q (q (ReplayFast.packedGroup 6 0x20c0978386849703cc196836516ee0d5c58587fb138a27a44af8907139a26f44dd89c713ba276c1b18ad10456092c64980e306520c9c15c88351e920ff454d8a1310a621547028b7516f22db441c874318bb1f243e38c5d0ac20ea41d3886f85ce015c43788f6906b0814071876f1c0a2dec41a85b909021b1c7a04e059cce2122649cc931a132dd44298f48926b270c49a4c9396d203cc1f28f4893131dbc3bb889b9a3a2dc21f2c32d06ca2ddc1ab8b0b0ff627144f48907139a26f44dd89c713ba276c1fe822b1536284c42a8b7916da1d0c786876f107231743e487c707520e9c2b080571122275447b82e704af0acc1588324849703cc196836516ee1fec4e289e912be241c4e689bd133226ec4e389dd13120d8c56883750dea1c1c12b8b7116ea092c0718329064e0f945bd88331c010f962d783fd1536296c41788551f022de42f786c90e861204798424b8e0e03cc1b2824b10be2da437a8b7101e60cb41b28b770ff627344de89991376271c4ee8989095e0ff452e8a9d07ca3d943b786cb042e3c1a1f2cb690dea2dc4079832d06ca2ddc3fd89cd137a26644dd89c713ba262425783fd055a34e4424876f1e0e1b2a125c8551e9103ce74e82fb16ea0bd416b8e051e9e2c2c7908ad106661c040798f3d153a28547958b770ffe27344de89bb07ca092c684819108660ed403584711e961b0c5bd87331c850f96257822b1536296c5098f2115a23cf470280f31e562ddc7a78b0b06661ffc4e789831172038c4e389dd11fa1c044e289e9120e0ca4102825f039e0c2c1c784330322040c024888513a6226c19382b912be27344de899913763a7417d8b7505ea0bbc16b83fd14ba2a747918b7b1eea0f940d58c929e473cac2d788451ef61a242f74e9d9c0a3d3c5858f2115a20ccc79e80e30e0203cc2188437071e06447b38d091e562dda684c7ff1a123a72790ca1501e63c8c5b6804b1c0a3d3c58587011e7a297454e8f2b16ee0cd43ff89c7138a27744f488fd12be3ccc17782f51e423d340d681a700d6020c238856b09c612042a8884316f618dc2d94f4d886624741c780ab06193cce2188f5504c524ce4ea89329e47012c7918f329e7f297454e876f1e9a211a702cb6f01e63cf47028ad11e7e0b5c17d82ef16ea3d745bb83410ffe27344de89bb1ebe2dc47c28f489ebf297454e8f831e962dec42188450caa3d7a7aec0f31eb93cfe79e8e0515a2038c0798431086e0e3c1d8819116160ccc7ae8b770ffe271c4e289cf13ba27a44c188fd120e22e418583291d3a073c79f4f5d8e122032702cb6f01e63cf450a8f7105ae0bec1778b7510262ddc7908f330ff227344de89bb1f062dc437a8f8516f63d74219891d07620ed47024f8590861dbc3d187c90e6a2dca7c1cb770ff227344de89991536284c52d8f8316f63494694848f091a312c7ba4f8394ba2a747a688449e4303cc409804b1e7a297454e8a1501b23c845bd8f751e4717940d981251e4610ca409c7090bd2204a7b8c04b01e63cf41fe83751536296c218838f07622c2c7ad8b77066a1fe44e389cd138a27744de89e911fa2664483830b039e098c12c86f50e0e08145b88b750652349419280e71ee13d6e3848f78987b02840ab80d698770724100491d8096046a079cf491e7a03cc61e8c3b16de0bbc17a84251efa2ddc2d787f9139e260c45c89c513d2257c48389cd137a26644dd89c713ba23f47a78b0b066a0bec5ba842d05ae0ff41ba8a9b1426296c417885516f22db47ad8ad10bde038c194832705723dec74e819b032a0f9c48c891d13aa25d444888a318de01bc3e485330fa13dee102882f0e020dd454d8a5b04be07b47c18b710db61e8c7bd4f839f021f3c36485570902139a7c0cf6f0d8e05e42dc4f5b96161c0452e8a9d142a012c08d80ab061e073c12f8f7f04523d6c00b84690932035c27186d900ce151c2c04f7f83960e127bdc27f070930ee61e82fb16ea0bbc16b8f7d16ee1fe461d8f489eb73d6c00d4f69809617a40914f53864620da61dc9cd137a26ec52e8a9d16f21d0c3e4876f18753d366158b6a987b3cf461e87011e9e2c2c7a9838f084e3d327b3c26304c2073c102830b19960ca27a9cc3d1e9e2c2c3808f3d1536284c54e8a15085e06447be8b77066a1fe44e389c5139e27744f4898311fa241c45c8e9d04c609840e781f7040a0c2c1878329029e038c0728ad1018206b4456806b1386141c4498057074e2de27a0c6df16e130f679e8b6f187a3d041c783b1084e2c2c7a6cb791ea62ddc78a87f9138e27144ee89e911fa241c1858f4d039e081413183290096038c5684f4196de30f479e842f03223df45bb87f9139e260c45c8e9d04c6073c7a08f489ebb297454e81a70106127440e8b730f4a1b627a0c9c713ba26244298f6916e930ee61d8b6a987b3cf42578a9b14262a7450a86f50e121c1c5b88b7716ea1fe44e389c513ba27a44c489db11fa257c61e838f07620ed421383b316162de478a806b0e860c3418585070d5620b40f1815100ae225444989af138622bc49a8463000612346de80c0987b3cf43848b770ff2273c4c188b90e0e2dd437a8b71085e064474e8c3d1ece2dea61ecc3d16f13a76020804b15a2038c1a08102987b271c4ee89890e861ab40e78a5d153a09647a0876f10922dac7ae8c2a84ab20645b940f384aa) (ReplayFast.packedGroup 6 0x2440de404f8072013a157c287055d06de04881b698c300fc63040ef807603ba078c03b01e1089e01e8226844700f411140f5807603d223bc02d08ed0c060498300840700ac10141b9812206e2112c03d044908a601e822888fb00b423e4479805a11e223fc02d08fd0806015820083ff00ac0ff41fd805607f261ec0291879381628c8ed0878300b41e04d3f8dfe204269cc1eb03ea09fa67bc75d0d79328e0cf8345080d31be0b3863118bb01a41e34c518096048a600c0e31801304e27e872e93b7129437049cb8d421a6c0d985f0939313f439449bd8fda151c3fa49bb89fa1e94394499f8096139a4ccc4fd0aa903ce07983ed1e91257e1998c34920f012c09248ff840a328a47ec9cb11fd22e64ee899e91231d7439485190d7521b60c383868be71d643ad806a896b0a2c18543e59dae01ba079cf4b16f60f940798b6d16d606ae325884481e721b45bb80f316a62dec0d5836315a20d5c5858d8b139e260c45c89c513d2257c48389c9139625f44e689bd133226ec4e389dd11fa0cb41f28e4114ba2a7450a804f07fa0dd41158a9b14b622445ba82fb13b62da4071832706520ae410285f3096a0e3c18581cf04ba1bbc62e44b5886a064442281030c6612d42dc49db908a3b9432f8c5091232b441fe8a9b1426158c3e387cf051e095c17388f713aa22445bc891b18dd06ae1f2886d16ee03cc7028b0b066a1fec4e389cd138a27744de89e911fa26ec48389db16da34145b48cf705ae0bbc17a8f591e7e1f3c3e4855716f21ccc52e8a9d142a1d0c39b8b6f16e634e40d580831826194c4234d3988660e3c1da830b00d6073c7838c130caa1a8429286c099ef297454e8a15086210dc1c781b306162b4402781cf01c63dcc12c49db90da2ddc7028b0b066a1fec4e489cb12fa27344de899907ca03cc5a98a5d153a2de469f873313b62dd417d8437032233dc5b48d390ede1e6462e4d39908e1fc431985570cf533de17d84371eda069c4228ee519ed276e0798b5310da2ddc1f28d3916f234fc3998e0516160cd43fd89c713ba23f41c7830b039e0ecc54e8a15076a01ac33589cd137a26644dd89db0e861cdc5b48b6f16e6399c783c7290a321b0269cc43108660b5c17d81911a722dd269fc0f316a621b45bb8e0516160cd43fd89c9139625f44e689bd13760f9469f8b7510322dcc721c793108534fe2b18ddd0f8e0b5c3b78437108e064469f4e0590da2ddc1f280f316a6297454e83b117e210c4219817b05ae0bec177819116ea020c69c8b6d0ca6211269cc5630ff227344e489bd139626ec4be87cf0cf634263b78633108d0f961f28d0898570af415d832487cb3d2c1f2491b816e0ea418643e590da2ddc0798b5318560d8c56883571616362c4e289e912be241c4e489cb12fa0cb41fe83751536296c5bd885516da158c1f28b6901c60c9c19482b90be717cc31c8635123517ce33d85b9032a121448d43e581e62d4c42a8b6d0ac630ac1b1886d0be62de45bb8ad106ae2c2c6c589cd137a26644dd89c713ba23f419683fd04562a6c50983e51e7634e43e787c710920a3c39b8b730f462dc47028e19042e390a615cb7918563d1a44bc05712ea225a74ecce5137130ae4368b7701e62d4c42a8b7916da1fe44e689bd137626644ed8b691856399e2b1876f0f8e1cdc5b987a318bb35445b84c2b90da2ddc0798b530ff227244e5897d0ac608ac52e8a9d109218cc33d819116d630ac1778f151e1e0b5413c825493b721b45bb80f316a62db43fc89c9139625f44e689bd133226ec4e389dd11fa158c1158a9b142634e4424876f0f8e1cdc3a1874b0e922dcc5b787a31e9e2dc45858e19066a276c1c7830b061a079c46a8975112e015c3098be5829219f24edca5d142a3d8a4c9c6950fe926263f685230fe521b64368f7d19b921b67be8b7910da2da40798b530dfe1bcc3828b6f16e22dd47a3848916f21d0c42188450ede1b244c989e9136a1f1c2b18b6d0c962daa48cc0e306660ca46fb85b8913b33544b0486d9e923df47a2442b840a0f9e06c8328849706c421a40f381e60cb41b28b7706c62b441258f4907ce1ffc4e289e912be10aa41ac86d000d10ae733884487cf3d145b4424b9e9203cc196836516ee0d5c58587fb138a27a4483836315a210ac07183270652092c5b7895f07fa0dd4429885516ea2de45b688350ff627144f4890701c60c9c19482b9040a2dbc38089cd137a26ec4e389dd13b608ac1f38b710db620e43d18f5113110f9e3fd89c513d2241c071832706520ae44af89cd137a26644dd89c713ba23f44ed822b1c3237d44178a9b142618cc31c884907ce262448c89d518b920d64298b75105e081438083fd1536296c3b78f810db62dc2215c0f306ca2ddc1b18ad106ae2c2c2158421065a092c5b7870116d220d41158be516e222747a44e4398ba0b9c4ea88f69c0b27144f48907139a26f44cc83290d9e33a606c8c938902170a44ec3fd10a621545ba8b79113a2db25f2c70114ba285424f8be4913b1fec4e689bd133226ec4e389dd11fa276c52e8a9b1426296c54e8e191136085c786883913121d2c39b8b73182605ac62e89d5113a23dc03782e70aba1f3a62ec74b1ead262654d8a1318b9226e67487fa906b1dbc79d8b7b13122dd444d876f14ba2a7450a878116e61d5c39582730fde09e42bb857100d6)) (q (ReplayFast.packedGroup 6 0x128c635501987ca2fac44f8871111e3f6c22a5017839609f280ac0470471404e1c88ff8a02317a47fd500f92b61682806c22f0d99402e043808b0479402615a82bb046d401e3fe89c7195a0f9444f8beb111e3f6c22a8871200b02d46c1445588aa167a801c44f0d81400605a85a29fff117c3584ffd8ba23e3a7fdc6fd10153fe605d8ca31a260c327fbc2710e553fd61c88ff3832e101a7f8c3991fdf02f41864181830210d27f6c013001e00f27f5c04304753fa607e823a9fcf1d7c3604fe5808613027f1c6e30d793f863a285610f8d3f7e68581e10d613f763c886d89fb7183c3058c0e9fb30d2c7dd4ccb999629527ebccb30b4d3f561a48cb5817632d46c84fd383921b027e8c60b1f853f3e3a9805713513f362e4880a94db2abc5368c109f97083c1058bec9f93155c33a4fc787ca24c27e2c7f917313f0e2af86749f831afc35d82a703f93efe6bb857c9f7b0b942024fbb872e07741854fb985ca290a7dbc2e50f9d3ed65e1856316bd3ece67e859e9f63357c4e24faf889e3eb60e786be9f57122474a4fa98dee1af27d3c2e5068610127d2c36710293e8e1f083269f4312245ab4f9f915203027cec551094d3e6e37286d89f330d2c3fd4f9790e622ba7cac6eb10193e362f08f8c9f2714544474f918ac612fa7c7c6f110153b7e04680890cf52a965528ede94730b9451c400788ca001c49b4f8d86ce203a7c5c60b1f1311842cf4f87939a339e1088ce69f0b3e141a8834715cd3e16575834b160d3e0e3fd8f81867e0cd45734a55872229527becb9d171e18dc5be426d84da1cb27bdc5450a9e139a7bac3cb072a10127b9c27b1e2d3dc62b0855d18213dbe40c89a49edb038c2dc4f6986820cfc5634f67830e05027b2c181036d3d8e16682d103993d7e11086e09ebb09ec2f9872a9eb317cc3944f578102152c3988a4704f93d5637686d89ea3206c40c8b309e9f2b7c56d8ef9159d3d362a784ac9e8b20645ca4f3f9e7e3d065e4873b176d3cfe3558bb69e7b1cec3554a7394e62f0c39d8bb09e77158c02184be9e672c0c6ea8bc09e63154c3dc807d0cd1199e01580290635198e333807f0cc53c8e03d80770cd13c863ec87df0e513c5640d8c53902e2ce261dc5b5150737dc1944a7f831603d253dcc5317450146047805094ef0cdc19c8ac694e71cdc3a18bae94df038c56a4a6b90362ca2533c03f007a1b82532c729148e1db2520c1c91481298618d8319054a07fa52ec5dd14b31bc44084a55868629460f0830a949b1774524c6fd1021291e394829d0e61290e0cf834f0819290614c81fc94730f2c19b8211064a2876681840493f30cdc108823b1bea011a4f9c1df0d59006e518801a93d328644f449dd942a27724ebca0d13ad275651c89d493a728844e949c3946a270a4d7ca3d135d269651689a4930728444c14975940a25d24b5c9fd12d5259e5148966929728944a549479402251a497ca09125d24b650e892c810727e4041491f93f2247a489c9f7122500e60138038805f27c401748f3803a23ca4f7c02b187501460138050809b009c026404f804e013a023c087008d011604380448093021c02440478062011a022c031008901260188048810727cc04140138026020a008c0110105003e0078082803729dc00d49e994c2006a4eeca5d0035275e52a801a93ab29fc00d49d394ce006a4e1ca7b003526be541801a934b29cc00d498394b2006a4baca4d003525ae523801a92cf29bc00d494b94d6006a4a3ca49003524be528801a925b299400d491f9486006a489ca41003501e603c801a80ef01dc00d403f807e006a01ec03d003500e601c801a805f00bc00d48f393de006a03dc07b003500ee01d801a80af247c02b4007923e001a46bc91f11ad238648f88e0911b247c446406f92ea01ba44ac9af112921d64d7887490e726bc439488b935e222a438c9c310e1234e4e188d2915b270c456488993862222477c9d5134923664ea896a91a327544a348cd93aa23ba465c9d511a122ae4ea88aa9193274c46c41c593ba071245dc9dd122522664f48898914324b4450409d925a0272453c92d117511064c184409147260c4b3482393ae208a29fc94b0a7d11064978440857f23cc15f41c591960712450c8cd0389226646481c4813b229c04e406f914601ba44ac8a100dd015e44c80569127224c02b4875912a015a003c875000d21ce439800690e321c40034c0186823002787c7771edd385619b8e14989700cc6254c45806a3112780c03f1e01371e1a28dc69adb024c6b64f0d8ee23542409c36910253c1e37f8cdc9de30da47b44c69807e31a2175c08b05d50ba604582e8834302240d041a38112068a060c02101810b9e04582e683cb008c0f241e78046079a10cc0350431124601b8490892700dc2494465804a1192231c02508c515960468564808f007c0234045803e01122b4c08d0ad1159e04685668093007c02440bf804202fa61dc29918753b5e1ad8d4c9da30d5c7a74e67812a3bc26b9c02d1ae535c60168d708b0702542c144ad807e12b2253c03f094d12ae01f84aa895300fc254447b805a11ea028c03900a1161604a85848afb02542be4581812a16022bfc0950afd034601480d081ab00a406a40d38052034a06bc02901ad0bfe04982fe85fb024c17e41b5812206d20ddc0910375013601c804c837b) (ReplayFast.packedGroup 6 0x24005800d125a2824004800b001a275451691a51386462c8d387fb103624bc4e28d590c6600a401386590c02286453f83871bea109c210917aa34f28b442151a5909e210a898c3ef07e244c404151a38dbe28a2504ca2d141146861b38c70a33f361c4b34a09941221228cec48f0d9140c631c9030a337039c2da4a09801a002c00489d507da28228cccbff0651465643a8917075528b6006800b001228b48c6d17113d128b6516918d0b5e46448ca51978cba21128cac3f100be003400580630012166432e89d50c62206c40c892f134a464e09d86070e4e0e328c8c00d001600248c7c58912594636516918987e2215432a8844945b46243d58a2c9137084419f889aa3170cb419a86671409462604187a9145b28b4006800b001220644ea5187858e0bfa8c2c3c90c6621227fac3cf1fe9460e1a68c4c9a6b1df469a414b8816052c20251818a1614342cf517fa2fa101c0a681490b4145f60a9814f0b4145ee08d89fca2f30b7461587c8a2ef0fb442a81aaa2eb1ebc04151738ac619f28b8c58f125945be05a830ca24300b40159120a2db09e4395516b801a002c004864b125945a61d089d4a2cf0f5c19251658b3a0c3a8b1c7fd1385458630e892ca2bf00340058009229945761a5915b83c237a28acc0d90322046a8abc7a10f3e020a8aac85b1a21454e4a28928a2a31b643cec6dd0f3a088a8a7c00d0016002489b514d902e27526a0c1e11a820c3a8a5c25f04c60b0c180514985ca084486d86caa28f0da4407514585ca450e1088236a28326e44ab85a0a27f0e8470f513d8d42200c34e513b909a448a892c6f7224a289289cc4891ba944de40d89d49bf302ec6fc8df490f70784172887b124a10120bec125024205f40dc4fb388be3ecc7114879833e21e46c8513588be44ce0f08ec4a263196c496512f8db61b84896c6f1094d44ae1f6884f108944a640c8a2ca24f1d0c00d4cb39966167a892c00d001600243828703128e387c5085123902e28f2890c7330e86447e3608a249413206c504511d830a0fda88dc985080d44660de81b50d1205fc42251178e9e44561d1882ca227078c35651118ebe1d74035510f819a0c62886c06700ca1daa885c38f063921f643e85b6a213351c25f44038422038c24480431b7a25944b488e9114e244411d810308060caa883c70309d1441622585430959440e246848f17d9440665685a2a1ff20645e450fd8eae1faa87dc0bb12b6168a87cc443095943de31a8f6ca1eb038c57250f3864e30a66148908a1e30e1c14d838ca1df38ec76a8211130e0e8463a8bff0d960ca419281751e1d43b61ca8a38856f1f1c64c87fa83870adc0e18268a1d707e435e50e983c221ea3b9c7730d5637fc873cd0b136d43961d281990819438e19390c907aa0f92870c81b182a2caa86fcaa90022003c4e94c0583b6301286ec037181e433286dce510f9143661ac8d4ca1af197c86ac7ad1091434e05790d18c1a360a867c18301dd433629c90cb82f22faa864c32705720ca2863c4830b6d4316056830ca1871c04860c04b09c942fe35a86b70a5542f60088013007542ee014802d0b5942e617c87f0989b02ec6c58c4d061942de74585b4a16b02d443850b3914e25a2858c7430f8d3ec67d887fa9afb0d146be4e7183c239c283ec08d20f9402e80581e1155542be22d84b88cff42bc04880950cfe1a92857c091012a1a8a856c037006616da855c3e5110a011a854c05712a1302e1878c0b111d429e27c857ea14b0e447de50a39f0a1fea850c6eb1021427e15a82bb047542761a7819f0815426e3a387c8a133082c365506fa0de1caa84bc489097142564448892a12710344c2c881130941ee83d84b8a12319d40b8867ca11f158428987c6a007073c801508d890616ca845c19d02a219da844c6cb17813e467c881a2949317a452450878d7a1b0437e8476a10b0d246be50839a5a0c32840c5870b123df283fc7490f8d41f604587ce9ee302347b8507b9ab224f2809c345202541e62ea881094b317a452c50778ac61f3a7d3c3911f4d41d63ab86baa0e722b4060507194821cba837ca410d7941b6307906b817a1682834c16d064d419e1c88ca2a0cb158c711814d0cf5239610288e4a0c7010c25e506183423e4644a88c694af00dc0188f9114ad417e3738d1ca0bb3f6c5f5505b83a6407282cc2310d9d415e02284bea0ab1d3c4f950538a1e3042828c2111805413e28b857ca09b0e547f4c19f080d1e2e22d84c08e832a340078013002225d2175c7fd139e26044e688e9138e32b43068beb07ca01bc80f8c0f11ea26c400080050e921d04287851305d61e2c33e85a71f963fa2825c60d16d505ce3fe8b98813705cc04d812aa093156424284bea08f05e431a8beaa08b186443a896c98fb31f4186504386662b1a820c011128d40fe00889c2a07b260433b4fc38c223f0a81dc0990b6940e62ac867a9a8b008400f8d45020140de0e98c06a06b2404819c8e9046d40c60b78676a05f068477e502da0360dd478a502b816a1682814c80f0dfa17b2813c53b0b6540761f2901d17d540961f28beb1fb6360c2cf846108b2223c0598834a047117c741502181320c9a80fc3e517d63f6c6c180b9015e407644784551069406e40f8bd49ad73f6c6c84d419206341c65e8901128602ec021845f186635046b544a39f36)))) (q (q (ReplayFast.packedGroup 6 0x343c3c589c517fe36cc4e888811ab232b44fb89f1003a0ca42da85b7208e18d445e889f025a24ec4458f090b3e10f462284929e1327dc00e866f1fb60e746dd830a911702d404e4401941228348b08a1909062884006800b0012270c19787fd138a2ffc6d98d5900c627f44fb89f10bbe284444583d32322100400080e5065216d42db863509123d9c44f44018ffa274444089cf130227344a189c71a1e27dc4f88401110e463c5f544018b3627dc4f888ab080240e478491728803067420080c1061945ce455859b001a002c0048053018245a4186405380a60e7c186840d02a245cc174519186062824115836d00120034005914f125e222c1e4848300c627f4030805f0052009c8c880d9023646de0dc91b582f6414a8c8c009001a002c44583c922c2286424189c31412283419787fd138a35645ff8329042228a42da8633108a21243cc88669117120c510800d001600244e18a09141a0cbc3fe89d1110227145ff806313fa0c0c02f8029004e0c9c06c9191111608ac1b6811b1b4706440dc817f02f6368a8c8c39f033a4332445ca09141a166c006800b001245a48b08a1914122834197848314421ff44e28bff064e03946d989d1110227344a189c71a1e018c4fb89f1061a101412b80c1115222bc1f2888b231f011482451758d7e387c51251718f26219a70ec06100be414a6d1ca09141a0cbc006800b0012101c6d1838f1c394586004800d001645c28afd09500893fbe3d6917489070024006800b090646327b3c8dd0431362e16983f898432824506805f001a002c00483c907962114421892f0ca619543258f668b3309e461044838906457c51e884d001a002c00489d51036206449789a5125a192c42088450f521eac1fa80828907362c50a866b00c627f45048a0d065e00340058009138616642f28a110ffe271c4e289d11a1e2ffc440878b1b663fbc1e982570816068c46188c51112120a6d9c32f1b653fbe5048a0d065e362c50a800d001600244e1806313fa16642f287ff138e343c3c589c51ab227344a18a1113ee27c47f7888717d612142d985b70a62039425c84bf08b61144022916122f745a4185516193ee27c400e903783ba40da7f7ca09141a0cbc6c58a15001a002c00489c300c627f42cc85e50ffe271c687878b138a35644e68943142227dc4f8801d0906221444483e5090a16cc2db853101ca12e422d8451112620d41ce81d706151e2e1cf8fee89071ffc4e38cad001a002c00491690ffe271c4e68d0f12860c3418580b513ee27c400e8483106a074c0eb80450f15120e4fb801d08a2120c2cf84b9097a14348bd8044a19b1ff467f84068f17303c8c0878a8b33362c006800b0012270c2d7806313fa2824506832f0052009c2cc90cd147a0f5c8b050cd86062824506806100be003400580090c96463c1e483cb109224bc1e38387070a04ec866518f80c627f45048a0d065e00a4013800d001600248b0c7fd138a27445ff8881064e036408e819122d2101a6d1c32f0796368a866c2cd01061ea413f50c78b5e2824506832f001a002c00480d901ea060c1938189079638761c3892e92db21d44b6861a9b17018c4fe800d001600242ed916121753506379881080c735045108e1d0c120024006800b1412283419780631386275462689dd0b0e286407183a113ee27c400e8d8b138e27146878bff1ab24314185832721920ca40e090bb0b6e37d42eb90cd1422431c41a4e1d8012002c0068a09141a0cbc03189c32322387450a4c4d87423132829c3c7070d3506006800b00122754006800b0012018c4e18a09141a362c4e88881139e26044e38d0f19aa067c335832f0742246c1858ca31b760f4c1ea8a2d033e27dc4f8801d1afe20b433e853120a5018e5048a0d065e003400580091a8228844ea918f235e0f5c4ee8063147946be1d080bb0c1a403a031ca09141a463c1ea83d30012002c00689d507423504510819f065e018c2c385dd143228448d7897d145a19f433b88190ac618cc8d9c9a51aba28c281cc635207146be07189f713e2007447e890b12c643141858329218e070441a904717d612147b6518f94122834004800b001a27541d08d411442067c1978ff9080e27744928587121630d450c4f679ece020c166838c9a83350450c80e314122834197800d001600244ea83a1231e17642f18a151422372605d90fb061a23ec4818d591a0e37228c7ca09141a0024005800d13aa0e8419791af0c12256c8c789dca3631c141b5495b8176256c6c851af941228341d08d411432038c197802d005216b450a80bb1bf20c3431988fb12062ffc683832701fe0f5c0c88a3d109a1a7a89dc80f10161bfc1b54d418b0e28545048a0d0012002c00689d50742173407b832f01760c344808c3722763502892c743105935065048a0d07420cbc181800d00160024407880b06d6449437f8709003628947518a108c5b02ec6a0406380be018c31690baa35b04046e88328923308442448918a3570ca45ff8978a35321643818814a34f088c37051a5a2be28f28bdc1dd181d448e3fe8e079c0e16da516c00d001600245108a2d125928268bd8a092245462e016802b0df61b0a8bdc00d001600244ea43ad875a44c643a891694ff312c2da4a2d801a002c004860d0b122772504c00d001600245049131145910fe21f84ec945b) (q (ReplayFast.packedGroup 6 0x61c1c64401801a0024005805f140a00a4015831b06c225ac18e838f00c604b45048a0d19b227a42e685d1144228444ea819f0802101a66cc00d0012002c66c896700be2814014802b06360d844b5835f128e018c0968a09141a387451085e30806284270ec00d0012002c66c896700be2814014802b06360d7c4a38211025a0d844b580e30656242c7844cd9801a0024005805f140a00a4015831b06c225ac1af894700c62024403812d005a1afc3cc8a251c3a28640718cd91d4e28842ec85e3142a284422f8f670656081436f84a70ca621027b3c043121224344878cad1286341c451859f1fca040c2da86090aae366e0c88d9a9d4f04b403180290056017c502831b1c3a2864006800900160d844b580e3100e33647538f09924a0c741c78a091fd2283266cc3c919b1387600680090016017c502802900560c6c1b0896b063a0e3c0318807025a282450685cd0ba2288450889d5033e100466c8dc58792101a51ac05f140a00a4015831c911725ac071832a80c7017c5028a09141a00b4014800d00160024015806307920f2c1eb892f147a222c18e838f13aa28b451a882d18421ccc88f4a359116017c5028009001a002c5048a0d00c600a4015831d13aa28b4510838f06360f5c51e83c9025a277c4f189e51a02260444087fb146a0d7c1b0894712d6290c0cf82e50cee28c4319884b108930861c7800d00160024416912510321ccc51889a5125a1e4c424865d0cb6020c2cc82790c061cb2445ca09141a018c1eb8a3d00120034005888b10a2275400d9121001a002c0048667138604b43fd89c719aa2734623805f140a00a4015831d071e3a245048a0d07ae28f41ea83d3079227dc4f8801d105a45ac40c86091092269485d876f0f46285415b87c912ce185c30a82e30d92303c2978bea9117018c5048a0d07ae308451e4667941228341eb8a3d109a3082031c063025b017c502832d0ccd018e02f8a0514122834014800d00160024015812d1212243448589111a1632b4623892513a21fec51a831b063a0d7c1b0838f128e25ac203840505b20b9416f8193033e06645188a2100c6215c68a89671b8a28943668e1d1116277270ec9f713e2007436686cb0a762fac60784610d5614542cf4dc58dee202a445c00d0012002c68a89670b0e2864244880b0e06260a096c00d0016002409689251a02458c193805f140a00a4006800b001200ac18d836112d6038c8c644838b3a19f2200ca2112522604006800b001228b433b867d102e20643198563236628f2096c32701b2017c5028a09141a00a4013800d00160024015831d071e101c0c8811d12d6038c004800d00164632031c05f140a28245068029001a002c004802b06360c741af838f128e101410882e5145228c442b8d1480bf46948b08a190906288403189fd060628245068029004e00340058009229e24bc0968401111624344878e891146017c1f983f5010603d408e811b0bd20da440388091422251c1118dc5108218cc2a78d8723453716006800b00121dbc8ab801b1b470b9483b405f9b462824181848300120034005914f125e04b4200806313fa00a40138dc5023a017c08d4dc59b460024006800b229e24bc50483030306387202fc06100be201c422818720a5368e445890f11462824181848300120034005914f125e04b420091611432018c4fe8029004e03d408e811b0bd2201c5088843108a3fbc319919e91172824181848300120034005914f125e04b4200806313fa28341978029004e222c08e811b0bc217a44048369142a28444a389d5074200b401591749117458450c83031412222a200c06100be06e40bf91b4825b0024006800b229e24bc241806313fa2824506832f0606018402f8029004e270c3fe89c513a22ffc440812d08020f246d191b70239368e004800d0016282450689c322c2286419787fd138a2ffc181888b80c2017c1e390c68803120c03189fd14122834197805f0052009c19380d91b460472096d1611432120c510800d001600244e18a09141a0cbc3fe89cf130227146ac8bff00c627f41818401142a04b4115836d1b8a222c1e9820d0649222e5048a0d065e458450c848314421ff44e38d0f1d8e1e2c4e28bff1b66273c4c08cad00120034005914f125e27dc4f8801d17d6401c7ed8c0f041246041928329111619d26e2c029004e18d477e91590b6904b6006800b0012270c5048a0d065e1ff44e88881138a2ffc09683d304ae45a4202412d94022824506832f22c228642418a21001a002c00489c30ffa271c6878401142a1e2c4e28bff1b662744440812d064e0c9407288ef1b8a07048bd4dc58ffa27146ac89f713e2007480386350b66440c2458dc5043123be1ce830b05161012096d161090610042f584af141228341978a19001a002c00489c30ffa28544e28bff1b66273c4c08d59139a311c8a7892f13ee27c400e83c9025a0394191888b0b66120478489672206123c5f588ef1ece210c3b78e189ecf2884006800b0012270c50687fd138e343c66a8cad13aa219c1d0860d10321ef4185882d0b3e076c0eb85130ea13c26510802d004e003400580090dea138c2ab86750c1a2752445c3c90ffa27346238061001a002c00486330b6224b43668a2910923fbc3d787a3027609fc1c6412d9412283419791611432120c51087fd138e) (ReplayFast.packedGroup 6 0x1a824feca0113fa28245064a118b6e14e42da49fd8d5a27cc4fe4a0d9f962fac11b828f181d282610790090d9528162da8d9b01fd28060ef89fd83aa301a4fbc0e301fd08e63818238857302ec15c49f18e0a2052445c68d09c11f5e3d3916c88031e8c4214311874e3312174c7d70d410ae622f8cbb1b3108e62f1880a84630e740f1831083333a246ff412d833e03fa041c8251d05018e2ec884d101d0186427880c80bf117c016c60d0b3d00ae3d4865b109100a642487d91089009e72887ce803b3354491400b8572002a006c1c10615002e1588404801300340058009080228c400e8a25004e28048c5875722522752013c00d0012002c0138967010601844e1812d20a1009e00e8a25080228c4016802b0dc61afa00ec00d0016002403089c3080228c4041812d00be28145048a0d004e00ac3fe89c513a22ffc4408a11080a101c16b8199130628f450c801d0e0e08c4131820506ba222a00eca09141a04b4041800d0016002403089c300c61ff44e888811422101c0cc8983147a28644e28bff146a1014174828f139e26046ac89c7195a27dc4f8801d128e00a416c8a15145a30844fe85e51442065c11c889f112618d428785150ce908e6006800b001201844e1812d0ffa271c65689c517fe35645048a0d010627444408a11080e0ba4202828f0332260c51a8a3d1432251c16c8029142a28b461089cd11d2017c4f8801d111222b402380bf0b461aa422c8239041221c2610c083025a282450689f713e2007407181931bea0cac2db853904120f947c9901c947b018c5048a0d001a002c00485d30b9625ac0cf8a20946b020c006800b0012018c096832701b603944fe85d313d128b6006800b001201844e1812d0ffa274444089c7195a020c504917f14190ba60068009001606644c1812d14122834041806113861ff44e888811422101416b89c71a1610045188a35040a08c4782894680530184031805f140a2824014802b0bbe38fa118c02700561c1c12e4199825a0034005800900c2270c3fe89c71a1608c41748ddb03310ba6006800b001201844e18a11046204b45048a0d01061ff44e88881080a271c685828b0d5906660968a09141a020c006800b001201844e187fd13a222045088405046228d41588407139a250c4e38d0b080227dc00e8a2d029a303c47b819905d228541168ffe84630034005800900c2270c09680830ffa27145ff832513ee28f428a801d025a28245068083001a002c004806113861ff44e88881142210141478407029a303c4a788f7139a250c20082b103320ba450a823108be130425e86730ad314bc2b44a3d825a28245068083001a002c004806113861ff44e88881142210141478407138a2ffc4e6894300be2814014802b146a28b422e850f098208c4500831b06ba25ac07d8326945b0034005800900c2270c5088a351412283409680830ffa27444408407080a27344a18a2d0332277251ac00d0016002403089c3025a1ff44e28bff01060c920ccc9f7003a066460788f7005200ac02f8a050636100403080631412283415882e904560dcc2ed8a35032e28820ccc063141228340ce81991442176c4fe4a35805200ac02f8a05063610040308a0913ee27c400e888f181e0f9446188f705d208ac118837301ee161c0d19049143128b6006800b001201844e1812d0ffa271c514ccad1865284602f8a05005200ac8854929833e35fc333c67d0a62159a2e2c9c70907342c751440188022884006800b001201844e18a09141a020c031812d00be2814016802900560c6c18e8801071e271c4e689c513a2342c4a18bff11020c9c202840705ca28041ae896b01c603ec4f485c50b9628545088483145232c4512845f1b1e1f14260448380c604b4006800b001201844e18a09141a20044e38cad0802288402f8a05010627145ff8327005200ac18d831d071e2744440840505ca28041ae896b01c627a42e28a15080e03e42e58a1101b606641718325042a0034005800900c2270c09689f713e200746c185a30a2211446034401801a002c0048061138628245068083025a017c5028029004e00ac5ef89c513a22ffc4408a35071e101420382d705ca06440cf8a0113fa0d7408d825901b20814195408380be2814014802b22160034005800913aa44a40418a31141228341eb8a3d079200b40158793108621442008a250eae1b02200c009001a002c5048a0d079624bc1eb8a3d00be281403089c313aa2f7c4e38cd5079200a4015831d145a3082041c00d0016002403089c3141228341e5892f13aa2f7c4e38cd507ae28f41e484010c1220644d2892d145a45ac42487a90f56464c0414401a24220b2030c063025a017c5028a09141a00a4006800b001200ac18d831d06be0d84403838f128e25ac030801b05ca10041e483d70cce28f4510819f13aa21142068a2d0c6640f44944401801a002c00480610036017c502802900560c6c1b0896b06be251c18e838f00c604b45048a0d080227a42c385cd0ba228545108a11033e010c2b18407124a24a445a89411302041424184c088032824506800d0016002402f8a05005200ac18d835f128e018400d82e506c225ac18e838f025a038c50e832680c3469403180290056017c502831b100e28245068061001a002c004840107920f2c49788431dca21148ab879304fe))) (q (q (ReplayFast.packedGroup 6 0x22042d08c2f15621e8c42483c9067645fc7828a8905ca101420583a10746224c43a88ad118e02fc0d1817120753c16039807100ea1ba465886db0e8208148634e758cfe21347418abc985f19fc4268abd1256113c6178ea91caf1fe44e28d59138e32b4048808f1cea16842db80ab01b20472617c67f109a2af4495808513ea173c2f287f915422a644e389cd138a12242288cad188e35642d985b70b4205dc04c8c87131b3114366467f925603dc5608a3f0122023c04289f50cfe3aa42f385e5157a2a6472b898d1572206474187f9156a113c22f8451138e27344e28aad195a3a244a18c4717fe35642d080ab185e2ac42448d870b6e03640bb809902363c143b786cf1c32084462288690ab6221482b4f05865a2ae43198ab1147e02144fa8847079238d439991f91cf538d635d86c1049e1c4a617c07300e201d43d191c0931b395c495867f0bce2af42f28a99185e263455886e320462ab24c6ce57125619fc2f28a99158238d44c64e57958202540488609237e1a824c6c093012a1fc43998d7b131a2ab271ac92b0cfe179454c8ea90912179c55e80950122023c3b78e950d9218cc4ca899b188e1a8465688a3139a18242db87ff0b42036419680ab023530be56080950126395c3f94c07812a024c3cc8e3492572a1c617892b180e2af2495ce0f158a24ac039807100ea3c12617c92b012a024461786330d4225547548a87138a35645ff866b157a0d048c94c2f938a35646178ea89abf12246af893ca3e347c43a0520387f2072c1c651f1867202ec1d08c2923e125de43b89770c85409e29e9026a403165c2ca80d3123e47fe0f9831ca32728fc042919292573aa45438ac10cd628fc0428817158a21544268a95157a0d4c49589c517fe35648c9c0e31bea432461a8a1102f222964529192a3fb0f2461a4d5580860d3c6aa4a1f889e287a8fdc0d3063947e6298853d0f8d47de13e8730a3eb0b9420651f380e601c403a8aa4a3e30f5c61a51ef889a14042cb891ea3db02ec54351eb97fe30d28f4c7351bd5479e06f81950205025e04b891ea3cb0a3c20251e38ff2313c35751e1891a123c53f86caa3bf19cc2064da9889e11cc6d451dd8ee2226a8edc13d0715476639d86aca3af1d0c55c51d5887a37528e9c7f9157947461d0830ca39f0524854d0a90acd46fe039807100ea18348df8aa8a39b0b942b187cf1372265c6f151cb8ac6117c3e390e70d5547263068d7a9cb3025404987330e7639628e3c793156947165ff83249b2b024c0488d949c4b2ac43de835b06be2a54544870f1bfe394471251c39a1625828e0d1bf10813c164aa8f04a37b10dc1f683c49eeb3dfc111462f8ede1e8c3e48737156910ae3fb85af237210ac1fe836d158246f42d791b908562a241968e0f158a0254048807300e201d433f885115720b943fd89d111023dd4548862f0d3a46fe3258aa4a37b16bc8df8ac115522a742d791b9065a024404780710c1a360c05591bca37f02440478071019a46f608e80a701e946ee3068dc19cc62a72215c5af23720cb4039807100ea0d741b18741152a37043fd89c517fe271c68780930122023c51e830d039e02ac12e842b023946e6048808f00e246d2103c2db040e08ea3bfc3e30efe20da8dbc44f0d7546d60918125013e03d28d9cd591b0d469627390f909d1468e25684490e513c4e04980911e25467e0f08d7914a940564e28bff06520394071832502ea273462388e90d961224615910307ca07544429014a32720cc321475190323354656860d0b3e40ac05e87511059464613d872ea2f70c6c18b816322f5463e18b918d876e0ee4035518b86360c5c35e86bf02c6149c8bdc2a900d545d643b89b298471c841538c231de545ce1f987ab109145ae1af8361009945a61da813502d1458e17287fb19321f228b0c52902ce01aa8acc1550281455e10f86da9bb71d346ed514f89321b72894c66122430fc4422511f87de210a888c84f19bd442e5a78eed166d009601280230d6126a66878cd5195a0d1c1d08a192056206466280830f161d461498a150a26015c4d48750a20b1fec6278dcaa1df031c067814099fb02f485d8cfd0b41432e54380110026003c4b550c7865e0c9285ec5610c16288285dc19d0c1e19da829c4e9220a139281ec0a301a940263b88b169fdf2b9c58a8b19160e28e45824ddf89aa35ca031c995132e342c4dc86ab08be2a740318dde9fdb024c047825d101209627f4c2e318210c460f183109f2710f42d94f738b122a92004c00921793d9e00491109ebb00247f64f5980123d72791c0091ee501e600480789e2f00247914f0980123d6203bc00900ed00ee004803a80f7002403d403d801200f201fc009007d299e0048a668ecf00243b34ef380123c5a2f9c0090be535ae0048ef298b7002462d4c6d801231b2612c009184901ae004806a983f002460f482380de208a118c0bb033e08c40828d6b110e0122782caa5012a02446fe4ea782ce056c1c44e7f866243ba71fc33501c6246c6fa83272192448c19490dd0d8e423a5fdcbfb1e1938763b88faa9b37177c08e4d998a32140266cc2a1060132ee0ac813e98430a6413e4c0786821fea602c15d086928f619a8cc4946b14c48654a318c6e39fa516c81d1349289632083db106d288631b867494330e844164a1588c211646024a0d836a) (ReplayFast.packedGroup 6 0x36e4258c0680a7383c562921708122aa446e8a99040a02540498f730dc21b6c24080530dde1bac5448abd0412083402187ff139a273c4a18d07097e12f42ac855f08a6036c081819f02a62a5439988530fe1036e51f808513ea037c06d8bec82a7102455487ff138e342c51f808513ea06540cd8beb13e6303a029c2051c1e2b147b986e109021b6c90b84091552237454c86c50d4e02144fa8ab90ac63924492897d13723a3c55e87150ffa08ac4e389cd1a16343c4a184b908ba054c55a873523d20adc3e8921f05160aec10c88db1192232c60788f503ca066c02982e682a7237454c840915522ae42b182051c1e2b147b986e10902485c7478abd0ffa27344a184b908be2a7403a81530e661ca42248587094d054e7078ac50e2e237454c840915522ae42b182051ee61b8424092171d1e2af43fe89cd128612e422f8a9d138a356436282b70576054c0ca921d21ee485290fc1c10d59487651f80851359054e70784091552237454c8ab90ac639244be89b91d1e2af41028ac51ee61b8424092170ffa27344a182b70576249425c845d02a62a544e38d0b0d4e1b6c38a8093011e19ec3198841109210647368258a43710245548a3f010a037c07d867b23f226b68ba878e82a71f4456287170d8a1024554808513ea067c171867b0cfa18cc8fc88490f1e0f244d68153080d3a3e55c8e491372102455488dd1532158c1028f730dc2120436d86f31512010c25f893f1a16486c7478ac0a437081436d86f3151210245548a990ac61b8403a87d1045a3ffc54e85870b16129a724c4091552237454c8563040a383c5628f730dc2120436d92171282340425f87fd0086392455e4f739c1e2b1446e8a9908122aa43b787990f462ae455a85630e6a1f1c4dc807300e201d44c58d9f1bc33dcc54e48dd9c1e2b1410292171bc223744878911114627443fe8abd0de2486436e4de19c1e2b1490b82051aae2ae40718aa1093e38b436e86e1157a1bd43b787a310022a2455a89cd0e6a47a47448de091bb383c562921711b94866240849f0b6e2a8290bc339067a0d0454a8a8922222af246ece0f158a08146ab8ab90d8a43241938e6307922a7490c8abd242e20044e389cd138a32b47448d5911ba2a8424f86dd0dc21bd43b787a315122ad411687350f9123760e08409155228fc04289f50b6a284431c889f203e23740ef8218a433383c56286f11d021b6a90bce0f158a355c55c8801138a35648f48ab50f46212437086330902127c7b68aa09aaf1e646ab52158b0e2a82909cd0b0d5511e62d6858b08f148467108836a41f472454c520d80860d3c0cf82e50ac619ec4be897f11ce2504744823d1fca1aa46ee520b8bb62a92904c5e12141481e88390f909cd48162308e82a3fb0a3c14a840c82a7054c60751af868a46ba747c74315721bac74751938d5a0e3c0e783169d53071c0ff4e7586a21fea617c747111d247e19b82110d962674488916690d70e3c1ca8f611521176e2cb8595123d10267088091185e02542048a9d0bb62a642eb886b0d39394e0a684069c9b206c5604dad81560c340668a8c8bb72b0472e8409153a36b42ed8a871ca61a1c73a8e0f158a213455e8e4d1d521fe44e28bff139a311c8c991fd109235447408ab09b5b383c5628e53185e102454e809501221a746d688392383408c55a4e4d88122a74048808f065a0d4c1a38a87151a176c72651939582464c72a51bf9356223a8c9c409153a1dbc811c07500ba16242c6858b0a02319c48f4fe982f2311273aca951ca621547084e53985e2b0404a80910d4247cc3258e4e985f10247298a9c88132b042048e4e9257185422d859e8cff23bc608442b8122023c02c81250246027c06b4409925603dc560867f10a221544268ab9152a2af4754842b0c2e18548df87f9139a27144e88e8917fe35644408c2f156239d42da85b71422120420481791fd23a043704fe9840a0cec1954409905e2b043358fe90c8618bc4b888490792102273acc2f156219fc560892b1d52213455e8851157202442158609012a46fc34e85e515321fe44e88881138a35644e38d0b0c2a185c42a8a95105e03dc335808513ea39d43b7902710920f240738fe9081225c432185b309021b648118875118e068c19d840aa0470e8c3a58d8f080a2ab41a886e915111026560866b010a27d4460888f03460e8c2044fe9947e02144fa8f0585ba3fa273acc2f156219fc560892b1d52213455e8851157202442158609012a46fc34e85e515321fe44e88881138a35644e689431d12185430b8855152a20bc07b866b010a27d472b888f112621d44b88889118e39d42d9848501ce2b043358a3f010a068c1f282dd0c5e1f24424882b0792102273ac1770b62190c2ad84bf1f6e011272bc74b05c61f22617c67f158224ac754884d157a214455c80910856182404a91bf0d3a179454c87f9138a35644e68c47105e19ac2448d870b6e05dc3648a3f010a409c3bd8976885719fc4958ea9109a2af442a8a95158239d42278c2f0856395c558442b8b5e0244047807300e22f7c19d842b237227146c18d590156206408e8ab501b203d43d185b7002a12043708245044530be4958ea91cea113c33f884d157a215454a8851157203dc560866b010a27d434385e51532206422d845f0ff22ad455689c7138a27446568bff1ab2)) (q (ReplayFast.packedGroup 6 0xd444008e0f158a27146ac8bff1b622a241a8807300e201d46e98ab110322ad45528dcd1b9d374e1088ef70422273462386cb0a7628fc042807300e227d403a90151d622a926e7c7a30dc2210424086330cb216cc5504dcd840a089c19283c9080136c619d8801138e27146858bff00a62a1c1ae84091552348c0498091011e1ab40e78259040a0ca406c811b015603348688a9c997f2b04691807300e201d43a08cbf152a1fe44e38cd512a932fe7078ac500ea01cc0388741066a2b040298a871b820d8c5448db1197d3706049809100b601648de84389b63342c6918e3a9b2f16342c380f49adb32b42cf486b86ba177c066890680a735b41c7886b1582383c56284091552014c61b89cd0ff22af44c789810d4e01cc038805b00ea017440c881b10522ad45528a911b2a2a540cf86770c6635743b685db04f64644302838a9adb21ac5608d2300a630dc4f08d2b88f220b2691ce0f158a1d0c72c8ab899371d0c73f486b80a630dc4f089cd1c1e2b14353805b00ba2b043fc8abd10962ae43b6874310d5255623c8a1890d7213c54a881b152201cc038807508f220644168ab5154a176c13d886b10761caa494c3cb209911761d08a3c875739741d88d948413123c87b40539cc6014a0a9c79310a6017e1f6884280a72a740298ab91c1e2b14560805f109639640a987031b2d054e7078ac50d4e025404987f30f2635b202fca9d08122aa430680531572383c562808513ea2af43fc89c7139e32b44c0805f0e9e1d3472c8853152a0344607894f186624a2068c35300c702e46c1405f88122aa43fc89cf1302271c66a8cad0c1a014c04289f523921ab4355882d08c20a4440d85a11b2202e46078875129e245c49483aa80a7014c56084090e8633cc35580630f7a054c433820900ea017c204805315622b043a18cf30d56018c3de815310ce08245508955152a113c0e780f7012a023c039807100ea11743a08e3b151203441028c9b0e122a6422f8dc088bb03dc6918a8906be1172691c0f7012a023c1a7845d100a138c2018a9888bb0c6c0518e631ad5082622781cf01ee10245548095011e37342c38a9d23922a6427488050e122a240f08a8d0b2635aa0a9c06315821d0c3558cf31c1e2b14039807100ea213c55e87f9138e3354104882d10360e3c1488aa51522163c04880931c1e2b141f6842f00a62ac455e87f9138a35645ff89cd1d12271c687844f0f7a1a9c04a808f1542054c22e870d09c639e454c445d88122aa4042807300e227d403a83571c7e1d02104c4791581018e5608409155201cc038807500c62af43fc89c719aa348c54a845d0e86383c1048ac49a47018c55e840915522b043fc89d11102273c4c089c517fe273474489c719aa1d0c6798a3f010a27d40cf83531b7611e46bf91250cfa47e41d291791ee21584447817721c511e620491bb155111763068de08413206c4168a91071e3652031cac10e861aac67981cf081203dc039807100ea255403187411c762a240688d23101a203c3848dcd1cc617b2031ce0f158a014c5588ac10e861aac2278cf3039e102455486a7012a023c23c8a95033e018c54482e520aa0754104821108ba2a6469584e909c23894240876f0d9a210c4ce83c911024272695c44f00a62ac404a808f1b9a202455084e301c6120443e42098f7a014c353840915522034407870f0bba2a7418b846108b218341c78dcf0b4234ac89240639c1e2b142048aa90126023c1af8259101a203c10287091b9a2a64550856309121b344cd80631302082223cc1cf1dae3972068c6a70126023c02c805d04ba3fb43848a9908be2a7423c858d01a1348e227805315620254047807300ea081411482450032202c6e68aa1095a326e07184e310fa122454c4c07802a301a0a9c07500bf112c2564053958210245548053157a017c54c81530dea2a241aa86ed15721ff44e38cad1cc62a7451f808513ea18343a1802d08c211646f590d31b0602e45004c07838e35aa0a9c0531cc6017c54c8e0f158a03dc3538e8102a5014e7078ac51d02017c54c86f100a61b6246ec3c90655014e7078ac500be2a647168aa100a6485c07183291bee48620a9c409012a023c02e86d91a3a12642f7847d09d1017e02986a71c1e2b1402d805d095e017c55c8153157a237454a845d15121bcc560876d1caa01d402e87a30e521b6422484a70b1e140222ec4091552067c2b1808513ea0d3c02182e5241a08ec47588e911ce341c4a28927137204147f284bf148642743e887cf029e117414a82bd21b923760a98abd00be2ae40298e0f158a485c46e8a890086301c46e8a891c1e2b144278093012201cc0388075080210dc55a835b0e8207846918e70980f383c56283ed17db393454848dd9c1e44445624715a02e1caa2afc76f1b4a2122104cdf30cf5054e6d8805f15722b043a184091552158c7078ac5242e1ff44e68e89056e1f4415a871700be2ae43a184091552158c02986c51c1e2b1490b87fd139a27144e7894317fe341c4c0815324360ca20a9c409155212fc29d91e72439036e6dd86ac80bf054c7078ac501b62af44298a9506a620044e38cad15821e6402f8a9d103620648e08a9080bf102402f8aa882a7383c56280db157a1e6404a80930fe61fc4377873315120d5464d8dd31c1e2b14204807100ea161c2c486651081) (ReplayFast.packedGroup 6 0xb641ad8e63153a183451f808513ea255c4b185a1125602ac18c838f105a27844f18e89130237743e38e230cfa0b8415a90270c72052460844a38dee320a16cc4a30bb6277c6808e29045e398c2048aa9153a183425185db13be255c4f1898113ca220416c8053155a0b7e0f9807300e201d490542d99b9a2a2454a8a9d08122aa451f808513ea18bc1c78d9306360d84543819f148616842cf867d0cee101c16c82df0172142c6078a349b27310c54e462f80b20c5c18e83610146034a2edc4a308122aa41178e63153a183402c8053155a01cc0388075105a2a941c7862f0bb62af41b092008bb70e3c2048aa90c1a014c5568d830156176c18e462f80a62ab418b85db83e6176a251c40915522a541178e63153a18340298aad065a18bc416838f062e07e4251462f93be34048e98a951b9a128e19b8a88845f01cc03880750e8208bc251832f1529128e251807500e601c43a083311512374c72744a380ea01cc0388741066a2af2117ce25157a206c548822f00ea01cc03887411cc62a742048aa90c1a25744ab890513be286440b8a95158a374c4278a891b2a37041c78367210a2a1a117ce25157a01d403980710e82398c54e84091552183411789df14322a5440b8ac5109e37041b38d92845f389455e807500e601c43a08e63153a1024554860d11fa08bc6c885a10b3e2a1c055844f23e601d403980710e82165c6cb8053155a0244047807106ce2a5407a83a1023a0c2c4048fac845f01d403980710e82398c54e8409155218346c8890b11fa239c7128abd00ea01cc03887411cc62a742048aa90c1a014c5568091011e2a1c2ea842b06d20d9c5448a9507422864185830d13c2073c0558e89023a03641948817042208b41178ac51562385475c8e2d094618bc55c4e259cba01d403980710e8210245548e63153a1834039807100ea205c40c87fd158a2ad455289c719aa28644168a95071e32fe1f68cbf0709383e05d83330619379e42788409b2f016406b8091011e01c46cb4de18666389a6e9cdcd109e0d946e04d978856365c08d4dcf8dfe348a6e6c053155a1bfc049808f1b5536c60668dad86ba0c6a6d5c1f91b5535e619a87409a4717844aac36910211c561eb90c6818336e454340978dca204204ac84f1f19014e039807100ea014c54380971a460254737874112aa277c6bc895513c23a244ef898b012e02547078ac501822b044258ab91b621a9c02d805d0eda348c0298a8708122aa4049808f00e60da440887090de62a6455885630d5a3be43e381cf156a1dbc12c90230e29255603a807300e2014c5438097012a39bc3a08e0f158a03044278a951582348c4aa4095812e2b046d88d2300a62a1c2048aa9153a36b41b08811012a2a24384920e812b014c54380971b5a0d847078ac501822b042048aa9153a18344278a950d4e016c02e884b0eda2ae4691807300e201d404a8c371a1627844db9125103237fc1c78ab50ede2a9418b872b0392176a04ac0971b5a383c56280c11582212c55c8053150e0d842048aa9153a18346918095136e33548c99124812b025c7078ac50182213c54a884b15720b945608db100a62a1c1b088110122023c09186a700b601743b68d2308122aa404a80751bba37fc54c876f0de22ac43b886ab156a113c27085c1234536b67078ac5012e0304560840915522a743068db1109e2a546918053150e01cc03880750e8210ac50c836913be35e68748a88818301d403980711b9a1d045608d23012e014c5438db11b9e3e3440780c1152a0cb41b483a1151236b40f08d789b9f2b0404b8db100ea01cc0388dcd0e82348c0298a8708122aa454e842b0c1a0d9c1b48a95151228640f08de69b63348c04b8053150e102455485e11b6137365608d23012e014c5438409155239bc6708db1953a17a49074d239b62348c5604db1812e383c562884b23ae2b026cbc5d501e92fb60e481fe875744c41d740c18122023c0388d970239025e1d58abd00a62a1c204807300e201d456080970f7a1d0c4338db10e820304196836322b62a22060c07500e601c46d887410756102404b87bd10ce2b043a18abd00a6383c5628aa901260244047808513ea2fb41f6842f071e474c4e389c51a1633546878bff105a1ab430686110c26073c0f081e310ea2a244578259040a0cd4194830d013203026d8c3ab0812025c3de88671582014c5438e0f158a0d6472e8a8d87da3c4a04bc3ab15722b0454687d9012e1cec55a87df0e5601cc038807510362a945488cbf84f6176a04bce0f158a0eac4298a95157a1fe44e38cd510362a446878a8d0fb21f7c029840915520214039807113ea01d465f8741068e0e841888a19103218343088613156a0c3455288751e421cac45784ff04f6025c0604cbf9c1e2b141d58853152a2af43fc89c710362a446858a8d0fb21f7c0298a870126023c0398cbf06762ac43568dd3039e2a241ae8259103208a455a8d2b84f61caa65fcabd0ff2271c6568a8d00e601c403a86ed08f22a646198de0951b2a347078ac5012a024c399873b238e1fba546cabd0ff2271c66a8d2b1c1e2b141d58853152a2af419d87f9138e206c54889c517fe01cc1c783a1151a32fc5448dd315621e6436d82051b4a3dd265fcd0b00a62a1c049808f06ba39b413143ab957a383c5628ac1197e0eac54a8db11512))))) (q (q (q (ReplayFast.packedGroup 6 0x2a260258262950f012c1304a6d85a201ce02980728ea30c243a8462d869218b23b9c7350ee51ece39f91128f63014c0ab806a8c571ec404087b28c5318a4033862a8ea300843a8487b868621ea500c023140128560118a1488070cdc2014a3f806e440a513c0351f9528861a98c4c93eb0ccc6fc46c381124182317ca2714d9176e1a18ec68b4f154c7ab44798f461b82215c2c9202d10260e48c2087cf029486742eb889e137a117c0530022003c00989668183014c008800f0026275a049cd61011f014c00780130022299a03ac0531a3501ce0088f5c80e3183402dc321100101665ea8f1d1715014e02d83fd0182016454c8053155a01cc37e87010df21b9c55e8a891f0a2ae455882e50ff627344748a21042208dc0e786c1089e11cc26a807080e7023c560407180b601d4039807101821d041978abd153a1ff44e383fd06da440421591ec812303fc453895c811f016c03a807300e203043a08053155a1024554822f07421ccc17586bd0d762a74042c1cf089e18346598e2880b701d4039807101821d0402d808506662a1a042c05b065a014c5568059153202145248abc80b701d4039807101821d040298aad00b22a640428abd191e2a7437e8a9508122aa402d8367150e02ec560822f0c1a1ccc35e86bb039e113c7eb8e2680b7023c0428abd158201d4039807101821d040298aad00b22a646478a9d0dfa016c1178e490e66257435e8905039e07f471380151b2e2a1a047c053155a016454c8085157a323c54e8a9506ca024c37e808f04c6073c03a807300e203043a08409155229245608a870c1a32d2042c0591532014c556808515121c040488a9d14420baa048ca95010a2a2456084091552014c556805915321c0403a807300e203043a080930122023c117860d0e661fe44e389c5195a343c5ff84790b4e2a1c1b1826304c2073c102830f01560f9c48e45a780ea01cc03880c10e82014c55680bb1c4e169c0e7844f0d8511e603a807300e203046bc4085810a2b042048aa9045e1ccc1758a9d0c1a014c55686bb089e0c8403a807300e203047cc874085d7016454c80531a622ab2042c08515810b7e31a85b2810b014c556805915321be455c807500e601c4060874106961b9c55887fb138a2ffc1088329064a05d451f808510363c3c44d40c185be2af406082eb01820cb402c8a9900a62ab4049808f03f21c0413142eb867e2a22060c053155a016454c8479152a030437e835b0c5e2b02060c479152a014c5568059153202440478abd19821c0437c86e715122ae45588801138a2ffc0608587153a2b0410882eb150e174c1ac85da85d720044e78981113608bc3a584091552183451f808513ea1de43bd87bf0cea19f40b8819b05d503066608053155a016454c86f915721b9c558807300b6393c3b78771156a288439580c108e61b040f9902304f903065508e4f0ede11e454a8cc1157a014c556805915321be455c8801138a2b143738ab10ee22ad4510872b17fe1c045448211151a0d640604a8d80a62ab402c8a9900e6016c546827d03e638fc36084d52371393e6608abd00a62ab402c8a990dce2ac4380889b15112b160298aad00b22a6437386f90e022a2455e8ab115722b14726c7771135330655e8ac1198239226d4c0ab063111e656082df157a014c5568059153208bc3fe8733138e273465688e91c921c0437c86e715122ae455882e5042208dc0e784791b521b02724c22f0e66016454c8053155a1aec724847315390b7e0298aad00b22a6437e8ac1045e1ccc16f86bc9c93014c5568409155208bc3068733236e167a71fc01503e635aa716c3a11c530cbc185405d87ae0844863405980b212bc02e8e63088e11da712c48717d5370e0cb8dc29c2b18347414e118ac60ada6f3c1cf1479016602c8053155a288435d4dd39d3a1f1a6cac5bd10152a46021834f047928d664a85ec85b3158c3b88f291e1901660298aad00b2288416f86c080b30b6455e8e9f1542014c5568a3500a62ab437b8ab90dfe2a243728ab109121ad4520805918ea3c3455a872b0ede3aaa02cc4091552014c55686e51562122437b8ab90dfe2a2403a807300e21ad402d81fd002a29042b18091011e016449e84bf00862a1c548899b114616dc06c8aa50b12035c08d880902392a462048aa90912158c49e84bf136a3c3455a872b0ede41643e742d980a62ab454886e31572365435a82d9156a384403a805d0f461cac39481c923dd0b6616c8737158136560298a3515592a460298aad146a374c3fb84af0e26014c55681f91cca3a7c5508ab11ba6014c55687f7095e1c4c0fc824f039e3654562807500e601c43a087f9138e343c0498091147a0e3c5608c7907422a4454a83ed085d374e74f8aa1156212240298aad0df62a2419f8dcd900237061088ef49b2b102455486371002364e8d989c499c7010c6718e26997f1dec82e4a358d8228865608733045d176e1f3812285b32b04117ce63153a1024554860d00e601c403a82d9045e2af467289df105a206440d8aa5071e2ad45488cbf1c9d08be16c822f00a62ab42ed84a31571176e51085db1531288616c822f06b6014c55686fd0c5f20344278e4e8bb710245548e63153a3a7c55082d90c1a158c2ed897d1372388c51087c70c662b143b78de68bb710245548563045e37345448e9f1542) (q (ReplayFast.packedGroup 6 0x4aa640b8aa89e1301ac27c8f08a54f1cac3ac85f31f2f46347cb52a58312060c1c652a3859e0fe2950c183014a03d294fc06700d20f1294ec1251a7e014294dc85d1d994a661ee83df17d54a5e0fc8357063d06560ca867702ee040a94ac20f0f061b2a934c01124d14a4e3a18deaa02b0bec377826098ff08444e68c470d9614ec4e28bff202a0ca41928c2b092205d463f52918fe21fac16082970df60bf2947c06b077648ea742c1eb1d09358e2bd8d62a4df0874937528d8db21b843748222a5171e8c68e52898dd24a1e0f68c6aa50b3a244a187c7143e12e2941c1f5063d457e0ce819f22bd4a060a486c2a4ff1ba436d4fbd86a23ef293ec2cf044549ee1e084e2a4f32c0479dcae3179a3cec5d452778dea480293ac2ef04b148063d69200a4e70e84203526ba4ce49aa938ca6d0db949be37486dca4db24ec449526b831a154c1699269801e004c4d752678aa606341698010a4cb1e9c3d28d60a4c71fcc3f582a305f949864698892a4bf13fc867525d8026003c00889e8a4b72214024456990ce2112260c4bd0ad2130292cc26104be0a7c18052578f52212292ac06702ba15fc34e525390322d7a928c3550086322a927c29f05fd49362a184a6a49707cc18d52498f5a1ebc6b0524780a217ac090524580a2048a921c49b0b851a5e028812102361a5c2f552419c06038c71389f50c1a183c305812d03c60eb2857d181215d48fe1f88842a47b1e047d54e079c0e1fe291dc0c906310eee1de83bb00d548e627c806a9eaf0e840058405061623bc11682191eae079a91bc731246b291c21552338b2a165c4b35231992a33842f4870ea45f1014689cd13061548b61a0833b159948ae6d78f70a45307b435f522785ca4272912c1eb062d3e7636d8f9d0db9488e3cf8010a44309dc008521d83960a040408f6324371b8436d86e7094d48663d78842a42f0ed41d9806aa42b1b9c049521198ce1cac154851d0ed9306e60d83249c7b0c5c71e831ca41f1eb4424854f0dc1435632990d4a3cb0a548f2520d84de0e128b0c32d06363e02029c05322c145ae029916aa2f7014c8bd518f80a6463a8c5c0532315002602980089ecf014c7b34f5980a63d62791c0531e453c260298f088023014c008400f80a6003a009c05300251d9e02987669de7014c77945f380a617ca634c05318d1316e0298c5a98db014c636404d80a60132027c053009d31860298c6080d7014c0354c1f80a6307a905c30b061e1abc0a785131125481e0f186ad052a0c2a900c49d0dbd47ce0298073001e004c008803f0dbd47be3cc8d570db2127403a462380a61894311806aa3db162c2c691e7863607ac01d51d782be443a8e9c2a5040140fe0298013207d3b76029865b0cba3b728e3c5db181d471639d8d7aa383014c0fc90eb0d7e149c8bd51bd84222e828ddc69f0d4614842bf51b980a61944682884107ea31842e1859301dd4636029918ca36f168433b903b029203e40d080bf1156230a854c675211642a2174c7d505d141060298013208137f63068af31bfa2bd28d9c3f3070a0b34424486d831a21b248ac3d707c22d3c76b8b36890f121c2ac84be851b0cc410881e10d5e261c4c88c7517fe23b448286cb0d9a0c941948a09046e0c2c187853b02ea0a341ff814f07ca24528d1c2d1044541ee83d85b6a3270b9484e8ae306c210141c78211062e073c11b91c511c5456e319865b22b62f52710c8371c421b2a8adc77724223492898d0dd2207165c880c59521ef275440b89aea1bb2e74869c817173543465e68817179d433e3978729059a09f284dc2e3213542960298011001e004c49750858796418619d8e7aa0bb014c3c98f08a0b30b2c13e4f8d9f1a2c7a811c99b114618dc6c349f186ca21644f8501789123c3474985b8a0131524224850089f7006427d827e9fdf1bcc36d4129981e20d405981290139320637a8c809fdb07b47b14fd78f5e21227e5c6e30db53eb622f84b89f331b9c36d4f97826a0e2a543c707150d3e3640b8b1c9eeb3e5c05f4f738ef628fa7aecc871cf53d5e46488ce9e27084410a81e49def0e8c17184049ca7274444089c719aa0e94729882c9deb223c8bc83e49d9b06cc3514ec78f3e2102758c3f107de1d02129d20700a6094c0264eab86d2241a74fc57f0d353a7632e87409d1f1fb414b82fc8d1b014c34681b10be61fc2742c21d04bd3a0622f8ecc9847014c27f84f9026a04f40358c2300f139fe40d8b049cdf0d9c1b28ac915ce08446fa8e930d95399627f84a69cc7014c381857b0bc646a434d836706ca013488384e7088635c272ec45f1da539665998b2d15d22cbc5478a4f1935395659681e115d1393e5838b05072a3fba724c18907ed37e603286309ba32ccc3a18b2c9b2f2c1c5648b0512530ce44944d7988be3a126b0c053001e002268dca191681330658c9009162932ce8258b8e991f073c10282d704b5289e31c8a26989b150428b8580825b02ec1a2812c9853295468990a498430fc41fa8b4f07222cda562c65f15831ea44204abd8f56210a55cc48908be158c83d8d86956b0b4c3da4ab1865e038c05d819f186a374407f4a0581c602ec1998c351212243c6568d07114616843048a04955b30a461a4aa980a60044009800f13a92a862568a9d89ca139c28f847c953320645d74a95909a2102546c1cf19e5) (ReplayFast.packedGroup 6 0x9d40e6530d87e60fd400852fda57206641e0930d25f94c4e5e3873517994c360c6801107e64c168c892d690c72f5443192f8a5fb4644303813b00220fcc96b52f9960639d45a852b983324bf426984d5089e4c1435b86e70e021bf437c92f91c0a4c2400892b9031a4c34988d2d9261f3c5440f8b36a61b4c2400883f1044e0734393930b90ce2102984c2d305961caa983cb0317a62c7c1a58b03178241445e9530583320f0497d801105a61ca4980530390ba1fc2980cf51166e4bfe4108bc6a5fb006423d84770d6e146497cd2f925f706340c28606a5f3004403a82cb03994bde78a92e8a5eb055c09f52f380ca0a02974d02d166d349e5c68bc11a4e2d9a0ccc589033148f65da923d17994b3e3558b2ca47b372c5e34ef99e1a394477c41998332006491e86b7259e13c427e908708ee1b9c38086f925d14bc642a83f6a5df0484091815d01ad4bb65998b4b16322e948098adea5d33d44971cbd1179a2f1c58091dd177d300e3068c02a37b46f457a52cf8332020403f92cf07f54b766c38b84a59f48f435b8199010201fc00c80150cb6443c09f806700ca11dc26384d30dce1c042aa87a905024af291ec199010201fc00c801508fa0f04033813f221e0fea8add2cf16dd443e32d8606833316240cc481d902e207279fc359221d218e6278f3e8dab214434d41998332006436a87030dee11ea36ac1990032113c43186f90dc611dc28c91910daa456c31986570c924b6497590ff16ca2e2c91e8bc6a5b32f4c5ea8b7b1c2a2eaa8adc19910c6006437c84770a321b8c37d86b70102456c30352c78ff22ef236ac6f90cb61e7c2c786d490c706640408019089e11f41e0847b00ce01a428f91910dda1c1c96392e90c92154c30092d9040607241c583b110c54b661ba8081002a4b6497192dca5cf4b9c58f52e9803206641e092c7089e11ec37687072322181c1c192ed039e43fc97452ed81024af2975c817177d4b1e32d879f258d4ba65e891e317694b9e5e98b03176e07848f1486385fa218c3f852e5a2ba2c7a971c08100fe0c7406990d907f106662c48198a5c30d7c91252df86be0c5a96ed0ff259b2ed453e8abf177e2c041468b1c9c3b2f545c58637175137f65618a8116062edc5e08c9b163d18ae5e78b870c6e2e920cccdfd0332006431586fd08ee4b3428c8657232218cc37e86e521fe2d945e68b8b178e38745df4f4f9e9e2b7296dcbbb09122d8296cc37d2579456e1c192bc8c5737f40cc801908fa0f0423d851f098e1bc4384915b0c554b5e87f9230a2b746441e490ff179a2efc580821122b54af611381cca1ff205c87f4dfd8b1206642278dfd0a9619248c892d69bfb37f40cc844f259a135426384d30dce18ac27e92bd25af48c496487f9138e4b56656881725a72eac0168b7a8c5746443158554a59b163c35b8199003211dc36a85192322181c31583830da6073295ec69b0d3a107c95e4dfd8b12066422783c1232248c49668dfca5a32f1c8f48bb4a59f18345cf52cd986e27343fc92c5902e2f4a95bc317063a0d74069523197aa207640e8bc69bfb205c79f4c039d064b22123cb81170e372c5c241998102006432d824703321bf435b86e50dfe089c2c481cd08ee0e0c28c86068333162400c865b048e0fb4040807f0792113c23e83c108f6019c034851f2322181c96384d50de21c241c1883b256e089c40781b9039a0cb40e78203246206645e68b4f177e2f1c5da8b0117521cd43558dfd23250666539876f1806066459e8b6f15a22db457786ab244e37f64408990833337f42cf881912b22d240cc8afa9bfb18346fe8b9f168637fc87386ae99ff20645dc4c0397622dd45d2860d1d892f6640c8b84848f162496286b70cb6020403f8cff1a3e091c3808227039a0e0c9678606848f1adc1f68019002a0f2423b871300ce146428f91910c0e163c1c1837f01ea07341028245048e0c5c06b8c030d4206449668bd9179a2f445c58b65177e2fec5e34bd9a5922f643fc89d1110249cc59f8b4b16762d1c5fd8b48a59b2c545868b1b16322c5c5fd8b08980717ac09092cd18062d3c5bc8b8b17522ac45714c03a59248b460152cd963a382e40c8b1699ff1adc32d83ed01020f2441d88670b1e1b5426a84c709a61b9c38084710d3a1554113819109fa07341be826f00d605740d7831d19fe382c5a78bd1177e2c04965c34720a1382e70592c990322f12705cf850ff6273c4e88d07110249cc59e8b3f159a02ec4fb4cff960e2b2458d8b1915ce0cfc172840b19fe382a36ac6b7003211dc28c851f0c0e15541c184ab0daa0732962c65b25920dfc9628606a593196c1f6807f07924b2468f870d0e161364269858909aa1a6c96592cca59f153442052cd80320054227847d0782019c8c8858f0372035c07a811d25824b3c96692c317a14b3653992cca59f24244e387f915c2257c5c452cd9a1620643558baea5834b0458d52cb83d60f043038383062e09140e652c98cb6006441d92c5258f162423e847b0a3e131c2aa52c58b120f02961cbcd169e2f1c5da834722094b0658c8b1716262f5c88252bf978a20645e852bd89e2006495dc58908fa1bf443052b98c9a05fc34e52b785a6499c34e869b02fe20ec008862b09fa464295ac4d10a3e11da959c13502c60e2a958c81b125d4abe6228324a55b205c93452aba4d2))) (q (q (ReplayFast.packedGroup 6 0x37d457253e1813e00ea9eac3cb16794f3e59f8df515994c461b98a60a59f4f3c0cc844f260216242cb8d7108fa11ec23f83c100ce01a426a84d90e521cbc9ef90cf27c24b3c32693d4a59f01fc20485970b124c4438687b926a21974422860710ce05ec0c192cf01ae034c1ab8122a59f1fe44e38cad023a4f8c96753e58c1a2e829f1c35706354c462c487a326214f8609f92210aa6181a9efc729059a1cba739cbd70ff533ee67d800f155200444a58e7300354b3e96793dd96f22c746d38ae2a7b707a40e64d9b9b3604841b181b8a59f1fe44e38d0b259d4f669ec882ca59f4b3c9ecc81b1ba14b3e40d92cea7af3c2c4dd84010cba20e423c872b0592023a9eac6070d3a05ec09f53d390c21a840bd81b49c0b153470253d191760dea9e7d301089e16246b8847d08f60f0403487290e5e3c8486787930f2a4884988864d27854f2e910872a827304c409c93cb00d54f360cc8028a7973fdc03b52f5a5ea0c729e4c7f9138a35649e2881b278f2c8c5938d87165d4f165c58bbf1b0e2d921f0c3e1166d4f0e26a84d30d350f4659b83d1169d4f060f08b1ca77f0bcc3f84f3d8cb6197479e53bd8c96214434d93bb8c3a35c29dccb3717a22c045a7833f07964dd29dbcbb316de456c7414d979b2e2c429dacbbb16c235445c353999c462cea0ccc5950331377e3248554833306642928ddf276a1adc9cc53b5833214942c4847c9bbf16546ef5369a6be4da45b78b751b962dca9b4d35f26d23a0c5e28dcb17954ece5e693b190322f0a9d7c3f30cb6004a9d6c2730e5d4eae40c8afaa7530fcc1fa80130cb61e7c2aa53a5976e2f3c7398bd4a5872e2c58e895f15c5377e2c48dde9333196c3d48998a42729cc96187fb1032271c9098baea7034c24139872b0e5e13f43dc4ddf833235c46b986f90e021b9c6ef8525089e4e049d2862100d64e9e13985f90e5d4e962fc93a3a3224d029c0c609089e4b8c9c092c8a7433a0c4ee539f90322d226efcddf25ed4d4e01c82589bbf4d4c35b81990a4a16546ef93998b12421a9c5cd03244d4e267278b1ca6df213c6884ddfa60206642928609089e16546ef86210c3a01ac2cb85f90e5e09c44ee8e8313854bb640d938a9bbf16542c4930126a64c2435b81990a4a18242278d731bbe136437387010df24e642cb85f90e521ea497683f11d62004481f833500b62772976c3c9089e0db41fb8e4902fe048c9bb936f124a4bb45928aef16ea2cf47d38b0aa5db4ddc9b7892525da0c847c18b3527122bfa9cec9671386251c9cdc33f20a14e669c88630a72f2d4c5b68e2316e94e56310806aa7274e2c3fc89c7195a206c2cf8b78a72305940b3831ca71f2f1c5b28b8b177e3c345e6529787764a5a9c6c2d310814e2e7418b24a7132d347d38b1aa70f105c20c86a2a70b073403c5383966a20845e253818ff23a0c4e68b7316ea2dc45778c4726413b3642a8ecc940b2de45c58b1d140a2b8a9bfcc53166d304e1388c1300214d4e0cc858926a54df61c8936aa6f70e6c1ca8b06a6f34d7455453779f0a29dc5a65375977e2f448288b00a6e7206c59a537190362cb29b7c90b1a021fec57f8c3117794db642c90b8a6d72cdc5a78bbf179a28e45804f3d95523b740098011001e269479e894aa6d32dbc7418bb2a6bf263c61b8cbd139a1fe42cf8b76a6a716546b84be796f23a0c5e841998b122f9c0cc9102a66f165c87b4be7a66e2f9c41f85ff0e512f9e9a983f507da4cdc5f393090d6e06641e485950b2e4d7c03d803d007e275c27c934b08f2421c380822f207e251c9b3c33b20a149ae8c6831ca29b205c6fecdfd179d2f9e2c49353266e06641e092fb0b2e4d7c5f38729107e49ac2a9801322994d9638186f10f712f9e1698be700f14d7e30383830e5d4d4e9af9353033211b49b1c597226f44dc497535fa66e4c240cc935f031a169c554818d26b94d7e99b935326120664227859526aa135426987010dfa4d842cb935ea6c3165c03b535f879227744ea807b125e251c4e187f91d062744306888121be1a7434d8191083e275c1ca8351080d4d569a5935508ed4d7640d90a4a6a7066499b858926a54d6e5e99359902e2f429abcb2d10362ed29a9c3c125f64d4c98e83c1002611f49aac069219d4d4e1698728a67b4c8486dc2e50ee21cdc86d533783324c0499b92d69c2b2aa486f8e1513b94cde1f9933d0b2e4cda9a8cb3510362f42831cb5f15f62ee45c2906315b94d3e40d8b2ea69b1edc047534b8a32111423b4c9d993a3032831c48920c54d266a289faa4f349e45b253478b2a4d162cb8f6f13a94d0e59f8b3b168e3c345a553418b2a165c99fc9d513ba274c70a89c2a67b01fc70292faa67740b459c533981020fda99bd31d266b004c999cf6f15514cc6702844500f54cbe72a8b04a65b0cd458f532b90362cca3c0cbc70f022efa994c35d06314c9e269851f0af94c965af92dda5ba2ee28d3c6f3234d4c8e007801a9e7b1fe46278f3ca64308446064fcf8f163f3a98fcbd7065e2d3298ec5950b2e01ea97ac0a125e94c6e2ca859700f111fe269851f08fd4c66033806907854c4e263844308f506662c48198a5fb2d945e38bbf17162fec5e652b9866a4412539ca7326262ed20ccc19900324ae497e86b7261a4c5c008813b031a181c70284f904f611dc39586e70df21ee298bc2cf262b) (ReplayFast.packedGroup 6 0x1b2c963544797662f845b7400993324f7c8c88009207e2774090941781562f8290ec28303323d942cb86b7243a1bdc37286ff0dfa421c0338eef282e4d542c79419268e51169ff944503994ffe1c082752826443c9ff5445844e072c7b1838d0c022122a21c563091241eaa0cc59723221cbc4ee898312ce006c4ea89d313d20e0430686070c66385aa0bc59703564d529d1d31b04fd487635b828303323d942cb844f243a3f8c373847700ce147c8fd9403282e4e8c7b286e708ee165c35b806723f6500c96b54178d6e3f8c430869b284e1924a0592d6a62b4c54008540ba7be4aaaa01d0d510ce1004421884524324d1c3d693ff8cba004286ac5970c9643543038f0b1fae04ec0089332a43b0a0c0cc8f65243a4f9496b859727df464487b53e58df211dc28f86d527c947ee1d890d923f54f969e682830b2e06642279341a68200a432d860118aa385236ac64b0da93c263c98f08a43b0a0c0cc8f650b2e48749aad2d72663464403d929f8e524f7c3dc521d850606647b28597233e11dc033851f089e163c255921d253e4b3e95f87f9138e2734656894328762064a20529f93324f7c8c880771c2948760cc8f650b2e1c4c35b92b71da2113c32586070d3a04ec1c081b50e5e36b405591dda3ba20645e88be116f147765e28be116e5467e35b870108e246349358385070e1ec4139826f1386251c4d2896723ba006a7b2c5190782463435b8385070e49ac09e87b104e609bc998491f977e2f345808b4f0eee247a52acde315cd0a0e97b828314aa1b94378858908f529562c48a549cb3206c72c8b049d8b2d3c2d583cb066e242c492919299532bdc8768b4494ab066414181ab089e487423e847b0782019c03484d50e061c2452a884f1a222114421929f0cba461c218843506ce06da52aca551eca32a4596932f1d8a2c92654d41f10362ed45809133163929560d594311eca29545b78b7916ea2bbc59e8b0b0e86467a52ad2cf0c1a2ed45808b4f163a07846548a54a59f206c5d44f6580d2165c7b281ff03921cbc980521d8506066435b86f70dfa487442788451086197432d93f726aa1ed290ec44f03320a0c0d586f70dfa1adc843858f0dfe165c7b29393259e48729c9cb23166e2cac5978b251666502c593521da6fa50742cf8b7916e22dd490e8aeea6fb25644a1881b28814b3e1418199035650c40cc828303561adc84386f70dfe165c7b292cea64f4fbc5c552cfa7124c649bd92cf16e22dd45778a3916794b3e80690970c1a4b3a98cd37d169d4b3e5d48af5168648769bd8a38a12f2f343068ba4a01b4f945df4f6580d2019c7779319109e0d6c6888843063635ac0899187086d3bbe18e831706c2034a0d5c84d035518962d58aee8507487414192cf0dce16246b9428385064bda30ec4a90b850a0e14193508b570844777428383324874967861d272611cc2c786230b56189435b844f212e1bec3fc900d139a311c993876f0506510ca08428385f2214c21a843105563d9414181a706e14c9e42990b9108e151499342838f421e4c3cf801105053d961ac8f65005140369dc87f9139a311c4a19443063a206c5918ae9165e2c145908b270912117480684bca12f066490e92cf0c3a4e4c239858f0b56149422787130b0a18249ff92970ff2271c4e68cd51286311ca20932b212e5024a0b839b2831425ea01882d0f7e206c5918b2f212e2c9aa21c29b28061dbc3958f50a7ff219c25587f9139a250c623930113325104a21865d27fd510e423876f280551065df8b8b179a2ea47438b64a727113c9a886092725187690e93510c3a18242279392a87f206c574889b165d373619f84891b9950f63f48436829b0534206413f8c0e165c09f543b978e2e8c0168b72a8731cdc3e45437871e50d6055831c814b029401d5433928a26faa18cb3716561834592542f8316060c303542da5c6205c96c542ba5221caaa14c81f102e2cdaa13c64d0c0e05ec3505425a4420732a11cb1f068e2d42a10cb25283f206c5bc521da43a4bdaa0ecb3d169e00b45a1541b966620845e1541996462cac7438b2ea82f2c245888e87162950565c18df515b5504e4248e050c0d503656f92db1b7950163e7828f0f8d4fee5688aef1f722cf290ed2cf0d6e06649fd807d0cba4f3490e8f0b0b1e165c42480770ede50349a887f9139a311ca029411977e2e2ca07cd5116c950363808471257a09c639382710c0e04c4035540b8ac612240168caf0971502640d8b26a80f250c7434db79b6e1b3aa02c9cd188e500e40d8b23165e3544593521d8cba01f403f86b70b12163c2cb884900ee1ed437386d308ee0734034921ca79b19749e653fb8b124feaa00c793108d32466488a02a7ff100442288430cb21dbc3d5800f1dba004492e822f13061fe464fc489193d37062448dc0a7fb0db408d53fba59e1adc0cc93fb0c96165c4228849005221549fb93fd0c0e4d2c2a686e70e0203048208011214a08bc55483951472006a9fec13f00ce055423b84d509a61a729fdc199089e165c980802b1c2a1eac9e5931a9c2b40fc0088e14a7f32dc45b48d8716a54fde7b1931a980b058c60253f59dbe2a9a9f9c81b16554fc640d8b24a7df2dfc3068b68a6ab4d2c9aa93df00214fb68f186ab0e8e498693081e4a7d72f840a88e82a7d3023c7af8a66a7cf085c0728a3ea7c7)) (q (ReplayFast.packedGroup 6 0x46443949331130648cc4f4801b128e1dbc0d5848913a6158c1088db698072f045818b67171a2d442018ae489ab0ecc2c486b7210e019c2698283001206649a292d70b12165c06b86fd0dfe1bdc35b858f089e06ac75a84d51006201442781b9253a300c40c9063195e50ea601d4411a8e4e3a26ac8451086196c7b187b489a71b94378847a876716241d983c10506066426984d5180631568c891309807066414183b309a6135496b44d9a7822c0226ac58908f6135423e806900ce11fc2cb844f277a00a4784933f0c02315479e44d389a616241d9847b09b2135498983c108fe165c004828303321c349aa85890782165c2278c0323224f7c4cc8cfb1385300e2c4847d00d2019c2278eb5268a162460188630102196c42292bf14e632746c693b6993b21541e383011efe096419692132581300e2c481cf13de4d7c1c2864b078e215434d44d387661624004847b0dea1bb41e085970506113c26992d72322270c4ba894b13aa006c4a387f90e863f7c4e345f180f201ec03b934c89a70ecc004858908fa01a423d86f504064c4c1e085970506066422793d721aa134c4e989dd180627521d9c58f0b120a0c0cc83b309aa4d2c2f585f1193a43548984c9da41a17c62c483b309aa4d2c2c78597001217c44e189751306275491989e9066a12243ff89cd188e20644d28dfb0e5117c614186b7076613542c492b52696163c2f592c70332464464e85f0939721744e54c9d8b1e16248ee85ea8be316249a58283232232721d9c5970b12002422783b30dd21b9c028847700ce035c90789c313ba25d401d807900f601dc5f085f11c29483e1d9920d8b121b9c9a586b7050606648c884d325ad02460718090a19b2f645c54e05a12e2dd2269ceb509a63dfc907931489a74ffc1c681cd0c021b4c42443b38d6e165c2c785890012113c1d984772696019c06b84d31c0a270c01c89dd12ea260c01d89d5246627a424483350ffe271c4e689c5195a20646238d591b4e269473b896b0e5204740d9876f0322275c36783a106464332702c2830b124d2c96384770a3e01a4033858f095600240cc8e05241a0f1c42e89cb0c924f32906d2c7070e3dfc30093150d361f646ef4e058b124d2c1419191258e11dc28f8c9d8b1e12ac38988631bbe1dbc95f87f9139a311c9c7881916be2ee46a88b8489a7165c2c4844f267e163c2c483b326960a0c2279191259e4b5c2c493e4876716242cb82830332113c38084710df20ecc2698c9d1386505c4ee43b38b2e113c99f844f076638148c8942c9c0b381479192d687670ecc2ff860123220e1c9ff838c8767211476488671c0a181c09a806b0766483264ec70109b2165c004844f09a6270c4ee897500762f842f8c0bb12d604740d9836d25dd134e37c84710e02134c35b80090506066464e85f10c9219349f745f189a60a0c0cc869d0d364aec21381b10be13276325869d108a21240c888551c0a4644303813500d609bc1c281cd071e08149a38bd1177e2f345e38c9d0ff14d1e9648f850ff62744440881923eb2f0c5a491f515f538167028605243b09ec1c64dbfa31a36fc93540098b1200228cfcd5910324c927b2c1eb1b591dce1d88f3e8be3483403540098506066400485251ae235cc8c686e70dfa1be41c3813d233d00260cc82831eca002426a847b0b1e17c437285eb258e1dcc86a92d68ee726ec39487a3281517c614181991eca002426a847b0b1e165c23b80670d6e17c42f586f70dfe3bbca0c9347288a4b5a2f8c00909aa11ec35b85970be220242f38d6a8be306641418f650012135423d847700ce1adc034844f0be21dcc8eed2d70c9600a23b9d2c70b2e4644784807b281517c62c785f10b2e47ec389835d1b5a02ac08a877323b9218e008821b26291dce8c893df007a0c0412c4009850606647b28597089e487423e847b00ce002438187090de21dcc431919128060e3c1d893c394e64c143558c371a1627844db93c316022efc5e68bc7169e1dc46ff5403870a072477753c3903220b460a93418c1a2dca982ca9917693ad609d865d2825218e4ee894b003627544e987431d6a00b23b9c59703564c12004c28303323d942cb800926091ac640b8bb48013487423d80090dda0a0c3b9847d00ce4c4c0cc8f650b2e113c9eb92bf14e61fe49db89c7280647ec68581cf0d611dce90e847b001211f40348067050606647b28597258e4d0486a877307620e14431807904fd218e1d883850b2e07248fd47738dea1bb4227886110c64f0c32493ef128e26944a5801b0ee6275a9f7c01104ea512a9a0c28303323d94989859727ae4fba004c28303323d942cb844f00124cfc8c8934125ad4f3600893151ec60b0c3f8534183320a0c2278597001251249e69340a6bf4edc35791e326be2ddc5e8860d174d4ede9db8bb4a893002490e847d00ce0a0c0cc8f650b2e113c386944923224b5c0f5859723f64adc43393ff108a512e300838ca893270c03c807b19f701dc67d4009a43a0a0c23f81991eca165c00486d52609218e4318bd280130a0c0cc8f65243a11ec26c847d00d2019c989847f0b2e113c3868009260b4c1487b52c78276193430340098b2e192c303869d0d3604ec42a8849036a0d7400492c703d6511e98d931d0f694b1e539835d0ede4fdc6d683010156096410294470d56261c61b8c75139a) (ReplayFast.packedGroup 6 0x373440b92cb1c2b0f5c5a749e7a6b604d44f38dc1a42e349e1c5827b2261315e30387250715279e09a873317ae1fec4e689c5188e35646e089e717822d9c62b86330b1e361c5c64c578c0e163c898872518ae349a4f3cbd70ff6273462389e69c23434440b8bbf1d762d3a4f3c58f21a2205c5df8b6513ce2e2a6e0c7fb138e335430493951b8237365ea8b5114322c7a6e0c817177e2d945e68ba90eee38426dbc60710c21a6c2f293d295c30e2434bc75725ad0dc62188435035a0dc22b6c0c906e515063068baa8a4b00a437c86fb0cb218cc292431386262d92292d2bf17fa50643fc438187ea0fcc0078c9e86272d4c3068b5885ab1be437d838900121b0429281f305aa0fcc1f683f50b2e4c742b642d580121b0429281f303f60c4c2a0918d07620e2416a93a307190b5609e813b07024c7437c86fb044a15b43d0807905aa13d43f490be8adb004c117903f208203044c1858f17be37044f44541a7460e12292c0090d82073c18986f90df60e24520852503fa00542b6854110a64d7c09a92b3071a0f241fa92cb0b120db42c780f50d2e2b8440c8e148a8307f400a8a411b6e0fcc1f6837f193e0bf4887879f0a821fc26dbc1c7071a04d409d935f0c46004432d92228c471e8417982d48adb00242b6838b0fce04d403586050a55149637d8a41039e1be41c4829f054a07c48ed8225263a327c29280290c46061c41c885305aa3734060874115523b741d093ee993f0f241f983f5045e40fc9cd90408c4729048ed85250052061c6db86591dca210c117903f2082004c92e876f067e1ffc64f89828bef196c76343138df21bec1c480090d823bfc42987d9275207ec0f9862328260c5418993a30bee0fcc1fa85950b1e165c919931d130600ec4eb894713d21a5c20190ca8bef0e342fb8848a8332064a0c8bbf16ca12245c54e159c2a2ee2a0cc9cd188e20645df8dd516014ea642988510df629049d4862318de17ec1c553a990a216246fc4eff9dfe4afa911c79f108d3bfe00486c10df60e2491181fb03e6504c8c683b10a42146c77f87f9139a311ca0c83f307ea0bf43f8876f18c21e7c9d4822f001e378c4a354198df60e3409e85f70276211c3b787a10f3e41046f1822ea82717ec57f52238df60e245209413283207f4311856d02ce31bc03583ed0a420e3464e85f70276488c423456d87160e1409a83f307da4c3403582fd0f3e15b43f854198df629041c482a503e237e48ed94190792162c9ce54198a4a17dc01454138df629043259395053e0a948ed8f8100520f241f983f519d6502e8209051045d500e31c8d869b9b07f414f8a410a4a04ec6e653ff8b2a165c4d74389a5ae0e242ca859722624cc413d84fd0c0a487439593090f714ff68c8827b039a13f439582d10f714fbe51e8974a7cb4e54976c6a109b61a7a1c4c0090df64b5c1c492ec9b27364c3fc52eda5224efc93493e525224efc934813b27de487497653ef87924c1a976c6c10a4b290429281fca51f0d649474389a5ae4efc94886f90df600241c493cd25da4f9636081f327ad4bb694893bf279a1b0409d81cf14821cbc9f284f903fa01ac90e92b30b124a941f5817f25da2b829f2c2a507154f36007903e87134b5c00483890d8207cc9e693d78b2a4d829e6d3bf25224aa21c4c38925ad4f06395876f139a311c40b9410a77f1e5c8b653958c3e4e521c4d2eb0ff227145ff86fb00124a443608f81039e290440b872b16022c743cb8211147a2aa4192838f02760f241c4529189fa1e54394489983a6082c44c4df980d237e277fceff25212bfe1c3838b059609fa570cbbd16ee2bfc5b18b1b15c2338e198821119c54ef685c806a9c2b2bec1088e14a5972efc5808bd1169e4b2c58e535f854a0f1a292c2a507110a0e785930083332d9c5d59077179d002600485250b1206642ca847c833306642ca8282a5db01449fe508795e2378c5c146b7a5da2f9a0ccc6b70b120024292908703314d0e2fd90f08c632db42b18b528333162400485250332113c9de934326be18c29a1c621268601aa9dec60917ce20649a350878b2a421a9d0d18d1ddd4d7e09a8167070d4d5681f801127414d361088aeea68f2f147418b729bbf15cc6ef534591fa38b29a1d3ad0bfa43c29a0c03f0076170a99fcc490b554bd69958bcca5bb485c1c452cf96be2e8c70b8bb8a5832c8c5958e17165d4aee16682c90dc1494632d865d2432004a004c595001147768ee8b1ca427215ca13520f909e10d48c3884294c3034c530520d8c92193400951dd96ca2de45808bb5175218b457150d5a6862d22831d34117453f7e1d8835b1e7b0e1416084309d6b2d7c57d8b1716e60ae456e4e438cb6351c0094cbb99764bd270acb5f15f6494456e4db99b722b426fdc9c51ab24f126e6c013044a0b525fecb5f17fa4b726dbc5450aa61fc26c6d0231aa1351e4258ee499f7212c7214caf928e37344c14c9d8f42214c9df498f82760e3226ad1e30d561cec26c43b38a9e154c370428d84de0732004c28306ea002422785890b2e0ecc26984d508f60f043818709131e46444ba894b005e244c919801b128e326c146498fa5ae0ecc2c484d508f61c2438184d3050600240cc844f035616241ba8a73260a1aac4c792cd197a2064a1d44d58b120ecc26985970b1e0a0c0cc844f0dee1bfc37e934b09aa)))) (q (q (ReplayFast.packedGroup 6 0x165c4d7827b16f62f4ca2891910e5604ec27c87d90fb60e348c6817f163e1a845d58a3d25b218343548a1898ab2f541c78819179218240b385f328c6463428d8c54a8c72c7ca1187fb138e32b46878c3306162d9c0f08707160551861078bd51e2a083c5ea90ff19cb165c2ca89af04f63d841c58185026a17cca284ca7841e33945e946af8d5e329c7144181831a06023ffc2cb070d1a26278852b0fa61552320c911065510d621a84310d1206cc196804d0ffe1904270545f8026437a136c5f30f2e09b2a2ed21707d210d212cc35703ea0962a2dcd871305516604680890cf9515e62586cc953f02340438a9f091212fa9acd2172831268e2bc89a2841f083c9ac482b842e1b2a155c75b0555083e10792d689831cec3a6882b156628ac5af8b7308be185c8c18c0f110e253c02284c0a8a34a44a288010a8ab05949c8824f0631497e00c925ea8a707ac95b54518f2e4f2aa27c85d198d083e107930ea33b206c591420f86e2083c383919d0e6616243fc89c71a16205ca26cbb516ca363c5bc5445826a4e5462b815f0d414fbe27c9190a7a7277430689d2a7833e5c27c872e9f2f3e5c035519d841e1c1c2c787f9226209ec9e050b5a77e0042812c57921690aae1db82f705553f3e139872a9ed74d841fc42ab84e607d41554e758cea303c297894f0ea5083e10793589a2f46447b084f9242d313e3c2919c90633e4c231475397d6159c0cb86788c83313c7f9420f8b12083a31ec0890116102a107c20f25d50f6e007904087a314bc364428f89f215dc295420f86e21ac431e828f0c82083c68b93f4841f3d2c107864106e24b5c388930f102e30643fc8b4f138e342c6568ff31f160cfc4e68c47138e343c6858a7d146e1c5c25787bd07b60f443ac84f90aee14ac3048e830d1b116463f8dd487b728dc58e84d91c76481c3a943d1a7de0f24828420f8c820a3c1b892d70e2239d44e389cf1a1626047f993f51e9639d44e68c47041e509c4e38d0b1a66273c4c08cad06a20ff438b84af0f7a205c60c8fcf163a42ec7c5868d07b620c41e886c90eb213e42bb852b0c1219d42978f6a8d1b2714652881f13a2220441b93d30f0a0eaa320c33f25ae0dc4388857b1346190432686492536409434653bd8be64ef29f7c3bb27de2fc2346d30f102e2d3c554885d242e1e5c17983e90d1a10d294dc817157d40963de8f4b07fa1fec4e68c47284e271c6858d330e2e4092320c3710ff6273447492d70e22511494d87fb139a311c2bd89a3102e19045a7542da31a50661c393ef870a04d4911529b9e961fec1fe89cd188e509c4e38d0b1a6615ec4d187170f7a409640b8fcf163a0f448284ce98a161aaa147c28f25d5268e3ac8009216918fe9d48c0e851f0a3c31ec81716010a3e3fc863f28320dc4388833f051d18ee2b3867c851f27344e38d0b11d212bc40b8abf16f22ea431d89f303be0a3c8a1463b939a311c1079427138e342c6998cad0c6e18ec31e902527de227a31fc7f906e21c442bd94190c664b5c4e389cd1a1623a46238ff3134642d494d8817041e19045a783d106a218fa320cde52859083e10787870d950f461e483d1231a0e147b0838704e607fc3d8831c8c7f27346239427138e342c69989d1110232b431993d319d22e2c31f8b791716512c320917f18214f4e4e88881138e342c9e9544b96f211845f394498a2a1aaa94dc57b288a0d441aa8a9325362a12a22c08b010e084411d542d8af62174a16875b217150b603581b127c9488e139806aa16b1d6427c900b8c3e14aa4d1c9cd188e509c4e38d0b1a6623a468786330e2e1ef48058817163a2de426c834b216a3f3c8ae8a090d5e1dbc3c28b4f0a26488c4d186411715509e01b80350d99402e545834b201550661b886b0a537179494d541389f214aa674c5cb19d14fbe49d820aa44721742bd85cb24461a6c3ad93949fe7113c71980088757303c1d58ff317d50a6614c8beca7a747944f94ce9938a2ffc4e68c4704221b34674832aa04b18f4812420b800a082c24886cca75311843a686aaa417067433e45378a6e10fa3a9c34b0ea6269c44b80bd061d42d60f0834b0ff6271c68586af08b227346238d0f22ba426490390b49f9f07841a587fb138e342c357915d0a26273462388e9141227444408d0f24161e144d183db23ca3f3a4d1c34b07ca268c9038752a41707841a587fb138e342c3578459139a311c687915d2132176c85ad20b216a0c3a983c17b247305540da522390ba15ec2e5864721724e5434d50bf83c2476282bc497007d40fe6f18ae89f6b28fc3644f8397862e8c7da87c69c9b0cb47268f689dff01fc3268eda9b83206c59c437186e2370499d4ebb8e661d2c3a486c1181e07b40fb81472472433a753c6b50eba45ea726c0c9063d31063998c409b9b222482b4dc186e24c3a570c17702e2040a4f3c33f15d10e26359800886e30e2496b875d1ece0dc409a918d1a4d0dc61c492d71ece1d7c3ae8ae10d6a279c380935b026a051c3998f83138e27344e28cd51a1e3a2465283711b8237347268ac314762a045ea8b0316a24c1c58f8bcf05ca0e847148ead07aa0f4c3e481dd0a6614346084e4d826a2184708863318ae163c0af93e5102e38721b8cf83138e33543048167272a217c6e68e4d260e0f241b88ea705820bfa726c817177e2c047268bcc9b9b) (q (ReplayFast.packedGroup 6 0x27344e289e926aa311c5ff8d5908b23d72155c09f1e5a0aac7354f2d8f2601ac27c87289cd736140048711051e01ac04f879300d23fdc13983b711165064604896713ae251c1e493669c23214c663831f086607fc1f894509b270fd49868013001e27726c2cd7f013e364c6c287109c0346745b24d859b0a059ca2a4dbb89f241726dbc5ef09c1364e3838d7f1b26027a6ced05115d5364e6fc87931b0a05940b3872b17da0c726c2cdf91e1135fe04f87930c9621444204ce5988e3a243bd86cb05621f22653c77b0f7e42445f54c5584e6222c60489ae988702d450a4c0b82da068a570c6ad142a1aaa30dc7fb138e32b46858de90d56078c30d488d911a24da4b8c33b07aa39ea30dc461142a015c30d902a911709cc8ed475398963492358c9eb106d0dc62468c4a850b1ddc35689871a1631d44db86c91e5a1f1a107c4f109ea12b204fc371041e1c349ad809f176e2f3c5ea828517561d4c3588b1f129e222a4b7d123091a3114194494f8e8618343fc9293138e32b466a85a1061220b2358cbcf176e2f549ad83572526073c3584753813e0a145d5820f179e0dc45db8bd50e864d6c5a88753163e34344e38cd5143218344454753813e0a145d5820f179e0dc45db8bd517824d6c3a98ae50b1e2e3444587f9138e342c0cf874306a6274444080db138a35645ff89cd188e3a245408a3b1586183406893a9190e35fc31c8ef4832b01240ca4753813e0a145d58371176e2f541078bcf26b61c341ae87f92526271c0e78cad19aa16245bd860d224a0e3c621831e850b4d6c3fc866b041e027c5e78371176e2f543a1935b0e1a1c2c4e38d0b195a33549d28cf3050a2c7c0f1896f0ea62b94605888a8ea72f541b181b30bca012c0928753111716245bd475381562c7c2d08829265a31f2142c09f17aa0dc45db820f179e271c6858cf3039e1c343a9809f0b1e2e345ea8371176e2f041078bcf138e342c67981cf1fe6274444089cf1a0e27146ac89cd188e3a243358743150228ec561935b0e1612bc386822b16a2218440d858916722dec9d48c8711162b941a980d1050a16d42d980e101ba253c72b81d91ee5253e4478c0f07ca253c3bd8565056d0a1633584af0c66190c1428dbb03224f92068c61701a1190e4478c0f12e2221c321804915c1222e1ae85e50096315431985b50b660364240888b024531562f2835d0696463a605d183105236124b7cb1f14762b0c5a894230742286463e851102a21674822475386ae1ac66a68f14813f4d6c3fc820f013e163c8688817138a32944e68c47177e38745c587771a4a3d4c700409f86e21ac4975820f26b6205c04f87f9179a1ddc4e689c5188e32946ac8d25106e163c735826c813f16249ad809f0ff110d610d9274813f083c7a58817179a1ddc55f8a37086a0dc49ad870b0e1a271c4e689c51a1632b47448c4717fe3fcc6948d250902302c2c7826d289616c43a9866b06c606cc2f2804b024a048c27080ab013e035c2ab85a1028e50144b6461b92de186a605c20509022f343bb935b0b1e09b42d88c0b0ea71d4c5714c0b8bca302a3a9c3410ea5302e1ab81b30096049427080c90aae15d43e7806b05ae09624fec335064d20ce13d81cc886b083c9ad8435102e1fe44e28ca50b1e387470844358b12083c21a863326b61fe44e28ca51c2110d697583710d624c3c21a820f26b63d2c2cb858f04da1fe44e389cd1a16343c7448c471a66509c868881d102e1ddc83e8d291a4a16545a7944b163a123410290f7068e06fc13d81cd240e1e2c0e78c0a8ea720cc1934435886a4c3a32bc15d02be0c62323cacb10362b8a21ac371041e4d6c386870b0ff2271c6568f4b086a191c8c683b90aea36dc27c92d68c8f4b5c2cb859521ee07ac13d92b725660c7221ac6090c3e4e542d0918d03ea50d21a5c61f0aea1a6a136c8171715083e1078371176e09b43838b67069610d22a0c7f1209e1cb221ac58916f6117c96c434b84da083c2a0870716ce2f043238b8d17a618cc6c9426d841e2f5478a820f16062f541368435175616242a0863306e2083c5e08bd316f618343fc89cf130219dc32b8b1f069627f232bc7f9139e26044e28d5917fe271c6568601076221b418183fd0c660e1c1e483e9067e0844934832b0cae05b48db8b8c886b09b410783710e222f542a08bd30c92193442e857b24d20bcc3a98b03176e10d4972475385e61ccc7a08797260510d6324864d24d20fa45db83b11e7a10d46ce8481139a311c799426d86e21c44257820f16062f542a08bb717822f4c3de8b51194e4be44be89c7139a342c623905504da2eac2c4863314762b0c5bd93a90c1a42ec33a8c0f129e159c29983d084db2f4c97c89c716a22f542c486490c9a49a43de8b7b21fe268c3a9918d04d91d4e5db8d0f16062f4c1a88a8114762b0c58f92e70ea626a2136c9a304f20e2c7cb8603026a09b22a0c20f17aa3c541078bd50a8243fc2cb8ce50b2a485c4d78bc98eb24fba4fecbb717a61fe44e38b1f14522d9c3838b0322ba07844138cc4927307fc0e493c08c77223c60783e5129e065c31d475383c24592105c88f181e27f449c8869129e1d4c31c820a8a83083c1b88bb717aa329c4ef94611e2a16245ea838f10322f245a88bd316f63154a3187330fbe1f8415485f3105a51142a0546397aa0e3c40c8bc90b2a) (ReplayFast.packedGroup 6 0x370a301cd5116a515c65d78b7318662d7a2b6c57b0c964bb436a85e50bee446403381551db50ef609c9300851f2efc5bc8c87176a1cf455f8a7d146e2d94a2693c50912354422f873f0c721b3415d93eb182106960cf89f68273027c3c981390fbe06940a9809f0556210432d911f26f1069609c875b0be61f843ef809f051e06943259444834b027c09c87df051e3b943c98733034a16243fc89c719aa210432d865d0b2e004c0608aa90e8200449e98a1887030fcc7918078851f04e43ef809f0f2615b42c481390e6606943fc89c71a160a3ca18881b27721c1ca26428f851e12bc38383bc851f1fe44e38cd5195a342ca268e010c064dc4416828f18660c2458541398b1204e2147cd0b26e21ab440d8827147a2c1209cc09f0f260a3c38383810272214c17d87f10c8e15c42bec6230cb615f2323c0671b7515c63c988530556192c675884707de4de209cc09f0f2604e43128381051e1c1c3fc89c51ab20dcc70086230c6615c2311c7931081180e65685a127e104e61c0828f0e0e027c3fc89c51ab2380409c80290c6619641b985718ae217d66c38bbe8ae3361c9a74139834a0a3c383809f10a21fe44e38d0f195a0e041df87e700121e4c2b894130b2a17d4a288ff7027205fc784816917ae02ac4b38b7916162c949bd830c8beb0e043f445ef986a191a2b8c7931d950e0604f8153051e1c1c0d2809f0f260e043fc89c51ab2210c3c983f307ea51442f7456d8c9621021c0c7930f7a21443fc89c70ada3c8c39582790052196c32e859700260e04554456d90a21ef41fa94510b2a165c4ea8381a7a6244c4ba89dd13ae00bc47989a8851f027c38883810ada1e4c42982ab28a215c492f85f710860f241f7828e8ae31e4c42982ab28a242e42b8884307920fbc009828e8adb054c04f4381834a0e049dc881b265e2c1422e8b20877b4ee46ce90a3138e343c7c293b90ada1adc9b886a9104e206c1858b048703069485189c71a1e0ef404f87931e5a04d431185f50cb60e0404f86230bea165c32e865b1f0a1e4c301838f0e5609e40098741208229444a54623a8a20fd490e4603813e17d432d865d0b2e20f41c2827900262aa43a080c12082252c0f0845c87030e0442145f5813e00a498e8380877b027c735809f0f263f3a147c00f273906962c4809f0f2606943ef87e30be61d6c31287f9138a356414782ab077a17d43838357198e10c40ae83ef063e07ac42085f70c6611f6007801308f917d63c982ab0bea3aa40ff8bed0e6213f400883ef0c4517d61de82ab108617dc72683c907de003ca05428f813e35fc3c981a50fbe18943fc89c51ab2271c66a8d0b0eb21d6c2f987e10e660a3c38385eb1b0a17d4a268db7071e180c00c81eb0956266442188410cba01d4a1246039e8218941b9884310824164319865d0b6a036470881bb02d2180c3984e1186ba38440904f41818a165489b45f58eb61f7c3c98843108217dc32e85f50e62488482c4f3386ba0494708c251063d36163838793026a50b47cb859904f617be1fa8625108217dc31993af001e11f692e945b045d0a3e04f8d7f0f2606943ef86250ff2271c66a87590eb617cc3f087330e220a3c3f4801908fa4ee46db838f1b0a01342f784e11e9a21026c2c0c91b0a0c726dbc82d1b3b206ca184d8597da1cc42ff88408fd316549b146258cb221022b6c7fb139a311c4e38d0b27724d3c9b88d330d56206ca138a8f164a1a34574428f8eb21d6c2f983b91f2e2fb48bd856d063906966bf809f0f26069442982ab28a20a3c38382fb0fe21894033931d0af918960a98f3285570fc432e8846851f027c6bf81a500123614388828f07760aac312804d02a6019492f87930e5641646db462580ca0d6406481ad1c210aae0d280091b0a1c4414783bb013e214c6bf8793277a01ac2ab87e90ae23fdc3fc89cf13020aac2ca8853247e210c4208f6907920fbc3199375001e437c9e9867485570d6421c84310322069c1f78aa90026003c9e9867d21bd06966bf809f0f260aac7a0872b034a1c1c3fc89d1110218942c78f73002a07aca28865d1ad600a419683c91b3a2de45b68b3d164a41345684d9d8ff2271c1b989d1110227346238cad1a16259c055831d071e3d0c189900d0b3a12249db86ab283a1b348f2800b1ea5259e2d085a30626117c8ad8bb48c4b03247b28f7286e750245c541a5813e1e4c39582ab1e82019492f8bed034a189400a83731ad518967ae9136834b1c442578f4100ca027c3c9872b17da0aac92f80671b0a35fc3de80c91ee6514432e81a5027205a41c7858f22c200a43fd83c9138a2ffc31293b91b3a4ee43fd89c719aa50244e88881139e26044e28d59139a311c4748cad1a161adc9b8882d0d521d3c4b34f7380ca4c6c13e462596e22cf43128b249ebb03149884f538ff2273c683922d269227146ac89cd188e250c4e38cad1e8640341899327153e509c2448e771aa2361c6ce86cd02ee14f45718ba9042a407a7a1ce0118664d5a6dbc09f0052210c7a18f4d0fce36da7a0c2ab013e3cce7848e6b8f263fdc39484ff26c5367630690e092cf42b4676934f26e24fcc6ce8c87275218f440d917f0c76282457442ab9afe027c3c982ab00ce019409a942d1f2e16641e483f50e5209ec2cb84fd09fe27544ee8967005e23cc48989d712964f4c3fc858f0676))) (q (q (ReplayFast.packedGroup 6 0x46523ecc02910ce0ef404f87d913e700a443385890ff2271c1fe8d0b195a335440d8b2d140e2ccc5478b2b164a50c4949894f275216849ec89cb8522053c8ca497589f230b23ecc8490fa70fbc1f88aa88df70bd421743bd877a4c02266c56f00fe1554887813f099a055434e46f9a5a22f321dec07f0052027c3d484fd077a149453246d58f52191e03f9339109114960338529027d0ef627e809f0f521ca209ccb791b222c72014c09f005214945e88139077a3b7209cc09f0272149401486fb0c8e1b544e587930eae1be236ac1390052027c29285f70c8f027c3ef87d90c8e1b5437cd1730b2a1cac9e6827b26c1191e3ef92910da915b63d083ef108d1496014935088fb122416ac5ab18923752014c1390df2027c01486470c66196c32e86590ff227146ac856d0a4a0b543e98ee3002211f22b6c6f90eae15b485a847c8a4b027c41e85248c8f04e4014809f0df21bec32389750daa272e16a87d30b2e327c4234975813e04e437d86f90052191c2fb86d58fbe0b52323c7930eae45cc2ca872b252209ec2c7936124ba003c657822e8053027c01481390df2196431993c88afb1e4c3ab86470afa1cac9e5942b2172327413e4029813e00a409c8389013e1b5498047e982ee25da3f3d34d06491f8e5b8934d1b711c463a0839b21491b563c987570d191ade1a88da11fb23fd47f881d3200d1a3698484c18e56102436043bd8ada4b2209cc139013e0ef42608edd257e15b69df87df1dc9130604f80290272027c1de83f307ea4f342fb809f02720ef41f983f5279a2f443ef929125910ef609c9350841718e4622413982724c142c4809f0416163c09c856d0c960ef41f684c10d1a1c1c3fc89cd188e1ada260c853108e1dbc5dc8b850ff2273462384c11aa22bec3838b5e8d1b192c42987e70c12272c3ed88408adb082c04f83bd07da16243fc89cf130227146ac89cd188e163c09c856d09aa1a3438884af0d6e18cc9fa8819146e29f45df8b010b66123419f8c7e8d6f214c40c8bbf09822c02346c4d507da214c38380f30fce40341898d871a1235422b6c7f9139e26044e28d59139a311c4a189c7195a342c42987bd17722acc5158b73170a2f1c5d1896728761adc9d485a108be1c1c6438afb20aa13043198677239e19d2260cde5108d082e26086d50982027c10589750b1204e43f18711095e15b430487f9139a311c40c8a3714fa2afc5df8b4f16f22c043468be68fc71304105866b0b12163c38387f9138e1f9c4e689431a1615c440c8a3716f21f8c5b24571955e2a7c54b44c1813e082c4ba85890b1e04e43de882f175e2ee45598a7114562d245b98b850ff22f1c4e389cd138a0cec6858c471ab24ea464384c116be1c1c2b68afb0c1208449a386cd08b231fa260c4891aa2117c6c786cd05761e349f5874f237d082e2c4858f0ff2271c4e689c5139e342c6238d59130215c438384c104161b54319881927ea135451b8a7d177e2d3c5bc8ba91602512c2da90bb252a27cc64380e71821082e26085710e0e16244ba820b06060ef436a809f0b1e0dd440c87f913a222044e28d59139a311c4e38cad1a16135451b8a7d157e2efc5a78b7917522c04a258351252a27cc6f18c870ede211c1e4917f0755135640c8b8a898315c438384af0b121fe409c8a28851f039c51f420b813e163c09c87bd0b120a3c319864b098212bc383820b09a91c660088013129513563fc89cf13024fd45fe89c68983027c2c4828f0c9618cc2c781390f7a2fb2147c589013e25d409c87bd051e1c1c85189c7098215b430487190fd113061478707095e16242c781390f7a1304105c819176a428c4e78981138a35644e68c4711d2271c6878d0b1f0a206426a8a3714fa2afc5df8b4f16f22ea458e8b8b1602512c22c87b3252a3a5c64380b50b3a02f410544c1a146271c3de8ab317f90a3e2c4858f02721ef4388822b051e19ac26086d514a220645b24a518ff2271c3f38d0b103228dc55f8b790fc75134a25845f0e7e4fac4b644c1975e2ee458b8ab314562dcc5af8b850ff237bc22f8489138e27340f1934727d6342c65689431b1e42bc260896c8d6f2ebc5dc8ba316e62d7c5c293250912117c7d6866d268d0a3e2c487f9138a35644e68c47138e342c04f89750b1e04e43de86b7051e1f8a35bc7f913a222044e28bff139a311c4e38d0b175e2ee45e38b1716922e8c5af8b851aa20d1c3b78311108e0f2452886350d6d27ce39f89f297fb2f1c58b8a7114562d245b9896713512fb63fc89c51ab2271c5fe87e306264c9c40c85f49557294440c8dfa94a327146ac932492eb027c428813912ea12bc38385890ff2163c51486d5139a311c38384af103228dc53e8abf177e2d3c5c58b0106760844366848d18fd28a64e68c47175e2ee45598a7114562d245b98afb12ce4d1c346c33b0d191c6685189cd188e1b5440c8bbf163a2c046f1871922b925d604f88510ae304e42c487f9138e27344e28d0b195a311c6ac858f0ae21b543f3828fa64e20641478ba88ae315c44b3d063178d1f9e40c8b7916ca117c5f347e38fce1f8c3f4cbc7162e2acc5388a2b169226a45b947e794462aac5348bb516de2d144d48b128fc720645bc8a2916c906965a78ba91716069457146d590322ed235bcbaf17722f1c58b8ab314e228ac5a48ba316be49cc6ed90c7042e) (ReplayFast.packedGroup 6 0x21043b7932b0e864fc440d8b271cba2c8a65fc55f1a1204c438785e31e2a21348aa88410ede206c5998dd115d24524590455f9a1204c42af8bb516f224fc3848e97260124fe5d48b8b179a2afc53e8a3716ca117c24485631572510476086350c7224fc49e8d0b18ea31cc3558d51052632fa74bc55f175234245e68b3702622c049748ec51d03213c42288410f521f4a2afd3011a1204c42af870910362c945918b2d08be4e4a38cc00f0e3139ae5c38b7f16aa2da43a191c88abf205c68481311036281c5998ae91672293c5968dd1165650c41088e1116420cdc712890b132e157c6f14e25866e0b9449289b913be36bc6ff8ead224a445c3bd83a51ee13846427884510820fbc1f887a9214938065ba8aef21da2cf26fdc8171781342609893011aba342499d4def9a0616aa320cdbd01c60cf432089689bab215c381870500a20d9c0d985e702461a8c8da8189287936ee31080d69b0b06cc2f38123236a06242194d3788be0c6418b80ab039e34da6bfc1c70079342609893011aba4c3a675cb2f10362efa64eccad0b3e32742d14cc7977232ee40c8bbe995f2cdc5b28b0108fa2d3a64fc4890e763a0264ec15112d931fe1bc82aa98870f2c8094c2d8b42279e05e8c429393235c0f2499981ca02d4879413182624d424bac5f912ea29924c6cb171b422d22450cba3033e2b72389c33b169117d65c18771170d14e62d08b2487bf2cbc5998ae916420b941ef44cd8aba14e433a43bd8a2251221bcc07f00fa1ed2098c131260108d603f9338827f21548904131826204fc11a876f114108d6098876f027e50fa0e8cf670e4218842fa4131813e074411a813f02620de44208855277104c61c4807d09821ad47b386210262165430385970e4a4af403b4379813e074411a8029027e1c4c1bc83891082212442a83c90d1a0ef403a86b50c42165426685971976181c39281cd2561133685189d11102206c5998ae9160a2c841d08fbc86f31ea427e8aaf272a1332158c7a9139104fe04f81d1046a0e241bc8701272a16540148589027e165c15887ab26f201dc0f686c11ece1c842fac1310c0d0ac62cb809f03a208d41c483790e024e542ca80290b1204fc616884907921a3435a87f9138a2ffc15892fb00ee1c940e68205048a3a9c5eb8324856301d41fb82cb270904fe2ca838900fe020429687a909fa13042cb858f10821cc4303813f10921ccc35a84ab10aa09940938147079232ec2aa855705622cdc3fc8b1d169e271c1c893d085631fe44e389cd138a27446568e891ab2220440d8a07149e2cbc5998a8f16462c9459393c7160a2c843e88e77125605dc1a38ef705ba30420e8d301046a0ac438081d10ede17d4450cb0111362efa2fac23503a20ac4380876f287d0f7e8a18ae8856308d4014858903a2163c2fa8389013e1ea43d580290e261dbc40d82b102d642921bcc1f71fcd0ac640d90e1140e293c5978b33151e2c8c3fc8563139a3a2462387cf0f8e1b2436582b11d7638920e8c58913322634580833f177e084459b8ba9157e29f451b8b790ff2163c9dc9051138e27344e289cf13a22e2c1fe83df07ba32b46238bff1ab2260419480e5190e1b3494c8a3f06f2279c45081d11fb5279e108833f17fe0ca40728d5907ba0f7c6ea8379147e16c444c91b6931b266401482350e02163c2c485f596ca2efc5c5848917522afc51b8b790ff2381c4e689c501ce03944a18c471ab251042fa84510c6a26324ccc235005216244cc87010b1e1fe44e7898118fe36741fe943f103643844f38a4f165e2ccc5478b2720623c3a63fc029133208d4380809f10ce211c1e489e790362cbc57489e720a12666980809f046a0e240148713133216549858c2d908221241f883ef083a106434680750022003c35a93529333020427e8aaf0e621ca413e875d003216144cc858f09552ff60f9807697db2a3c8ca4aaf89fa291a1decf670d1908d604f882f077a2abc3358235146e29f455f8bbf10821dbc2c787f9171627344e28c471ab2321c36586c917da123410b8c4b260216d43d58aa902d625da557c3bd0052027c11a8bcd146e29f455f8bbf176a2cdc5d4858916f21fe44e689c513a23a246238d5910821dbc7f086cb0d92386410b858f1716123c2468c4b0b6a18e45578bea97db1ea498047d989fa299211ac3bd013e211442083c90ede0b4c2c787f926021ea411a870b87e24d7211ac9cd0fb2311c11a934f0d96206c3648a8f164e0f0e2478370877b1fe41e18bbf176a027c1de8855169e16245bc8b37157e29f451b8029179a19ac386822b138e27344e289d11a1632b46878c4717fe3564440858f1716512c643833b079642148bf800508b23a0c9f6920712d90f0e9a7809f077a21542c480290e160f0c3fc4be797be03021e1c66b095e163c5f3429b983e0a6c1e14be7938a35645ff89cd188e3a244e38cd51a16206ca138b2d140e2ccc5478b25164237445938ce527521aac643833b08b241841ea887712a215943e882e307fe3bd430b93d893e705fc0c481228fb327145ff881b1d4a2c821ded301005216241de809f0fb21dbc3d587f9139a27447448c4713e62f3451b8a7d157e2efc5da8b3716f22ea455486cb1fc205ac3648e19042e163c5c5848f091a2fac6258aaf82521d1c6f58a9785161f22528c00f0022449c4a54a298522)) (q (ReplayFast.packedGroup 6 0x2134420876f1cba2c8c2f1899318a5334e19c8dd89327213440542538466009c42b8993065a4fc41298e6306b60d941b38cd31ac62cb45c08b1315b22d6c071839b1b91358e40d8b0515d22b2c15c8b2284a708cc42b802704a6173440542538466264c9f8832d004e206c5968b2104a6179c1b083691ac62c14574913f1645094e5908b27165e215c0138acb1e762c8c2f1857b04a61a8c0d58c5f0bee05fc3d090a49e77117c24484031b7a2ba44b0835f195a369c5824d6390ae15ec6b1869b022e441c27384432775094e42b857b0d461a6c0b09395036a01fc03e82530fea1fcc3ad87ba932708cc42b8027102a178c2e685e7009e206c5978b25165a2b2c5938b230912264c5908b2f1e122ba4639c0e3042221f24c9c857102a178c59185cd164e179c565804f0912038c6de840310fa258457482051a1631cc12f420185f6098413181c723a6080421c82a713253c2617d826104c6071c11482d1059e1fcc34a84369cb30cbc1998acc84674bdc1198e1104663c2479d835b06ca396279dd2f70466213c013880c84673c241198b37177e2de45d48b4f179a3cec6218b1d06be0d845808ae3079637bc9134c43969e2ea459b839118862b8c1b4936a9e7708cc5a78bb516f22cdc7848027102239fc5718e010b1e3b8a639c1cf18e53b8e19c83cb177e2ea40cf8bcd157e28dc5c5893f186a038c2578909121e242c6568d07124a3e2c0819193080e45fc0248393212939fe5df85d50bd224fa700cb37163a2ea46218b7884673c2473f8f3b06be4d3c1198e7f1e760d7c7848e0116563b8c5d24e019e1239fc79d835f06c2163c700881b1e533ca45654e019c022dc279dd37121c2009c4088f091e7617542f493f1269e1834735932b1cbe467279dd34f27e2009c784881b1ba22b2c8e48b231c563ca65938b21033e2ccc6e88a4f151e281c30680e306723cec9ec9117074a3ca44be867d0cee15742b08639111e3dc48718ce512193ca659380e3151e281c4c589571216258c355853906520c9c6fa8a111e513cee59380e3151e281c4ef89e31316255c485896313021aac29c8329064e3bf46fa8f2988b202bc7f44e7f9e524fc473f93f29e533c2479d8f289cff39fc40d8b21235e2b2a79dc3691cb13cb640d8aca9e534384784802710362c945968dd116422c148e491af16463de45654f09a5ee3be66ae930082af02840ab80d29da7206c58e4dfb9bf62efa760d0e117513a4e70e93c49cbf12242b18ec09c9f2c2c5898d7b161134265f989b50f9d31de58f8b67226a2c0a54ad22b1d59009e0138cea82630b9491740278b1204c454a86fd25ee163c37f802718ee06ac42683c910821dbc6848b6516022e2c58e84891cbd34266848a9525ee31dc72793009d033a4c5914e4f82621bf42c781ab109a2104169876f0dfe1ea440d8b23214a3a4c0bf85e7237531de0138d0902622a5497b86ff18ee2c746658e119d024c0263bcd0902622a5437e92f70b1e009c37f93012656393c708881b1c02281c5478b27149e2ba45918b2b272650c459092c10662084422d845105ca0e8480780b5017a28741e483d3208e212441a91c70ede31dc70c4a1d943a431a727c1311c22393a762cbcd05ca2ea45718f3b22a6290a75dc85b0bce06cc1b391bb00fe46d2688d433097d2a562c48a94989331244af4bb19e52354254ac58f152908ce1198bb099974c6459b4a95804e4bdc6848131152a1c246888b37176a2c0458e833104224c047408b4f1996442a688c1310e12396254ad2f70262342454a8a37157e2f345da8b7916ca2e2c49f866b109a37c464e4a95a6e24bdc0988d0926561d0c40d8b27164a2c8c22f93931da61dbc54a4cbf801e252a654c9df14312d865ba8bb11af62d825feca37157e2f345da8b65171632743e5cbcd0eee2f5209cc13915c51a36294876c8abf2dec4ad8ae4850b2ed45ea84d90509009e2c48026898321144208235156908ce6548b2c804f04c4684855f07121bf437f84c1004e2cdc5e68b6516021a342c78bc717164e3c3b88489133626744cb88a3122226e465782111b7a213c6888ae3108a21042f383c917520c942b18ebb04661f2c39986c103e6511a346c6ff16021bf45b283891d022d3c17282110b560cdc4868e8911d208dc11d81cf00861b0457187331ece377465f4027804e4c0209fcb731d8a2d4a013c4c10262157c37f86fd0712009c2c781ab109a21043d587a90b2a04fc1fb81d10d82165c5fe413f83560f248d0813f0022003c92e90412196260c320c48904221902013c58f098234242af868d0ede04c437f932b0dfa384440d8b2716562ba45918b21091208442b182e5004e1b3a346c131108220143464ee395ea43b45a1468d87122124753868c9c0338045924e1190363842765c01126453b165b68ef916d13aee88486c889834c04098855f0dfe1bf41c48d090b1e3c542608bcd17162d945808bd51ece1ddc244821107c21b3c320902315c632fe65f8ba89d272c9c5748acb091208446de8e930d9d32fe1b085e7019206bc94e44c18d8207ec0f990cf09fa4c6c3dc84c08abf163c68481310abe19ac65f8b37146e2afc5e68bb516f22e2c974884d10821dbc64e8b650e12178c5809155169e3a5e99f8de2993b117c6a88ed3132a1d1c3a28c9c997f4dc42af81311a1232fc3848f15109a) (ReplayFast.packedGroup 6 0x2a3c5038a4f13be094c4ab88e711fa1de41ef85db20b542465478a4f1ba22cb49ec89df1316255c8158ae09dab148c2c0457d90362c9c5928b2128623c54595863310f22b2c1d0865b0cba212c85287a110860b14980832f1daa15f45964ed5984e2c8c38188130fda2ba43998ed4a0e31c143f6457da02215f24cfc5e50af6267a835c869118224c40d0850b0ac61192831cf8b20aa41766078fdb20d541563a3911290571dec415505184662cd440d823317a127e601089f89c4b1d0c7124d9b8096366a827c757285541061a89162a063022481846258f4618942008d2110821984820504d8f462134420864b0ca6210c0c6904180ea1b8404782cb0e624c2428e90089deb0c9c07380e5255d00960128ef484630d1411843ab8c7a0eaa737c333248127e676f90a88e9f361c4fc40db8e9e036a42ec35b1cdd080642e82008afb3a042be4d9b8bbe366a7fcc3451ff128761978a1ca0670194a224bed940e2fb26eacdd518a53cf61f48f3ca063007c8af501f84f6484280dc16524a9404e524929c98471c946114e6390b2398a67ec60f19f929460098a5083a319340e84fdf87d23f7a726ce4d1f0136fe0348dbe9fef00649444d2d8dda47ba1c0c7ab0701096617a82588a5314a43b4456d87fa34b229bc8530ad9142628485369b330c0c98f44fb810213ea21fc509087d05ee0bd9158888b11146cc40538552014a7f9cc0f111e2fac10988689fe318e48cd4fe986c62a220d0cd910cea19f431c81a09fcf423c2324fd98aba19d2045c089011610327d6c0bd0c1e403a7d2c639032e19da109c77b04261b2a005c77b00161b2a277c77917d5110645184410b6618d42774fa397962aec53c8bb30e6a2b823c3c8ef200d0f661ec8787106d1e0e3c1882a9ef31d4422e4eab90362d3a740c757252137266e48b789c231654635437186e21b2a621cb7b18862f3a6eccb4316922ab459d455f8abe2c7a621cbb7171a2f045d58e5f16cd2ab639a91ca8467163c11949d996f2310c58e43e1873207e4131825f05de08a21e7c5ab16010bae28e86ba8467009c11983cf06b6018417592e8873307cc8c543979bc62bba175c027079e08cc1ad80611e29094e4ef89d912ae2fcc016848105d508ce1e78233004e094c3358c53155a2cdc51b8abf16f22e2c58e8ae30666038c7088bd507c23e8c22d8909072e0e646568d9112db4f74288896c955b3c540138c5310b621044058f070bc61dbc40d8e81165d116e05d83331559094e1e7825308b63c5246ec5e91d55116e1e78027109e2114420880d07de0fc4196836726021ea422d471190b227c417d84d10fe9116e38880131d62004400790cb27a6256c4ee43cf84660f3c46e8b3708b6376480d44c188062c0222dc8dd079e116c11984c125d1116e1e788dd0466009c22d92e89ee7179c73d445b90ae116a46ec233079e23746ec8f149ed32d1c59f8acd167619045754f658bce0d8440a4dd98356213442082d3098237641fb48dd9e2a23741e784c104653d0e35092390c0d1306013884d1016178c0d5884105a613041fb81d10d761af49a58f4291bb0f3c46e82329df31d5c35d86bd269641c246ec8dd1e2939ee1b488149a5b396419c8ac891bb215c013845b8356317c75c880d0f42178c2f383f706d6165c2ca928700ed0f3e46e92e9004e08cc46e83cf08b634b45e68b4f177e2cdc73d83610b2a47046358b01039e0cdc17285ab042240cc4864d2d979a2ea45c58b4f166e34b46d5c3cb033e038c19c8cd3121e242c68389250206489c205804116020b5c6d54e7b96ca2e2c57185ed080632ac5804d2d925e2b8a22dcc5f0f421e7c6ec8aa8879f237422d92e8879b0e440cf80bb068a404c6be900f079e0f3447d89031a1e35644c089231dfa10345f582e31fb5116e119802711ba2de458e8bbf17522d3c77c8c4310222f3459b8b8b157e29f451b83cb15622b8c2f48b6508a22e2c5bc8b37163a16541e5832f07222afc53e8a3718d6073c714922f120223ec17182dd188e2ffc6ac8fdb190e36cc5f5445187960cbc1c8900f1c2e02f431a863908a2249420282e305ba2fac607845b26fa167a228c9571216167c2288e7a91bb4d3c78a88dd0466009c696881b16562c845918a351666158c9c9844f0d7e1aec0e781f90e662ba419b8ead07be3d7647689c0946b3ae44258a349a5b2374119802710362c8458283a1260235749c9844f0d7e1aec0e787331c5234b46db4f5383e631aa7a6d3df1e87102439748dd9e2a08cc77c881b1ea62374497c3611491237601382331e9a2c9c5928b2128622b2c19c80e30b2e165449781f31c7e1afc1af916b089e2ba47a1859f0422201c4a9884517fe23727a9c81b16422c141d08b2b164a3be45998233004e3d3419791af159629242f483691e862ba402082e5042208ec50e88e3079231d46f288489e9b35dc2c085470c8d3d0e27384e921f215443234f4182fe06ea79dc369149137269ea8b3d15a20ce46e44dd99096009c62f87a11aba3bac11385970b2a01dc0f98c6d25e607326e4cb6d16d22cf4568904d1ac7340c66942338b1e08ca129ce1125d108ce1298b8b25d2094c5df8bb516f22afc51b82330cd6009c42688410ede202c2f18b65193a3be45e642538b1e094a629c85b0bce3e92129d37127e2094c119802710362cbc6e88c53164e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4302616c7f703aa30b454c8f29a10e3b8e65f8e6b0e321666848813d0b3139ae09d8e43a43a4f5a65fc3f3261a0fd40098cbe985b19fc79487f703aa390c3a18c2d13be438440c860d105a28641c78b49210e38ec7b093d7018209e48ed90909c770fcc1fa80c0985b1d0c4c5895719e61aac71d8b4314a62a4c3068c2c9c7730543a1898b1c7646bc7718e6b15e22b4c84dc5e912ab1c244aa4ee38c1a258c4ab898b0b4241b481590ad1dc5390e5d28b4b212e0e8472189df103220b45e18733210e426c8518a510f5645b2851c13b0b2e48742ca801aa1370fcc1fa8a509c870e8453a895711fa00b472185a09e531fdc0ea881916e6421c6c985971e5242463d58279070213fc398508789fa1ea482dcc6726393ca62a0813b0b2a48744ee4d9387e6364a512cd510d923f84246846287b33a54247897d137227ac85e83d9144a0f9484d888e9e23205c60e8b7b15022b0c5a88bb7179e18341d08743105a277c4c58957274a30b46794ee387421d0c8928cf315c2279418388810115390e55b89e71c5126666fc868c8cff390c7c6867f1c861fdc0ea8ee317aa207427e879518ce44c23a6c4fd0f2a1654633807a8cff390c7c687f703aa390c33f8669030e06343a68bd5103a4874898467f9c8619fc7c64785902e2c7a33fce430fee07547718b8b17aa2ea45df8b79169e2ed470e881d19fa2afc53e8a370f7a0f5c1978f110c12182c2cb859513aa06fc13d8f29124a27ac1ec88370ede1e147ac872b026a315c1c78999080e43e40cb88fb0cfd3ca6197890b12c636cc863832727ce16ca788c32f07ae309c788897d13d619d47d283d9106e1e141f2894d0ace46044a98bff21f2000c77a4f1192ae242c4b1902b1b66431c2d9821721e53b8e721874d902e1ef45e08b51176e2dec5d583a10c1a2b0c5408a3b171a0cbc8078fad1d6225f44ef8fa5105a445c771874d111e18d41f2821707a6431c4848d0f0ea20c2a771cc270cea143c4fc85330a5e3a52758cb7b175618348078ac31502255c47e92d313ce0c2a721c7f703aa351c42585f71d6218cc32e8e430e822aa4007822f0a82004492e894b27a6309c848857d1ff13ac64258d47108a0fd47588aa89da713fc13d80769d63212c6a388451aba4c341fa800f00263dba6d5c5e30dfa205255ecabd0466192c9bf4abda17208ca1b8c1f90732097a0eac1d506e22f4212fc26304be0b0c1144371a6e607561b881d48b572c0c57293e304220cf40718a828a73196c32e884f1d622af43a0437186e24dfc1b8881b25d10dc682d8232851f265c84342538a5e27e20eacceb04a616ac5828b2716562c845478a07046618cc6d58b3303aa2ce43bb83d7106e27ac4b189971e3a16cc247837083ab36ac5998b21164e08cc319865b0cba42941568ed315d2075459694311dc62caa0eacb2716562a3c5038a4f166e50c4712898b12ae258c67985390b6a16cc0ea8099051d3b4e5908b2b16662c9c76994311dc74b04706892f15953b4e5998b27164a2cb455c8b2319f217a47948b369b572c9c5928b2b164208cc3198b37286238345658f150c66196c32e884b214a11443d082c50afa428c5918c27165916ae129941f0b5640b2657c961132a243e2da874f989630322d5c2330cba196c657863310362e2c5d48abf14fa2d3c58e8aa9179a0ab42d58b011b564f145b2896512d2258c2448563128624444be8e95097e19ec6698779008a065c78845ab85ca16ac19b890d121e242c4748c4711462494643874f1b5e3c426d5cba917162f343848cf90bd22b8c6d58ee3176932be816884b046618cc7698eeb195d442639987ec995f442440d8caf17154426425857d0e062034196881b17162c0457191078422038c61d425384a64d4287ccbff1ab236cc86385b321e7085451f4f2786ca3c9a876c9f515c9437e0d985e7236941462f18ffa9cf71c1473d4253a0a2094c325937f20a2094c85cc64b205942d60718ace8af7178c2bd89f1009a4692100c365040227c2838c2f120e142a6204872aa1471bdc8088e678fe6399c3f650918182517c86591af1551094e675905104a6416c9bf902d20b7197432d905b214a213c1f788430f564c02837c3ef1579416e32e865b109e206c55487d310861eac97f4f2b86ce17a48d44e3387de11422a0c00f002638ca228c84b079b1e844214253a0a20f341298b36879b41442a0905b04a618cc1e68451171527663b88aac88a32d3c795839106062ea451b8abf179a276453e8a49065e2d949e2845112c225946878943061a1674a204ff9801e004c00889829e570e441818ba9179a27645da936b157239fc7928b64879b4144129854120b62ea45a78a37157e2e2c5e68a7d079a2b8a722c3691e5538ce00889dc8a8341441298b37205a414482d82530cb6197442585410dee3ae44068b8b1c8a17a41b48cae8a834144129884b0cba196c82d86331ff215f45c58aa9176a2d943d0845f1b0e210c4b082c505964c046858e330a813fe6425865d0cb639165d48b4f15c62aa41c88ff90f42391282dc25316f115f638185e91d71094e2be881b164e4c0478a8b2528622cac3198b2119fa0e848488b33258221e456586fd0bd20c0c32d865d214a0ab48088a4910720cb41b48ae911220b941088581143a0f541298db70e6641ba129cb3315d22c841d0900f016a) (q (ReplayFast.packedGroup 6 0x29144df41a18342254c4ae8c75114e241457e823b074218347d286cb190e35f44fd8a85188a0cbc8b741a18dfe06844cd8d07047618340168a1f143106860d090ad0d4e2bf44df8345235e067c6d38bcd04762afc77e8fe71162038c4988bff21c526fe57e8ced0ea62b8c831860d005a3864815800683431ef46a3884b0ea617dc8d786031551038602081c30fee07544ab890b12c6265c0708b431526282c58381a116a218dc78e8d870b6612044df8aeb21320cc4073821101ca0c941f18a3e937f2cec0718acd0bd2430c227941c83432bf45a18b071526294c5058b4f283a18342278d9120562b347c68aeb1b7242645a58869118224c40d084891b0e1b3c31a8a26834340ac57e906d0d4e3db47f38561137e26040d04f8d9e76354459d4f119b22369c082860b0da129563fb8c1503a92236442888f008e077411e46d18092223423240e18082070c07086d1132e2952368c99712ae2c745888afd0c1a16843688f3b1aa22c22368c22b1406292c4cb8ac9033e02bc6a88997116a15b470c80e310d2496c08140e1838601040708abf146e242c3688b0106863c4410880e506511b464cb88b504763ceca0740e181c21fdc0ea81c3008230544ab860d2056258c856802d19b6265c4a0906315fa3db42448a9f0da13db63538e19000d2bf624686c88ea72b7c6a3884b0bee180c86546d192c616cc31a85b702ee255c8158ced132e311436840e181c23e340708c1d008203844ab81c319da2bf44b1890b0ea52bf64ab802d089e43fc8688ac78dee41d2070c7f703aa246c3fb81d5038603844cb8041158e3db457e91bd0d952bf64ab8cdb15f93db65e6857d281d2bf64ab860d005a40ac2278db9156e2bf4788c9972132242c1088db30d9e431c1e98a3e9b731bdc42585f70d7e1aec7e08a410ece4c34627c13507192b1e3fb81d50386038447e8957008233b45638ad717522d4e1d08d7c958f22d411d899712ae18348d7802d20562b7c5428ac7089e1bdc6a3884b213241d42fb8add21964a540b58fb481c303847c680e10386010460e895719da258c4858b530ea72afc5ea8e1d0ea52d4e37f8957005a113c96b907521a127068d7881715c9038602081c30fee0754070891b9632351c42585f70e82180e32e84b987ea2112070c99701c23cec722884b25b61b22070c8fd116a08ec1d080e11afa2b5a11dcae301760d140d240e18dfe255c8d7802d15be113c83a881915b901060e187f703aa2dc459e8b0b1e220104492897d1372277c4f580e10ef21ddc5bd90b916f228645b686110c260e8425c823b15de0d0c17291df1d5908ee79d823a89732db452d8a9b14262d4c3188ddd1e0a065c1cbc6390cf508ee52d8a9b14262b441a2819f194610341ea8f0481c32cf45b68f1101c22bbc6ff90b91d7a2dea070cb6d1d7a2dec85c8b6d01c22b443e38f3b0c6103860cf8b0b068a296c5098b792172286440c8e5724e61f243e3861316e60f2416e8f710b3200ac0b5854080831fdc0ea81c31e222c2c47388fd121625044b183970fee07545b8877716f642e45bc87790ef6010459e8aef05ca0d0c1d08b6d16e2038411d8b531bba26dc4e093f919aa220450c866f081908ee07b8aef0686296c54d84af269a36cc855823a81c32cf457782e506860e8452d8a1315a24fec491892719aa3a2450c891b0fa219b42da85db01c23dc2020c7f703aa1bfc5b8877716f61dc45b985990f7a2cf430183691e762d4c3188489097e12e4020844f24b21afc33fc1c70451180e3b78ad1068a180c8c28c348c072b447b686c71b710e5e0e187f703aa2dc41cb8b3d16f6265c4858b7116162a6c5098c4f0cfe1b221cbcb3d1e222c2c5bc90b90c060e5a748c6130c223c12301cb6d0c7218d41d0899711fa296c54d8a131d222b443018aef06860b946ff8e4b136e19bc7a3ccd51431180e79d86029d233d1c1d08345033e392c48d8f049c971f24748840c91ab158430886751c9628621cbcb3d132e23541cb50b996f21ccc39b90c091ab2db45bc90b911aa0674309867712f6335450c88190e6643065b985990562364c7358540a173265c4b18a9b1426395c4da90b3a3c22fca46ac3a111aa418e3a48f478ac218443e38f1b143123561158a9b14261a9c44b88d5132e23f47148e1903cd3c465ba8b791e8e34f66a3884b0bee364c8cb8540985b33b465c8d3295c3482c60749a19a1632b4831487d825a42cc2da47538b66123c33fc48d07ae0cbc77a450987aa3dc2048c19f1f4a3dc405c80910b41082e071898b116a258c4cb86ab13ee37d450886cb08b202bc10544ed85ba1f221ecc037006600d443e41c38fee07540e18b1d102e2c7c7058599210e08c68488740838719fc0e18c1d1e222e2c5df8b79169e28dc53e8abf0f962ed45e68bd51c3a33f474a83d9091e12344b189970ea601620e1c67f0fee07541ba8c2d17162ea45df8b79169e28dc53e8abf176a2f3449f90a3178e29cc1188771134226e47f087c90f8e0b8c16e855d0a1218e467e8e95112e015c24688f1129213b438f8269038600043658d3d15c114262ae877117d63dc446688d1017a33f48368d890a12254c38f8c7503863032851d0870b322aa4848c3f51cd508c64cb88fd116a255c4c584af176a2efc5e68ba9157e28dc5e3923d1ce2391c2278b01046212043848ae31cfe) (ReplayFast.packedGroup 6 0xac61b0820684db1bfc1af91c0840f46348c7831903f60324035408d83e609ec9fe875f0eba3e5a00ec7f703aa00740468199971606645ec41c39a8e212c2fb860324b906662cc811981ba0fd4843925c81bb16640158e6b24b9023600e808b84da2e3200ec7f703aa00746fd8bbf19fe021e2cc804107ea08bc3d484fd18ce48ca020c599005639ac117401d8fee075460a87f703aa021c00e8b4f008204b40878b4b0ee22d22020c81716a100763fb81d50386021c3b78041033220bc06e801d12360e84046808b0c6618d431c8c5f156e29d443b89b310321e32046c2b5057a0aec50e408b87421834197900f105e1dbc04688fd1216258c7148db3215a16cc363832507922064421808b109625ec55b8750811b20bc3b7897d1f4a19d440c8557011629c453a884b209d022e76f86750a6602268ba878c803b1fdc0ea876f0d4e1dc400e8b170b32022432d8e9c8113166442483f502321d0200ec7790ef618343b783a1065e3eb480780210342255c4858963003a0234044808b130a19f200ed0ad1b6600b41d0860d065e403c05a80211f5a227c49a82070c6621241e490c7042a40743a58ef7003a2862103c60d1c2e3e4c232851311a906861d0877b124a25f44ef808b14321f043df874b0e92101433a8c0f07b2411a06ec76f01ba2f346a3884b18be17dc32e8aa881bb29f455f8b1d105e1dbc1ba87710ef61de406e890b1b66208a06eca7d157e20bc1ba897d01ba3e9441140dd924a2c740d08ae3065e29f455f8a370c16183c15880dd16020b941088daf17d63f6c2ed81dd206903764ef897d045603742b18206856318cc31c866f10923c1474d42078912361c33d8965032e250c6e6889e8343038c558918510f9066602081c3010e06640d08817163e2f3c37b820713be255c016844f04632b1c96b42078c1a2864399808483431fdc0ea81c3010e1dbc3e58bd50f021d5c74093bf0e521cac55485971da506663de877b0ef21ddc3e58b1f14762a0456183a10332255c47e890b20da00b42278e291b66073c5f586bf0dfa1bfc5b38b031256471a0ccc60d07422b0c5408a3b12fa277c7d28a1917d60cbc3a587491f5a303a043c7f703aa021c5a7881716a2043c9cf412d9a8e212c2fb8e3b232e0302087c10f210e38ea08cc4fd20b5043e2cc802b1cd60302043c08714a90386878827e810f1fdc0ea812d010e03844dc810f15ce246c58e8dff1c161ccc2cc82b10461043e3fb81d5038604b404380e1137225f4492804103320cbc08783a10c1a022c7d68fa5201e00841ec8fab1aa218d44ca8cad1a1e24ac71481a10ea1043e2448b01080608446d18ae30d9e2f344cd899d0dee3ae46a3884b114624442fb880d1b0e0c94554810f023218cc1e48f348333070c096808701c2010419789df137225f449282070742183450c808b201e3e9439983d9057e06646f189951a1e1b4215fc9c115d9081e3538a3716022afc53e8b650dfa081c5e6884b0afa08ee1b5880c840f0cbc4dc89251bfe0b946d787cf040e0afc4ad823a857f15841728211073a0e7c44b8f71134e0f4c3aa871b057d08ee2ae8561065e0b946d78fad080a0f4c1f288d71ee1081e307867323fa25147b84199a35e18341d090631cae41f41ec834305ca3eb480787cf081a008405a86711ee2303c4478e950016221c246899d008e21a44768206825b03844f5823b0386021c02080e113be26e44be812d095e12246c68bd516060e843068a19068608447d287330d9e3eb44ca8fab195a021431a892b0dee0662096c04101c227ac4ef81c3025a3af43068a1916ce1ccc4e0c6fd010926fe1d08fb891af176c6a7888c810f010407089b912fa1fdc0ea80871516292c50188d7161226fc48d8b1d0ac618343e3867d1f4a388c3a4819d0c6a06824dfcb091b1a2c7a46bc0871406292c02080e113be25f449281c30fee075446b891b1e762c74564860d033e19f42b6894501221d2c88a494587a60b7420548d7810e03844f5823b9d7a2c7a042c3a10d7a021435d40878386010407089eb13721fdc0ea808711ae27044df848919da41b46a8899b1a0e2514451823b153e42bc8568d87235e18d431c81a10ea527066c689c117a9235e24488d71c8a212c718848919da41b46a889951336267468789451146244454f90af215a361c6d986350342425c5e685a107421b420d0c5630341235e46b89bf97ea254a46bd06d1b1a2b0c5408489095e0cbc6a88995133626746878945114624448578d871b6618d40cc87bd025a0e84306900f0da31d44714419995862a0451d8bcf1e0a0662043c7f703aa070c02080e112fa26e44ef89eb010e037475e8f3b16cd068678287ce825b2f5470e8e3681bb1bfc79d8b650626286440c873316be166415886bd1ff207b49eb4087845606844df80bb068a067c043895312ba31d46ac88a7120a2bf48568d45025a041406e8049110a21a436581c11c4d021e4df819f068a02ec11586a7010e25944b48c47114e2bf47884087938233b411586a7137e02ec1a2819f1b22369c305844f1416235c4cd8d07020a021c02486d1110e3e4c7ed866d280a18aa46bc19f068a02ec11586a715fa1b442328105126e22cc46b8d0f13f5282e563923093f70d1470c8d7d1c4e0e740f349bf9d7a2b920d0c6a7034225844b28969195a311c453823b235e))) (q (q (ReplayFast.packedGroup 6 0x3b4409f884f26de0fb49078113057504fe00e87f703aa021c76b81f325ae0ec4096941907d60fa498e92aa810f00743fb81d5010e1ef437b8859027e0fb469e8e33123601842fb88450c060d9c3198aa928be432c3068e02827f007404387f703aa4b5c37b8e81158e1d5c9df86bd027e3be45208f2b104611a490b91db0416140c15f854103322772281d45f0332274a15fc7570d7a073c3068817163e2c0c7ea8ae484172aa44ea819987d6345a09fc8590dee0bec3888fbf0fe9021e00e80870332213c78382bf16e22c2c5ba8b7315de04fc19893210416267448887e2857f021c66387f703aa305400e80870332213c3fb81d507da211431988430ede0afc3068819162e2f0c967820b08d7380c56e42bf9e0e2c745808fab16ca082c5718331220d066696b8087803a1fdc0ea8199109e0fb42cc80870c0600ac42287410e3615045548013001e517c319801b27a6385c7018983041625aa096c12d057d0f6609a8f66857f1d7427c931d253d06663fb81d503320072105c36714910666898827b025a485ca0c838b026a3d9c9c0806a825b1d749f7410f8662084461d86cb1f563a5407180e7132a266c4ce8c47091e32b44c088ed13da41b485e877f07ca2234170888e81230ed409a8d26803b00743fb81d50332022c00ec01d025a1fdc0ea846b1a8e212c2fb8603001e004499a402190963baa00ec021025a29cc105801d16e22cf45ba82bf16e50076105812d00421fdc0ea801d198e4ecc53988d527664c14539810f065a0d841ec8090821f4c14281810f0afa0e3c18b8319039e02ac6798cb90b4115f6982810f0afa20b405589df0636262c73643d9821e30b4281881907b22d2456e8ab315f60e8c1d28e0d2292389431a86390ef6262c31f8bea821f2d3c5e3810f160102466638a73260a15f49e1859d11aa024441689e5110220645a488a123e902465e38771012115f6663857d11ab2d0c53d914915e915f628185a112a6255c63a89df105a2f1c9908b008a07259c3068771169e4524580420b803a15f4281820b25c115f6096850996e620645bc4503803a0d7c09680210fee0754539820b25be0c640e781f50cde2bfc033813b2542055c0dc8ef1260a140c7028b608a070c6405585030b42254c4ac8c75186e33cc9c745039a6e0c4a105c7f703aa30543fb81d5003a04b4010846b14e60e3c98285032766331c1af85090e1233e42f4820b0ede1dc45a48bc715ba228441683391c1a279431988811b8a2122105c091105a277c4f0898b132e3a2467986cb191e1f22048c3d9185a2d3c55f8ae30672067c725820b05ba0b8c4be80910cf914266bd925311ad140e806909712ce1dc472e831319f217a461683d9182a18343078b4f157e2b8c19c819f1c96082c16e82e3124a26e420385090f8d11ae96b812d80421fdc0ea801d08d61ef443e85030b3234f4425812d1aba1e4c2ca85f7108618cc32e8cbf001e2aa4a2f822f27a6309c70689830afa1d4a43ec27b0e9a4a9c3ca801102760e2c5e4918c8a07165c3fb81d50a0611aa3a6c79704f24a9a281c5950e9a26bc03c8077255111ae3fb81d50a06421c235871b8b3200449868e6a88d7140c00e87f703aa165c01090871e52428c2ca859927ae48cc00d8039007a27744eb89d311e600bc9e98a511cbe260c38d89471c4a0cdc108898b12ae242c4cb86cd0d5a16840e780ab06360d8419485b108d51c6e1af870924b1140e01087f703aa0074881801504f6219428181cd0e36089c16782d11de51c6e7a4835f1ad6204c6708c1d0d1a183440b8c428d1b39fc5da45038fee075400e80212206307413d81cf03d607bc49c8f970e661a3428e8c671e62181c09d8d8b1ec20e3c0468503102e20b43068b7a8a07277c4c588170d5a2eda046c91f17a900863fb81d5003a023401086f71a8e212c51a85f70e3619c42ca88230cde01ac28181f300224e4409a865d0c0d208e3b08f188e37212c37b8eb90b2a2b1c3c992b5209d0afe577810f8ee20afa010c7f703aa0074046810f04da165c41181f311aa1bf41c486c10e6604fc4c2832d06c215c47778021174a29ec56b91bd01c61c6a010c02111ae2efa2b8c06710f90086306838f231a238c41685070042277c4f089e313ca25044b189971d1226044408571215a43547a78fa5033e038c05c8efd081a16dc78292da930b07cc925831701560e3c471cc15198e235c3068d811059235e5e68b6505b22f1a46ac6bd0d7e149c9d0887d80ca1da2411c5970b2a006c4d289d5128e48cc99e89d6827f2dc45ba813f16f11c6e5d0871b16851d5616c8b3a8e371b2c4cd8997114626e42db92db091237fc576410f8b32043c043859504da165c113878100364c744e98077128e1d54172833704221bf41c489830806432c1b082b11d4e13e4360871b0e511e060f988328eab165c13685950036274c4a382e5066e08443aa896b08d6038c3198781046e073c35e8cf71ece46349c8813518ad1e068cc88e28eab09b44a382e5056224bc4488cf713061c6e3b781cf1b463d7411b46d18c1a3832338c06503f631b2337d18d00d604d457f446b8b2a165c4b589d513ae4f4c706408d811a4b5a15fd3211ca237fa15dd029101902363fb81d5003a023437b8ac70eae4efc35e81f3057650b42ca8f6a857711ac99b408d803a1fdc0ea808d2261) (ReplayFast.packedGroup 6 0x6d40af838685db007406a80d705da21744a389750d1a260e30f8621272a165c453468d90ae165c4c1868d03e626124d3c59704ea26162ca8078930746341dc8579141925d6060925d1ff208bc865840307b5251e42e888d8dee215c11d485d8dee1a0e42b85e710150bb600e82ed0dee215c7b9804f06e219041788d2f03ee188409a8eda83ef0bc437b876700d641c40fb8a6d04b919060608aa924ba150493491f121950bb642b8ac7269616546b984770af21a6c2f38f4281af1bdc00e885700fe01f440580d710ba1eec310868f0ece1faa06bcac70b2a39ac9a58d7325f5035600e8abd003a035c324864d0c82216c06a86830c3e4e5495582ed28b9035600e80d70c6619ac44680d525ad24fe62983670366179c8da86ff00a105761b390de81ab0074320885b025a485c06a8ed706b63b447ef81fb249e0c64035815d0871035600e864110b604b490b80d71e0e014448f85ff025a485c3248597253e03543008f67036205a248fc85b06ce361248dc2731ece1cba476c5e7228e1c3c405488d9e92223440b8bc1171a2d9c5e78bb71b0e470c75148d788b62b92320d2d7003a035c32685950b2e18042ff90f718ce362c90e40d781ae4b5a2fed3432729035e00e866b0bfa3d2444680d70b2e165487b88d707d60fa495584fd2662190463348d78b2e165487b827b003a19ac7a4888d1a2e3bcc320c7330ede235a2fec01d01ae17f41ec84fd025a216c78380511d764d641e483eb07d249747fc822f07b6190486543d98b2a165c99883d90c0d17f60968621272a3d9c1399381275a17f496e48a783f64e8206bc0d7003a229c96b866b1e9222342ca859721ee09ec4768d8b07f21cc480f86050c7d23b62cb8595243a3c8c302876f26621ccc46bc81711ad238e3a18d7a91af2f045c68b671cba2eda453d2d7003a229c31093951ece4e9a453c5970b2a229c09a86051ece4cc2453c01d025a165423b80d70c0e13f42bf88d707924a8c1fc827926124c6c31f81cd1ece07b40af869d0bce229a46bd21d285a43c41c687251849035e96b80d700fe01f43dc8e6b12ea165409d859725f64d84769901f071523560bf807f25f6429c34e488d97fa2efa06bd2d701ae223473583c9114f3da4601881709832e2c5df8b6509822b8a446c5950dfe31ac0f6936090bb04ec9638eff26960baa06bc07f003a179c0d4885d111a014445389f303120d8408e901b0b2e035a453c01d0bce22860d4813b031e43c49ca942f0d3a145c77f488d86d234fa42ec07f00fa1ee4096857f0d3a18849ca8f671f9d21661f688448fff28ac5388ab318211f8e6798bb68ea72c746f08ae28e2308a413046b18b2a01da1e7cb37079e2d3a346ceef026a18fe3ff838a80bb2efc58e8b4f00ba2c02316cb3b159a2bac5a2862d160d16ae5bc8bb516ca117c966457d92a2159a29ccacf15ba471456c450389ce139428f858088d70d8483c43c786d241e21b8c6ff06be0dc21dac81f16410afe818867a857701cc92c424d865e0cdc57341b7969637645a2410f865e0c9a00ec58f003903ce163826081bb0aa41e340878e12202a00ec7f703aa007404380f307da2e2c06e8bd881e7022c043c01d0fee075404380f3021e3b5c1d881b707da00840ffc299070906de7a4810f003a0d6c3fb81d507620c6407988591fbe3b5c04381ff04160e2c0ab8f2b049a04fc69b81b6841734e414c41ff86b60ec476b887d041609340cc81ff0eb6205c62a424d976a34dc5b2420b8e06320a087c01d01e621643de80870fee075408783ed1a7a38cc2fb88451236180c1178aa90c661c64a2f860d184e380c7fc8f2b0ea5043e6fd8f490fee075460a80f3010e00743fb81d506ea043c3068199027e082c31b8b1f160607841988c77196a3cac572420b8c1a309c0cc81b71e56205c2d541b7902e2d9a0ccc8590e0a3372087c859163a2ed451b8e1d03323cac5b28e9308be25849668fab1a160bec382876f22121aaa079c01d0fee07540798ed707620d6c087884f07da01847ef8431049a493a087cdfb010e00740798f49183a0d6c3fb81d507620c640558ed7039e043c30685a112b230dc09f8cf321a104fe40b8bb6821f007407980871e920d6c3fb81d507620c6476b8bb517aa38743e5893f021e3d6c14c8b01070a08441e48e20821f055c5718bf11bea0f244b186b081e7021c00e87f703aa04fc087884f07da211463f88430cb61ed416380f3036e3162079c37516e22a6c52d80f316162dbc5ba8b7919362bba0dbc84f07da21143198cc7109e0fb4421876f06ea06dc1b3930510ba30b40cc860d103211aa0cccabf03322b8a0dbc84f07da210c3b78eb3086210dc1da81b71f561a342f49252827f021c00e87f703aa043c42783ed108a421c2cc90a30c063ca402086330a721c6c009945f0a823584306800f184e380c01c8ff921960d9c2f492ee821f021c00e8c1d1e92043c30687f703aa0dd440b8b1f17822edc6fe8a3b15022b0c5e78c430e860d947ad8ae501760ccc7018d911b12403c31a863912b211841d483a719ca3042087c0871e92307400e87f703aa0dd45df8b1d176a28dc5ea8e1d157e29f45e687cb15722d940cc8ae306ce043c09f8b00833337d44b089691a1e229c737413f8e123d243468810810f007404384a3003a021c1ad87f703aa0ec418c8ed703f6)) (q (ReplayFast.packedGroup 6 0x4c7206ec57101b9083e37e85e30c9a04ec2cb80f1031e202c34986991dfe4b1c238820f09bd035e73586410c92086a06ac01d01a61bf42f180d501ae090412481b1027a43c4125838c836309c413a8385071a06c409a80dd0d790926040827903ee0b441248d3b04e109261248f6084e33f042348078849306c498a4241844e1bf42f180d7255619242cb8201043713f41ec862112364e52100c21b0482092423484710d72080403d42498c7e1afa120c63f0d79086e10d86bf0d7615c49af421b88d211c403d81b10d7a0806146876883632904627935e81af193473588a081ab1bf400e85e300960da406a807d0b2e03d497740d5a4b208a40f68f7f19b2098a069c01d157a007406a80d301ae3b5c1d8835b0632128c0d8804f02ae0e2c14c8705048106c6629891f0e0a014206bc0d301aa007442b80d707d60fa40d8820100a215e415085ab0ae64b5c3ca8249095609c20d8c01d10ae1bdc49f804f0482086c2b9864904e210a44de87630ece4e540d882e88437086c2a042718ae619243f982f908364e54350421ba19649747fc822f0e820f6c07180bb0666010c10891ac81af035410d827101aa035c10d424b84ea4e8a10dc0d5003a034c14e824b040201442bc821b05421e5496b45f397022d6c5d6913915ed13c675a8bae8497007442b86f718a6013c1208ef90f7615cc32484291a5e26f490b824b0ecd10a642b82f9272a1a84214880c853b035400e80d3053a13c496b44ab8ae6215c9b68009272a165435084ab03621a2403545799baa19340ae44f193464d6214ec01d0af2080442b8c530b56165c2f980f11e6e0a842b987f30fd60be43b5859509e20a722f9c5ab1cd60a842b982490fd516ae324864d0541080642b870504023dcc0274579803a215c37b8c53009e09042d58579242e17cc7d4863f94820e122f9c579242e1d8c3b387e5272a06c409a8c0502d116ae3f987eb05f21d843b39395242e06c409a903d02d1090642b83651e1227c2069c0d50b56034c3a692d6847746341bf80530a3a181a0ffc387070a04d409e82991ddd07de13c8ef281af4b5c13c872b189e17ca069c1f701ae035400e88570476034c2d582410fb61a141fc85970c7e187c310918d03fe4e82342c7db00fe086c3dd817f10fa268c2ca913d231a01dc44593948483007406a80d703ee16ac11d80d3048215e42b987e10d0a0fe40078013002249a4a168a2c8d0b463409d86830716188414c85971ddd090642b868507f2165c120863f0fe2187c31093950d1b0a9c9d0468590ae1a140bf913d0d46187c31093950bce20242cb93a103de2982342c13b04820e1c878838d0fe20ee49ca8c5b258d1a0e09d8597258e3bfc769872a8b57035c0fb83750b56205c5bd8b6716a22edc58f8b030742093470f463f8d1a179c34d429d8956377a124d0330be508ee324864d2555034e0fb80d701aa007442b823b01a60fe403f813b04921eec2ca887d26c109269318579231a0e2c747829d272a315c3b540d3803a035442b823b1eca07dc06b85970482092410d89750ae626f43ca868d221a4e540698dbe849326243f6918d285a1dac88682a71ddd08ee0fb80d5003a215c124823a85fb2de45da8b65163a2c0415c8ae285e32cf45a38b3f167639745a242cd97162de45df8bb51cba2d92150d0cb07b61c647fc854105721d02124c0d50d060072120c2fd052e0a841c2421b80fe39ac3dd41f781aa007442b87051ee6013c0fb86490c9a4aac178821b06be2054130868505a21fca10dc0d5003a215c3828f7303ee192432692ab05e2013c10d8d8b0fe61a14405421b85e21c1442b880b0d0a09043f941f7803a035442b87051ee6013c0fb82f104920d7c130821b2635092606a81f705e201f400e88570e0a3dcc02780d704920f246c592a320e2262412e81cf054e4e54035876b026a315c1c7863f16f62d9c5a88bb7163e117c357424981aa07dc1248135059a17cc96b42cd803a215c83882718f2e4b5a124c9a70719090603e8081059a29b41c6838504ba04d49af41f7803a035442b8eeb003a035442b87051ee607dc1fc86410ae61a34310939505ee26f414e80dd070907de06a8705003a215c03f813b03ee05fc12087bb049209c435087eb0fe60a8c9ca42718af21a3c77f42498e0a31ea120c01d01aa07dc1e4813b10ae1c147b982410eb64e5434a8c568483007406a81f70b2a007406a88570e0a3dcc06b880b101a09c417b824904824e542cb92c726c23b4c0e64271803a165423d9025079204ec42b87ed0fea1a3c9b0827107161a561c7863f0d232dec5c688d7163d18fe40b82ed97162de458e845b15c507de09d807f10ae1c147b985971cd603c43dd818f10161a4434a92131dfe14743f540d7803a035442b86f701ae192432681f705da25d4446863f1b160b141658d2f0fda1d8c7cb463f8c7e04d40ab87671b7e01ac2bc8cf51a5d18fe1c3838d231a0b0469742ed803a217406a41f7803a035c326864901aa1bdc42b8f73009e0dc432082f11a5e07dc09a82ed071e18fa176c0d5003a035c31988570dee3dcc02783710c9a192432082ed103a2dec5c690ed163d0bb63ab93be81af035437b801d10ae035c17680810ae60fe42cb894710ba1a3430f8621272a229c11d49478ae61bdc42b8f730d1a18849ca876705ee26f2346c6a1260e) (ReplayFast.packedGroup 6 0x9343068eb11951092640b8249171509be5a190c71621092670e8b1d169e16cc6fb90c6841f080c17480090dd64c7400493d70851080e101820f00124b5c119c4fd0f4a319a107d31d04074b5c004820f0de21b94379829d00320054174827b0b1e0a3409d838b203e1b4c0e682a5040608ec9e0420f85d20a7496b8009085204ec1f5807d079209ec1c58cd9041e4bec029872e841f0e3c13d886500122034196880b0b1e006427c918d0946407c3b782f10902129c36b85e9039a09bc0e7824907b208cc306820e85e31b7463282050626205c8688b01169e0bc458e44a3901a202c00c801503e240441b58c65043a07b4267825c853b002414e85950b2e17c214ec5950b2e163c03b829c88b716542cb82ea885307fc03a8c610db50c4e5e78b51163e0bc458141bda60a16842d1845f062503c607881bd031d0bae01e803f0db90ba62c782e884032e8c5e18201175d0ba600482eb05d24b5a1ecce1d17162b8c4fa8b1c853b1654004931b007e299c14e936505190d2e3d292d685f320645a742f185ca2872175c2eb25ad0bb67ff8b5e85d7165c3d285951e4601ea174c597001239ac2ca828d0de20a7401f82cd9e461e9c008429da4e24fa2146c4a727d21e9c95542858db608840e5898f23e509c63168b42841f157c1078b0d196a2b4a137cb3d167e2d0c5a88b07159a18dc4fa424996d22db41078b7a84672eac5bf8b1115ae0f5c22d420f8c6e321475e42019af22d7a0ffc6dd14da1b62046c6f3094e319404641f1894e045c63541c38a9a152436c412d8db6154436e41179afe1b7206ec6071db61464175408d894e00f436e4009811a0074325823303560fd4426884118c21dbc89580dd0bc6202c40786fd0e121c0c096856f0f521a6c35187650c4200240da811709c104b61fa83f3261a38ec0098719001e08bc55483db00361d0c8a440dd803a02343258233109a21043b781ab07ea0fcc2c780dd025a34f42fb8d5d03863fe498680130e32003c1178aa9193e2692096c01d011a192c11980dd109a21043b781ab07ea44ac2c788ed025a07c43d4854d0a8e29cc7a182f1059a182430f8621272a2d842cb93a1039e07d40ff898b132e1ab42f941ff937237fc9d541f187ea0fcc7fc930d1b26004c38c800f045e2aa492e801b0e863972096c64b10821dbc1fa81b10f5215342a38a731e860bc416686091c9e28644ef89570a12168405d853881bb0074046864b046644ac0d5884d0b1e04b406e85f70dee06c42f38eb8825b023400e864b046606ac1fa83f322562134420858f025a013c1b889750a9a151c4c18f42825b0d8463840dd803a0234325823303560fd4895884d1082163c09685e703621ea42a685471e864e542ca931d0bf635cc0f8826f0d8203741c541b187ea0fcc1e487411b2638ec554925d0492432a096c64b03560fcc895884d1082202c37f822701a6151c34d9395263a07c414640d387ea0fcc1e48741261a38ec009800f045e2aa41ed8271003502362c7801d157a0074069808d03623cac381857b0c9204b473141b1803a023442d80d30bc63c9c0d88ed707620d6c7ef924f1b5610e418c82990366055c1c541b1803a023442d80d30bc606c41f583e9255619242b79387101d06c6046801d01a6178c42d8f270362080453981fe8403023400e885b01a6178c79381b11cd6080432492ab04f2083c39981ff86ea203c1b381fe841f34ec68b8c0921ed080600e80d3011a178c42d834b26b107fe026914d177e2f34966844f050906c600e808d10b64144069412d8bc6216c7fd40d582fe1a8a046c01d01a6178c046870318f5023606a808d25ae007409681b103fe46343b6806511161a320ffc61f09f24b1c6c583f905961cc2096c12d03621d7c9ca8f9704f21c9496383f883634c249c093c107f24e542cb8ed3258d02360d880d5040207fc8c692d7011a165c1078733102e2f045e78b51160645243b78f230b2a26ba107c59727de4402100c0d525ae04b4a1641b181aa007406985e319f1035600e80d301aa0a74107820106ea06c214ec0d50792007433581398272092e40b824a840303541e4820100ba205c5e08bcf16a22c7c581827187420b941088a1c80bb2efc5ea805d16021f2c673890c8403080496b424b96f62e345a88b1f15ca09261d0845a84030804120c07d01024c6c0f68862840304b400e866b01aa0f24069820f02720fe403f864d02761ee4100875f272a315c1c788170d2108069c093950d0504e65c58a3717aa2afc5a78b1d15c608044af839f073a2424656896d0271083e2f1804b06d227cc1fc8081041d086e009801101af003c7b740d586ea03540d880d5003a034c06b8f49095e19ac1158241103a035406b801d01a619ac2578f490456086c120cb8d14762b0c5e78b51176e2f5458f8ae50ada1d0c1d090fb12b6383c4fa84610c2e24044818c371d12341c82a91f90c85086e06b859704360e3c7b091008437205c100420f8bc61c240258f7306d2469434c91b484032d3c1eb82ec81af03541ba80d301ae06c68a6808c81af00742f1895481ab034c37e821b01aa165c0d840d58436035400e80d30dfa035c113820f0c82165c10040d781aa035c00e421b84364b5c98d8fed1e45086e069801d01aa1bf406b820f0c824c7410d81ed0ae2037435f8f7f08e20a34035421b9dce)))) (q (q (ReplayFast.packedGroup 6 0x1b0a349c59926a11a466ac8e788d1f37c46a842f785ee07d4131468d90a62112344c05102351a161f988488d07065c7824657819a0c7a323c01104ea4c341c242f185e22d3a321c35d23810b665e28bcb17a21cdc5b18b89178a2e9c5e582d9177919061f8808e89ff1e8c32084ff094e11e403a82c908021f7c395464181ae3c8416584008c7f1ebc7eb863190820fbc433462d90a60ba2310c7351ba50afe15f84be8c030e8463e44f1843e49fa251d0e109e2128a2f8cba917162c0459b85f115c515ce12685728a7314e458845fb833a101a2f9cba917162c0459b8ae3079617c66b192268b571eb4323457b90963e52261cbcd09862d2a2bcc79918bd14e61d085388ae72d3c5808bb5166e30a458e45718cb61974009455f801e004c01c4539a106286228cc56312f626dc81c867b0cfa377431c8e90857708d401540f3857629b407944f193ca22046cb83a119463cb226cceab16410bc65a58b490e6e0bc2269c5dd19f1130e56f8ba5170e2ccc255cd6312511296730867a89474dc49958743076d128624485631a110f6640d8b20876f206c50c8b0486ff17848a342f196960bc45a44313864e340c93942fd84922baa043c5dd010d0bc65a38b430eaa2cfa176c65b1a3d0ba61f79218859b1bf46444249891231ca0dec7a722ad06de25381fe835731ac7e081fd00d211da06bc7a70e610236004815d01ae01fc32e83f50276180c89588491e1606ac425876f0b2e06e400c8387071a163c12481c903960ee407882c706c20234253831b0dba02ac372850914e64ecc0db81bd12b23a247c18dff10322c020dcc13b07ea01f407040d782ba002406b86eb1096351c2fb879923e5035e06b815d0012213c1f6912b24324944200865b02730044007933281af057400481390cb2196c0dc86f1050a165c06b42858032004425387af1ebd035e0ae8139001206e437886f30dca196c06b931b0026517c039854101821c647fc83db003600fc2b18479134a1cd46cf90e71d5906e60ae81390cb60024142859703710b1e1b08a58850b004498687af05090a861f992188373057409c865b00124c6c0dc42018f5e01e424c86d88373004c175413981ae0574004824b0b2e080437986e50de2014415080190022134c3d68d1f04662124401880514e61d942c780f505d20b1c0dc81231ad6071c0e486e1071612041c7813915320b3209cc009046604e428441b98cae06e209cc009046605743d68d6b039e071c0e481ef0dc20e2c7cb84810a8615241c7852b059a182409c8be910590b1e02892ef058d0ba6028813506fe06e4091815706320b1e17e881909e10a8600486f10dca035c2cb800902ba092c98e801328be023c2a087191ff2006c3b787a3155a2692125c3f31fad0806004824b02ba00443d6812d0126071c70880d704960044004815d0f5a1b640498481109204b40e581c7043a08cc0e182a1058e181c1c58609071e0ba41b0831b01564c1453993b304022cf4577863116f2449478d8eac840329cc9d981bd12b2255c61b894313be08044168d9f16c90ba653982cd105a277c4a0881904010b365a78b011d8a2d92163c13506fe3bba150c24b002200240ae87ad0db2129407a812d043a024c02881cb0386347c06b82a1059a04d461e82c70372201c08d42cd8c0e31bc1c542c7826a30f40dc811c854317b4757424b82ba002411dc2eb040610a47eb801284071eb425086d881af05740d580090c96213468f83f315524c34009904d01ad07462c7866882bb04c40ae813b031a390c96b415d83a204c400492d70b2a165c2c7815d1e2e08cc334415d8c02163c2cb85950012192442d82030496337c37286f1263600e40ae82a11dae0ec414c838a8407192421481ff059a192411d82028587088c1d941d1826200240e886eb053a0b0c6ba80110276063490e92d6858700240e886eb08b50a9658e8715169d0a762a785530db108061008b7283a3074409880090b2a163c3009131049601f40c6838d243a072c3db912e8497004413a838d08520b4c37884a71ebd0386070838c84771e9c13c87311a7613fc01f42038c9a483400782ea83e30b1c16186da83a304c400483b3010201fc98e8601240504c6004813125ae04fe119931c82630024098820325ae215c3758fdd0b2a163c40585e3094d04e68ec82ec82634b5c0049131002a006409886f10b1e129c09c80110f4e4fa209cc009040644c4098858f0de21b9437982a504f6006400a813b07d60e2c80f86d303e2073411d83b7127104c6004820322620a9413d858f08520fac09d838b071e0ba40e8813104764fbc8c64131801210a40bf81890792006400a866b03e2178c408832d027204c43c2813f102e2f3c5a8829d160504c65e68b01163a2ed45a784d9026104e6778813883e305fc0c483c90012023402881f10bce23546dd811c83e3092c17e41d180120a94214817f0b1e006400a81f103a2178c8c886bd0d7617e40e3869d09861b72174c27b054a10a409d838b02fe163c00c8c670db21b6c80f85f9094e071c35f85e309861a72152ce6b05990a763a1887a851b122c434420384064b5a124cc6f1db6083e0338c5c8407083c10180090dd60ba41e4887d0f223f7413d8f5904661b6c240872b026a10a4102821d0e661d5c1c583eb071e163c1248b7b17562d4458f8bd5176e) (q (ReplayFast.packedGroup 6 0x12461568bc7169e2efc5d48bb521761cf424780e501ce2fac51f8c0f0e7e13521e1c65d0cb6208c33886470cdd0b6673985890c66015c3de850904ce12bc15689c7138a273c6568d59130216cc2da90ad27ea305416c860d005a19d433b85110a5e159c0b68bf885b306842c486330a12271c6568ced138a35642d990ad139e26049fa8c150b6a2ffc1568bc7163a2d3c5df8cfd091e123407280e718960f0a133d2bf0cb206843198aab0ff1091e6e48b24840327146ac85b306e5068602b81a10f4e35d42cb82008343196432e865b0341015e02b858903c702349804057a57e19648668057048e1a9c13383030b120ab431981e316e61fe45388ab317462d2416c8bb883c7091c353826700ae0c0c2c482ad0c66078c5ba8ab714ea2e945a58bbb0ff20b664e689c5139e311c6ac8981190e16d42d98d8721761234142c7f9139e26044e28d591bea039c0728beb115624cc05f8be10a2211920f1c65904ce0a1431987f9138a35644e7898127ea271c6568ced139a311c744824700ae0ab40f187f9138a35642d985b5138e32b467689cd188e09a425787f9139e26044e28d59139a3a241818ba1168e505485d82d90aba1dd47db87cf15f20b5c0fc870106ba2a2216cc7f9138a35642da80e501ce37d485685b317d6227c455893b017e124c7c98be083c742b42d985b521aa1f84073826921762d747e8848503c61ce4317428584ce16243198b710ee2305c247848d0ff22a6c50989cd138a311c6ac890e848f196413385890c661fe44e389cd139e342c7448c4713024fd41428b83142e2da45bf8b85170e17d459f8b81048e276485d8e470c423f8439a84590aba1f2424882e324d90a162c4863304ce1fe44e7898127ea27146ac89cd188e271c656805706060ab41428ced0b6616d485682d917862e8c5a48bb9175e42ec6438f8b0a6b123407380e51fe628fc3a384d583b237aa16cc2d905e320645e642d984ce16243fc89c51ab218cc02b8303050a16d42d989c7195a33b44e7898127ea273462382d9175a09a6643826885b3099c2c487f9138a3564319805706060a142da89c7195a33b44e7898127ea27346238d0b1b9611641338819177e321c3a742858ff227346238e89138e342c5b68b73167a2dd45b88b6f0e6a47a46e58771181a28946ff87c9243e24dc17189c884d312343a7426784ce1b5c9c142678dae099c598881b178d099e36b86590fca1fe44e28d590c661ebc2d984810cba196c370807510ce48620f1c563090a3774341867a83430a1498d40578b12196416c81e303422f145d38b1b169a07541ba8bcb177a1dc42c48b770c6619645c48cfd157629e451984af055a3a541348cad00ae1a9c13385b512ca25a47448c4712223034246848f065e438c10a8db3126228fc7f3900084cf1a9c65687711d2a12342478abb14f228cc1568c4b01ce03946068a3f17d6266c4ce89971266260448889b91fce07142cf82671fb509a63b88e95091a123c55d8a33195d015e5e58bb30e6a2ef43b88abb1466342c45c8fa30f661cf40008057112e2524478826905e1068632c81e30c6606845d28b8717862d2c58c8bbb1a1a271c4e689c5139e311c5ff8d59130216cc26a85b48787071451f8beb04ce0f0a26ac659170e12342478589145e29d455b8b75055a18cc62581c50e3a1b2a0e2c48f195a33f46d980e5147e2fac0e281d707873f6c60791810ce90a36247848d2109068632c81e30c661fe44e689c5139e311c6ac898127ea06845018cc1162a42cc5864221891e29fa0d0c5890c6619643fc89cf1302273474489c7195a34040f182ad04422dcc5d18b8516922ee48368347174629c45158967178e19d47d281a11cae3dc2110c65909aa078c14687f9138e32b44e28d590c6616d42d98ced139e26049fa89cd188e088465d428d8b1218cc3fc89cf13024fd44e28d59139a311c32c8a1316d22dc42d985b504430f0c60641e38dae4e0c36b87af05b2162432c81e31f32088498d41e3a83618cc3fc89cf13024fd43d787370a6a078c58b88211609078e3fc89d1110227146ac89c71a1e32b415686b7145629c45c28b49175e2cc44c6906d0b660d1c1c881db03c63e2c4478c0f1fea31f45f580b505191ade3fc89c51ab20ab435b86f5043e1b7c24085b30fcb208459346b793a222044e68e89138e343c7c287e5144629a45968b4515ee33f47fa8fbb0d6e3dc43ba8fb68fcb47a44108e548daf1ebc36b4535938a35644e38d0b16fe14d437a821f0b66120436f47378ff2271c68587af16e62c2c5b78e710e6e2bba29acba3173e2c447388af485b34c0432c86330dae1ebc16c42f18e3e14d435542d985b20bc497e8bdf233e27123f0cba116b2361c5bf47bb87da4d723dcc07d010210a478547b7809609723d3c6ed005118c63d5863110911e166cc8bd716351dae38092288ed30d8c628476787ea04ec8784763978e2f345da92b916391d8651e8b1c8eb7067c19c89f68c8f463432347558d922efa29ac535087d1d36852882113491446288850b0ce91cde37a91568e2b2f345df8bb50ee21882210c421084e46d236bc3f310ce210a357c771181a1f241458f128d430fbc3d588468d3342449e646958eae42a435e40fb8ff2273c4c089cd188e250c53e8ba916ca2e2c5e68d5109123c0c83285630ef212fc33d816d01f6) (ReplayFast.packedGroup 6 0x8b435382ad198e110460a82f117862d242cc85890ff2271c6568ab3138a35648568ced139a311c74486a700ae0ab464386850ede2bf46a882d90c5d0bc666382f10ff227146ac89cd188e321c3b88bfb1c8e2bf41e244418b120dec2cc83930ff2271c66389c51ab242b46568ced139a311c744805707e608b435382ad07fa219c423876f15fa30542208ab31786321c6a886cb0d920b6411044418ff227346238cc715fa27146ac8d51190e1b2417883c58ff227146ac90ad138e32b467689cd188e3a2483e82d909aa16d2116c375055a29cc3fc89c7195a33546768cc7182a0f141fe822d156650ec4b38bc717862ebc230882d1bd6253c8be8a28845b0bc43fc89c7195a33b44e68c470ee2303440c822d17690f161f9856887874e7c5a743938b3206821bdc5af00ae18fc12593011fae0b3c03e80810f72355c27f42f38c7216c407286cd05e63112116c7f9139a3a2483e89c7195a342c8f487350e7a07043e4822d05160b9c43788f720da0dde46581e485e71164220428d8ff227146ac90ad138e32b46768bff139a311c5d08aa716560a342d98e07190e1fa216cc63910ee2fac49b8fe71d0619b4a028fda850f0cec40089cd138a311c5ff8afd2109099e626927a84431234110413987261014143837a80ab225445787fd138e343c65680550c16360c80e80bf0382368202bc5890cb6197402b857100e6003c008803f0272002404684790e9904e632e865b00ae00442b8800f28be196492e85890c663b7409c8aa927a600e611785890a820044007803f122623cc017803904ce03040eb801b0052214c16c87190ff2273c4c086750aae3dbc3c990fc85b31fe46138e83139e3fe422789811f92138a0ebc7f91c5e271c4e689c5139e3a0c6568c471ab226047c985110b4216d42d98df5207619dc073848f02921b0c0eb8213000d099e1178011001e00fc48988f3005e00e419d8bdf1b06271c4e689c5139e32b46238d59130200b42da8d870b6640ec85d86751f4a113c7c985111ff2123c2ab84e30052006c0eb800708ca084c7e341d781ca123c24680e7188a1fe44e68c47138e32b47c585350ef61b2a09cc0570cb619740088571001e00fc0398479027103e637a84e280af0b642c486330cb2196c32e82ad00ae16643d580f90012075c2288401109e191c40d8b2b149e2a3c5998b21164e50c417984810b6625844b18cad19aa25f47ec826685e72ccc7cd81ff165a1bc47d98b2285b3015c07c858900120a140eb8401109e11443d585990cb218cc5e68b8b169e2cdc58083cb066e0b942f882d9090216cc4b4891111020c941938fa70816081406c8b1d03221b6c16383611006491216cc58900121eac16c42858de606f20ebc58900121eac32e865b0cb20b3c165842908f21cc43788e6481f3015c2cc865906e6191c02b85990cb216241e181d50afa0fbc1fe87ab055a18cc76080f910a60bcc01489890fda1fcc1e28557065a1fec4e289cf1ab226042d985b5215a19d4306866e81f30ff415680fb0c1a206c52780f9165d03ee5e68abf177e28dc53e8b370ff2271c4e689c5139e03ec6568c4717fe35644c084af0b6616d4643848d18960394073866f147e0f942b081d70606124c3fc89c51ab216cc24689cd188e321c2da85350509075e51b8abf163a0cd48368325111e0ddc0eb87608787015c34980570cb216641b987f900ae1eac1e1464780ae16242cc94208afb1624319865900ae166432381d50d060806a10837309b21ef4156820119d61adc01b848f091a1fe44e389c5139e32b45ff898119da4fd484242019656293c5478b2f166e50c45ef89c7139e08046568981091e12240168fa50cea21dc288857c8d070ab467586830ff2271c4e289cf040232b466a8bff130200dc1b9848f091a136467693f5210a099e6768b2b16662cdca1890bb005a3e9433a85111ee2099c3a58db68d071a0c5b4428d806e0a345d04683964a2cf454d8a1327aa0cec40089c517fe35641928327042a03940738a3f0b65191e02b85990c8e4d4402b86830902166432c86330d6f08043fc46838f56197432d86591fba3d5427f46718b125082323c0570b1219642cc863310ce1004167930908f21ccc24082010ff22e245a68b3517a216cc1ca889d1b6d124619d832480af162402b84910012213c1744491a57e196486684910b12015c1f782ad0c66191c3d0885305e600a44c487ed0fe6155c28483c5065a1ff44e7867113022e8c4b38674878b10c421b921707760aa40af83c48ce30ff44e289cf1ab226042da90ad0b662064337cbbf1752123c33a867b1bea039c30786c28c8f12442c48057055a18cc0d093b30c5f0ff43178a7117462ee44b380f98ff2271c4e289cf195a35644c085a10b6a16cc33b80f9091e05b4940462f8ff2271c4e689c5139e311c6ac89810b6a16cc9fa84d5995a33b440c826984d22efa249c60f1c361682248c659219a4afc3fc87af078718cc4e28d590b66120416ccf5f263506862c4850880af196c2c480570f420684004845110961bac16782c51a2a1b7c73384c91add099e30690bb1f4a0f941d1888e83434c0495f8659219a162402b8267095e068401487bd0c660b641e187f90a120ab44e389c5139e342c6568cd51ab2260467685b30b6a42b49fa849110322e8c5a48baf12ce42ec9d491171ce9))) (q (q (ReplayFast.packedGroup 6 0x68402b80030166015476487ad01c20ec4044821a81c3015c1f68597016601542c4823b182a206458b821b066a04ec3fe80dd138e37e42948cad0d620384016423b982a20645e18baf129e2c5a0dccb65155a2ed2078c1a11716000c07881b926010716449888f10e208ec07290c88373015c05980551d920ec43d68089155103c6078930081f31ff44e38cad20da273c4c0900520d6167a078cba90b122c7419a87fd138a35647f889c7195a41b45ff89cd1d12342c02b80b300aa0fb476485970ede1eb4554813b01e203743048df90a52167c35880e1889e03e206ec0dd0c0e3b6c1c4851d01c203e67e9838c81e32c745e68bc714fa28dc55f8bb50ec61be450a82b301ca27f2059c79910a62102001d2bf2602000c866408982760fd41c3400381f202249d9802903420f0c05993b3105e0cec3fe89c7138a273c6568d59130200dc0018c150c1a00b47f8945910322ee416f833b1b0602ac3fe89c7195a33b44e28bff139a311c4d48b170a6a03c20d2c217064903c619d86a717d6227c43b893313661e3457e8e1910e203946a8832908ca08442838afb03f249aa001cbc7177e03c419d87fd138a35645d48ff105be2afc01b89c7195a33b44e88881139e341c4e68c4711720dd402b878317d6233446881b90792000c0d285a117c23f6c21f931d23ca06fc143871f038a2c749cd864316010a1e15782890809000e19d87fd138e32b44e8888122fe27146ac82df1fe22734623878317d622ac6768bff20c230d40018afd038a02fa0dcc79f109103c602a8057155206e409d83f5071a0e1c06e81c902ce31b2059c3c3198e0cec3fe89c51ab200dc078833b0ffa271c6568ced13a222044e78981138a35645ff89cd188e33546438c150c1a00b46c1881915662ebc4d48f8b222e117c4fc80b3036f45fc1d740b386761ff44e38cad19aa183488b8f8b1566360c4e28d591fe22ffc4e68c47139e0f4c82387ff11a202cc14340f186761ff44e28d59006e271c6568ced13a222044e68c471a16331c1ba93b300ae2afc5d48bc7176a0b7c7f8873d0f062fac1f282f1052a2c74078879f10920f248bf840507560a2c39f8dea81e3015402b8aa9037204ec1fa8015070e0e341dc820b039603c442488450ede1f746f194110f6e2c02044d301219a162404481a100ae1e6442483f5079203e402a87f907b6271c4e289d1195a2ffc4408ced05f22acc5d18967178e2d2438985a1135245fc58b83af175e1b8c90a91f3040606da1d7ccd5195a3e2c88b8875115e0c9c61a80e5017d0be617c85890ff227145ff81a100ae1e6442483f5079201541d786e3242a3f2c8f982031032116a0dbc589036d116e1028c01218e2b8c58e86431ea6088a1d7c0570f3221241fa837500aa305440c87f9138e32b467689d1110227146ac8bff1a160f2455f8bb515520cec7f8873d0a5a45fc22d8e8323c61aac5f082931fb621d45f5891704ae101418483ae88b7117c6968b64836f31ac0f9845a81f34c0486685890ff2274444089cf130227146ac8bff139a311c4e38cad01f21ef44338509198e0f6c67681b715662e8c4b38bc716921c4c16f8fa50abe0f248bf8ef70ad21dec3ff845520c115a657e90608abf015c42241b789fe305207cc7bd26020226433805710821dbc68f858900aa180c0db800f01f202220e2c7fd138a356416f8ff1138e32b467689d11102273c4c08bff139a311c687906d04021c740e2821506461e1a0e2ccad19da1b342d881c485bf123c16f4535842e0f4c19244ff8ff22734744877120fa27146ac8c47190e2bf46068bfb138e32b46768ff1042e312c5f585b511960b6439a91e913421aba01bc037006616dc52f423b87ca21a40728a10836f003c008808f04761dbc37381b687b700dc0198e0714bd0ace39a86210f661f241598f708113003c04441b7802206da07cc7ad0ede4f340608c690026004438c855f0676269400d8735220a410415b844f07b6155c07c41b7a79a0304a2f80131ff206dc00d87f90ac61ba44e683db1d123eda220cb6d17de2e7a044c54128be004c0088ff90e322694556801a80ab163c02b858900aa00247eb82cf0b2a020404487b9225a11e2044c58903c6015604480550b1e0dca1bdcb3b1af22d12116cb091af22c4a0eacb2b07962d0a044c0550b32163c86640558b1216bc1bd805503aa166495f405586f6162402b822d004e0224a1084410a6e33ac02a90e1103614dc5908bdf138e32b4016844f103241d459840558b5e0ab455f8a3714fa2ea459b8b4f06760f2c3fe89c7138a274465688bb17fe35644408cd31dda0c9c7f8917f042a039451f86b70c6a0f9444a8055117e223c04dc09b02710f7e0e783fd076e07e41ef4393867e0cd41a08b01163a190c57142019c0e1b1c194408986f6015c11685af0b120ab4417839308821ef429b93010e2e0804675808909ab43849b883d90ff2271c656802d08c2117c30685a1138a356485686390c6a33b44e7898117fe27346238cd51036445c547863b10ee0cec0598949050f0bcc4b74089957e28dc53e8ba9166e2d3c31a863901120a1a249c9b10f19110602b822d0c624c021e2d3a919e6253c148881b17d90e4e338822d80ae0fcc11687a110910bc639e87b320b90a563fc89c7195a33b48be888f052a0a446f5422d8b12015c1bd85990726) (ReplayFast.packedGroup 6 0x1624001800900821e8c02b8841109e023426c800301f2162400486e500821e8c7cd808d00ae3c2c2ca8129094e1b6c02a81230446071c35f84c510220cb42278841109e0f242bc80b3125e130c2f98d9d048e167c4a98bff0bde0dca059c00301f2162400486e500821e8c04680571e161b6c02a81230446071c35f844f03961cac7b392370bf2210442783f702fe447410283c90af20efc0b480ab034202cc6ce85a527e106861e48bcd16022c741728c211439048e2c48003001201043d180f9011a015c785859500aa210442783f70dca1b6c10e93608167254c5ff881b016503e62c785890006023402a80570012010478587a31082213c2bc83f70b2a0f2409186f10db608140d092fb26c213e42cb821d0396071c39587330eda01941548eef011a4bd426c85731b3a15cc07c89df076d03e648580f8834337e44cc842b0e55048e2c4800300ae002402087a31082213c0468f0b0b2a0f242bc8055025239241fb84a702fe11e436c86f3100620148d38051024600540e382471ad647741388ec10c1a128a09fd34513bd04e67ab90c682531624046800905da213c2d540fb8de637b207cc24d064902ce8638b04808316240f1800280731b8c36c4037a7aa0102003cb4306f62d2a001c58f000e4d4402b8003000e00dc15d87a900aa2104015841d083200e401383c909fa162405980f9155e1cc4204842b20b2096c1cc8f810ffa33ac35f89c7138a113c6568bff27e600b43f340f98b12000c003803700ae0aec1fe80390f5200ac4208419083a214c05987f9138e32b407c881b013503e62c493f08167015c01380550f5200ac1e484fd177e4e6c5808aaf0e621024215825a8073015c0018007006e0aec27e87a900fe162402a8f0b13760bb405983c9155e1cc42928419082a107c204842b20b21f6403586e11f3249fc00a8e4d090217ac02880f50ffa048c4e689c512862ffc93c85ef281100de003837300aa000c0038037007203ec38585890006001c01c803701f6015c02a8129284233ac870881b025604a401383fd16661fe44e68c471eee1834741844f149e281c3538e1915fa03e458286bf03f240fa07dc05700aa04a42c4942107fa1f4c0958057004e33ac5d487f9138a356416f8bff139a311c51b8abf0d4e21243b78afd01f60e4c77a40fb979a1fe44e68c4715fa2ea44e28d5905be3a2459b8a7d146e2afc1ee8d5105b203ea094cf0b0f46190201bc00300721624003805706e65084094802719d604e45d48b4f006e2cda09cc81b165650c4590833b17be271c4e68cad19aa23a4016844f0d7641d435f873307bd04a600180070072015402b87a31082219c37186948137026c595408f909245c442240398b12001c001871700aa20bc047803902520fc49ae87d28253001c1b9808f0b12015c001882f00aa1c5c003803902561fe44e38cad0ce20ff4760809b1036162400387f9138e32b46758ec1013627146ac82df19da27346238e891a1627444e783db00ae000c38b8abf179a2ed47f88f8b105603ec43b8beb12920bcc703848d1eee38640948747152e1ab204dcb372862026c2d0412b90a6500204dcb2d0ff2271c66a8d0b27b22ccc0a783c480730dcc675942100721364a10812b006f0cec3fe89c7138a274465688bb17fe35644408ced006e0b7c7f883cb1dda18f48bf8327042e08545f580e5117a026c80c412b9656281c5278a8f166e50c48528b2d06762f7c0b58d83138e27144e78e8319aa35644c08461222e0b7c095813907a62fac1f28c0f052a42ec89284d48257253c7bc408f800e000c02a80571e161e8c047884107920fc42ca886702561b6c26c820517be27145ff849082732cac5038a8f166e50c45968bdf0676271c4e289d11b0632b45ff8881036d04ae3d186ed0dde1f7c253872b08f204660e5822280832db459e8b0b20ce2b4201cc7f9138a2ffc5d08b4303aa0a3419d81a480530c9c0728873038a22fc0958138800f000c02a8007210e1a62003c00300aa04640019087000e0fd41f683c90b12015c02a800301e22aa400780130022517c1178e3b11e600bc48993d317be00e44e689c50c6a311c5ff80291d921dbc2b4402987ea2aa42c48d9307da38ec5ef89c7195a00b4227833b07922744440917f138a2ffc6c1800f0022004c489802f11e61ef40148f79075e41d4771400780ae165c0018e6b0b12015407880410056212442285411552004c008945f0ede1e4c479802f00364f4c48988670ff23a0c1fe89c7139a113c6568e89188e16848478afd1c3202ac09f86a701f21d049ac83b106321d741ac8e35219612bc057800681f30cd407c413f8b1215043fc89c719aa2aa41ba8ee314a24a4c4a789cb105903c678587a307ea04fc0474003a57e000c98040e18cfe3fa2001d0cd0b12015c00180e10a120fb407881a10d1a4ec20d0c5890006038428480f107da165c1fe8055182a06840eb83b117e20e1409a91fb03e607ec13f41d78c1a1fe44e389cd138a273c6568cd5188e2ffc6ac898119b616846638e0b006e0b7ca2c80bd016a075c19a8ff112de16c436486cd0ef6085480c874b074e20b20d0c60d0f7a29cc3fc9369138e27344e28d0b195a33546ac85a1103233fc41682df175e053c7f88ce519e6118414887fe81e30fb402b8a7d17522f1c5df84ff0d1a2f32070d30101e2)) (q (ReplayFast.packedGroup 6 0x192c020802b1d6e006c01380290b1e19ac4178bcd157e29f45df8b3717162d3c9dc833b0ffa16544e689c5095a311c5ff8d5919a6375c8858ae301ce085c643899f12ee4f1200dc0030c96188c00d4029808200ac2c480030c963adc017858f005202cc837918926b902ce001864b0b1e02cc5a787d3108902ce01783fd0006192c75b8589005100be3de800322ee006a015c041005e000c42a8081210e01fc1fb802a80af004c765402f800621544288041003600bc97a85890006214442a801b0c96163c014c66b105e00a41ec881b06761fec4e28d5917fe2734623866b105e281c5278a8f164e2cbc6438057064a0c9c77a821701ce12344bb85b280af2cbc19d87fb139a311c59389c51ab22a3c5278c870cd620bc1e483d507a625dc2da83231eee1b2a014cbbf17162d3c5bc8abf146e29f459b87f907960cec4e389cd138a274465688bb1d12311c5ff8d59110245fc8858327042e085407380e5147e16cc4bb902723f22bf401485130a2a016a017c0410006214442a801b25ea163c2c480030cd6010442a88510036192c78583c90b2a00bc02b83d881131ba48754057a8120cec001864b1e1616541e487a30cd61ff44e689c513a23a245ff8d59110206841928c3501ce081440d90ad0c7a11e490d8dd11ca61b6c24084a70b661bd48fc812915d100be3d18b8b169e2de455f8a7d166e0cec3fe89c7139a27144e88cad1d122ffc6ac888119a6442c6eb917f040a039c23c86db0902129c2d986f5160204a481385311f6d006e001864b0b121664078871b21222aa42a08013001e08bc060891311e600bc00d833b0b1e2f9c92e89cd138a27446238bff1ab2220464380890e861d240418827001602cc1e483d500ae2fac3b789331aa2078a059cef5080a1f0457e4089939a311c4e28d59190e2ffc74489c7195a0cec001866b22f202241e483d500ae0f943b7894d056e35448c085648113274444089c517fe271c6568e53064a3bdc193821501ce03945f5901d0c2a303a020d2bf2602163c04480030c9606dc0208859169101060db80890082180c0d282ed17722e14091833b0bee2f0c0a4874b016505265dc8bc30b122dcc5c28bdf13a222044e28bff139a311c4e38d0f195a0cec1fe852d03f6075c3a48825104e07546c1800b07aa05243ff41d5a2fe0c9410b81d483f72ee45e1833b14e602ca044c58f01110696009800f00222692044d301000621540918089034a06dc5dc87130b122dcc5c2800310a22f0c3fc89d1110227145ff89cd188e271c6878855169214b40eb8a730e961d2441288271b06002c0a481d483c72bf4232414981562d24068878b02922b7458b91f506ba350a0ebcb85016716245b987f913a222044e28d5917fe27346238e89138e33546568ab314e228ac296917903ae185c30a8829263a075405981bf1dee08041ea80e5064628fc36641d7a2f22acc515882d074a0e8c0ea918108aa1f441ff8ef483ab2acc5388a2b111e1ffc07390e2834b0224001885510a2162409181b716e628ac5388ab317862e145a4871317be271c65687ad0006192c42483c913a222048bf89c517fe3354296866b263a06fc0d080e301ca06943a4861508aa360c50c8f74834b2f7c4e888811dee27145ff81a4836f206409141a5981e230c31e81a101ce038c78281a30815068689188e5065503767568aee81131624091800310aa010410d83f50276095432588490ede20645a4871317be271c4e68d0b195a335474480dd000621545a4885117862acc5158a73175e410472b82b7230202243b39394811304ec0018855258e3bfc27a9361011206fc1c7820f105a1ab4181861724c1048e2c793010082048c0d086030bee2aa20d0c1a50006192c42c81a0834b000c32582ed108a2aa41fa93008247000c42888550246163c0d0cbcd178e2efc3b887f9139a311c5a789c51ab22ffc5c58c1714fa28dc55f80030cd61b2c246848f0f06088483083d51149048e980858f0b12000c5bc8851179a2f1c53e8a37157e21545a780410cd60cec3fe89c71a16343c45c81230ede20ec3d68aa9027603745398765176a48f415b844f0aae068458e8387071a4634132900b09d61c7a0d0c78b0c350376001864b0bfa0372091c58900062de45c58855169e0cec3fe89d1110227145ff89c7195a342c4288bcd178e29f455f80410c9619ac42483c907ea45fc554852d064e0c9461a80e7040a04a4580927724fe048a094c2e5041a3e44205412396ca367c5da40f9a71a3412059cafd1c32395c3e3882d2302185c643906107aa0712020c041260101563d7884080830104001864b07e62112020c58f257e4c048668589000619ac428885500821424059864b0ede01540918bd70ffa27144e38cad19da2ffc4e68c47055a03e467f881915662d2458b8db30c02386405a8a3f17e5048e98d81f327ed03e6001864b0cd6214442a8589008202cc3b7850900aa0904971405587b61fe44e38cad19da27146ac8bff139a311c7448cd51a1629cc02a91b3071e20b440c86170c2a2acc5e18baf16921c4c5dc8e5715fa321c4b8802480ab1fe44e38cad19da27146ac8bff139a311c6858abf178e2efc5a78bcd176a1c543aa8d9f190e0cec39e826900a9015e02b80028167000c1f980578c96212202ac56521c62532020c0030c96092c98040038b1e) (ReplayFast.packedGroup 6 0x2a1c27184670079006e01d8363009604846b281830ed202ac06680c3034e03a4075815d034200fc00d81f5003a027c107401b807e03ac01d8769034e012c1b18121019a1bd400d821f00262a720fac1f5041f469427285030a3e0bdc035403f8076012c1b1812101861da40d380eb02ba112c01f41f58e12078a0dbc72d260106862e18497268103ae074803b2486068402583630076048406680ab030635940758003003a027c0db82f500d615ac274844f26b62f847a441b7834200ec0258d6506c60484066801d013e09847f481c7263906860c1804b0dea1274273856b00d6062e0fa82f51fd103ae040803b0ed2069c1b1804b01d61c244098421085a4b8438840eb8076012c1b18121019a02ac6b281e281d300ec3b4819100960d8c09080cd0156359431980e91ef61bd4384809f1d823f144e389cf195a26040ea867719662de2074c03b0ed2069c02583630242030c6b280a702ba415c025836300761da40d3815d1aca029c07480ea82bb07ac21a801081d7012c1b1803b0242030c066803d190203ac384809f125903ae1f08a9c81d31644053c665000619a201dc0a702ba03a407680eb06c6012c0c580ed01d60d8c2c8803b03d610d486c83fa83170fbc6b08ac50b221054912803a82bb029c0ae8709048e027c86e83ed2601060e1b180c9035a241a053c0e901da03ac05383630096060c2c8803b03d610d46b0849b09c215ac1dd8316830703a407680eb048e0d8c0258183020e06b40c58d61034a119c01d81eb0869062e04091e70032119c114825900d5060e074858702ba1c041e0931308fe1c2412380ed013e029c1b1804b120e0324120806908ce4f840f584351ac2437432f92570aaa4364140876f039a4afc10281a10ff105be04f81e281d30d8c07480cd23d903a6123815d0e12027c05380d906c6012c07491b5032206cc5b58ec117322df43fc89cf1302271c6568e0709022e6c659802d1e5e19f204fc003013d03a60ae87090e021c1c12380a701b20d8c025807f01d2069c0c58907015603240c18481098e132c2568449003206dc1078ecd02dd083e2ca8628836f06241208069031601f4950869d285e14ac3b28bf104fa1cc43b781b703aa50820dbc95318ea29ac3aa418383120904055870903064f8423384e10aea148428b820e83070624120818b0e121c043838019030606dc2708c4d0a42083ea1781e397321fe44e38cad16d607560eb85a0836f00641e08d71285e514c1c783b1041d060e2ba84e11ae21a720aec247014e0d8c025815d00fe03b40d383e110d6060c00c8aa08307029c1b1815d034e241c06480ed048e012c03f91a5030606249f081d504be13940fa8315089201ac29183871e9a4c020aec247014e03641b1804b04aa241c0db81fb036633e40ae8d6109363dec2a880f5002a097c11481cf04c20bec216841b108e078a0aec0a7036e091c1b1804b05de3fa413081eb0b82057212ac247014e0d8c02580cd01860324083825527c20754272849701e9095600c81eb073227fc00880f509362a720ead3e108ce0eec03582f503a9091e053836300961bd410f82471ac212740db84e70186151c68e80f4848f1bd41b1804b1d0a029c0748189034e01dc48384990192139c272851f04830eec37d806a843f087c177826082571274085c56b09c5029e08580a702560d8c18c823b876250a2086c23b252d029e05386f502160d8c086831f1fd20ec4208842508024c0211dc4711961043605386f506c6012c742823b07620904177823f0219090637a8261043e09041f8818b0505090692480928477042c1b18318821b48046b080e9229e01da053c5d3014e043411d83ed25420e1a11dc0a7045f000c10dca6b17350436053800300960d8c0fd810d0bbe17942f4838f0762086c10782fb10a6359c5438cef07e201d210dc0030e0e083e7e289c719aa2e6c100ccb327b106864e68c470d9633aa053c3630216174c2f285e901b2029c18f83b1034107ee38083e0834330749ad87f9138a356478a8058814f03642f485e50ba6029c0e781f903c5029e086836300960bec3838a871fd2071c0ea83bb03f2073c2e9810b0bca17a406c804b03c61c1c2bb81a1014d078e0458c1d26b61fe44e389c51a1635642da80591e3a1f8c31540a783d6138c23380a70075075e6598b9a83ab1c44040807d05de098403a842e836f0d8c025890709ce13940d6851f034b0eec941806a83430d8c02581a101d6126c24b80ed007632dc6b041a186c6012c0d082611fd2071c0aec229010201f40ae41a1890203640d0842d11ba05ba0d0c0d91bda05be9ad8e07011505762568149802e03d2095c36306322f541d88f14825303a4092c1a71239048e2a385530d4503c62c5858d135d03062558b388167033c1b085e123ae049202bc08d173901065ce858902b900be10c88db11be20d40378635091616ca015c16f20d100a60019230804f000c96b401b8dd207fa004c1971a9636ba001c00300361624004808d209a4c0200dc0030c96010400d807f01021ea4843884925e2210200dc01b17a24dcc00d80410b321a6200dc0410006192c0158ac1008200ac01480030c96006c3508027005e1e4c09582ab0f7500be001864b004e1a8402b90912655009e5e687d30255006e020802b0052009c001864b0036188c99540278006))))) (q (q (q (ReplayFast.packedGroup 6 0x205c3758c8300722d440018b40807300e470640c18006042a045c08b0af603045ea881f166e02345cd40c1811615ec02bc81700ae3702045c1131d82482452e804f0dd6030474290a10b9215ec089808b1efa05ec31b80f0811742842e492090dd615ec01c8c83011600fc40b8b511c1a2b9201fc03f15c503063fb86eb1906044c850857b241217242c4815d171d00fe0608b4e8073044c01c86eb195600fc2e481d7011a50c4010902c807f00e43758cab0042044c01f85e103ae0234095403f8dd6320c089803900423b0401f8143011a075a0a1c35f09a6013c74281830316050c2c48b4083172b542ca859712d5060e5be817b8b2a165c4f441438182205c07840c194622f5201fc11300723b043758021190600fca148bd5171a0304572403f876a2d4201cc11300721bac6418143007e000c2bd884b1d720cb41b08fcd17362e3c00187f70c2618447678a6314362e445518ad516822bcc5be8043033e038c08188b3116e22c445a8d0b12862ffc492904901b6438c447403f82861bac641803f21420d840bd818315c62d3c2c38bd514622e2a0c1c1430b1205ba0bdc1131d8100fe3758c830226050c2f085c90bba05ec0c190e10bba17842cd881716a22c0c6b48ae516ce00fc53b819f0086040c4588bff19a6010459c418395c62c045d48b4f17aa2e2c5b28915033e0ce402180e323d63ce20bdc1430b92177437580390b163e7475481c7053e0a9c780915082bb2e7456a8b4101d20ce40ae416f902e2e720aececf16fa2b545a08af314de010c8f5819f1e71050e08981290006075a096c003171d04ae816943082534bdc04690dc82271bac42b8ded022600642259150824b36f456a41138dd6215c6f68c831986202c2f18125094e49340408112824b1bac7ee86d90f324b5a085cb9117361cec5ca40eb94de2df201cc10b00721e6407581f30d2e3f8a085c10b0dd603ac0f986bf04da35d400c8c83101613146358fcd249a129c089c79b24c5042e07581f31fc61d5c42592d681d7042c0758443024903ae375803901d6044a092c125109608c2092c10b0dd637b42258112821b2b4c5bf8e09167d042e375826d021604344058113024a17742f18128824b49342538125044604b2094c6eb04da0434089880b192a042c2f684c509922b1c09282231aae4b5a092c1f11add044e3ce8038821b212c898410b8dd6164c17540eb9dd61f5487540e987ae2d02064c6c91725030e3a28c2e813f18345ea409b92c639e201fc59b0bc243d46b4403d89ca13a42a18d770b0100ee3279242803b1bcc406401b86c6012c01d80c9007a1bd410f8e85007e01ac00d82fb202a3fa404d8073034e046c061801d093235fa04dc57702561e6c29387ee8037006c2ef80c9007e01ac01d803d00960d8c37a821f0bca026c0618129001e043448e849d0256099c293809f04c203a41d8842b036e012c01e86f506c6087c04d80c30252003c3d6834a81d30d8c04d80c30631027e21183188137032401f806b007a0d8c02586f51d0a087c04f812b01361264074409f88ce01ec074409b819200fc035803d06c6012c37a8e85043e00ec09580e90136027c09240e980ee03864ea892d00064ab204fc01b022602ac064803f00d6012c01e86f509c6148c2ab85df0bca32c41338363043e17a404d85950db21b743b7809f062a08fc217843907e2217a04fc01b0bbe179401f803d06c6012c37a8e851fd2353418b82d7219e0e3c53993b30f9a26e44db895719aa07541008b78807f00f437a818a807b00fc05583630076006c2f485e50bbe174c064804b03f624740c881a7007a027c07481cf01c22ed45e88b7917522e6c3fc8003139e478c70e89810b3a19da070c03d0b2e012c1b1803f015607ec00d85e90bca00ec2ef85d3019224740c881a7007a027c7608b9919661fe44e7898101d619dc0a186331efa0fb41d891b3108a10b4070409f813e3b045cc87f9139e26045cd8cb301d619dc0a186331efa0fb41d88385063e21248d9800f0f52082a01ec03b06c600fc055891d0322006c2ef85e90ba6179401e809f02f63b045cc87f9139e26045cd80eb996619dc7be8cc914d500f601d8363007e02ac48e81a70192069402581fb003617a407481cf03d600f413082fb05de026c4ea89c3129601ec5288dea8137119c0758012807b00ec1b1803f015624740d380c9034a012c01e8467013601d4075c4950215026e00d85e90bca00ec1b1803f015624740d380e9047e026c07580c9034a10c4070885f05a215dc3f7875925ad03ae00d85d30bca038404082d1059e029c424409b807e02ac074823f00760d8c48e81a70192069402581fb0036177c2f485d30bca0ff41d88413084e038404082d1014e26244238f4926b61fe44e38cad205a026a074c03b06c6247418f84231fd100fe00d85d30bbe17942f4803f0902078c0018f4926b6022c60e87f9138e27146568d590b4216cc3068e1c807f03ac01f80810036177c2f285e9009603a2064c03b06c603240d6891c81d7012c03e801b0bbe17942f480e982de03840b782d705f6078c0018f4926b630743fc8dfb138e27345f08cad1d12113c2d084e31c0a18342ab87cb0f9d03861b1804b01c2098200ec36300960bdc00e806a807f012c1b1815d0036177c2f285e903c6000c98d92aa803b0d8c02582fb0aee) (q (ReplayFast.packedGroup 6 0x2d3c5c58bd11c3a0cec85b80d9048a00fa02ecf67026a01ec90e828102ce181c27e872100061d5c2c481310eba485c430815f071e0f242ca839920661a7c2bf84c9256a136c2f2876b0db21afc9bb92cb039e205c5e98cc5163d00fe152803f023e046c2f584dd099e012c36c805c854b205c5e9932d17561ff404f8cd6848b0cb41b6836f03da07341028243048a047494386bf0bca113c15287fd26b50a964e389c517fe4b541528bd487333d9c09a875d231a0c06140807a8127003c3d280928077172c01d423f8b5e19ac11f862a85d349bc94642cf87c630ac41b42c588d201da15cc2c5249d0ace0d6916885571a7c35286530afd0a5e11f90d0851b0fb421942898de234744c9839884fb0634214417d819a05f201fc03f175109762f083691a81009e01380e080ab211468f805507ea003a127c2cf044d072e13d81cd0d6a0aca0dac6ff250d05fe2c790dc812f025c094c1230a8e04a207cc09701df05fc8dd4097a3760e240da40138b0e163c2c882a705d2004c04b824f01de173407c86512372392411a861c81df0a9c2c7858705d2025c12780ef01e64c340e585bb075d072e40591b1101d03ce32f8ec681df163c2c382a705d2025c12785870b1e075c15381cb01e625f456280ef261a29aa127c84b109a20ec0eb824f12fa277c14480ef14d603cc13d872b0e66346a127c84d03972c3c4ab81d715aa36445b540978b1e025c32f925701c103ce0eb897d1e8a03be5e68b4f15c62ea474c8b6481c33d145cd409780260ba42c3858f0b26164415384a9049e2114424884b109a025c2e180ef07ce0de490e8a6b169e380457140979096013c4038803012e1ed4079827d1afe072c13180e106021cbc034850081e70efc0e78c6b0571025e4018807109a075c3b7884b009e01f43d580f31e8a2d3c53b8096849f0ba415385bb0cc2003c228825d1086202c4078f63049e0daa12ec6510b0e0ba42c786610c6620e40eb81b91e8a2f345718b1d17520a5c5bc41b9854e488415541178f521eac0074097979a2d3c5718b1d17522de48ee8b6501760eca009c01305d2161c2c785930b220dac15c86e5012e31ac2de8116806f164c2c885bf0cc220e49f44013876e0a3442685870b1e18a442590d70b060ba40278591054e1bcc7fb8c65043a004c23d85bd0b7e3fbc6a08fd71e161dbc634832d060214143b2825d0a56073c4f7806b006e04bc1c64037806e3d445e68bc703722ea21dbc2a7076e20ec1e0821d1fdd0f061db883b0782163c2c382e906d6025c15c43c1900616f436c43b785d2163c1db858706d6203437282b8876f0a9c3798d9518c90ba642782e9109e161c2c782a7076e16ec330865f1d66003c1b283ef10863d8c0e783bf95aa2e4c5b58b57161e338c57943b7909e21141f883ef001e2b1442c858f1db10ed665e88ea8767067c2b18e991a3225f44bf88b5250a12cc08243918ada39645834037967a2c2c59283911a2600da1d7cd5d1db10ae65b58b0f17222b545ab82b915e50eae34485ec873317447fe86f1093e219441c88110b864924076836a8727213c02f4389a376019c0b08e9e85d30ba4690828d06f70fc4007437380062bca1b1c87f1d310bb60cf833905d90c8e5db800317210a8e1af81f90112098c1518322869717344c9432b9e460a9a191c1f922950c5600c8f5285f3063405342f78dfe37b2175c65305d50bd62a980a685e721940018b6a818b0bc4062813306320e1c0b4835b1e810bc61b0923a85df10cc21c82c505fd0bb688d8e9885d7195400742df84f61aec159844523210b663ca8797001d0b0e3bc83d10f8d0aee41a8457181d0ace395854d0e5d0abe3d289da855716442c782a98e561cc428e8500854f164c2c88076853f21044218ee5031a003a0d0c2e51d5a1ccc0d042979b2232b44bd887927310a565878b41171e21e456a428d9a42211490c8661001d0a2658c8ac916222c1c74c8b08850f258c4ab81d527f10a0e1138832850309ec1c5427f87e20fbc007427da4b201f407941e98b1a162c03b84730ed5004e0f4801327b509c6161800e83ff1b9c14e81fe84d302043d291f684b31474804825884cf213c86e42658762086a130c3eb0709096e1f5800e80f7165c2ca807680f3162c03bc07700f601e400742598e421b6212ac79b10a63adc0a9854b076648d46314247893a3d52120c50d1d5908fe0018b96825304a434d423188561cc201ac6610cbe003a019c033006a0ca2114c6ff00c1087e3808d30841f4624426906f0417003c3298ac0840323a44a18e1311fe12f20fdc2351086154c42241f595b62eec5d08d4916b907c605585a116d5078e5e081b780062e4a0d2c84f20de2b140c1d1290305068654890031fc903e632880f883173a2c73b40e185460c02009c29704b9004676186ce801f004c008800f01c1060e0018aa482f70f5c193883701b218cc6498ca082bb12248118d28807f00fc5c541438b96127c2e1409f813e2dea096c00316ad00e601c8b9a82573e6c8d186dc825305840da411399ae1fe2078caa300062b0a045c2e50ac6010c0cf867d12fa25fc47389411d12384c25f86c720ed00e60898817007204b45d54039822600e43198579210204a201cc8170072022c09485871719022e01c800310962df43128f448073205c045836100722b940018ad48073) (ReplayFast.packedGroup 6 0x2e6c5c7803313be27844f288fd12162504744888114ae093464882b122f22c2457685db05ca2a5207acb1115ae2d0c05d8538805b004c0698149018a027c3af875d0eae1ccc0af86fd02b5004e00980d30292031404f8f67028e1d5c399881110160cb4427829702d2055435f844f08d206045a080f503ae2e6c5c7802d00672864587402d93be255c019802d161500ce4f08e8913be242c4ab8023006606ac2cf8aef03ba3ab46d991791ee106ae4ef89570b3e2da207ac1d701e906261da82368303164c15383810505055604f875f1ece1d5c35c81fd1cfa05543d4849b18ce313426f4155802a00641c0800f261a05520b4c0c50026202c427809f0292034c0eb873301ba0064635813f839e03d65878b9b168204fc50c40dd8356111c7e04013818a037407a85d50025058e01a81618972003a07ac0dd01a60524062809f0ebe3d9c3ae87570e6603d40ad815f909e41bc17f815e821b1dbc8c240f583a217b4427906f035a0d9c0b282ff05de10dc0b183f10756003c07a80150b4d03760698149018a027c3af875d0eae1ccc37e85e90ba20134086884f20de018417f815f02ca05841c7840f10861ea476a80dd089e3f042718019095903760eb80dd0b3e25744ab890513be36dc58e8e0f15c50596427906f108221143d4837a82c341bc0c0800f1cfa169a0afc84f22560e4c90b818105e9043606985d10bd21bf404f814903ae03147b3875706d62e5c406810d1cfa3f0422784d1098a11a403b813302be0e3439182f3109218cc14a415f8e660f2441d883d03621554392838b071e0bcc2cf895312ae2ffc4ef882d2585056e5cd829716822e3c0eb8af3161e2d5c1728a191e3637720aac12f2439034e0a480c5013e3d9c3ae875701a6213c0aa86fd149a1774239836b1f821afc2c3858b019607242d6805302b60a040de84df201212b42a8873082ab161c3ab8f67013e0314069884f02d201440aa816503a24a842c6858b00ee03d40c4921c82ab1d5c7b3809f018a034c42781690bc2032c0b0815f02aa16b4236858d00ee0a040e8d38914d6332a0b4cb7d03a205a459d41d196ae2bcc5c9840315a906ee2608b4e82d32d1c17e8acc81a7052404f858701a62114421872305ea061c5cd838d14d5059606585e10239034e2c382cd00a2031404f824f02ca034c1f6906f07e2003c3d488410c6605a45df8b0117162b8c1248b6482d30b340b441af8c1216b20b4cb7d233a2c3c40d8b2f159624645744167a82a16d46c390b481a7027c5cd8a6b018a1d5c06987a91082152c633807882cb3d9c06580950bc2202c35a86b30b1a16b42c5807700a6056c0b081cd0502047413b8e488293082c122820f109a027c7b3875d0eae07ec0b381af0bce40440288389055619441758655107e05941658731023a05242804167818a082c12283c9041e213404f913b0b9a178c0e8410d96822bcc5358b37177e2ea457183cf07964e2a06eca6b16f1031609a809f1ece1d743ab873304da059c02682a5231a082c1598393021a1bf40dd82a700f205a431481d71082031403b84470896414c27188070aae0c640558c1516fa037411f8af316d62d048a08eac81bb305433a897d01ba255c2d08b7481bb25f44bf895712c63a242d080dd279d06ee0f987811e464c5c11341698eba463443686fd013e3d9c1538079014e18a42a78545018a0b14271410d854a04d43ae918d05660e4c105816704da027c3af8757021a0e1c7b088490f620a9c03c86330632075c196816903762b6c5a38ba11c1a2e0a0ddc1bb170e2dfc5698af101162cfa0ddc2971c2e30520b4cb5916aa2b3c7068b3a821b04343ae8757026a0a941058585231a0acc136809f1ece093c1fa83f3107a1e0400780790c52031403b844b089a1552086c757026a0a94105875d231a0acc1c9816704da027c7b3884310820f2412783f507e618cc3c081bb001e0a9c03c854b1ed218a40eb8731070605a4055828712fa4e5c0fa810d1f42356a159c7ab0f521c8c00783f50709082e426824507ea0fcc10542b18ac63ab457942a5813e086a122c84d108a210c3d582ea83a33da453584c0837b16042a286d480f3163403c416784da027c3af8f670eba1d5c158928f05e20e3c535936a826b027c86e413188720ae4219411b8c1a3642049c1bd0125027e004800325ed0026004803f8b120232004c03f1ece04d4004864d0c92003c2ff805d263500260018009258a16240048003007e3d9c399811b102e2eac04f8112823704d41c782810006046c0c6931d03a1046e1c7838680bb48749338c6680130e643ab803f1ece2f345d48bd1001216245bc4009957e29f40018bd5163a28dc319814700ba0cd43fe89c7138a273c4e88d0f194a2ffc4c088810efe046c304860b02620f5c1ce8e371a6a3f6c0048bea82632afc51b8375028e2d3c0988291075904c658e83350ea60c3c05582b2823719dc33a802b0aba3dc41ce82911bc21b0a02ec633157e29f40018bd5146e051c19a805d23061ff45a78ae3138e27144e78d0f194a2ffc4c0830d0efe02ac15986090cee19d4015855d0d8501761a387fd13a222044e28bff194a271c68783d71c521dfc8638d35080e23bc0e08197200d00fe1cc8f67026a000c3ae87570e6616242ca813100f60a0413d838f242e059c0b1815f0c0e163c390805d054a))) (q (q (ReplayFast.packedGroup 6 0x152452382688123199c33b40759e2a43fc86e809102be3c5487f809121ba0a540208bd30e66027c5db913104f61fe46f589cd039e311c0e6820500ea307c3b78a6d0f4a422203ac2051ec20a0403a86050466319c78f8bc08123024486e415f82d213e490b806b049a0a84609815e820304040b6810485970d5c6a64169a32205a20f6c0d30d7a07b403c42c590aa41bc42a82c523121ea400742c5908621041f782ea853b10040b2827d853a09f215cc3030572410a159c00314c502362c4800301190ac62c58076855701045e942a1827630e214ac3eb1cd50a3e8ff82a685170ea4309882c849b0fa49ef84f926b1092e656906c848b1fe464c87d084731af435d8a4108e211a40fa42358dfa3332117c76f1a5601e2107c6e50499082e0cf834f020500fe78a803f21b907f619b840c830b06140a441fb80f209ec60f828080832f5402081d083eb1cac397854d0a0107761af8d3e837739f411141b7810201f4053824a82fb20645cd412986e62c0a091c35b00c102ce1b085e1016605f207cc7c70fa20a2c15a886e81ab11cc37e85dd09d213942a181f48153210442183f300690236816808d03a9025e86e805580aa009a03fc58b071a0524054405581aa213404b8055101e0d9c4c986fd191a07f41058245006607ec984807e812f213402a809701f203541078c8d0ca2264c37e81fd0c66000c0db8b7c81f3083c426805501aa203c64681fd1082211455a84170245025e06a805513261bf44268c8d03fa025c1058245006608d498482eb01f1025e06a805513261bf44268c8d03fa04a432881bb05620de404b41bb80aa21348dc4129909a015406a8c8d00062e4c0018b4101aa01544c986ff00062bcc06a805513261bfc4268c8d03fa04a45c28b870bea0b945c59439051e26e2094c0d500aa264c37e800316ae0a5406a805513261bfc37e884d191a07f423e81d5025a1dbc0dd8d510252266c45182c48253436c78640ef8ef613ba06ac239045e015442680d50f321ebc3d682a100ff0bac007807f01dd03561178055109a264c155884505a604a43cf87db01aa003a094c84d00aa203c4c98239045e0774387836501f201fc09442ab855608ba11cc22f04720aae17587ab004d08e61178055109a0aac0b2880f04723e3c42293870ade2ad2155c2ab0416009a155c84d00aa0aac7c7822f0ede000c0ea8a6b169e2efc74b8b00845f2134096822e8563211c11a80f882cf1d0c5cd412d908621041f982ea80ab0154826802680ab17340018b7d00062e4c2f18003004e2d5c24485cd0bce000c16582b3025a173402a85e7041e07541e485e3109a000c4b4891115aa334c4af8f6905ee2c1a096c05503aa178c2f38003025a2d6c5d68ad9091236f44b48ed91222334c1078b44825b179c2f180550562000c0968ed91aba18cc0b342b180062e4c00185e70bc6176402a8b97109a19ac09681670c660ac46858d3314d621045518b5716d61dbc64e42b1800621342f385e3025a059c31989950d1e2d5a096c969122201540ea85e700063b6410782b080ab01542e685e30bce000c096899b11462df45c98b5709120b2e07585b6858b50345c3412d85660fd41f9800f109a0bac420879f0ede01542f185cd276a178c02a85cd05660fcc42682eb10821dbc001812d058a2d52096c05505660fcc42682eb1082082c001876f025a0b2c6a88bb885973c345c942c5972635445be41b7800606dc5cb80eb172a405c5ab42b986620cf4564412d8bc604b2150c84d05410ace122802685632d046698ad485434864175884480ab213402a82a105d50aae2f18709132505863cf8160854b212c6a380f302c50a560018b94830738cc0798182850f2f8c153405f90a61e6402f42838cea19dc2878dc284ef1de43df8ae1194d09b62a582f8849b3a64100897e847f07cc03c422987aa064c2054201869e010c47482011f5e3552090c5a101560d848098121032203648d5867c83fb1bdc63d41f59daa34c20eec84d11d9075659b81d1a5ee000c53541bd877a48120bdc77702f506d66ac8ff080c7185c03141b18d5a1aac0ed82ba835b12c42cf41aba84e3fca0c0c59b03a9037603c80dc82cf16bc0b3416980064ffa0afc00318a9056e3068112828b00640da414180324a1a063c7a30e5101de0638076826704cc03b4137826e01da09ec13d00ed02a605480768147028c03b40a1814201da00bc0170281005600a8144829300540a0408b869e022a0a3c49b0ba6170a09ac781054d032e0658627097503d604f90dd00671ccc3ab8f67028e027c062801301a603d401986ff0eba264c426820f048a082c2f185e7079208d42bf8a6b140900ce0eb8135172e2dac50d8b0f17362e4c5c78b4116fa05540198f3b13be27844f18b5712ae3a244c08e1728b218e431a8a6316ae24ac7828ddc81eb027c5cd809f01a605240eb80130dfe0f1c062873321ba06940ad8b0f0722055407a415b813e034c5b54155968246bc56a414980261bfc04f834b21b904d61b2822921b9034e00981e90dfe027c3ab85870b1a162c6e7807703da1afc22785a9026a264c5cb80d3177e2d945d48ae31716158c24480e320f5034e5cb90e117262d5c075944316f9004e04f801321b900b670a8bd480270a9404f814901a603147b381470eae1ccc00986fd005a06945a0829703ae) (ReplayFast.packedGroup 6 0x1545c7801116822e6c5c982171aba21044228b970f52090c1fa81d5072a12ac136ca3915aa3914579421781ea2e4c5be8055171e00445a08b9b0c66085c3b78793172e09b45ab84890ac612845f982e505c625e449e8fc3057d09b65be8b8f00222d04166901116d61b4456a4217908609b439440119e0e2bcc86e8055042e2d5c14a8b93053a009c00981a516fa12241088011247e1ca42a580a6802318cc3b78010853b43740b28026852b4374372829d004d09f613e8400842f437478382cd202208d437e8ad516fa048c58782b916d601545cd81d712b6380c1cd863310b207520e5c24916f905062528d8680672bcc1e490dd043603845cd83ed07ea0fcc5a0800f0f5200ec5cc80550dfe001c87080330e5643ac13d8b0f00f202145b5403b95e6437410d80e116821ef400782e90fee0cec43387fb0cd60cec86e80e10f5214b410d8af3138a2ffc193832501b2081493f8b93042e161c01d82a7039605020a5c9d11102394c3e0814a842f0cec1928217064e434c50d8b7d052a039c2468312863f38b458742e98f52286c054884116fa18cc2a5854f0e520ba407a8b9317320cec3fd89c517fe356419282210b650c4e1508fb082270c4c1c7811286270e1c5354081810201f405342ff9bea2b5217ec2111862459c1e48cfb00810bde1b082f685f31ccc3978a7285ef0334925807885e71e943984243814e003c9c68844823f047c08e824306d90bc63bd84ec85df2e4c6c38b5684ef0e7c2fd40f9828e01a2078c0f101f104de078813704ed0a0e09b80f1050503be09b80f101dd06c607881370361030e07880c2857703c409b82ba85a703c409b9036859f03c409b89ac858303c4a2b402f826e03c401742b381e24982110c0f10441071609b80f103890a8609b80f112ed0a6e07881370a310a560788ef4835703c40d5428d81e221ba143c13701e23c12142c1371c4909fe078813713cd09be09b80f1194d09960789194804b03c409b802484c304dc0788750847704dc0788a0083e703c409b90e283df03c451f41c9826e03c464d41c781e241120dac1370d85069e09b80f12039063e09b8f7082ff04dc4384147826e21a209fc13701e22faa098c13701e2227a097c0f1026e0f92088c13701e221da084c13701e22252037c13701e201ba083c0f110e903ce078889681af03c4449409381e2303a034c0f1111d019e09b80f11e1d01960c382f480b31cc42a582a8802f016424f80030cbe00d433087af03fe18b495d80e101ae0aa439584f70eda019400b8cc90435016600a817f00b2161c24f8f0b08f24a2c31286f50832301c93e405982fe000c07040298dea024a00ac10704ca07bc03381070052161c00d8359054e164418b831903e607240888015034e01640a4849b0716003c97b83ef10921eac76c4015838e07240348067025e03cc1f880ed04c200540c740f38ba61fdc09880f30e1a042413f81b5085d04262e9849b028e042454e40f390a603cc09f4131893e1b8492485c2825f0724033813082230a9c0e48111025e04c6098826125ed04c60a4838b25ed04be32f80350cc204bc098883903720382088c5bf054e16442e987f7034e04440a48a9d07164bdc32f8035025e0fbc3868037243107be0148359054e0c5c0f7928e836b461c42441078b1e00a202cc5d30b86041c18c402984de00a402c8359036a000c0ef800303ae2dac6c180ab03aa0ec418c41df86ea086a0dac00306b206cc42a821b07620a3202cc00306b2177c066877306363cfc1dd846f0b5a014c28d8f4d01c100a686e858921ba00a4137801b06b203dc142823b1e9604dc07884af07fa1ff44e78981138a35645ff8ca5138e32b46858303052a4c9c6768817183250a470e8b0100b2182c30781b5059e039414d80bf0b463e4c14383e50d8624c44a6888f0cf611940ef8ebf0acd0a1e150852d1dfa003c0c88286853704dc07888a9115a0f94462902e852b36a46c1428580ea2f52014d0dd25ee06cc01485e5052a006c1378589050a0eec14d800f0ade1a743048359040e0acc0558d831e910ace18f811f05324a841c5429b87760a8497b429580520d640d985e5050a0eec14392f680531924326800f052a00a45ea881f166e0ec41f4827907090a5640b8074850f0fa41c282c1085d09be19f826e850b15d430f869c84df006c580801b15e6000c40b8b02827f14dc0074137826e04fa134c49f0dea0a1a116c84310824c2401a421d8762216479e80348407307c13d829a827f0acc5404137902e29f2097c3ef10a60f3204fc5b316f901ae13d8273026e04bc27b806a800f001c13483690de61e8c36d821d0db2296404f400784d21bcc3d183690af60a5c14291110db60874153825d000601540eb86d914b2001c44882072012031c399813f01471afc2218c6a800f000c0eb8b9b16fa000c5b587a30db6087410286d90902000c14a863317223c2c1e483f5001e070c101873106fa028c9948ee10b3e254c4ac895717fe250c4ef826f000e08b41d09124852b16cc3408963088225f47118b5684d31bcc3d191110db2120436d8205043a0a9c0018ad504d20ce45a0426996fa03ac5418124849b18547c4404981e2007c84a8048806303c400f8031182103c694d80f0848b0cbc18941cd826601aa0b4c7330489057e6d881eb00f1027e153844b094e)) (q (ReplayFast.packedGroup 6 0x1fdc50d8817008201544278b8f16820e8450c89df13c2279466a898b11fa265c744888120aa33cc35582f103b6013c5ab8ecf014625541968ad523a2431465180b705760f54161813e809f2e5c0088b91102e010402a8b8f1436013c04540a38fee2d5c7678f24809f1d0c14d8ddb1aa2065c0ce809301dd00760218b6b0b0e007405c809716fa2e6c00e804f1682213c01f404f972e013c5c9801d010b0ff44328007800e3d12027c04316d6134c5ab8b8f0ac600741af80111722286c244815d0082213c5cd8b410e86220c5d8863901de013c408808515aa02cc06682511b5902163a1819f06c60a6c1718d0b19aa376c89283a50125013e0088b91003a010c5b584d316ae05740208b9b0e86213c5a0835f143617844018ad5009e067c1b1829b05ae342c5468262803b010c5b584d316ae0d7c667801d101e3bac5be8b930bb201865cd801117222e3c5cb815d008212243a188831be636d2021c0111722010c56a8097171e028c4098b57010a2c3c07d8eeb1c722e4c0308b96810b02145a090d3008200445c8804315aa028c4098b5708be2e6c06a8b7d0b3e254c6ac881b103207545ca80d310b103560428b4121a601040d28026810b010c56a80a310262d5c5cd8011172203542ea8e7b010903565cd83a121a601040088b9100862b54051881316ae117c5be859f12a6255c6ac89df224a286440d8b9702160584069c0070c660bba051c0a3172e02e6425822c81472e6c04b8b8f00862b540088b910e86472484d8b5680c3397c5be40439736010c587835f00222e440518b570e1233e42f185d1171e2df401f806100422d045cb80d317261b443a1819f143618e405c897d1372277c33e82f1224a445c1d2818e817318d431c874301ee286c4c5895712c6265c35586ad2752168422c80af017206ac09281d9105607ba069c03f018b001c01340a380862c3c0518b9700424372051c01111c62e42042c8e3172d010e05d8011172202145ab8ea101462d045cd895713be00445c8804307421c148928b96814700445c880bb010a2d5c7508959186e06645cb8ea3173502165cd870901761684021c95d12ae24144ef801303322d4c5a0401380222e445cb8743102e28640208b4106ca0182008c011002600f61338b40802700443fb90d3008201544258085161e004c5ab86fd125e010c02680a31d9e11cc01e40a38022434c020884b00860214587801316ae24bc02686fd00aa028c40380c5089e00f2062ca1b0022434c0208b9b00aa2e3c4258b97010a2c3c0098b57125e2b540218af303ae2dac2cf834f05ca067c4ae8cad110225ec7dc90e50452251433e83a3031d028e869804100aa0214587801316ae2dac0eb86fd004e028c65681810b3e086c055844f0d760c641dc8f668147004c5ab86fd1c562df4869804100aa2e3c0428b0f125e2b5400881d700862bcc1a7884b172e0b940cf8b9b1436248c4bd8fb921ca19f47d283a3128a063a021c085161e004c5ab892f0dfa434c020801110960ff467c835f03f2134c71f823509ae1afa009c085161e12bc00982f7009e010c1b8804317260214587801305ee2b5457982490117161c5be4043a1a6010402a8b8f010a2c3c00982f715aa12bc027801110962e5c1fe86e505462bcc0218201116e082c028c58701d5004e2578085161e0044869804110962e5c02a8b8f07fa075c0518af300262b54045820f1725004e00890d30082212c5cb83fd010a2c3c25780a315e60b945cd805503ae2e3c40c8b9500a22dac2b180c50dca200c5c9801301a64d2c36081cf04220cdc0c48211066e0482069c3fd0022434c020884b010a2c3c25780a3172e2bcc5cd8055171e20645ca80c50dca004c5c987290ede4732062c01121a601044258b97010a2c3c2578b9b00aa075c5c78819172a2dac2358b7d018a1aec227934b0b3e031c4ac9407172503161b080c50ebe1d7412c87a31d1a081c11840a3828a07e40ee8235009e04546d64085a1a6010402a8b8f1736009c0698b6b01461bfc00380f50109028e00890d300822e6c1fe8055171e034c5b58155004e086c181884b15e606840518b570bd208e400982890f4606dc0dd8e8c81472bcc0d090d300822e6c1fe8055171e034c5b58155060612bc05185d51cfa0372051c01121a601045cd83a101a62dac02a81d715e60d0c5c7900f0156212c5cb82e50ac603540c884af00a206841fe8155004e047406c810d1c52073c35e8c6b0146004c00c812a821b240447d89031d122ffc4c08da3021a0c9a0d0c3430022434c020884b172e0b945cd83fd00aa2e3c0698b6b02aa075c1d086fd100620145ab856301aa064480980ab201d0356849867c81a7434c02080270342034c06a41a18dfe001c0f640d595aa0044869804110962e5c02a8b8f17362bcc02689bf01aa24944938b5711ce250474485630341034e013801121a6010410d884b172e01545c78dcf15e6097c37286fd1726034c5ab822f2399097e03c858b05be09ec069825905e61e8c154410d821a388a11ac1f90dfe0d7c151825e80230044116d0d300810046008802682c307546a381611081085e7348b7c82c73b3c5b5401184fa03d45c98055171e00445a08b9b042e08b411a8ac50f561e4c5ab803502c62e5c422858703aa0f240eb839505da09b213ec6e5048709f475b421796fa) (ReplayFast.packedGroup 6 0x424088812f118e2544034874b07463ab440c8817081a159416781a30422015a03bc1d70a7a1de43be853b0eea2e4c5ce8fb1172a3c2c3288b7c80cb0d443fd89d111020b94414840480c3068c206405786aa3faa02ac33b138e343c18689d1110227145ff88ef13fa328c06b809920e5013e3d58034809b01bc47c4043844a089c12782d11e4501060888950805f00bc04690dc807f000c3d186db0db2127424c82a90592046201ec6cb1cae3c4a01cc0b5017a03e2017c003000d00861ac8656803b03cc47c4013800e3f12008c12d21b9001e5cd90dd0042001c587801d0435001e10d802721ba00840098b97000e2bcc0088b9106ea0e4c3d181c91725008686e8027002601545cb8b8f000e2bcc0088b4105ca086c0178ad5004226fc521909d161e0e3c1e48387070a3d8414c831d0562055a010c013172e00445c8874321ba01540038af3124a248c4c5895721d233543568b0f039e00845b581d7105a50dc2d0402180262e5c0038af316820b9486e8055171e00445c88743124e3a246ee8b571d5a155c6ff876f124a262c355844f21d22c3c4918cd512c600bc026821b004e1fdc767802109c220b4240866d0b66022a017c02f124a001c5798b4100262e5c0088b910e86437402a802f13723ab45c782e51bba2d5c01c8673105207f2017c02f00262e5c0088b910e86001c579898b21d21ab458781cf06c22f72017c013172e001c5798b4105ca00445c890dd00aa2e3c5b581d7007a00bc5ab403d8e86377422f8d6d136d00be86e805503ae00e44ab802e80732d040098b9700222e443a190dd00aa2e3c0038af31436277c50c8b0f058e0a145c9402fa1ba01540eb8013172e00445c88743000e2bcc4c590e90d5a2c3c0e7836103e20c6a010c58b071e1ab40e7831d019e01dc0fd81851ec100761ad884f00aa332442c821d00ca0e4a009c027000e2bcc0098b0f003a2d041a18011172207845cd90dd10961e4c6ae881b03aa3b9414f854524c638b437588fb17262ffc17e401d9736437400e8b9502a6074200ec013161e001c579801d15aa0d240088b9103c22e6c86e90bf130e264463a890518f2075402f83931bca2e4a00ec01117223cac5ab90dd012a2dac22f805503ae001c579801322662c3a009d0dd109601540088b9100722e4c00981230e062d5c00e8ad5012a38e45b581d716fa35ec61380c10c66059200ed0dd0026048c3818b5700722e4c0038af303964374009884b0305004e5a0802103aa00743818b5700722e4c5cd90dd109601545c7800715e6004c16a8ad5091238e45be4021803a1c0c5ab803917264374425800715e60dd477281610c6600d410b401d80722e4c5cd90dd109601545c7800715e61fdc64a880b15aa004c0ea8161054a18cc5be82170da2058a009cdef1251001e003801303ae015402b8b9a800f0074116800715aa348c3828b9700222e4412e8b9306d2028c5cd8743004236d40454021800e2b546918705172e00445c8837f17361d0c00986130c22213c5a083690146158c12e8b930456286c3bd87790042161c5be8489005e18e40978287110a37740228d10805f158c244867b1abe12fc0cb8045111204c2010c01117221d0c50d897d12fe258c7448ddd050e161ca018b7c800f0074003808716ae00845c9803d06be3bac6678b9716fa158c0178041007e010c3b78e4117362104319804f1682067c0a0404f87da0742021cdb5172d00fe0088167172100f60088b0f1722001c0438b5700422e4c00e80130456286c01e8b970ac6161c5be8691007e261c4da88fb116224f482a83bd1d0e114c02180ad016e01a403c81bf028d010e19989f7061e066c35480f0807f067c2b1833301ee29bc348898712f224844589055077a40e433d89451b8e040c31c8030807b00845c9833300222e44003808716ae007407b80130e0a06645cd8fcd168218443098b7d01d6067c3488245130e25e449088b107a60f5406d90390062040a010c007003a1bcc66f8fcd1682010c5be4007811600445c8803d161e0d7c0518007172600740098a1b17361844309816f109e00845a08b97033e026c2b1874312fa26e481c8ddd072e0a1a003c007173500f601f8b930b0e2df400e803d008728c40628040807f00742c38b7d002600445c880b9172e00bc020884f17362d04308861307420d140cf8b7d01ee286c075824507a60f5401f8925137210341718287031e1de4858403f931622d44b1905502060824018402f803a0574051836514622d02003c817000e010200ec097171d004e0218b6b003a2c3c009808706fe2d5c56a803f172e00bc3798b93009e2e3c02a85d90b0e01044078b7d0eee0d946a880e91891013e0218b6b0026021c5ab802f0de62e4c01f858716fa19ac030402f80862dac009808716ae00445c8803f172e0dfc56a801d161e08ac50d8fcd101620345be85d9065a0d945c78b4101d628c474c804112fa262c45a890b12c6026c3ad895f1b6643241948b93015a0f24200802f172a1cd490f403f80862dac009837f15aa1c140cc8b9b1f9a202c5a08b7d0bb205bc5c784ab02c218cc706401381722e6c0098b8f00aa00fa009c04316d60074587804f17261bcc00989e313022e5c335808516820d9442780a319a23df471140858cd6013c0428b92809f2e5c0088b910e860074587804316d6)))) (q (q (ReplayFast.packedGroup 6 0x1c5cc833b14361d0c012802b00021fec61b8e89188e001410a89c7138a1aac3568e190d9a33545ff81d9064a0f5407789330046449404383bd0026166c258846280470e941ff80930a161f42009c743000e2e640128e891d5a2bcc3e88c370d5a487c0118b0f039e004c4e28bff06760ca419283ff010e36c40284025800e325c5cc40238e860d1c0ed8de88003001c5cc874317be271c685802b0d5a27347448c47058633944e28bff19aa0cec50d80231d5a1f441718025077a449450c83ff161e07940008327119e2b5406f812e804b1d0c5ef89c71a161ab44e68ce5188e3a2466a833b006220a4045808d004a0dda018c743224a28641d282b28047001c5cc874317be271c685802b0d5a27347448c4705861aac67289c517fe335419d8a1b0a16008c892911714320e94159809318620f5409f40238e86001c5cc8bdf138e342c01586ab0a161ab44e68ce513a222046238e89067620a4045808d11962364012803d010e1f0c2cd840d004619cc30c402597be27347448743188e0b0c4e28bff138e342c19d90550c020544012402b800e2e645ef89cd1d12271c66a8d0b14360cec3a1802b1cae1f2485882dd0d5a1aac018850b161e0e843008a19011609fc0a8818f038d00c63de800717321d0c40d8b2917262f7c4e68e8900561f2401882dd1cae01244e28bff138e342c19d83fd0d5a3d1486e87a3014900c60038b9917be27145ff89c71a160cec1fe921f0062459c1e48b9d10322e543d180a08057001c5cc8bdf138a2ffc4e68e89138e3354685833b0e8600ac29987d100da06fc01883c907fe449403c807680db001c5cc8bdf139a3a243a1802b0a661f441718a1b10361df45ce8775172a01b43b78049172627145ff89c719aa342c594833b07fa1ef435686ab014a2c3c1d08601143209fc0a883bd038e015433583c910ce1002052c30303ca233c4648219064a0f24050c8491de6100413c82eb10cd01260038b9917be273474487431bfe3ab4299802b800e2e6440c8817005500c690f832480572f7c4e88881138a2ffc4e68e89138e342c19d874322f21e3c16789b300560f54470840b064a0b9490f82188003073c00383fd071e00045b5815f1c7900860038b991bd6073c01083a1161e0e8c1d28b8f000e2e641c78a1b0ff2271c4e689cf1a1632b47448c4719ca341c4c082c300622dac0eb8ea308c2000422c85a101262b540578887027e0d4c11d81948063286c18b831d065a02ac0668ad5033e041407f80df031e00c41de867c8043205c5ce800717320e3c5a08049161e1fe494989c7138a073c1488cad17fe008404e8a6b15aa001c5cc8b4106820b2c664831d15e643bc44d876f1cb630fc075409d94362dac0eb8461103616840a782648043073c1c7800100422daa024c007173237ac40b8b9d16820e6c59483ed000e2e645c7894f16d6457457983a707520e3c50d830506121fec4e389cd139e27447448c4719ca341c4c082c301621dc45ca8f61013a1f446ee850b031e2d5c02480d702d620a449a811308c610ec05281330142366c0808ad4813b342c8ae82e7051a1f0c47a88f7077a04bc0d88113024e02740b681770cf102c63e4908f051902b63a180ab06120c1c3fd89c71a163354355882d089e06ba04cc2dd000e2e6468689c517fe273462381cf1436030404c80b1015a062c56a8b5705ca2bcc16b89c517fe273462389c71a16001c5cc8a1b0d961b24102848f0f6e1c045c8808b03e60a1c0618ce9056d030636586c9038236cc0f74085810a29aa05fc00702e501a60038b99141e001c5cc861500d22c3c1a38a190ffa144c1904069800e2e6419d881b165243740038b990ffa271c65686151b0602ac4178507231a09341478322808f18541a3805b0ffa144c7a389c6800303dc1818291000e2e6450d87430ff2271c4e68cad09063a244748b57049a00540608b41074a01a404989ab110e011c0008dff1d5a384c40c88170a66427c108878e800309341488107115e0acc00080bf10521682060cd0b000e2e6419a834106762c3c56a8b41002a3ba205dc0071732004c4e38cad19aa03043a18d0b049a27145ff89cd1d12166c19d80bd0166205c88b83a3173a02ec04381e281670cec05980248183185c8be9124817b27146ac89cd1d12409c8fc8efb056d02ee3a180031032363c5ca8b5700520fd432a8f0a8173001c5cc833b0b3607e418d831701560e3c6c185a3010e113c6588b92816f1b14021878100f102d61628f448167039c1938179216d028e2d193eb017d00fe0f4858921ba1b9c01f80e08137063c33e40979436024a04aca1b16d618540494087904a001c5cc87fb10362ca44e68e8905e2274444089c51ab2311c5b586170c2a286c82588171e8a4374043808b011a024c77b8e5705c60f243bc840d1e4604bc15088c1034637d41538b7c811b1b14077813f0f8e14bc064408b93a222044e28bff07aa00ac203408794361dbc3d187ab0f522e4c00786c902d61f1c3e4852f050d021686e8f4510a21e4c0084057800e2e645b580bb195a16841a68d0f10520c3200fc06506a20b943fd89d11102008c4e68e89003e20946ff4023874a053200fc3510ff62734744802305ca23a400f83d500ad008e3a48240803f007c011823c80af0af41e483510ff6274444089cd11d23a24172904b00ee) (q (ReplayFast.packedGroup 6 0x945a080071732006c579835100a200fc3fd89cd11d2081470982e50b362d5c18a8e830da612dc0b4872a803700945a08051173602c40038b99007e2e6c0fc801b16ae1c0440d8b2917b6113c238941724d5006e0fc8007173200fc5cd801b0e661b0422780828037001c5cc80511736004c3fd89cd1d12006c5c9881b0066012c0188022809700fc0038b9900a22e6c00987fb138e006c5c989cd1d12311c65687c7009600945a0803f00a22e6c009859b1052021a025c1ad0191011e30b83a5105900c6594801100a21dbc3b88b950eba34ac1534023800e2e640128b4100a200fc5cd80130ff6206c594801100d207e44e78d070456286c935918f01560d7456a80d100460a1c01840338ab61de43e34031800e2e640288b9b00261fec40d8b290022273474487c90ede0384019832a8047064c06f80fe8037004401f859b04d22d5c5cd801b172232c404485270b2211da00dc051000e2e6401f85c50ff100465cd8011000e2e6401f8025168201442cd866b1436004c3fe89c7138a27446568bff110245fc77b8023161e043c023805724e6006c6054023800e2e6401f8051002600945a08b7d0ffa05bc41789d1110227146ac89cd11d2271c656800117220044335802315e60b940328fbd103216841c78b9501560c740e78237040a08441068b9308f21e8c2258481243616dc7d8852d02ee0a82011c007173200fc0288013004a2d045be87fd138a2ffc4e38cad00022e4400880b906ba30d456a401180a200945a08b9b0162001c5cc8b7d004a2d0401887fd138a356401183d30021008e0ba81790b6900460118b9b00a200443de8007004a2184417803f17322d045be80310ffa274444089c51ab2166c3358a1b104a185405e813f025e0a844608df50c2e0a1c04a83a300c1008e00880510f7a001c0128861173600fc5cc8b4100621ff44e68c471d12271c66a83c9007a286c02d8819172a3c2c5c9804b0e6620b404683a30045012e5cd805100221ef4003802510c22e645a0803f00621ff44e38cd500b6113c40c8b9500962c3c01e83c91e162e4c4e688e90d82073c0fc914515e5012e50c8c4108b900460038b99004a2d0419d8b9b000e2e640128b4116fa1ff44e28d59139a311c01e866b143620645ca8a6b21ba205c0088eb70ede045c5c98ca102d60f4c3658c870542088201fcb9b00962e6c0128b4100fe2c3c5b58031000e2e643fd89c710322e5400089d1110227145ff8d0f21a62e7401e858716fa00fc5c98f0b00f20f240df8138807f001c5cc803f16ae00945a0807f161e2e6c1d080310ff6022c4e38d0f23a228f44e28bff139a311c74490d30cd6286c05185350542156c3bc80990f9d01fe0578b911736012c012807f168102be5b5821b01c202d47b383b9019e02bc18e40b596d6021405786c1063a11d423680cf014902be11f8b6a810b463423a823f0d8100c60128031168101fe0008b9a807f2dac01f8b9300a200942eb807f173a021410d8007173200945a0833b0ff61dbc3b88b950b0e2df43bd877913a2220401e866b10920f2405780e701c604bc4608b9b0002052c5c881a303d202dc9398b0e816300045c840af938a2ffc0038b99004a3a945a04085800e2e640128b4106761fec4e68c471bc62bcc0128b41173600040f48b9080ff001c5cc8b4106761fec4e28bff194a03a43bb8cf119420c9c0bd85b116f900fe0128b4116d600fc5c88b9b0002012e0428b96807b00f40038b99004a2d045cb80b516fa18cc50d833b00962d5c40089cd138a311c051807f172200ac5cd40a39ab242342448bf30b721de4160407f804a2d0431980af016a2e5c8698b9d05d6012c03f800717320cec5ab8b7d100227146ac85b305d602d45be80af090212245c98f5f00f101fe5ab8b7d000e2e6419d8801138a356484689cd11d2271c65682ad14362dac6fa8fb1216e0bbc240848501ce039427881310dc22bcc456817f040a0b9470982370966074c051404b800e2e640128b410676434c5ce865505d62e5c05a8b7d016202bc3198b9b014227344e2881b188e35645948001172237d40968ad50d161a1c03f8b6b1f62120402581ff15e62e4c99081f7172901fe03c80cb04ea01fa025c5e5004a2d0405d804b17221c0427340b58ca24372058c0b121ba0fcc10d40b1831a009417583f8815f02c40578b9c816300943b7863301d220dc4f58d01000e2e640128bdf168102be17587ab01c1029691181f480d709e4139806b001e13cc27d81cc8143004c05f409d87d2096a03bc2ff16f901465cb803d810a2e6a012d0dd016a2e6a00dc107118d004e0038b9900ee004c00d8b6b000e2e641a0815f15a9006e10d8013000e2e6404e801b17223b44012401b800e2e6401e801300a202740038b990676006c5a08b5703660ec4a2787f90b8a2e5a04ec00700ee2e62028c0071732014403bc33f15e501b61d88a6a80a3001c0098b9900a22e4419d8b411da229aa00dc00717320cec1a08b4100362b52028c00717320cec5c7800700a22dac5cc87f9138e32b40eb801306062d04036815b1bd635b4148809c80db004c1968743172e0bec53590dd07620fb4429843080a3001c0098b9906760d045a08ad50ee6086a024c5630e8642c46ee82b505cd00f61a08ad48063001c19d8b98804b0cec5a04013800e2e6419a8b0e8003) (ReplayFast.packedGroup 6 0xd404740179e8a00145a08007173200045c780130ffa271c66a8a19095e0e8466282931a1e0c344e78981138a356400b90dc803319d42d9852f0505005e04788430c66219c33a85b30f7a143c12940159e8a45b45354011800e2e640008b8f000a2d041a387fd138e343c3998d01172a0e840ef8b29173a286c5c987a3018e1f5c2758e2d00aa022c14983c907a603cc049808f108604fc4d88633006a219c2ac8b7d0f7a12143c4853e800b2e6c7a28b9b000a2e4c008881b165243741f68f0a80232e6c7a28005172600548698b9b000e2e640098011173a19843fe881b165227146ac8b7d031a061c03e8633243a1e8c5fb928c802b00545878b9b000e000405089c710362ca44e78981138a35645ff8cd51a162e44008816b0c66004c0028b9317322e3c50d90d3173a198402f8b7d172e0c443a1828b1bd21aac0ed85111f260712008d0dd000a2e4c00880350f5e0fbc32f80371085004600380011736004c0028b931732005458783fd171e286c331808105ea029c3fe854f0a96271c4e68d0b19aa206c7448b2900be0fb45cb801717220044188874304560a2c070802914ca2d5c283801d0091005e2a78b9b000a2e4c946801f1e8900460028b9315e60fb45cd8015161e2e4400890bf044611e45ca4005973629ac86e8005172e054c0704005800e00040098b99002a2c3c1fe8b8f0ff6271c4e689cf195a3a244c0801716d6075c12580050ac200c433a867d0ef21dec0b8811b036900160038b9900022e3c00a8b0f002e2dac01080130ff6271c65681d71032092c4e68c4711d227141ba8a1b000a03cc57988f1003216842cf8309141209ac44c91d50071006650d8007173200045c7802100261fec4e3824b012632b481589cf130227346238d0f0d8a01c40ad830b00320b4c21e80c880430e9c3a5815a800b001c5cc8015161e004c00087fb138e2e3c00b8b6b10322e544a78b9121ba0fb40eb8cad0b3e168408d822b0496273c4c089cd188e250c7448d0f0d8a0ff450d80d71112234c02280050072079c21d843d061603241c78387070a1dbc7b0806b02663d9c394400581ae24d4049800504261194146848720ee09bc6ee40198ef209ba00bc015161e001c5cc801300021fec4e38cd5139e260400b822b004200943bd8779139a3a241fe8b8f00660e9c413882900322e4401d85610fa219f433a82e702e2013201dc22b00022e3c50d828d1bba07a45ab40198026001c5cc80010ff6271c68580188067005458780071732004c00087fb138e33544e78981002e08ac01080250b3627146ac89cd1d12343c68583fd171e286c63e830b006620b430880f10ac619b45ab81e91722415435580ad01ae171c49a883116f900ce3bc80071732004c00087fb139e26045c78a1b0e921d2c412809304dd0096003800100262e645c7828b0c260ea43df803a8043005c115800717320054587801300021fec4e78981138a2ffc4e68e89138e343c66a83fd171e00840188033004a0a2c30983a90f8a00ee5f28c7c80670e9c25a40318ac241fa012c0131436095c146402180022e3c3e490770e661d0c5ab821f1721005e1ba8af3000e2e6400987fb138a2ffc1fe8211064a0ca40ba80671135005600b8b97002a086a00cc0210d5500561d88b9b000e2e6400987fd138a35644e38d0b02fa2e540008b8f00322dac0eb80151b063fc40558b7d063a0a3c0e78cf3172100561d8801517262e6c0038b9900261ff44e78981139a23a40008b8f14362dac0eb8d8301560c7418c81cf06b20d5c56a8af300c6084411b8c8b05b60b8407e809a802f43740be8b9502a6086a00ac17d172a00545cb879121ba18b44298255247e2a9200ad0dd0002006c0eb8b9b000e2e6400987fd139e26044e28d5917fe05f45ca8b8f002e00941028da51e1618cc03b8e23002a2d5a012cb9b000e2e6400987fd138e32b400d8b6b0002005c0c080ab16fa05f45ca87a300da27146ac84790db612047d88e07024a18cc06c801506b23c2c75b85eb248e107c79940178002006c0eb817d172a2e6c0038b9900261ff44e78981138a2ffc5c7801716ae388c3198f0b07e236941f78205055e003a00dc17d172a006603c90dd0032006c5c9800717322e6c00987fd004727145ff89c71a1e2e6c009800717320f2410d83ed16824e6c1928af3040a20cc0e781eb063d00660038b9900322e4400d8b931736004c3fd89cd188e271c685802321ba21243b787930d962e5c1028cf3039e20cc5354019843600640038b991ec248741c781591ece029423a80850d82379c58740238436007e7b0921d030e05640a4401ba1ba086c3d180190002001c7918c6704f60fb498680590e56347c0e187df10cd004679180e08003001c5cc80251682006c58781df1652437400883470ff6271c687803d003e2b542e78b9b103247447168b950156073c0008849022e03b40d4811f10660a9a000c01b161e00945a0800717320d1c02887fb03be2ca486e8b9b00022e441d089d111020f241f983f51f7a00ea00fc01b161e001c5cc8025168200fc5108b9a8037086c00f801b000e2e640128b4115e60d4402887fb139a311c5c99321172a010c0088b9b000204d45c8401f81c22e6c008801b15e6014401f859b007a00945a080071732007c0008b91054e1e0413d80230286417c95292648047))) (q (q (ReplayFast.packedGroup 5 0x123c2b38535008100460008010801f00545c990dd14d6004c0038b9900022e3c0028b411436003c5cb88670ff602a44218841138a273c4e88b7d079218cc5ff898111023e9433b86751dee067429a818e801f003c00d8b6a801f007400b800e803b29ac86e8f4504f20fcc77940178a5a005c5be8005168200045c78013000e2e643fe89cf13023e944e28bff0f7a00545c9800d161e20647a288170a6a01bc4d8878d1f0e2bcc00e8b910eae354a00ec12f129a04fc0028b4100022e3c009800717321ff44e78981138e33546568c33222e3e2c048819d012d005e009800717321ff400a8b9321ba3d1432f925700460a9a00ad0dd1e8a29ac0028b410002001c5cc87a300362dac0eb8bdf138e32b400a801d015206e400b8866803b00540038b9921ba00145a0800100362dac5ef89c7195a075c7a287a30d8a29ac0db8e7d001e005c5cb886700563adc1218b910dd209c200bc59f089e091c5ab8c3317221b8c83a4015800e2e6486e8005168200045c7801b16d62f7c4e78981138a35644e38cad03ae3d143d18a6b187e0fd404784010c66219c33a809f090206b47aa8b56801b000400680118036075a006c0071732004c0008b8f000a2d043fe89cf130227145ff89cd188e271c66a83a1198a437440c8f45102e286c50c87330526003400a801716ae007400f8aa5002218cc045802117263c2c06383c90a92431c1028478804314d4084806f12e626c43228d510f1a1d2409b4011801a00145a08007173200045c780130ffa271c66a8a190e66005400b8b57003a0e8466282931a1e0c344e78981138a2ffc40c881714363f0c84582831c5e098429a8010803f00340028b41000e2e640008b8f00261ff44e38cd514321ccc00a801716ae00741d08d0f061a273c4c089c51ab232b486e881914d6205c61f8b7d003e18cc7e1908b0cea16cc6c381ad0021007e86e8a6b187e2df41fa816b138a2ffc4e68c4710323d1440b8013000a2d0400080071e16211c5c988670a6a1ef403784931aa100760038b99002600045c787fd139e260486e8a6b0a5a15640078675187e18d45be400d800a2d041d08013000e2e640008b8f198a1ff44e38cd514320a4c4e88881139e26044e68c471a1e43747a2876f0f461e4c08b8b93172e05ac3a1800b01921b2c00684cd025e233c10881e6802f00145a083a10026001c5cc8001171e33143fe89c719aa286414987331a1e0c344e88881138a2ffc65690dd14d6286c00a801707920fd49398277080a328c552819704ae431c810852d001a069c0978f9e802f00145a080071732000400987fd138e335450c8733002a43747a2801716fa) (ReplayFast.packedGroup 4 0x181417c8006801700bc9ad4007800e000c97b800502760b6414b8595027a002c40b87f9139a37ac62381cf10663d8c10280731a4a08cc5df400b800e000c97b800502760b6414b858f0b121dbc2ca813d17aa01d45bd8b8d16a21fe48209293138e27344e28129039e342c66a8e8917fe218c0de80471cae14b40594007976a205c191400580064bdc180800500064bdc0058817001a003c00192f70016205c006838f00f648741e48006801b000c03a400b8006003400292f70016003e1dc820300f50036002800325ee485c27c8c6700f5002e1c78003005a01ec003c00325ee09ec003400580064bdc00284f909fa1c9c1c6838b079202741c7918d000f00bc3c2800300f6002c5e88b1d000e1ff2005c02f0f0a205c1558b51163e2f7c003c9c5198a2ffc60d400580064bdc002860700f609ec39780530501001600192f700ba01ea000cb9b002a2e4c53590dd1e8a004c0038b9900022e3c0028b4114360044006876f0f26045c5cb886707ea1fec42289c7139a27144e789d10c66013c4368cd51d12311c6ac898111022df41c7882d1cae002c00c400d802200545c98a6b001a2c3c86e8f450026001c5cc8001171e00145a0800f02d630fc1fa8b7d011e210c3fe863310da219c4e289cf231a1ef45ff8d591302141c6c385b30cea)) (q (ReplayFast.packedGroup 1 0x4ec2ca813d04f6001c3988ef31a56308c27e809d07f1001e002800325ee165409e8007001218148c8400780064bdc002813b05b2002c2ca813d04f6) (ReplayFast.packedGroup 0 0x4e000400192f7000a)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  intro h27 h44 h45 h52 h58 h59 h61 h64 h91 h105 h122 h123 h125 h126
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z896,Z3906,Z896,Z896⟩,Z1590,(R u105 Z2315 105)⟩,⟨⟨(R u71 Z313 71),Z3339,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1054 u69 69),Z3977,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1746,Z2464⟩,⟨⟨(R Z551 u44 44),Z3568,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1213,(R Z4046 u126 126),Z1213,Z1213⟩,(R Z1900 u69 69),Z2689⟩,⟨⟨(R u71 Z721 71),Z3762,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1462,Z4125,Z1462,Z1462⟩,Z2061,Z2817⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u61 (R u57 Z3123 57) 61),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z937,Z3924,Z937,Z937⟩,Z1626,Z2359⟩,⟨⟨(R u65 Z399 65),Z3386,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1097 70),Z3996,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1784,Z2485⟩,⟨⟨Z577,Z3614,Z577,Z577⟩,⟨(R u27 Z1330 27),Z4077,(R u27 Z1330 27),(R u27 Z1330 27)⟩,(R u70 Z1946 70),Z2729⟩,⟨⟨Z760,Z3805,Z760,Z760⟩,⟨Z1494,Z4141,Z1494,Z1494⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2841⟩⟩,⟨⟨⟨Z141,(R (R Z3258 u123 123) u125 125),Z141,Z141⟩,⟨Z982,Z3941,Z982,Z982⟩,(R (R Z1661 u41 41) u49 49),Z2401⟩,⟨⟨Z443,Z3469,Z443,Z443⟩,⟨(R u71 Z1139 71),(R Z4012 u126 126),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z628 u69 69),Z3654,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u27 Z1385 27),(R Z4093 u45 45),(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u71 Z1988 71),Z2761⟩,⟨⟨(R u1 Z795 1),Z3832,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1530 u126 126),Z4157,(R Z1530 u126 126),(R Z1530 u126 126)⟩,(R u105 Z2211 105),Z2863⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3312 u126 126),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1002,Z3960,Z1002,Z1002⟩,Z1710,Z2427⟩,⟨⟨Z481,Z3506,Z481,Z481⟩,⟨Z1176,Z4029,Z1176,Z1176⟩,Z1847,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z674 70),Z3718,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1417,Z4109,Z1417,Z1417⟩,Z2025,Z2791⟩,⟨⟨Z860,Z3877,Z860,Z860⟩,(R u27 Z1547 27),Z2265,Z2897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3098,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z900 27),Z3912,(R u27 Z900 27),(R u27 Z900 27)⟩,(R Z1611 u64 64),Z2329⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3353,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1065 6),Z3982,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1754,Z2468⟩,⟨⟨Z555,Z3574,Z555,Z555⟩,⟨Z1286,Z4051,Z1286,Z1286⟩,(R u6 Z1912 6),Z2693⟩,⟨⟨(R u71 Z729 71),Z3776,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1478 u125 125),Z4129,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u121 (R u105 Z2096 105) 121),Z2828⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u61 Z3168 61),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z950 u91 91),Z3928,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1630,(R Z2376 u126 126)⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3412,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R u70 Z1103 70),Z4000,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1795,Z2560⟩,⟨⟨Z586,Z3618,Z586,Z586⟩,⟨(R (R u27 (R Z1346 u25 25) 27) u59 59),(R Z4081 u45 45),(R (R u27 (R Z1346 u25 25) 27) u59 59),(R (R u27 (R Z1346 u25 25) 27) u59 59)⟩,(R u70 Z1951 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z772,Z3817,Z772,Z772⟩,⟨Z1500,(R Z4145 u126 126),Z1500,Z1500⟩,(R u105 Z2145 105),Z2846⟩⟩,⟨⟨⟨Z164,(R (R Z3263 u123 123) u125 125),Z164,Z164⟩,⟨Z988,Z3946,Z988,Z988⟩,(R u65 Z1679 65),Z2410⟩,⟨⟨Z459,Z3477,Z459,Z459⟩,⟨(R u71 Z1148 71),Z4016,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1830,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨(R u6 Z644 6),Z3670,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1389,Z4097,Z1389,Z1389⟩,(R u71 Z1997 71),Z2767⟩,⟨⟨(R u65 Z824 65),Z3860,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1534,Z4161,Z1534,Z1534⟩,Z2252,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3317,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1025 u5 5),Z3965,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1722,Z2433⟩,⟨⟨Z501,Z3512,Z501,Z501⟩,⟨Z1186,Z4034,Z1186,Z1186⟩,Z1851,Z2677⟩,⟨⟨Z682,Z3724,Z682,Z682⟩,⟨Z1421,Z4113,Z1421,Z1421⟩,Z2035,(R Z2803 u126 126)⟩,⟨⟨Z872,Z3881,Z872,Z872⟩,Z1562,Z2269,Z2904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3102 u122 122) u123 123),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z907 27),Z3916,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1615,Z2343⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3373,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1074 6),Z3988,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1768,Z2474⟩,⟨⟨Z564,Z3579,Z564,Z564⟩,⟨(R Z1295 u58 58),Z4055,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1923 6),Z2697⟩,⟨⟨Z739,Z3783,Z739,Z739⟩,⟨Z1482,(R Z4133 u45 45),Z1482,Z1482⟩,(R u121 (R u105 Z2104 105) 121),Z2833⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u61 Z3226 61),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z957,Z3932,Z957,Z957⟩,Z1635,(R Z2381 u126 126)⟩,⟨⟨Z427,Z3432,Z427,Z427⟩,⟨(R u7 Z1116 7),Z4004,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1800,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z610,Z3632,Z610,Z610⟩,⟨(R u27 Z1377 27),Z4085,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u7 Z1967 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z781,Z3824,Z781,Z781⟩,⟨Z1508,Z4149,Z1508,Z1508⟩,Z2188,Z2853⟩⟩,⟨⟨⟨Z190,Z3298,Z190,Z190⟩,⟨Z993,Z3952,Z993,Z993⟩,Z1695,Z2414⟩,⟨⟨Z468,Z3489,Z468,Z468⟩,⟨(R u71 Z1155 71),Z4021,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1836,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u6 Z651 6),Z3696,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1393,Z4101,Z1393,Z1393⟩,(R u71 Z2003 71),Z2776⟩,⟨⟨Z846,Z3864,Z846,Z846⟩,⟨Z1538,(R Z4165 u126 126),Z1538,Z1538⟩,Z2257,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3321,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1037,Z3969,Z1037,Z1037⟩,Z1731,Z2444⟩,⟨⟨(R Z524 u91 91),Z3524,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1196,Z4038,Z1196,Z1196⟩,Z1880,Z2681⟩,⟨⟨(R u7 Z695 7),Z3750,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1425 u91 91),Z4117,(R Z1425 u91 91),(R Z1425 u91 91)⟩,Z2043,Z2807⟩,⟨⟨Z878,Z3897,Z878,Z878⟩,Z1570,Z2273,Z2909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u61 (R u57 Z3110 57) 61),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z921,Z3920,Z921,Z921⟩,Z1620,(R Z2351 u45 45)⟩,⟨⟨(R u1 Z370 1),Z3380,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1089 70),Z3992,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1775,Z2481⟩,⟨⟨Z572,Z3608,Z572,Z572⟩,⟨(R (R Z1318 u89 89) u122 122),Z4059,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1938 70),(R u61 Z2702 61)⟩,⟨⟨Z751,Z3789,Z751,Z751⟩,⟨Z1487,(R Z4137 u45 45),Z1487,Z1487⟩,(R u105 Z2112 105),Z2837⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3245,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z975 u52 52),(R Z3936 u126 126),(R Z975 u52 52),(R Z975 u52 52)⟩,Z1639,Z2389⟩,⟨⟨Z434,Z3437,Z434,Z434⟩,⟨(R u7 Z1127 7),Z4008,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1820 u44 44) u52 52),Z2586⟩,⟨⟨Z619,Z3642,Z619,Z619⟩,⟨(R u27 Z1381 27),Z4089,(R u27 Z1381 27),(R u27 Z1381 27)⟩,(R u7 Z1976 7),Z2757⟩,⟨⟨Z789,Z3828,Z789,Z789⟩,⟨Z1513,Z4153,Z1513,Z1513⟩,(R (R Z2195 u44 44) u59 59),Z2857⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3308,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z998,Z3956,Z998,Z998⟩,Z1701,Z2420⟩,⟨⟨Z474,Z3498,Z474,Z474⟩,⟨Z1168,Z4025,Z1168,Z1168⟩,Z1841,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z667 70),Z3712,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1413,Z4105,Z1413,Z1413⟩,Z2016,Z2782⟩,⟨⟨Z852,Z3873,Z852,Z852⟩,Z1543,Z2261,Z2890⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3331,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1045,Z3973,Z1045,Z1045⟩,Z1742,(R Z2459 u64 64)⟩,⟨⟨Z528,Z3550,Z528,Z528⟩,⟨Z1204,Z4042,Z1204,Z1204⟩,Z1886,Z2685⟩,⟨⟨(R u7 Z706 7),Z3758,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u61 Z1443 61),(R Z4121 u126 126),(R u61 Z1443 61),(R u61 Z1443 61)⟩,Z2051,Z2812⟩,⟨⟨Z886,Z3902,Z886,Z886⟩,(R Z1585 u91 91),(R u105 Z2307 105),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3095,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,Z3907,Z897,Z897⟩,Z1595,Z2317⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3341,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1056 u69 69),Z3978,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1748,Z2465⟩,⟨⟨(R Z552 u44 44),Z3569,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1269,Z4047,Z1269,Z1269⟩,(R Z1901 u69 69),Z2690⟩,⟨⟨(R u71 Z723 71),Z3763,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1468,Z4126,Z1468,Z1468⟩,Z2062,Z2819⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u61 (R Z3129 u45 45) 61),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z945 u91 91),Z3925,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1627,Z2360⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3388,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u70 Z1099 70),(R Z3997 u45 45),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1786,Z2486⟩,⟨⟨Z578,Z3615,Z578,Z578⟩,⟨(R u27 Z1339 27),Z4078,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u70 Z1947 70),Z2730⟩,⟨⟨Z761,Z3810,Z761,Z761⟩,⟨Z1496,Z4142,Z1496,Z1496⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2843⟩⟩,⟨⟨⟨Z161,(R (R Z3259 u123 123) u125 125),Z161,Z161⟩,⟨Z985,Z3942,Z985,Z985⟩,(R u65 Z1670 65),(R Z2406 u45 45)⟩,⟨⟨Z450,Z3470,Z450,Z450⟩,⟨(R u71 Z1142 71),Z4013,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1826,(R Z2593 u122 122)⟩,⟨⟨(R Z630 u69 69),Z3656,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1386,Z4094,Z1386,Z1386⟩,(R u71 Z1991 71),Z2764⟩,⟨⟨(R u1 Z804 1),Z3854,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R Z1531 u126 126),Z4158,(R Z1531 u126 126),(R Z1531 u126 126)⟩,(R Z2221 u123 123),Z2869⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3313 u126 126),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1003,(R Z3961 u45 45),Z1003,Z1003⟩,Z1715,Z2429⟩,⟨⟨(R u27 Z484 27),Z3508,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1178,(R Z4030 u126 126),Z1178,Z1178⟩,Z1848,Z2674⟩,⟨⟨(R u70 Z676 70),Z3719,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1418,Z4110,Z1418,Z1418⟩,Z2028,Z2792⟩,⟨⟨Z863,Z3878,Z863,Z863⟩,(R u27 Z1552 27),Z2266,Z2898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3099 u122 122) u123 123),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z902,Z3913,Z902,Z902⟩,(R Z1612 u64 64),Z2340⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3355,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1069 6),Z3983,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1757,Z2469⟩,⟨⟨Z557,Z3575,Z557,Z557⟩,⟨(R (R Z1291 u25 25) u58 58),Z4052,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u6 Z1918 6),Z2694⟩,⟨⟨(R u71 Z730 71),Z3778,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R (R Z1479 u89 89) u125 125),(R Z4130 u126 126),(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R u121 (R u105 Z2098 105) 121),Z2829⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3178,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z951,Z3929,Z951,Z951⟩,Z1631,(R Z2378 u126 126)⟩,⟨⟨Z421,Z3413,Z421,Z421⟩,⟨Z1105,Z4001,Z1105,Z1105⟩,Z1796,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3619,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R (R u27 Z1347 27) u59 59),Z4082,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,Z1952,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z775,Z3818,Z775,Z775⟩,⟨Z1502,Z4146,Z1502,Z1502⟩,Z2161,Z2847⟩⟩,⟨⟨⟨Z187,Z3295,Z187,Z187⟩,⟨Z989,Z3947,Z989,Z989⟩,(R u105 (R u65 Z1681 65) 105),Z2411⟩,⟨⟨Z460,Z3479,Z460,Z460⟩,⟨(R u71 Z1150 71),Z4018,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1831,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨(R u6 Z647 6),Z3683,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1390,Z4098,Z1390,Z1390⟩,(R u71 Z1999 71),Z2768⟩,⟨⟨(R u65 Z830 65),Z3861,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R u27 Z1535 27),Z4162,(R u27 Z1535 27),(R u27 Z1535 27)⟩,Z2254,(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3318,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1028 u5 5),Z3966,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1725,Z2435⟩,⟨⟨Z504,Z3514,Z504,Z504⟩,⟨Z1187,Z4035,Z1187,Z1187⟩,Z1852,Z2678⟩,⟨⟨Z686,Z3743,Z686,Z686⟩,⟨(R Z1422 u91 91),(R Z4114 u45 45),(R Z1422 u91 91),(R Z1422 u91 91)⟩,Z2038,(R Z2804 u126 126)⟩,⟨⟨Z873,Z3883,Z873,Z873⟩,Z1563,Z2270,Z2906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3103 u123 123),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z911,Z3917,Z911,Z911⟩,Z1616,Z2345⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3375,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1076 6),Z3989,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1769,Z2477⟩,⟨⟨Z566,Z3591,Z566,Z566⟩,⟨Z1306,Z4056,Z1306,Z1306⟩,(R u6 Z1924 6),Z2698⟩,⟨⟨Z745,Z3784,Z745,Z745⟩,⟨Z1483,(R Z4134 u45 45),Z1483,Z1483⟩,(R u121 (R u105 Z2106 105) 121),Z2834⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u61 Z3227 61),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z968,Z3933,Z968,Z968⟩,Z1636,Z2382⟩,⟨⟨Z428,Z3433,Z428,Z428⟩,⟨(R u7 Z1118 7),Z4005,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1803,Z2579⟩,⟨⟨Z612,Z3633,Z612,Z612⟩,⟨(R u27 Z1378 27),Z4086,(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u7 Z1968 7),Z2753⟩,⟨⟨Z784,Z3825,Z784,Z784⟩,⟨Z1509,Z4150,Z1509,Z1509⟩,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2854⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3299,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z994,Z3953,Z994,Z994⟩,Z1696,Z2416⟩,⟨⟨Z469,Z3491,Z469,Z469⟩,⟨(R u71 Z1156 71),Z4022,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1837,Z2627⟩,⟨⟨(R u6 Z653 6),Z3707,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1394,Z4102,Z1394,Z1394⟩,(R u71 Z2004 71),Z2777⟩,⟨⟨Z847,Z3866,Z847,Z847⟩,⟨(R u27 Z1539 27),Z4166,(R u27 Z1539 27),(R u27 Z1539 27)⟩,Z2258,Z2886⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3323,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1039,Z3970,Z1039,Z1039⟩,Z1733,Z2450⟩,⟨⟨(R Z525 u91 91),Z3539,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1198,(R Z4039 u45 45),Z1198,Z1198⟩,Z1881,Z2682⟩,⟨⟨(R u7 Z697 7),Z3754,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1426 u91 91),Z4118,(R Z1426 u91 91),(R Z1426 u91 91)⟩,Z2045,Z2808⟩,⟨⟨Z880,Z3898,Z880,Z880⟩,Z1575,Z2275,Z2910⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u61 (R u57 Z3112 57) 61),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z925,(R Z3921 u45 45),Z925,Z925⟩,Z1621,(R Z2353 u45 45)⟩,⟨⟨(R u1 Z379 1),Z3382,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1091 70),Z3993,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1777,Z2482⟩,⟨⟨Z574,Z3610,Z574,Z574⟩,⟨(R (R Z1319 u89 89) u122 122),Z4060,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1940 70),(R u61 Z2709 61)⟩,⟨⟨Z752,Z3791,Z752,Z752⟩,⟨Z1488,(R (R Z4138 u45 45) u126 126),Z1488,Z1488⟩,Z2117,Z2838⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3246,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z976 u52 52),Z3937,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1640,Z2390⟩,⟨⟨Z437,Z3439,Z437,Z437⟩,⟨(R u7 Z1129 7),Z4009,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1821 u44 44),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z622,Z3645,Z622,Z622⟩,⟨(R u27 Z1382 27),Z4090,(R u27 Z1382 27),(R u27 Z1382 27)⟩,(R u7 Z1977 7),Z2758⟩,⟨⟨Z790,Z3829,Z790,Z790⟩,⟨Z1518,Z4154,Z1518,Z1518⟩,(R u105 Z2197 105),Z2858⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3309,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z999,Z3957,Z999,Z999⟩,Z1704,Z2422⟩,⟨⟨(R u27 Z477 27),Z3500,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1170,Z4026,Z1170,Z1170⟩,Z1842,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u70 Z668 70),Z3713,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1414,Z4106,Z1414,Z1414⟩,Z2017,Z2783⟩,⟨⟨Z854,Z3874,Z854,Z854⟩,Z1544,Z2262,Z2891⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3333,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1048,Z3974,Z1048,Z1048⟩,Z1743,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z532,Z3563,Z532,Z532⟩,⟨Z1207,Z4043,Z1207,Z1207⟩,Z1890,Z2686⟩,⟨⟨(R u71 Z714 71),Z3759,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1449 u25 25),Z4122,(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2054,Z2813⟩,⟨⟨Z889,Z3903,Z889,Z889⟩,(R Z1586 u91 91),(R u105 Z2309 105),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3096,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z898,Z3908,Z898,Z898⟩,(R Z1609 u64 64),(R u105 Z2320 105)⟩,⟨⟨Z315,Z3351,Z315,Z315⟩,⟨Z1057,Z3979,Z1057,Z1057⟩,Z1751,Z2466⟩,⟨⟨(R Z553 u44 44),Z3570,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1280,Z4049,Z1280,Z1280⟩,(R Z1904 u69 69),Z2691⟩,⟨⟨(R u71 Z726 71),Z3764,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4127,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2063,Z2823⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u61 Z3166 61),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z948 u91 91),Z3926,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1628,Z2362⟩,⟨⟨(R u65 Z405 65),Z3390,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1100 70),(R Z3998 u45 45),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1789,Z2487⟩,⟨⟨Z579,Z3616,Z579,Z579⟩,⟨(R (R u27 (R Z1344 u25 25) 27) u59 59),Z4079,(R (R u27 (R Z1344 u25 25) 27) u59 59),(R (R u27 (R Z1344 u25 25) 27) u59 59)⟩,(R u70 Z1949 70),Z2736⟩,⟨⟨Z766,Z3811,Z766,Z766⟩,⟨Z1497,Z4143,Z1497,Z1497⟩,(R (R Z2142 u41 41) u58 58),Z2844⟩⟩,⟨⟨⟨Z162,(R (R Z3260 u123 123) u125 125),Z162,Z162⟩,⟨Z986,Z3943,Z986,Z986⟩,(R u65 Z1673 65),(R Z2408 u45 45)⟩,⟨⟨Z453,Z3471,Z453,Z453⟩,⟨(R u71 Z1144 71),Z4014,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1827,Z2594⟩,⟨⟨(R Z631 u69 69),Z3658,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1387,Z4095,Z1387,Z1387⟩,(R u71 Z1993 71),Z2765⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3858,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨(R Z1532 u126 126),Z4159,(R Z1532 u126 126),(R Z1532 u126 126)⟩,Z2250,Z2875⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3314 u126 126),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1004,(R Z3962 u45 45),Z1004,Z1004⟩,Z1716,Z2430⟩,⟨⟨(R u27 Z490 27),Z3509,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1181,Z4031,Z1181,Z1181⟩,Z1849,Z2675⟩,⟨⟨(R u70 Z677 70),Z3721,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1419,(R Z4111 u126 126),Z1419,Z1419⟩,Z2033,(R Z2800 u126 126)⟩,⟨⟨Z866,Z3879,Z866,Z866⟩,(R u27 Z1553 27),Z2267,Z2901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3100 u122 122) u123 123),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z903 27),Z3914,(R u27 Z903 27),(R u27 Z903 27)⟩,(R Z1613 u64 64),Z2341⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3359,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1071 6),Z3984,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1760,Z2470⟩,⟨⟨Z560,Z3577,Z560,Z560⟩,⟨(R (R Z1292 u25 25) u58 58),Z4053,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u6 Z1920 6),Z2695⟩,⟨⟨(R u71 Z732 71),Z3780,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4131,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R u121 (R u105 Z2100 105) 121),Z2830⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3184 u58 58) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z952,Z3930,Z952,Z952⟩,Z1633,(R Z2379 u126 126)⟩,⟨⟨Z424,Z3415,Z424,Z424⟩,⟨Z1110,Z4002,Z1110,Z1110⟩,Z1798,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3620,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,⟨Z1375,Z4083,Z1375,Z1375⟩,Z1958,(R Z2750 u125 125)⟩,⟨⟨Z777,Z3820,Z777,Z777⟩,⟨Z1505,Z4147,Z1505,Z1505⟩,(R Z2169 u122 122),Z2849⟩⟩,⟨⟨⟨Z188,Z3296,Z188,Z188⟩,⟨Z990,Z3948,Z990,Z990⟩,(R u105 (R u65 Z1684 65) 105),Z2412⟩,⟨⟨Z463,Z3486,Z463,Z463⟩,⟨(R u71 Z1152 71),Z4019,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1833,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨(R u6 Z648 6),Z3689,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1391,Z4099,Z1391,Z1391⟩,(R u71 Z2000 71),Z2770⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3862,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1536,(R Z4163 u126 126),Z1536,Z1536⟩,Z2255,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3319,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1034,Z3967,Z1034,Z1034⟩,Z1727,Z2437⟩,⟨⟨Z507,Z3515,Z507,Z507⟩,⟨Z1191,Z4036,Z1191,Z1191⟩,(R (R Z1874 u5 5) u45 45),Z2679⟩,⟨⟨(R u7 Z691 7),Z3746,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1423 u91 91),Z4115,(R Z1423 u91 91),(R Z1423 u91 91)⟩,Z2040,(R Z2805 u126 126)⟩,⟨⟨Z875,Z3884,Z875,Z875⟩,Z1564,Z2271,Z2907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3104 u122 122),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z913 27),Z3918,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1617,Z2346⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3376,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1077 6),Z3990,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1773,Z2479⟩,⟨⟨Z568,Z3598,Z568,Z568⟩,⟨Z1312,Z4057,Z1312,Z1312⟩,(R u6 Z1925 6),Z2699⟩,⟨⟨Z746,Z3786,Z746,Z746⟩,⟨Z1485,(R Z4135 u45 45),Z1485,Z1485⟩,(R u121 (R u105 Z2107 105) 121),Z2835⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3231,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z972,Z3934,Z972,Z972⟩,Z1637,Z2387⟩,⟨⟨Z431,Z3434,Z431,Z431⟩,⟨(R u7 Z1120 7),Z4006,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1806,Z2580⟩,⟨⟨Z616,Z3635,Z616,Z616⟩,⟨(R u27 Z1379 27),Z4087,(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u7 Z1971 7),Z2754⟩,⟨⟨Z786,Z3826,Z786,Z786⟩,⟨Z1510,(R Z4151 u126 126),Z1510,Z1510⟩,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2855⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3300,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z996,Z3954,Z996,Z996⟩,Z1698,Z2418⟩,⟨⟨Z471,Z3495,Z471,Z471⟩,⟨Z1158,(R Z4023 u45 45),Z1158,Z1158⟩,Z1839,Z2630⟩,⟨⟨(R u70 Z661 70),Z3708,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1395,Z4103,Z1395,Z1395⟩,Z2005,Z2778⟩,⟨⟨Z849,Z3868,Z849,Z849⟩,⟨(R u27 Z1540 27),(R Z4167 u126 126),(R u27 Z1540 27),(R u27 Z1540 27)⟩,Z2259,Z2887⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3327,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1041,Z3971,Z1041,Z1041⟩,Z1736,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R Z526 u91 91),Z3545,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1200,Z4040,Z1200,Z1200⟩,Z1883,Z2683⟩,⟨⟨(R u7 Z703 7),Z3756,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1428,Z4119,Z1428,Z1428⟩,Z2048,Z2809⟩,⟨⟨Z882,Z3900,Z882,Z882⟩,Z1576,Z2304,Z2911⟩⟩⟩,⟨⟨⟨⟨Z35,(R u61 (R u57 Z3116 57) 61),Z35,Z35⟩,⟨Z928,(R Z3922 u45 45),Z928,Z928⟩,Z1622,Z2356⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3384,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u70 Z1093 70),Z3994,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1778,Z2483⟩,⟨⟨Z575,Z3611,Z575,Z575⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z4061 u126 126),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1941 70),(R u61 Z2715 61)⟩,⟨⟨Z755,Z3792,Z755,Z755⟩,⟨Z1492,(R Z4139 u45 45),Z1492,Z1492⟩,Z2135,Z2839⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3247,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z977 u52 52),Z3938,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u1 Z1644 1),Z2392⟩,⟨⟨Z440,Z3443,Z440,Z440⟩,⟨(R u7 Z1130 7),Z4010,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1823 u44 44) u52 52),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z625,Z3652,Z625,Z625⟩,⟨(R u27 Z1383 27),Z4091,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u7 Z1978 7),Z2759⟩,⟨⟨Z791,Z3830,Z791,Z791⟩,⟨Z1519,Z4155,Z1519,Z1519⟩,(R u105 Z2198 105),Z2859⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3310,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1000,Z3958,Z1000,Z1000⟩,Z1705,Z2424⟩,⟨⟨Z478,Z3501,Z478,Z478⟩,⟨Z1172,Z4027,Z1172,Z1172⟩,Z1845,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u70 Z670 70),Z3715,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1415,Z4107,Z1415,Z1415⟩,Z2019,Z2785⟩,⟨⟨Z856,Z3875,Z856,Z856⟩,(R u27 Z1545 27),Z2263,Z2894⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3335,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1051 u69 69),(R Z3975 u126 126),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1744,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z538,Z3564,Z538,Z538⟩,⟨Z1210,Z4044,Z1210,Z1210⟩,Z1892,Z2687⟩,⟨⟨(R u71 Z717 71),Z3760,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1456,(R Z4123 u45 45),Z1456,Z1456⟩,Z2059,Z2814⟩,⟨⟨Z892,Z3904,Z892,Z892⟩,Z1587,Z2311,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3097,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z899,Z3911,Z899,Z899⟩,(R Z1610 u64 64),(R Z2326 u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3352,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1060 6),Z3980,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1752,Z2467⟩,⟨⟨Z554,Z3572,Z554,Z554⟩,⟨Z1283,Z4050,Z1283,Z1283⟩,Z1905,Z2692⟩,⟨⟨(R u71 Z727 71),Z3775,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4128,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R u121 (R u105 Z2093 105) 121),Z2824⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u61 Z3167 61),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z949 u91 91),Z3927,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1629,Z2368⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3410,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u70 Z1102 70),Z3999,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1794,Z2541⟩,⟨⟨Z580,Z3617,Z580,Z580⟩,⟨(R (R u27 (R Z1345 u25 25) 27) u59 59),Z4080,(R (R u27 (R Z1345 u25 25) 27) u59 59),(R (R u27 (R Z1345 u25 25) 27) u59 59)⟩,(R u70 Z1950 70),Z2742⟩,⟨⟨Z771,Z3816,Z771,Z771⟩,⟨Z1499,Z4144,Z1499,Z1499⟩,(R (R Z2143 u44 44) u58 58),Z2845⟩⟩,⟨⟨⟨Z163,(R Z3261 u125 125),Z163,Z163⟩,⟨Z987,Z3944,Z987,Z987⟩,(R u105 (R u65 Z1675 65) 105),Z2409⟩,⟨⟨Z457,Z3472,Z457,Z457⟩,⟨(R u71 Z1146 71),Z4015,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1828,Z2613⟩,⟨⟨Z633,Z3663,Z633,Z633⟩,⟨Z1388,Z4096,Z1388,Z1388⟩,(R u71 Z1994 71),Z2766⟩,⟨⟨(R u65 Z821 65),Z3859,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1533 u126 126),(R Z4160 u126 126),(R Z1533 u126 126),(R Z1533 u126 126)⟩,Z2251,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3316 u126 126),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1011,Z3964,Z1011,Z1011⟩,Z1720,Z2431⟩,⟨⟨(R u27 Z493 27),Z3510,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1184,Z4032,Z1184,Z1184⟩,Z1850,Z2676⟩,⟨⟨(R u70 Z679 70),Z3722,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1420,Z4112,Z1420,Z1420⟩,Z2034,(R Z2801 u126 126)⟩,⟨⟨Z868,Z3880,Z868,Z868⟩,Z1558,Z2268,Z2902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3101 u122 122) u123 123),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z905,Z3915,Z905,Z905⟩,Z1614,Z2342⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3372,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1073 6),Z3987,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1763,Z2472⟩,⟨⟨Z563,Z3578,Z563,Z563⟩,⟨(R (R Z1293 u25 25) u58 58),(R Z4054 u45 45),(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u6 Z1921 6),Z2696⟩,⟨⟨Z735,Z3782,Z735,Z735⟩,⟨Z1481,(R Z4132 u45 45),Z1481,Z1481⟩,(R u121 (R u105 Z2102 105) 121),Z2832⟩⟩,⟨⟨⟨Z88,Z3211,Z88,Z88⟩,⟨Z954,Z3931,Z954,Z954⟩,Z1634,(R Z2380 u126 126)⟩,⟨⟨Z425,Z3417,Z425,Z425⟩,⟨(R u7 Z1113 7),Z4003,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1799,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨Z609,Z3629,Z609,Z609⟩,⟨(R u27 Z1376 27),Z4084,(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R u7 Z1965 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z778,Z3823,Z778,Z778⟩,⟨Z1506,Z4148,Z1506,Z1506⟩,Z2170,Z2850⟩⟩,⟨⟨⟨Z189,Z3297,Z189,Z189⟩,⟨Z992,Z3951,Z992,Z992⟩,Z1693,Z2413⟩,⟨⟨Z466,Z3488,Z466,Z466⟩,⟨(R u71 Z1153 71),Z4020,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1834,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u6 Z650 6),Z3690,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1392,(R Z4100 u126 126),Z1392,Z1392⟩,(R u71 Z2002 71),Z2771⟩,⟨⟨Z845,Z3863,Z845,Z845⟩,⟨Z1537,Z4164,Z1537,Z1537⟩,Z2256,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3320,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1035,Z3968,Z1035,Z1035⟩,Z1730,Z2439⟩,⟨⟨(R Z521 u91 91),Z3519,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1194,Z4037,Z1194,Z1194⟩,(R (R Z1876 u5 5) u45 45),Z2680⟩,⟨⟨(R u7 Z694 7),Z3749,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1424 u91 91),Z4116,(R Z1424 u91 91),(R Z1424 u91 91)⟩,Z2042,Z2806⟩,⟨⟨Z876,Z3896,Z876,Z876⟩,Z1569,Z2272,Z2908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u61 (R u57 Z3106 57) 61),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z916 27),Z3919,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1619,Z2348⟩,⟨⟨Z368,Z3378,Z368,Z368⟩,⟨(R u70 Z1086 70),Z3991,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1774,Z2480⟩,⟨⟨Z570,Z3602,Z570,Z570⟩,⟨(R (R Z1317 u89 89) u122 122),Z4058,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1935 70),Z2700⟩,⟨⟨Z749,Z3787,Z749,Z749⟩,⟨Z1486,(R Z4136 u45 45),Z1486,Z1486⟩,(R u121 (R u105 Z2109 105) 121),Z2836⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3236 u59 59) u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z973 u52 52),(R Z3935 u126 126),(R Z973 u52 52),(R Z973 u52 52)⟩,Z1638,Z2388⟩,⟨⟨Z433,Z3436,Z433,Z433⟩,⟨(R u7 Z1122 7),Z4007,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1812,Z2583⟩,⟨⟨Z618,Z3641,Z618,Z618⟩,⟨(R u27 Z1380 27),(R Z4088 u126 126),(R u27 Z1380 27),(R u27 Z1380 27)⟩,(R u7 Z1973 7),Z2755⟩,⟨⟨Z787,Z3827,Z787,Z787⟩,⟨Z1512,Z4152,Z1512,Z1512⟩,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2856⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3307,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z997,Z3955,Z997,Z997⟩,Z1699,Z2419⟩,⟨⟨Z472,Z3496,Z472,Z472⟩,⟨Z1163,Z4024,Z1163,Z1163⟩,Z1840,Z2639⟩,⟨⟨(R u70 Z664 70),Z3710,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1412,(R Z4104 u45 45),Z1412,Z1412⟩,Z2011,Z2780⟩,⟨⟨Z850,Z3871,Z850,Z850⟩,(R u27 Z1541 27),Z2260,Z2888⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3328,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1043,Z3972,Z1043,Z1043⟩,Z1741,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z527,Z3546,Z527,Z527⟩,⟨Z1202,Z4041,Z1202,Z1202⟩,Z1884,Z2684⟩,⟨⟨(R u7 Z704 7),Z3757,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u61 Z1432 61),Z4120,(R u61 Z1432 61),(R u61 Z1432 61)⟩,Z2049,Z2811⟩,⟨⟨Z884,Z3901,Z884,Z884⟩,(R Z1581 u91 91),Z2306,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u61 (R u57 Z3118 57) 61),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z931,Z3923,Z931,Z931⟩,Z1623,Z2357⟩,⟨⟨(R u65 Z396 65),Z3385,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1095 70),Z3995,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1780,Z2484⟩,⟨⟨Z576,Z3613,Z576,Z576⟩,⟨(R Z1321 u122 122),Z4062,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1944 70),(R Z2723 u49 49)⟩,⟨⟨Z758,Z3803,Z758,Z758⟩,⟨Z1493,Z4140,Z1493,Z1493⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2840⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3257,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z978,Z3940,Z978,Z978⟩,(R u1 Z1647 1),Z2399⟩,⟨⟨Z442,Z3446,Z442,Z442⟩,⟨Z1132,(R Z4011 u126 126),Z1132,Z1132⟩,(R (R Z1824 u44 44) u52 52),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z627 u69 69),Z3653,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u27 Z1384 27),Z4092,(R u27 Z1384 27),(R u27 Z1384 27)⟩,Z1979,Z2760⟩,⟨⟨Z792,Z3831,Z792,Z792⟩,⟨(R Z1529 u126 126),(R Z4156 u126 126),(R Z1529 u126 126),(R Z1529 u126 126)⟩,(R u105 Z2207 105),Z2862⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3311 u126 126),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1001,Z3959,Z1001,Z1001⟩,Z1707,Z2425⟩,⟨⟨(R u27 Z480 27),Z3505,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1174,Z4028,Z1174,Z1174⟩,Z1846,(R Z2645 u123 123)⟩,⟨⟨(R u70 Z673 70),Z3716,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1416,Z4108,Z1416,Z1416⟩,Z2022,Z2786⟩,⟨⟨Z858,Z3876,Z858,Z858⟩,(R u27 Z1546 27),Z2264,Z2896⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3337,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1053 u69 69),(R Z3976 u126 126),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1745,Z2462⟩,⟨⟨(R Z550 u44 44),Z3566,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1212,Z4045,Z1212,Z1212⟩,Z1895,Z2688⟩,⟨⟨(R u71 Z720 71),Z3761,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1457,Z4124,Z1457,Z1457⟩,Z2060,Z2815⟩,⟨⟨Z894,Z3905,Z894,Z894⟩,Z1589,(R u105 Z2313 105),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1846902 ok1846902)
