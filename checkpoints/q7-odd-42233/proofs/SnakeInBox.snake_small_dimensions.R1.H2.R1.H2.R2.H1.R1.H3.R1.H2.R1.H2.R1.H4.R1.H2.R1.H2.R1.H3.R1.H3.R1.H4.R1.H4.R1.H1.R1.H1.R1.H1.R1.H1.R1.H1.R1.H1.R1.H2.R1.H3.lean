import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1825502 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3457381) (lf 286739) (lf 286739)) (lf 3288703013) (lf 5436448837) (lf 131407546245323)) (node (node (lf 1253401) (lf 123156577386536) (lf 1253401) (lf 1253401)) (lf 417811) (lf 1531274456747122756) (lf 132507192090799)) (node (node (lf 4228112407) (lf 125358956118106) (lf 4228112407) (lf 4228112407)) (lf 35738222026781) (lf 123709890977997) (lf 3260675)) (node (lf 125906229469349) (lf 106115691323553) (lf 6913040483) (lf 3424565))) (node (node (node (lf 385055) (lf 3441009) (lf 385055) (lf 385055)) (lf 3288719403) (lf 8707854109071898132676) (lf 68726792478797)) (node (node (lf 7969822190145161576584) (lf 131953475846196) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101167217803412) (lf 122610110881991) (lf 132507192107241)) (node (node (lf 53330676293663) (lf 138553901154406) (lf 53330676293663) (lf 53330676293663)) (lf 106115557187765) (lf 9298154428528259072156) (lf 3293453)) (node (lf 127004935774371) (lf 13624713411) (lf 13134568226422339960868) (lf 3350935))) (node (node (node (lf 1220755) (lf 3441021) (lf 1220755) (lf 1220755)) (lf 16040452267) (lf 13893198023) (lf 130307900350637)) (node (node (lf 981871590655615122) (lf 119859653066816) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953542185) (lf 1794139) (lf 15638143161)) (node (lf 1008911880453079196) (lf 7084401006900703232156) (lf 6376054815) (lf 3408153)) (node (lf 128105521160357) (lf 1026937276964839618) (lf 13208364209916567371814) (lf 3178833))) (node (node (node (lf 954848893111279762) (lf 116558433779736) (lf 954848893111279762) (lf 954848893111279762)) (lf 106114751783081) (lf 131955422773452) (lf 1957999)) (node (node (lf 14832345243) (lf 117661971955796) (lf 14832345243) (lf 14832345243)) (lf 34638576115755) (lf 53332555817037) (lf 16980476092)) (node (lf 29139809902627) (lf 106115691405487) (lf 12986944728738600517712) (lf 3162407)) (node (lf 129204361732267) (lf 58829979639883) (lf 15638257893) (lf 3391835)))) (node (node (node (node (lf 1597603) (lf 3424615) (lf 1597603) (lf 1597603)) (lf 11879686315) (lf 7315497029) (lf 130857723322570)) (node (node (lf 18143619751945) (lf 131952670539816) (lf 18143619751945) (lf 18143619751945)) (lf 33538661834789) (lf 14564368581) (lf 131407411994799)) (node (node (lf 10805829783) (lf 138553095848026) (lf 10805829783) (lf 10805829783)) (lf 68723570860085) (lf 139103053766861) (lf 3416479)) (node (lf 1026919682631049378) (lf 869299194305118384) (lf 7181492323) (lf 3359031))) (node (node (node (lf 1433759) (lf 3391859) (lf 1433759) (lf 1433759)) (lf 3154468903) (lf 6376005711) (lf 62129722662957)) (node (node (lf 50031738740763) (lf 116560715481146) (lf 50031738740763) (lf 50031738740763)) (lf 1396149973103820838) (lf 1777753) (lf 132507057856721)) (node (lf 53330676293657) (lf 103916399665325) (lf 53332690034767) (lf 3244303)) (node (lf 126455112851618) (lf 1613893) (lf 130307497435301) (lf 3522881))) (node (node (node (lf 46730922074131) (lf 3359103) (lf 46730922074131) (lf 46730922074131)) (lf 8781505959783715651750) (lf 16040714439) (lf 132507057823949)) (node (node (lf 1946378261) (lf 128655746220096) (lf 1946378261) (lf 1946378261)) (lf 106115288703145) (lf 1558297154291458074) (lf 15571026104)) (node (lf 2885984291) (lf 4362592315) (lf 123710025162959) (lf 3162395)) (node (lf 8560081976655523119240) (lf 56630687883331) (lf 128108608413863) (lf 3391829))) (node (node (node (lf 1677910035) (lf 125354526933016) (lf 1677910035) (lf 1677910035)) (lf 132503030833321) (lf 1745091) (lf 62129856897103)) (node (node (lf 12684861589) (lf 126458065109076) (lf 12684861589) (lf 12684861589)) (lf 11584825526706189451290) (lf 51133398294557) (lf 7449862207)) (node (lf 55528357437477) (lf 105565935485086) (lf 123710025212065) (lf 3375401)) (node (lf 102816082649251) (lf 120410416455883) (lf 15638257833) (lf 3342685)))) (node (node (node (node (lf 1245321) (lf 3391851) (lf 1245321) (lf 1245321)) (lf 11879686309) (lf 14832738507) (lf 130857655943338)) (node (node (lf 84628054252200188107194376) (lf 1474612) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 11363446580124630417428) (lf 1761367) (lf 1080995317645164718)) (node (node (lf 12819095707) (lf 131956428636256) (lf 12819095707) (lf 12819095707)) (lf 35738221977629) (lf 123709890928797) (lf 3547567)) (node (lf 56627600613411) (lf 869298094524989600) (lf 7181459491) (lf 3506487))) (node (node (node (lf 1204243) (lf 3539315) (lf 1204243) (lf 1204243)) (lf 7449468967) (lf 7449731147) (lf 68726792429613)) (node (node (lf 102815008792731) (lf 125356808634426) (lf 102815008792731) (lf 102815008792731)) (lf 1396149972701069334) (lf 53332287332377) (lf 1085498367919587536)) (node (lf 106113677910169) (lf 139100906021021) (lf 6510338135) (lf 3178773)) (node (lf 26940786663461) (lf 1459212463857246274) (lf 129757741613220) (lf 3162439))) (node (node (node (lf 46732801187861) (lf 3473791) (lf 46732801187861) (lf 46732801187861)) (lf 62126769446959) (lf 62128917192783) (lf 139104127590605)) (node (node (lf 4093911069) (lf 1753174) (lf 4093911069) (lf 4093911069)) (lf 12416622745) (lf 14832853147) (lf 68726792364093)) (node (lf 6644097059) (lf 532543) (lf 1008928926708973774) (lf 3178785)) (node (lf 1400875) (lf 127007486173379) (lf 1071984270166769830) (lf 3539285))) (node (node (node (lf 5838659603) (lf 138548666662936) (lf 5838659603) (lf 5838659603)) (lf 1080961229026328744) (lf 1761427) (lf 7449960551)) (node (node (lf 1302559) (lf 119861129461846) (lf 1302559) (lf 1302559)) (lf 104466222637226) (lf 68725987057749) (lf 210014103650366)) (node (lf 10773348923201055662114) (lf 11806208975238779568160) (lf 123709890961569) (lf 3162411)) (node (lf 837765199746654370) (lf 129207314768067) (lf 1080992019110461608) (lf 3408225)))) (node (node (node (node (lf 1417373) (lf 3285391) (lf 1417373) (lf 1417373)) (lf 15906218149) (lf 15906513101) (lf 62129722712109)) (node (node (lf 6789122479188201341064) (lf 123157382692916) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916265447573) (lf 1540279456911376406) (lf 13577312605488510992432)) (node (node (lf 14966841503) (lf 131956697071716) (lf 14966841503) (lf 14966841503)) (lf 68723570810925) (lf 139103053717661) (lf 3178765)) (node (lf 6912532515) (lf 5033746499) (lf 55531981545509) (lf 3440955))) (node (node (node (lf 1812127763) (lf 3219847) (lf 1812127763) (lf 1812127763)) (lf 12819243183) (lf 14027448523) (lf 132507057873101)) (node (node (lf 120407194820755) (lf 138550948364346) (lf 120407194820755) (lf 120407194820755)) (lf 3825639449) (lf 15101272277) (lf 1085498367650955440)) (node (lf 123708011454621) (lf 139101174472877) (lf 6376087639) (lf 3211543)) (node (lf 89464347826477860678565896) (lf 125908377247941) (lf 61029942616103) (lf 3195211))) (node (node (node (lf 117110136283283) (lf 98966247473176) (lf 117110136283283) (lf 117110136283283)) (lf 62126769446953) (lf 123709085573325) (lf 8855504637150434525356)) (node (node (lf 6241624093) (lf 1884262) (lf 6241624093) (lf 6241624093)) (lf 864792845361676440) (lf 14698504347) (lf 1711436585126035516)) (node (lf 11476967587) (lf 4228341807) (lf 1843297) (lf 3178789)) (node (lf 10994520702001000833058) (lf 126457663250626) (lf 57731273498665) (lf 3473751))) (node (node (node (lf 86871620378770) (lf 1376296) (lf 86871620378770) (lf 86871620378770)) (lf 3557187619) (lf 1744981) (lf 7449927727)) (node (node (lf 6375612447) (lf 128657222615126) (lf 6375612447) (lf 6375612447)) (lf 104466155389082) (lf 68725718556749) (lf 3187075)) (node (lf 125905692565667) (lf 106115691421873) (lf 1013431976714764448) (lf 3309867)) (node (lf 1417261) (lf 1679437) (lf 61030076801067) (lf 3539297))))) (node (node (node (node (node (lf 141841429446674) (lf 3539301) (lf 141841429446674) (lf 141841429446674)) (lf 7315267629) (lf 6241787981) (lf 131407546245291)) (node (node (lf 18143619768341) (lf 125355600674856) (lf 18143619768341) (lf 18143619768341)) (lf 3959840803) (lf 1531274456747122708) (lf 132507192058063)) (node (node (lf 6375596055) (lf 126458467762266) (lf 6375596055) (lf 6375596055)) (lf 68723839311931) (lf 139103322218715) (lf 3293443)) (node (lf 125906229502117) (lf 106115557171377) (lf 7181475939) (lf 3473717))) (node (node (node (lf 647199) (lf 3457393) (lf 647199) (lf 647199)) (lf 3288719399) (lf 1695823) (lf 68726792478765)) (node (node (lf 7969822190145161560200) (lf 138550545711156) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103366241058964) (lf 119311441649815) (lf 132507192107217)) (node (node (lf 35736342732825) (lf 131957099724906) (lf 35736342732825) (lf 35736342732825)) (lf 106115557187757) (lf 9298167940976408625308) (lf 3326221)) (node (lf 127005338443943) (lf 13624729795) (lf 130307766132933) (lf 3375425))) (node (node (node (lf 1269907) (lf 3473789) (lf 1269907) (lf 1269907)) (lf 12819226791) (lf 14966972619) (lf 139104127639757)) (node (node (lf 981886983818403986) (lf 123158187999296) (lf 981886983818403986) (lf 981886983818403986)) (lf 35737953542169) (lf 52233044189259) (lf 1900760)) (node (lf 1008911880453062808) (lf 9298023808194401632412) (lf 105784551419033653416149022) (lf 3424537)) (node (lf 128104447385737) (lf 125358554316997) (lf 13208364209916567142438) (lf 3211601))) (node (node (node (lf 954862087250813074) (lf 117657945423896) (lf 954862087250813074) (lf 954862087250813074)) (lf 132503030849705) (lf 131956429430990) (lf 62129856929895)) (node (node (lf 10805813397) (lf 119860995244116) (lf 10805813397) (lf 10805813397)) (lf 34638576115739) (lf 68725987057755) (lf 16980345020)) (node (lf 55528088969251) (lf 106115691405471) (lf 12986944728738600517664) (lf 3211559)) (node (lf 102815948431523) (lf 58829979607107) (lf 128108608659625) (lf 3440987)))) (node (node (node (node (lf 13020446866) (lf 3457383) (lf 13020446866) (lf 13020446866)) (lf 11611234469) (lf 7315628109) (lf 130857723322538)) (node (node (lf 48930482233365) (lf 138549740404776) (lf 48930482233365) (lf 48930482233365)) (lf 33538661834773) (lf 14832803989) (lf 1080995317913796814)) (node (node (lf 12819112095) (lf 125359358771296) (lf 12819112095) (lf 12819112095)) (lf 68723570860077) (lf 139103053766813) (lf 3449251)) (node (lf 1026919682631073957) (lf 869299194305118368) (lf 6913024067) (lf 3408183))) (node (node (node (lf 1695903) (lf 3424627) (lf 1695903) (lf 1695903)) (lf 4228243499) (lf 7449747535) (lf 68727060930637)) (node (node (lf 50031738707987) (lf 117660227125306) (lf 50031738707987) (lf 50031738707987)) (lf 1396149973103820822) (lf 53332287348821) (lf 132507057856689)) (node (lf 10625612834976808796184) (lf 103916399665309) (lf 6510338139) (lf 3260687)) (node (lf 126455515512999) (lf 46734412128323) (lf 129757943210180) (lf 3547567))) (node (node (node (lf 46732801122323) (lf 3383707) (lf 46732801122323) (lf 46732801122323)) (lf 1450033) (lf 16040845519) (lf 132507057823917)) (node (node (lf 4093878299) (lf 131954281152576) (lf 4093878299) (lf 4093878299)) (lf 12953526453) (lf 1558297154224209946) (lf 15571026104)) (node (lf 6644080675) (lf 4362592315) (lf 123710025162911) (lf 3195163)) (node (lf 8560118005452542083208) (lf 56630687948871) (lf 130857454854342) (lf 3424597))) (node (node (node (lf 47830433718291) (lf 126454038577176) (lf 47830433718291) (lf 47830433718291)) (lf 132504104607917) (lf 1745043) (lf 62129856897071)) (node (node (lf 14832345237) (lf 128657088397396) (lf 14832345237) (lf 14832345237)) (lf 105016045559963) (lf 68725718605901) (lf 25636487262)) (node (lf 55528894308389) (lf 105015844126878) (lf 123710025179345) (lf 3408169)) (node (lf 129204361715875) (lf 120410282221763) (lf 16175145189) (lf 3318163)))) (node (node (node (node (lf 1376393) (lf 3441003) (lf 1376393) (lf 1376393)) (lf 12685025453) (lf 15906480331) (lf 1941613)) (node (node (lf 101715631349909) (lf 116560312827956) (lf 101715631349909) (lf 101715631349909)) (lf 11363464594523139899412) (lf 48934106488855) (lf 1076488969238724782)) (node (node (lf 14966579355) (lf 138553498501216) (lf 14966579355) (lf 14966579355)) (lf 68723839311925) (lf 139103322218701) (lf 3383707)) (node (lf 3154452519) (lf 4765294659) (lf 1876069) (lf 3522871))) (node (node (node (lf 1543675923) (lf 3252619) (lf 1543675923) (lf 1543675923)) (lf 7449600047) (lf 6375989319) (lf 110016382146554406048989228)) (node (node (lf 120407194837147) (lf 126456320278586) (lf 120407194837147) (lf 120407194837147)) (lf 1515577) (lf 14564384981) (lf 1085498367919587504)) (node (lf 123705863954585) (lf 106115557138605) (lf 53332690001951) (lf 3227925)) (node (lf 57727112241189) (lf 1459221259950268482) (lf 1062977070777794724) (lf 3227975))) (node (node (node (lf 10182836931263069331474) (lf 3506559) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 35737416605737) (lf 62128917192781) (lf 139104127590573)) (node (node (lf 6241394717) (lf 1785946) (lf 6241394717) (lf 6241394717)) (lf 12953526441) (lf 121510733373595) (lf 208915598770268)) (node (lf 6644129827) (lf 4362592303) (lf 1008928926708973726) (lf 3211553)) (node (lf 58827831877675) (lf 127008023044291) (lf 130857387475110) (lf 3359063))) (node (node (node (lf 5838725143) (lf 98967321215016) (lf 5838725143) (lf 5838725143)) (lf 1080969475564880044) (lf 1794243) (lf 7449960527)) (node (node (lf 2214846491) (lf 123159664394326) (lf 2214846491) (lf 2214846491)) (lf 104466222637210) (lf 53332555767837) (lf 210014103650366)) (node (lf 99517145063587) (lf 11806208975238511067168) (lf 123709622460577) (lf 3195179)) (node (lf 1053937981860438178) (lf 981897982156300482) (lf 1925227) (lf 3440993)))) (node (node (node (node (lf 1679517) (lf 3309935) (lf 1679517) (lf 1679517)) (lf 15906349229) (lf 14832738501) (lf 68726792478821)) (node (node (lf 7969714099905612644488) (lf 125356405981236) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101716973625493) (lf 12617996333166656798742) (lf 13577312605488510795824)) (node (node (lf 8191210140627843104918) (lf 138553766936676) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810909) (lf 9298167940976811344076) (lf 3195149)) (node (lf 6912598055) (lf 6644359235) (lf 13134568226422340206660) (lf 3522875))) (node (node (node (lf 3422773267) (lf 3375485) (lf 3422773267) (lf 3422773267)) (lf 16040468655) (lf 14027448519) (lf 132507057873069)) (node (node (lf 120409073901723) (lf 1572928) (lf 120409073901723) (lf 120409073901723)) (lf 4362543145) (lf 14564368537) (lf 1085497268139327664)) (node (lf 123708011454617) (lf 139101174472861) (lf 6376087631) (lf 3227927)) (node (lf 101716168335525) (lf 116561924366530) (lf 61029808365639) (lf 3244363))) (node (node (node (lf 99516339658901) (lf 102264782405656) (lf 99516339658901) (lf 99516339658901)) (lf 11215908654132681343016) (lf 132506252353743) (lf 9298240007368015970476)) (node (node (lf 10805813403) (lf 1917034) (lf 10805813403) (lf 10805813403)) (lf 1531963) (lf 999920078253801626) (lf 1711436585126035516)) (node (lf 11476983971) (lf 4228341791) (lf 53332690051153) (lf 3195173)) (node (lf 10994736874783114616866) (lf 126458200121538) (lf 62129454243881) (lf 3490135))) (node (node (node (lf 963857191877664914) (lf 116559507521576) (lf 963857191877664914) (lf 963857191877664914)) (lf 3557187603) (lf 51133264076821) (lf 110620845065368920025317422)) (node (node (lf 2080595991) (lf 131955757547606) (lf 2080595991) (lf 2080595991)) (lf 1548349) (lf 68725718556701) (lf 3195139)) (node (lf 125906229436579) (lf 106115691421857) (lf 1013431976714698912) (lf 3211569)) (node (lf 3288703019) (lf 5436448843) (lf 13355938164705535475786) (lf 3375461))))) (node (node (node (node (node (lf 1335443) (lf 3359079) (lf 1335443) (lf 1335443)) (lf 4094009381) (lf 7315529805) (lf 130307900137643)) (node (node (lf 13745439023113) (lf 126455112319016) (lf 13745439023113) (lf 13745439023113)) (lf 3959840787) (lf 1531272257522401300) (lf 132507192058031)) (node (node (lf 6375858207) (lf 128657491050586) (lf 6375858207) (lf 6375858207)) (lf 33539064504365) (lf 123709890977949) (lf 3326211)) (node (lf 810742502202319010) (lf 106115557171361) (lf 6778806339) (lf 3506485))) (node (node (node (lf 647215) (lf 3482023) (lf 647215) (lf 647215)) (lf 4228259887) (lf 5436465227) (lf 68727060930661)) (node (node (lf 1269787) (lf 105565599039546) (lf 1269787) (lf 1269787)) (lf 846777897163456660) (lf 14967038151) (lf 132507192107185)) (node (node (lf 53328528777241) (lf 138554169589866) (lf 53328528777241) (lf 53328528777241)) (lf 106115557187741) (lf 1826911) (lf 3162383)) (node (lf 127005338427555) (lf 1630403) (lf 130307766132901) (lf 3408193))) (node (node (node (lf 1220629) (lf 3506557) (lf 1220629) (lf 1220629)) (lf 16040452263) (lf 16040714443) (lf 139104127639725)) (node (node (lf 1286173) (lf 125357211287616) (lf 1286173) (lf 1286173)) (lf 31339638497305) (lf 52233044189211) (lf 1900728)) (node (lf 1335331) (lf 9298023808193998979228) (lf 123710025195727) (lf 3490073)) (node (lf 128104984289417) (lf 1630279) (lf 131407277777095) (lf 3342673))) (node (node (node (lf 954862087519248530) (lf 119856968712216) (lf 954862087519248530) (lf 954862087519248530)) (lf 132504104607919) (lf 1761493) (lf 7584211051)) (node (node (lf 12684894365) (lf 123159530176596) (lf 12684894365) (lf 12684894365)) (lf 11584834534455804051498) (lf 53332555816989) (lf 139104060407996)) (node (lf 55528894275619) (lf 105565935583406) (lf 12986944728738600452128) (lf 3227943)) (node (lf 129204227498147) (lf 12175256455500821782594) (lf 16175145191) (lf 3490139)))) (node (node (node (node (lf 17717067785) (lf 3539303) (lf 17717067785) (lf 17717067785)) (lf 12684992683) (lf 14027432139) (lf 1071986469458493610)) (node (node (lf 84628054252200188107210772) (lf 102266661453876) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 11363464596172608782372) (lf 121510599237829) (lf 1080995317913796782)) (node (node (lf 14966595743) (lf 126458870415456) (lf 14966595743) (lf 14966595743)) (lf 68723570860061) (lf 123709890928845) (lf 3482023)) (node (lf 1368103) (lf 869299194305052832) (lf 6913024035) (lf 3424567))) (node (node (node (lf 1695919) (lf 3473779) (lf 1695919) (lf 1695919)) (lf 7449468971) (lf 5302214727) (lf 68727060930605)) (node (node (lf 10404224882845128286226) (lf 119859250413626) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1396146674166186006) (lf 48934106603545) (lf 132507057660081)) (node (lf 10625756950164884652056) (lf 139100906021045) (lf 53332690034719) (lf 3293455)) (node (lf 126455515504802) (lf 55531042021443) (lf 129757943210148) (lf 3178821))) (node (node (node (lf 46731190542357) (lf 3408255) (lf 46731190542357) (lf 46731190542357)) (lf 35737416622121) (lf 8781650092566125297862) (lf 139104396091597)) (node (node (lf 6241361947) (lf 138551351017536) (lf 6241361947) (lf 6241361947)) (lf 101716973658265) (lf 122610379350171) (lf 15571026104)) (node (lf 2886000675) (lf 4362592303) (lf 122610245099727) (lf 3244315)) (node (lf 8560118009301034123400) (lf 1468220762757849154) (lf 130857454854310) (lf 3473749))) (node (node (node (lf 2080579607) (lf 128653061865496) (lf 2080579607) (lf 2080579607)) (lf 132504104607913) (lf 1794263) (lf 7584211023)) (node (node (lf 14832607389) (lf 131955623329876) (lf 14832607389) (lf 14832607389)) (lf 103916399583387) (lf 68725718605853) (lf 25636487230)) (node (lf 55528894341157) (lf 1581121) (lf 123710025113761) (lf 3424553)) (node (lf 129205167055019) (lf 129207314784459) (lf 15638241449) (lf 3342687)))) (node (node (node (node (lf 630829) (lf 3457387) (lf 630829) (lf 630829)) (lf 15906250925) (lf 14027432133) (lf 62129722712165)) (node (node (lf 119307817394325) (lf 117659824472116) (lf 119307817394325) (lf 119307817394325)) (lf 11363464596172608667668) (lf 1540282755513507910) (lf 1974385)) (node (node (lf 12819095703) (lf 126459138850916) (lf 12819095703) (lf 12819095703)) (lf 68723839311917) (lf 139103322218653) (lf 3178761)) (node (lf 56628003282983) (lf 5033730115) (lf 59930162520133) (lf 3359035))) (node (node (node (lf 1812111379) (lf 3449251) (lf 1812111379) (lf 1812111379)) (lf 11879702699) (lf 7449731143) (lf 132507057873125)) (node (node (lf 102814874558611) (lf 128655343566906) (lf 102814874558611) (lf 102814874558611)) (lf 4362543157) (lf 15101272279) (lf 8892402629997261095088)) (node (lf 123708011454623) (lf 106115557138589) (lf 6510338127) (lf 3277077)) (node (lf 89464347826477860678582308) (lf 125907840311491) (lf 1892455) (lf 3342663))) (node (node (node (lf 10182981046451145187346) (lf 3539327) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 62125695672361) (lf 1513262256791076940) (lf 9298240007368016167116)) (node (node (lf 4093878293) (lf 1835104) (lf 4093878293) (lf 4093878293)) (lf 12953526425) (lf 14967070923) (lf 208915598770236)) (node (lf 87650737709102135901454371) (lf 4362592287) (lf 1008928926440472734) (lf 3277089)) (node (lf 58827831894059) (lf 127008023109831) (lf 1908841) (lf 3408215))) (node (node (node (lf 10256777031044749778962) (lf 102265856147496) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 434227) (lf 1794195) (lf 7449960495)) (node (node (lf 2214846487) (lf 125358687682646) (lf 2214846487) (lf 2214846487)) (lf 855787295844155546) (lf 68725987057741) (lf 210014103650366)) (node (lf 125905424130211) (lf 11806208974138999439392) (lf 1013431976714764496) (lf 3244331)) (node (lf 1053944579064430763) (lf 1053955576194228418) (lf 59930565173291) (lf 3490145)))) (node (node (node (node (lf 1679533) (lf 3375473) (lf 1679533) (lf 1679533)) (lf 8707709976289488486564) (lf 15906480325) (lf 59930565189709)) (node (node (lf 7969822190145161576596) (lf 126455917625396) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103366442524836) (lf 1540282755446259734) (lf 13577312605488242360368)) (node (node (lf 1318945) (lf 128658296356966) (lf 1318945) (lf 1318945)) (lf 95507501207548606221221916) (lf 8265136760400524181660) (lf 3244301)) (node (lf 10847144907794660253730) (lf 6644392003) (lf 13134568226422340206628) (lf 3277117))) (node (node (node (lf 10134659219) (lf 3391869) (lf 10134659219) (lf 10134659219)) (lf 11745452199) (lf 14966989007) (lf 139104127639781)) (node (node (lf 120409073868947) (lf 116561118134336) (lf 120409073868947) (lf 120409073868947)) (lf 4362543129) (lf 15101272217) (lf 811059)) (node (lf 864779649745649816) (lf 139100905971885) (lf 6376087583) (lf 3293463)) (node (lf 101716705222823) (lf 125358017388738) (lf 61029808365607) (lf 3260747))) (node (node (node (lf 117110136316053) (lf 105563317338136) (lf 117110136316053) (lf 117110136316053)) (lf 106114751783085) (lf 132506252353741) (lf 9298226494919463764140)) (node (node (lf 10537361557) (lf 1966192) (lf 10537361557) (lf 10537361557)) (lf 34638710399019) (lf 1810525) (lf 139104127525053)) (node (lf 93469629776035) (lf 516143) (lf 53332690018337) (lf 3309861)) (node (lf 10994736881380318609451) (lf 1663051) (lf 62129454227497) (lf 3539287))) (node (node (node (lf 117657945956498) (lf 117659019165736) (lf 117657945956498) (lf 117657945956498)) (lf 483379) (lf 48933972254741) (lf 132507192090855)) (node (node (lf 4228112411) (lf 138552827412566) (lf 4228112411) (lf 4228112411)) (lf 35738222026805) (lf 105180088500219139439820828) (lf 3219847)) (node (lf 99517413531813) (lf 106115691389105) (lf 1013431976446263456) (lf 3375413)) (node (lf 3020251173) (lf 5167996997) (lf 13355938164705535475754) (lf 3391845))))) (node (node (node (node (node (lf 1597587) (lf 3408231) (lf 1597587) (lf 1597587)) (lf 7315365933) (lf 6241755205) (lf 131407411765419)) (node (node (lf 48929945346069) (lf 128654135607336) (lf 48929945346069) (lf 48929945346069)) (lf 1482805) (lf 1531274456545656852) (lf 131407411994831)) (node (node (lf 10805829787) (lf 131956025983066) (lf 10805829787) (lf 10805829787)) (lf 33539064504349) (lf 139103053766869) (lf 3350935)) (node (lf 1026915284316102818) (lf 106115288670369) (lf 6778806307) (lf 3522869))) (node (node (node (lf 148439304618014) (lf 3359091) (lf 148439304618014) (lf 148439304618014)) (lf 7449485359) (lf 5436465223) (lf 62129722662989)) (node (node (lf 50031738724379) (lf 1523770) (lf 50031738724379) (lf 50031738724379)) (lf 4228325399) (lf 999917878962077846) (lf 132507192074449)) (node (node (lf 53330676293661) (lf 138554572243056) (lf 53330676293661) (lf 53330676293661)) (lf 139101174472891) (lf 53332690034775) (lf 3211535)) (node (lf 95668787273890) (lf 1663171) (lf 128108474179749) (lf 3440961))) (node (node (node (lf 29138736029715) (lf 3539325) (lf 29138736029715) (lf 29138736029715)) (lf 16040583343) (lf 14966972615) (lf 139104396091621)) (node (node (lf 2214830107) (lf 126456722931776) (lf 2214830107) (lf 2214830107)) (lf 35737953443865) (lf 1558297154291458122) (lf 1769656)) (node (lf 2617548835) (lf 1564735) (lf 123710025195679) (lf 3522841)) (node (lf 8560118009301034123428) (lf 47834057990211) (lf 131407277777063) (lf 3375445))) (node (node (node (lf 1237015) (lf 123155503644696) (lf 1237015) (lf 1237015)) (lf 106114751766697) (lf 1794261) (lf 7584211047)) (node (node (lf 14832378013) (lf 125358553464916) (lf 14832378013) (lf 14832378013)) (lf 11584834534455804051482) (lf 68725718605909) (lf 139104060407996)) (node (lf 29140078370853) (lf 105565935583390) (lf 12986944727638820388896) (lf 3309863)) (node (lf 129205167038635) (lf 12175328513094859710530) (lf 132506789404841) (lf 3277149)))) (node (node (node (node (lf 11275534473) (lf 3359083) (lf 11275534473) (lf 11275534473)) (lf 15906218155) (lf 13758980293) (lf 129758144315562)) (node (node (lf 84628054252196339615170568) (lf 105565196386356) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 11363464596172608782356) (lf 990910679573102740) (lf 1080995317913600174)) (node (node (lf 10671579287) (lf 128657893703776) (lf 10671579287) (lf 10671579287)) (lf 35738221977645) (lf 139103322218709) (lf 3514795)) (node (lf 2751782947) (lf 869299194036617376) (lf 7181459523) (lf 3473719))) (node (node (node (lf 13825851550) (lf 3506547) (lf 13825851550) (lf 13825851550)) (lf 4228243495) (lf 6375989323) (lf 68726792429645)) (node (node (lf 10404368998033204142098) (lf 123157785346106) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1396149973103722518) (lf 53332287348761) (lf 132506789224625)) (node (lf 123705863954589) (lf 139100906021037) (lf 53332690001999) (lf 3326223)) (node (lf 1384489) (lf 55531042086981) (lf 127558718357668) (lf 3342661))) (node (node (node (lf 46732801155093) (lf 3441023) (lf 46732801155093) (lf 46732801155093)) (lf 62125695688745) (lf 1712209) (lf 139104396091565)) (node (node (lf 2214830101) (lf 1736788) (lf 2214830101) (lf 2214830101)) (lf 12416622761) (lf 14832853195) (lf 2072701)) (node (lf 3422871587) (lf 4362592287) (lf 122610245099679) (lf 3277083)) (node (lf 8560118009301034107016) (lf 1468229558850871362) (lf 127558852591782) (lf 3490133))) (node (node (node (lf 5838675991) (lf 131951596797976) (lf 5838675991) (lf 5838675991)) (lf 864788446912544936) (lf 1761475) (lf 7584210991)) (node (node (lf 8117414157133615939732) (lf 138552693194836) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911211163) (lf 53332555767885) (lf 25636356158)) (node (lf 10773132750418941878306) (lf 11806208975238779568176) (lf 123709890961617) (lf 3522857)) (node (lf 129205167022243) (lf 129207314800843) (lf 16175145129) (lf 3375457)))) (node (node (node (node (lf 147339658756124) (lf 3309933) (lf 147339658756124) (lf 147339658756124)) (lf 12684992677) (lf 14832771277) (lf 68727060930667)) (node (node (lf 119307280490633) (lf 119858847760436) (lf 119307280490633) (lf 119307280490633)) (lf 103916265447589) (lf 1540282755513507862) (lf 13577312605488510992464)) (node (node (lf 14966579351) (lf 128658162139236) (lf 14966579351) (lf 14966579351)) (lf 68723839311901) (lf 139103053717709) (lf 3211529)) (node (lf 6912548903) (lf 6644342851) (lf 59930162520101) (lf 3391803))) (node (node (node (lf 3422724115) (lf 3187075) (lf 3422724115) (lf 3422724115)) (lf 11879702695) (lf 7449862223) (lf 139104396091627)) (node (node (lf 120409073885339) (lf 131953878499386) (lf 120409073885339) (lf 120409073885339)) (lf 3825639465) (lf 14564384921) (lf 1085498367919390896)) (node (lf 123705863938201) (lf 139101174472885) (lf 6510338079) (lf 3326229)) (node (lf 89464347826474012186542088) (lf 125908377182403) (lf 61029942616135) (lf 3162443))) (node (node (node (lf 99516071190675) (lf 92369177608216) (lf 99516071190675) (lf 99516071190675)) (lf 62126769446957) (lf 1513271052884099148) (lf 9298240007368016167084)) (node (node (lf 6241361941) (lf 1867876) (lf 6241361941) (lf 6241361941)) (lf 12416524441) (lf 14967070875) (lf 208915598639164)) (node (lf 11208532131) (lf 516155) (lf 1004422578034032798) (lf 3522851)) (node (lf 58827831861283) (lf 117661570228418) (lf 62129454243941) (lf 3424599))) (node (node (node (lf 118208171548823) (lf 105564391079976) (lf 118208171548823) (lf 118208171548823)) (lf 3959857203) (lf 981902380739608722) (lf 7449927759)) (node (node (lf 4228128799) (lf 126458199326806) (lf 4228128799) (lf 4228128799)) (lf 103366643761306) (lf 68725987057693) (lf 3162371)) (node (lf 99517413499043) (lf 106115691421881) (lf 8302034753247350751392) (lf 3260715)) (node (lf 1053944578930204834) (lf 1053962173263995074) (lf 61030076801099) (lf 3514795)))) (node (node (node (node (lf 13691617436) (lf 3408241) (lf 13691617436) (lf 13691617436)) (lf 1433647) (lf 15906611405) (lf 59930565189677)) (node (node (lf 7969822186296669536392) (lf 128654940913716) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103366442524820) (lf 14564384967) (lf 13577312604388730732592)) (node (node (lf 53328528793625) (lf 131956831289446) (lf 53328528793625) (lf 53328528793625)) (lf 95509714816837451367415836) (lf 9298167940976811344028) (lf 3260685)) (node (lf 96218610196643) (lf 13356277955) (lf 13134550210374361710628) (lf 3309885))) (node (node (node (lf 10403094675) (lf 3416479) (lf 10403094675) (lf 10403094675)) (lf 12819226795) (lf 16040730831) (lf 130307900350669)) (node (node (lf 837756402579759250) (lf 117660629778496) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825541145) (lf 1008925627905638552) (lf 24831082546)) (node (lf 1008894837821505688) (lf 139100905971869) (lf 6376054863) (lf 3375385)) (node (lf 101716705222821) (lf 125358554259650) (lf 13208364209916567371846) (lf 3342667))) (node (node (node (lf 117110136348821) (lf 1245208) (lf 117110136348821) (lf 117110136348821)) (lf 132503030849709) (lf 123159329751244) (lf 9298240007367613317292)) (node (node (lf 12684861595) (lf 2064508) (lf 12684861595) (lf 12684861595)) (lf 34638710399003) (lf 53332555817045) (lf 16980476124)) (node (lf 1351717) (lf 516127) (lf 53332689952801) (lf 3326245)) (node (lf 96218878664867) (lf 58829979623499) (lf 132506789404901) (lf 3359067))) (node (node (node (lf 117658348609682) (lf 119858042454056) (lf 117658348609682) (lf 117658348609682)) (lf 417827) (lf 51132995510293) (lf 132507192090831)) (node (node (lf 6375596059) (lf 123159932829786) (lf 6375596059) (lf 6375596059)) (lf 35738222026797) (lf 105181121531399715726917660) (lf 3227907)) (node (lf 125905692598437) (lf 106115691389089) (lf 1013430876934635680) (lf 3391797)) (node (lf 7315234859) (lf 7315497035) (lf 109411845445267746617638954) (lf 3424613))))))
set_option maxRecDepth 524288 in
private def p1825502 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a7a573c5d70b352b9636989f909011f2e41a87ca8fff20d43ff4743906a1d0a571c62513ee2b043694ae190822b7e3c682aa8f271eac3c947d9892a16fc40587d895bb2a743754adb8cc21bb256cc5e10b9926e618986d69047209441147cf8f9e26e41474ad786961bb2568c61515a12b5603782bd0fa60d4454d82aa95a70014004847695a3160c2ce4acf8d7a0aa2566c2ab12ee0aa2394c729004d27c64f885628feb1fdc3fa4acb8c2e1b4a4bec97d0bf92b0e09487d31586158a564c6130b592b1e17d86d6958b0c2436b4ac3942a1fba4a3c003128e1d42560c99910752afe34b884990922af6425881c957701740514ab994461b5a55bca230dd52ad641e87f09567198c2c485be956309d41464a1d82d626523c4ca1d0f112abe25b8a28955b06c434c499f933e009a555c4b1155304a42b14aa7809e0a42552c1970b811c260cb86bf0b821c244144aa386a2286c550c2a9153f213c3c6c8350f192a764278809906a202254dc7db0fee1e4254cc7d5107e20a250bca1709051f4e03784968e271f1c03787130fa6125a549ca93051d2a5e12c8698952b0bec1464a93942a1df2548c6650dd52a3e23a80be9413160c30a8665141216724ffc9ff0b392a3616786c49383140c37147a986962702388c7110f512a2e29886ea951313c424189f90db12a1e33885c0950b0aa40d8836e95070d241554a818c361b5253fc5e50d8925ae13e86be8df720e437d46fd8dfa0eb44b5495592aa009a53ec275055529ee027848494f30bf41b847198e32005a53bc5250af5200602784828df320042cd46f78df21bda40dc04f051d19ee013867b0e5a1fac40d4a7583a6075c26484c7014e02ac539c3e307be252a538c34b0de129be027816b058a0a423dbc8370f6d0f061d0840f078129b653589bf0c9a2732535c6e30dc214644fd4a698dae299e41d8713109224f24fec45d13f926fe19d89be94cb11b4232852094c71a140d285cc94bb2974530c5130ca21b7a52ec9d314b9297e09c85150af1297636f86e10a2a26fa52dc97907e528de1ea8a3694b3107c00f85150cb9295e20d83ba94ab00241e98a538b9629462e78685034d293e48584b511e9293646a84b511a1292e46e88790bba235a524c6850d71291652086510ca62912523ca410c9e1934522c961003e290e19d86e294831b7c370833912c128fe46c85d910f128f60848115071925862858960947704ec05049818d0a26024f2c0e7083e279251cc23b0d6128de34185ca946b184c2d54a33878a174a518c35713e928be10b801e945b0d443764a2b831a1732514c2d10d8d289e16886c4944b1b4c511c9b11075288633389e6943f14c450d4a1d90961fea50dc3510ddd28664d284948faf20d43eb4a1792da125250ac84b0fa5284e4cc87fa942311642104a0f867e0cf4507442b885210aa507c64d003d2836190829c8e5f1fb4383c0270e0e1cba505c30905cd28264ff86ea8f931f2441f87f0940f19dc3754a05817a0be2501c649003d280619b86e28edf1c443b7476d906a1db24ffc9b10ff527f632486ba93f719344f2493392661e024fcc9330f9527de33385810b7d27d629886ee93e7112435c49f193621fba4f7c243005d25a64b4884893db179436149eb8efe1e92215c42b0dd527a616586c68eff20fc3bf49e793621bb23fec83f0ff92796327801e8e8b1fdc3a249e38f12212c3d14749906e1d224f0c11906d1277e37784370dd9277601380af0e4e1d2e41c874a93b7125421a86ea93b30ee400f49d786061b5a4eac6bf0efa212c41349d38ca6007a4e8c5e9139f0b4c36249cd8a2e1b7a41ec83f1079272e25a86c2939326c43be49c789661b224e2c4b30d8d270e4a2877c8e131c2440349c18a561bba3c3c7110f0d26fe19c801e8e1f1c3c3e74801890a200441287cc937b0a444ddc7cf13731fdc3c249b7907e1f224dac2cf0d9126ce38687829363212c42449af89c61b5a3b2c8330ec926b617287958e261e524d5c2cb072126a62f086c2934f18f437049a58fae20d442749a385961b124d0c54b0af9267e39487b390661eca4cec74f0eef20643bb499b84ee0c241464999909620124cbc41b003d26562c0859c932712f436349918666007a4bcc41112f11c2e13a8849109e1c4c385877d0f461e34147837101060aaa4c7c22103b126362d785ad083a192c00f498b8b5e16b420e83ba931311244bd498783de18424c2c5830c2a17f24c1c1a10bd2173a4c0c683005d25fe33e861092fb20ec407c84b101d25ee123802e8ed306d4402884b0ed125e620986de92ef01cc03889748f1f1e3c405c825101525d60cc819b126f24dc0014973808a120a386c70d100125c603782aa92df065c154496d92d21f4a4b5c6fb000525a638987c692cf16c42d585ed03092526001816d1291259623a896388e6002a4b0c509003d257e198894092bb0cc4197801e92b7182c308821b12b3104c00f4957816e25024aac72712a7005c37e871a92a3198c2e0494f8df2012c37bc6f7000525361f8860e9297000c4a4c0170dee20dc38c4947906e1bda4a2c84b0f11250e39288370f8125063228643003d24fe19082f2927b0d5c376493b8c4a24e618986d4926f009c37d88390e4d24d6393802692671c2c420493187421822497c46f125b11c4005492b82e60a82494c0dd003d) (ReplayFast.packedGroup 6 0x23ac5e984dd0992131c05480ab0df62ef424a87db10a61bbc3758359086224d25e9c6df0dc60cec4a04bbf84ee2eac5df890b11ea240426f84ab17a226dc3ef87e10902120c26484c7072e013c02580a907fa2f4c24a842d0f630ecc3d687b10dee16341e74bd38fb6285442987ef0dde0d641a580ce8e771cec3944bd1909a2e1a5dfc8d3177e21e25e7c4bf0d8d2efe5d58bbf09522f3c47989c9096222fc5e68862979f12a425684ab10ce27244618bcd85aa1b1a5e5cb8717931f844264bbf975623445df88d4978b106c36f4bbf89be2efc3ea87f1092a125c2b0856301ea0adc213816b178a16142c38bc70f8e1f443d587870992131c57680a701560fec5d84bc78b0e16142c0848300962eea5e2c16b04ee1cb43ab86bf0fc61c3c3c384c9098e120c41a8aed014e0fec0278305178704ac5e0c7050ea92efe26f8277136e1dfc3ef87e10902120c41a84c9098e16042c285870b060ebc028804f009602a45de8495142a1fbc2b08563084a04ac1f387bd0ea92ef62168bbb879e000c3da4bb984ee26dc3bf87e105222bb42c2858700a2012c18286f70e322ede27783af09012ed62c087e0975b16145d64bb390ce033c4324bb1860a252a067c4df0ac2158c215871f0eaa04ac06380cf0992120c3e587e293930d2c41a89c90ddd2ebe3a58934975b161c49b483585fa20d25d5cba911fe14e44794ba98a5614c44784ba784fa0aa20f0c1e10c192e961a4830306dd2e8e43b85dd11952e860f78a02973f114c2288954973b017c19a829e893701bc24d4b9b822603025cccb87114d2e5e1dc85b0972b0904122815c972706942e94b9183de2d843054b8f970e216a543c589150d2e3648784e312092e265c38b889717198c2fd4b89943622925bfcb7f1246186c48c4b8786ae1bba5c2c44b0d22154e01485548aa3154c01585509707045c03f4b8185760af442b4b7f8c2e189448b4b7d9216138c4804b7b80de2192413c8270da61b54184889909c6225a5bcc271042a2a26104860a906f001441b49f7958a1b4c312889a93670c24312883f12661b52425c6091062197a416c159105920fe0b5899a9073175c442483780b20a8414f8217030d209e41386d2906b09dc160816b051920ce1a482bb06dd20c6304820f0c2120be09482c706e920b61058184905709f41a482bb032e0aa4414c9e306dd209e45784e3115920660b489948fef17644d947eb89562a223d0c5d713ed005e3d0801680071e84001475f8f421d7a39bc7a10e6d009e3f580268e071fac381473d8fd61cf238fc8190e3d1c1640c87048e03206438047bd90321ef237fc8330dfd1cee419873a8e6720cc39947b990721ee23b9c8390ee51d6e41c875a8ee320dc3b84761906e1d82396c8350e591f8641f88288fbf20fc3f04797907e1e5a395c84b0e551eae42587de82ab1eac0aa479b8f561e6a3a3c7ab0e8d1f963fb87e48fb71fdc3ed46bf90621afa3abc82f0d7d1cb641586be8e57209c35f4723905a1afa0aac75702a9009e39680268e3f1cac01340178e46005a38ec71d002d1c1638f801680071c1400147038e06000a380c70100051bfe37f800295c7175c571470b85721c2a578c58115e12c4e2eb8b12963b17b44e74a1d8bb22872506c2cb14190b261648b1c931f07ec4c74af3881e2bca5bbc5ed0d912dd60b9817d03e52dce09482c306e12dc6076852316df00741a24b6d802207340e781570359279619389e507212dae42486ec96d318dc3704b67889610f435c4b558d6610fc35d482587de1a1c3044815904a2052408c28d0f0320d43c047278a72238a38dc83f1021188e5ab8673004e1c9c41c871b16aa188c310801696cb18fc304840f0b552d8e07082f293cb1b844f286e296c318e431d801e96bf079c1784b5d87aa1132392c725004d2d6e10781f296b3103c2d84b5789ee0c6c36b4b558daa1b4c18d831909ea005a118c23304620aa25a9c35f0a6e1bba5a8c0d7051d2d3e0ac82f08e43005c3f58720969b14e424a4b4b8c2e1b525a4c4e311c52d1e2b986ba968b1acc20c86b8968704341c74b41907a1f5259fc0e7003d2cf65118aca967704e41c646fb8df6000a59cc3270dc12cde30a88ea966b00fc06e80649667056c1784b3190921a62597c4e30da52cb60378860965726943e94b2994461b52593c20b05e12c960cc858d0b812c8e33886ea9287115c4a18026964307bc1784b1f8c2e23aa58ec18114192c6e190838a963304d405d811a957b17b43624805957a201258bc6990daa2c5641e881e94070be417880df12b5195e3258a028cab195400e86568f6320dc3d84b138b02199c2e04b118bba2a5a587c27d06ae0b9a586c01b003219621b3c4dd0a0e158c293889686cb0d9c0148364961721043f984f70dae03442b14abf957e24f2584c881122222bc12c834b06dd1ad61eb843b08921ad2583c5190a2e007a582c5130a2a007a581c01b003a0d02580c4ab09012bfe150829d01d2018257ec8b50606232257dc41908bd2be615d8af784fa0d241544af58bde2a32414c8290d7d16ce2f585b2936705ac4d98a1c874f136c1d383f4953316042c1891c92d725ac54c87d28e4b20dc39249b393660a32579c3a107e92bc62df8a130b352bbe35f8a9909292bb613b828c807b0284051803d00fd2bae13a897095d3186c369469f84b2)) (q (ReplayFast.packedGroup 6 0x65c54341018ca61b8410b820d0b62182c30783b7088a296a035c3e70f6e1c62029cbab00d6164c080805311de242448988a311fa137c13b8b8717c312ac42788530f961f5c5f1872c8e6f1fd42b040cf8c7a182436f86e112f23012029c8d10b262eac0678c0717c2227c4498899112e12ac26f8b87109e213442987cb0fae1f7c3fa84830902125424b84c70992158c019839307be029c04183b300a61cdc3d74be197fe09dc6038bab181a2f844878bbb121a1b145c3884f0f1a1f5c24a83c50b9e06341598357174d303613b88e310fe1b141598c0910ca013c5c3884f0f961e0424282910752302e0af85ae98130acc13b82db05aa23045c4835705fa213c42a87810f1a1c44542ca8515d92f8613b8c0717562f845dd88da980f18f436f86e10b56106c602c0ed0a392f865d582db17c21f6c42986c30d8a12fc601c2d517112f862c98495078a2f845de85cf048a069c600c00902ae262a5f0c27711d2137c5f08b86819f2ffc067889097ff235425588ce819f033c4694bfb934a1baa067c8d504ee17ac2c98bf9019e2fec24a40cf8faa1f6c4db88530dde1bac1a58667019e23b402784df09052fee46788dd09be199c3758be1909e214c3e5872d0fea2f82067c7db142a214c3f786ef0dd60d6c1ac8667019e23b2080c06b0202237a5f5c9f516e61cd6388885483f72e1c1ab82b7032e07ea080c101112107ee54f8ba6820323545d5810103f62342366c35712dd07ee25484af11a609dc23c8beb11760d2c17e89f5109e213442a87810e5a1e5c38882e505ce054c05380ab17f62ffc36682b306de0a3c11081fb00aa1cd43bb858903b52ffe2f588dd10f22ff612c82c106dd2fae5f58bbb17f71b0c5fcc5e111b12fde16a86cc82032eac08088d097db0adc4b741018202234a399c84f109a21543c087970e220a3c1738b7306e2031c01a80f3015e0154399874c8e630d5c155410184ee11e40808bed10ee0d2c17e89f5109e213442a87810fae1cb43cb8711092a0b941738b730736054c05380ab0dee1cc402a8bf5856a0a3a5f6cbf310ae2fa65958b869777162433887e1091b2134375410184ee11e4080834b05820bf44fa884f109a21543c087d70e5a1e5c3888aed051e125424b82e716e60584019839b014e2fba080c10117d216242c7859117da178436186c509762eec32385ab0772123437389bf05b12fc622483d6977717cc5dd84950fb6214c5c34bbb8bc20f145de85cf0cc20914375868f109e108c3eb849700e22eea5f6c1010b1223625f4cbeb1175040613b847915de1f843958757078a1f543f8884d0efa1f9424b86ef0dd60404330815f177a2fa45d88bed0cce248c5f388ca97db231c5f3891c97d32a443388bb1123d2ef62f085ca9763191c4cfc5eb0b590b8e21d845e80d7235c16d806b05c50d9e1ad835912a901ae5d588d111a601ac46f8891095209dc5d884af06ce267c3f0884d17790d9e13b89c9177a213c396836711752ef616d8b8917e62e3a5d8c277110227244618be7121e160c3f0884d0dd62a44338891113da2432035c06b11a90d9e2c18bf317e101ae035887311460d9c1ab89f5086b213c13e872c86cf1af42c285870b06227c5f3888f069627d4427884d10a2214c3eb87970fbe208c3fa8495086a13741b38b07098e1584264812703f20fec536c0ab129510d637186df05f6184c31b82e705ca228405480ab16221bfc21a822d0e5101ae13b806b1116267c3f0884d0dde0d2c43b8be7110e29b45488888933f09dc23c85850b0e160c4438be710ee0d2c17e89f5109e213442a87810f2e1c441738b73014e02ac42b86f709761cc4363805505660a3a035c277133e01ac4fa884f0e5a161c2c28581109e21343eb87df092a132426380ab177901ae13b847900d61cac3ab877d0fb62fa424b406b89c2139426e816b0b0a161c5f689f51392213c4668bf30f021f5c4388497058a01ac5d88aec97db05ac4fa884f0f021b8c17d8bec97e712ec5e64bf197ce21b24cfc27708f2267c39587570efa1f6c3f2849717d205ac26482df17db0adc5764be982d609dc27284e1056e1f4c0388aed0522015418287558e661c72080c10106b21bac21a871f0e4a1cd43aa8bed0992158c0538be897db09dc27284e10e320c141498aed00660b1402a499f91be161c2c2816b04ee11e44cf877f0fbe2fb426480a701560b7c1498aed058a2fbe02a86f70e612fb626e88350b0605ac5f586e305f62bb415982c50d8e12ec42e4beb97ce236a5f4c2df02560b14576499f8faa125c24a8101109a16142c083590dd610d44cf83ce97cf2f4c28c851717cb25044df86e0977f1f7c2648bbf098d2f8e3fa849517c31ec42b04bdf8efa20d25eec2fd17b709644154bd98766000c3d747b18736109c2418481009610043d84bd784ee1f825eac7ab101e29d42fe42e385c6229a5e8cbaf01592efe24a849717aa03ec3f080ad04f21bfc3a642e397562efc44988731132226c44b889509be12ac5e889b70fbe120426484c7075e0eb405480a701562f5c24a87db10a61bbc375835905c610c449a87e10b0e1bea5ebc7fd085a2f543f082830dfe2ef43dd871d0bb20f9c30f881897ab16042c38bbc977f09dc5d58bbf11ce21ec47288e111de272445e8bd5095212bc5e6886097ab238c5e887df0fc216042c285870b06) (ReplayFast.packedGroup 6 0x30c4542816b187214c429b8c3d187618f43238c4188da23ec33288f8987b05ac0af82db0dc21b7c2858341187a231461585ac987f199c4634c3d8dc2084c17d86e90a6205ac3308c410efe1e941b78c3b04b230f461f4c418dc2084c17d816702c205ac33082770982305c147804b187630f461f82590cca19bc1b787a50f2e0b9c172899d815e26740ed4c3f88da23ea61ec5eb0d6530ee23688f498730b6c5c44c2b918a30842f5866711952a160b58c31150a0d6c29b8c2a98632904613ca43148a291c4a08baf9232199448b4a8589822a1429a8531175d2a1642a8711109a1e5c427816b18622314542863d0c8e2ee6464866511952a160b588c502be2a142d641b390f206cc29b8c27177224f261bc58311f130d61a588ba9773213c42887ff0f02208c60b8bc315da0bec17e86e30dc2142c6198bb9109e1e0457682fb0dc2184c17e86e30ffe30cc2858bc3182e21444118c230b3a160c3098a47128230d44914c27927a21e40b3816b036614c429a8537109e21443c08823182e2ebc5208bb91487142c5214bb9948a291c5258c36975f213c3c08c1709822ebc23688be836721e413b86eb109e213442a87ff0f021c445e181b306b6309c61c8aed05220bec02786e30dc213743098c3308fa2f8452285a190d2251c47a447d9846168423e8bb898730d6c3758c2b02d6291446b4c2b82c205ac42a8711184e213c3c08bc3182e09dc42987f5109a1e5c3ff88c5187230cc31e86470dc6232446582fb18560a3c173804b01e61bfc38e84ef08a6159261cc84d0f2e213c3c682770dc20bec17380fb05552f0e182816715d906ce1ab84c110f21bac427884d0f2e21543888c310f02305c13b81b305f62bb414782e702d6012c02780af0e9e1d243a8812b10a61fd438284ef0ac612a460f41b3898221e4375884f109a1e5c42a871118621e0460b82770ffe1b8c37084dd0a1630cc0d98291178627ec5228a4a9847164c6114bc3809e184c42987f5109e1ffc61c85a108fa0ebc5e185628367213c3c08c170f1a05ac61c81b3174d30e64288823186f184c4fd8a45123230d634c8697049e2e7a619c6130a1625844a089fb0ca6232446588c50b0605ac2ee859c98631e0460b827706960bf41b78aed051e0b9c172824d04a6058402580af0e9a1d3c3bb81db185f30ac37f4c2d8bd61b12615c58f0e5930a60278b7313d60a3a613c2fd184b04841b84c23948e292a60dc06f10ad305e13b830700a20a3a5d7c8550e2221343cb884f0f0209dc1a582fd05ce0b94147836f006a02bc1108bae98270a3c06482e698071d2c3b981db05d200d40574be58ee624d25eec5df0b59282631384530d2d10260b58581143a19e420449dd82d61682399c05311be119c43d87330a6211b447049c9845a2772399c277098227244738a45117a0d2c17e82c10e661bba4e4c16b139222f452388ed0bba28244758bb397a614242858be4971f250437043fb87f60b9a029c0531121296e33e85ca80a7014c46a47398cca24f2270c4b70d861b1c2f085eb05aa24344888bdd11850fee3cd8854819f17842f5890d0cce2442054ca4d0d8d014e52d805301521ce2055c4f309de254a054c0cf11de24242958b870a56137c13b884f109a214c42a87cb0e5a1f7c3fa8711183a131c2648871014e02ac05484b707f6246c36186c7183e17ac159834b05fa0dbc12c8926819f138460980ce937b12dc36185e10bd6240c48387d18cce24f2067c8d30dd61984377834b06b20d6c13b82db119e137c4de87d1183e12a425b88691766033c3f987f110da1cb43ef85f7098d1f4626f8277058a013c60e87c70fa21eac3c384c905be0a3a4dec16b137a12dc42f82c50ea526f636382b30ea6300c5c74753809e26f460e43fb873a27242c185870df6000c3a987bf025615941fd842507cd138660984e111a5251e25b8bcc89c3213c3e58c17128e138446784df183a306c60fc6c30d8e2a1416a88690bc207ec4354a8583f63082270c8550e2221343ef8797109e1e0413b834b05fa0b041738aed05ca0dbc05380ab02c2059c12681db0ef21dd439084e1098e1cb41ce86fe928f2a1442787cb183e12a44268277181e214c3fa87df119e137c39684c9183a158c2c880a7015602a44a3812a983f09dc36186c7183e137c5dd8c1d18420b5443485e110d5308646285e1118d307e47385e103f623a2542c8550e22213c3c6878104ee0d2c17e82c11509305e4e48c1705660b143638c1b896e217a60bc16b109a305c2548bb9119d305e427878104ee0a4436388cf009e22ec16a885e8e73222c43f852b10f6137c13b8c17110e1ce443b8c1b0f8e1eac4d8872b0992131c37786eb015602a41ce83590cc210c406787291106161c37f4c1b98361b1c16a8857183b12c44004c1b895212dc2418c19809e215a39cc52b04ee12441a582fd0dde213c42688550f1a1cb43cb87df0e220b9c17284c716e602ac0548153073a215c37d84b70e721b1c03a82b30555305e13b8b87109e213439687970fbe303c2c88a750992131c05380ab01520f7c1f086ff0e3a1ca4182835905c910262cf89350812254a28cc6e10dc614644a04c1586de2bb40d88ba6982714ac4694c1189661b0a607c58f0fc130362d785ab043206125f1c25906dd296e2328052905f096441741018c7a040458386de8f6f))) (q (q (ReplayFast.packedGroup 6 0xadc148804f08ca23aa656c36d04ee32b45688357056e0aac0378c1e95a305ac5684cad84ee0d5c15b82ab0d8e01bc16a886c99572a4446d41fb970e213c65581fb11b132ae2ac85e10d86293413b85e10d8a1b0c25e878d056631e442f4ca98dd62a44333891c994f12e4363433997a6145419c4c8f991e2f8a1acc3590cde1bb24e9c65113a50ce65e98b8f06722c12652c5890fc1277600b87c4929f253c38c4627875e189c4ee4ca386962f8c39a86ee99430fb42304c8f8f4e1e943d187810f2e26c45e18aed05ce323c1724be385fa2f8a64fc8c1193b20d44804c9b8bca1b2264cc2c7137913de27b830d0dad0c2e1858c978c5a1b52041c7d70f96125c0418482955b2c4c3128aad13293256163812906e5324e0cb8ba6832316340c885c088f70d2c23d4751824e035c2b1412d8ea204b262fc15318bd32463c0828e991f277c376816101fe08b4646c9350cca3192645c3bb0b613226162881a926724cc1474c8788ca119c5d54c8584aa18b434c4c83958a2ad42b04c8189c62b1263fc5e10d9130a61618c28980719946018934988f17846234bfd85fa2ff263ec34b0ddd31ee31a85aa98ef16c45e0c82d0c1d04ae2728c7681eb158c2b080f50256114c5e04b7385fa2dca63cc35712e131de05384c8946706345194c7587ba1822639c7970f492d4613b8b50939309dc14782e705ca012c07f89c898e318f43724b51860e2d42637c40b12a531b649a8c658ee6076a614c2771851304e0e8860a98130c2c36a81ff05c90d6e1ad83591269014e02988908e6309f439849bd8696209e181847b82520dc2029c47b00a626f415b8826969313c45a4482788f6014c41389bd910221fc4d6c35718d9209e46a847b00a60d5c6098c6d104e1df43c389b1108e26b4377482798da304c637827706120b6c5768bc3107e058448089bd10ca3194377884f109a20f43cb8827158a0b9c172840b0e42138439687790042317a4decc6d181220ec4d889f5137a23c2604c4bb18da304c4d68c090d8d31be13b830906ae31b447184f1158a20ec3ca89b105ca1bb437789df045a14dc62d4c6d89c614ac5628c6b94461bba3a8c7250ea131a607d8039015d1f9e0cb85c28eab09dc1848ac50daa102c3aa84fd019a035c173828f0f021e6227ec4fd0e0a1f9a23dc47b08ce233a609c2770612304a633c777015e03ec24b4c1396ae210441d87810f2a304a632c5350a6e09dc18489ad108220ec3c0879513620a3c17382e50dda011c4e449ad8a6a14dc13b8309158a1b5427a875512a61c8449a8817135a1bb4427884d0f021e5c27082e6935b09dc1848675045a19bc17286330f321e0441f475584ee26b202ac75500a9318e25d885e98c300cc24b4c5f8bea076a22fc40d08bd31665768bc3159305844a547778072125a270c27717860a3c38280350e9e02ba23dc27700a60c241ab877711022b24010847b05820b144618867128e23cc2a08c610ddd11ee13b830918b21bbc427884d0f021f5c41e8797051e20fc56282e7009e11ec48580fb10ce125c27088f298b309dc18480ff0a820b9c47987990f020a3c41f804f121613844334ac99102130462f82b704ee0c245648c590dd92b2613b83090cde19e41168911121a0b942f287990f361e044238aed107e1b540af8ac91215317e44084c118bd3186427884d0e5a20f43cb8ac50daa0b9427c84fb0bea054c0ff87210ef2076a62fc2b718bb09dc1848c5b13be3166427884d0f0220f43cb8c1717862b1417384f918b21d2438c4c5b84ee0c2438f87250e9e316c56286d509f213ec38c89ad978607fc4d6877c98b709dc420883b0f021e5462c82e68eef09dc18484f1158a20ec3ca89b105ce0b9437686ef0a6e21e442084c106120adc116878104ee2bb45e18c5902c21d3c39687770bf2076a62cc277182e0a3c02580ae98af012c2414c5590161c8a4edc53f13b5286629f8a19140d309e29a8c2680a7014c4484c538b06227a628c9fb0dc1313e45086671139313644f866511412ec65aa845e96131b8c370865312c11fb60d9872b0b3e0a0c37e41b38b0e161437d40cf8a62125a029c0530366244c067846711c9033e44084c105b611e462688c306960bf416080c7106a2bb4485815f019e1bb442a871117622c22067c0cf18811e164868671121d031e16082fd069609dc3be87850efe1e544d8870f0f4a0b9c17286ed0dde0dc41b780ff045a10dc06382530e4a1c1c3a887190fda04b42a1804f095a120c2038484989b09dc522890b02d6291c5208bb31222184c48785dd0b0630f2625c72b0ff531264888665121d06ce0d988de815702ac60e4c47977a0f4c4c54c45831e0eae39289350e521bfc38c80ab0755310e0ad81f08e6701c437b41b38e6606cc0294c2985fa30a2620c473131530f639587fb0b3930c61ea802e87570eac240473b855608c439d8074984f10ac2b041b390f20adc0d94c23802e1ebc1d94a858c26290c611859d0b06250446d447d91f2251c43641b390f206cc5428c3108fa14c45208a43148e2504620447d948211f46134c3b8b06236a23eca41170e184c13b884f109a1ffc3c0847d052130c60d98c310a6230ce23688d0986321e45428c3110f230cc4278c38977327ec4a08bb898671ffc3c08aed05f60bf461986e298631b8417d8aed0efa26c461c4a8582d6) (ReplayFast.packedGroup 6 0x2b52617c16b0bba09643f687a706dd307e051809f02120502601c7c90ac52f8e1d783ad12952f0e395883a96b7190431f801e95e30b44571c05d053d2b8600d80190cb924de1e483cb126d2b7e19e833f003d265e37086df067a0cfc4cb4ad18dc21b7c2d680ed145d29be197833114dd2ab61558a858f261afa537cb07003e107436f47cf895a29ea242c4ad009e1f3c2424a5f8cc21aca527c2f3041a0be2510c30317b5279e114814d03b126ee17982f7047e2d6a4a8c1810b5925261a8827515c224e2415cb110ffa207a40dc58318962b42091c31702460dd23f6c7ff0f0216743dac6bd0519064e28786df0dc6086c0c9801f083215d42bf8385021b043409e419381ca03a40c943b187fa0ec23bdcc4b0b350f36208801e84b7161c13c872c844b05944a44205863218c436a41058c4a16042eb866704b61bb43758105044a0f342df8af115c6201c40484070ffa20f441089950daa1a5c06c82050e3210ac39243cd8cce096c37682250dd6175c2c08625079a208440f87ff107a26542cd86d30daa101c06c82050fd90f36333825b0dd610cc3768225020a175c2c086250d2e1c9438387c10f6a0f342cd870d10861b4c201855b08a90f36219839308020f34298845484b7199c2eb85810c4a213c42688510ffe202441e8823132a166c5898aad0da61b5434c8205028e101c11180d912a61c843bd875d04b624e40b747ed92a61fb2112c6670bae189411782251626201434c480f851e26ec24147ed88661e6e08289348f070aac11782ac8eab16244a845f98cfa173229dc53911e91386135838c87f709ac35b4023804621e2063c14903fa076a011c0c700a6138446e835700450d664f3883a80470adc0114025819a13f2011c755061209dc01183590eaa0fec3be802487f72b1427385f8804b1d5456284fb09f20c24273827707f603fc08182e715be1e62011c023004a14ec62e4755861209dc2ac879b0eaa0d66420883b0f021e544d8899b17860b9417383590dda058407f8c8c8eab1e0c3aa479b8a76277c511875489c30c2413b879b095212f425c84b511ba0d5c377884f109a1e043eb883d0f2e2b1436a830b05ca0b9c3158617019a1c143a784e1058a218443184e718cd138618480cd0e421de44cd816103b6008427084e7119d1e6e18482770f360d5c377884f109a214441e879710462b1436a830b05ca0b9c31586250c2e203c60a87ec901f1e044cd8161019a156439089530ef21f0c0ed80250cde093c36185d50d3b115434e47ed858a307a3cdc30904ee0d5c377884f109a20f43cb8ac50daa302417382b7019a102c39088170e3a1e041848277107e266c147863302c200d461747838a7a14ec1848277158a0c2c26284eb09da0b9c4a9879b126a21541ac43fb861209dc62e84e107f60d622fcc30904ee1e544d882e706b2277c07f8c5a8a83189434b447d90761eac26340c7818e21e221ec70f0ead07ee161881a8327143c247857f0af210f420a846082a7004c05040c784ee014c0fd8193018e249c466834b05fa0b0464740c78a4a09dc16d80c708fa12f425c84b50a82054c45f88e110c60bf416085f913d632222a0c5030dbe1b8c581821b0682037c07284db0af610e4230447d818e149416d847d14de15043bf87a5117617e61a58be28a83150429e853b178609dc45d834b05fa2f8c57687a70f4a1e8c0b0872d0f2e26c417283590dda17e463645419182327c1a58be313521e8c510890282a709dc2a0853f0a7223041a582fd05822f8c3d387a50f461e043cb89b115da0a3c5e182e706b21bb40b080c91805031e13b855911960bf40a984bd097212d443788ed11f6322429c80c682a7232c16082fd0696149413b82db08fa241c29d853d0a7223ec3c1877d0efe1e544d887a505ca1bb41b7822d04a61cac49a85f902a631923c1c2c105fa09dc41a8aed051e24640b089a908ca247c476804b1056065c1268ba7126a1e2c37d872f8b161f8223ec5030af21b7c37180e505bb086c1a0419391be09dc2ac88dd032612f425c84b508fa292c16e8a4f10c623840b582c5009e0ce414888f90f061c3456842dd88fa064c25e82770a720b74162886910ca05ac19c8a4110da2a142c18c4a85bb1cbc16e87830e1a32c216ec2dd109e1ffc65842dd8cca1bb446b816b15a22bb43fd82dd101e2612397c33911b511f60c98559149a14e452288d283270adc13b8a5f032611f442787ff0f021cbc46b85438bba2b4223ec27714be0d5c0c98359127a277c3328cb302d617742a1853d0e5e1e0c3be870d128a0aac49a833911f211f423280690fda23aa397c339195d150e13b8559196a1df44a282ab02061cbc2a1419384ee150429f853906ae32dc42787810f1a0aac5d380710326063c3968cb50b1e24da65accb3196a05ac17d8aec996f0d5c29c853f0a8209dc1ac893d0cca32cc0b58cb505f62bb43be8945055624d403881b30e5532d619c89c1120932ce19c891694df0acc3634a5f8a4a297c52e41fb83f629ba656cb8f195714543714a6f94de305445d4ca38af215fc21e8460982b0b046514a6f91960d2c17e82c10dde213c42a87810f1a1c4460a41fb80a6237446f827703f6292c19c8cab109e1ffc3c0878d195a12f425c8cb1122e21b453788ea995b0ce413b8cad195e32c656888d6995f245c47c847d02d6)) (q (ReplayFast.packedGroup 6 0x214c3e587d7107a1fd42408483092a1b4c36b8819075e03541e5863113b92ad635c86b3089e184c55a856088bf10e422f42b186ae09f41584dcb956e1b4a6e4c6d31b8f288c50d4dc5820a22826e1c6b31b8308241374dbf8ada04e45b086b69b7b2b5c5118d429b771f8442686f495d32adc5744db980621bda6dbc545005d36d66a18db3944631f26d8c6711a6536be4d887ab0dde1bac2638233086219ea6d6c3ef07e20f5a51dc4bd05aa28ea6d5c27d111936a625585270ac12a0e15a8a829b4f2f0c3694da5916205ac43a4da38032148a6d0c8b70c4a22c26cfc88f10b222346cec2bd1379366e2eb88dc980722a4027885a969316045734ab39692239427388fe8f23092c0e3434f98aa2aca1a6c4b10252300c60e4155856a09d425585d70b0232e435f87230fc21d141e583c90f0e202c3ea8349069a0d3c24b8729004e01c44bb86ff0ef2358c0b2866302aa0a323a2c4ab15de1afc1e583c90f262b32046c27500de013c25682b912e21e2c3c889b70e8a1f6c24184dd011932d665a89709a7f09140174caf8bb632ba67cc28700a52bae15e8d3e952709d4549468d85722baa345c5d719f1147e345802d0d19146e28d801b0a3d335635e8cd4985f0b046174083895a020a011c2870045252615a894895270ae454946278bba189a62fc6710dd9179e34285e687630e541d841ff83fe317a621c23d188535562208d5499ef056467b4d998bca23726cbc8ef019e23f26cac3270dc5364e2788b009b2300140bd8afe95630ad45584d8f8a56138c2b04d8d82ae173a6c5c5311521362600380be9b0f17ac4d14d85809e0ae41474d838606312a6c0c31306a21c2c50d4d7f8a6a281a6bec05d059b0b341504d7b86121b526bcc3511a0935de66b8c4a9aeb05640c34705865a1b9218fc705063d35ce0f7860a9ae300140324d6f84ea0ab26b6c00907ad35ae2478469077935a64a380789acf2ae43764d6589e21b4a55acab50da52d0629884f1092a2d0436943758406081c1ba4d638b0217026b0c18b02b9357e26f8562819f12ac0674d3386a216042ec81971a6617026aec84f0fae125a5b5c66516d62c426adc24d0e4935662718a251aaf14ac50d4d5587460f626a9c6370dbd35463eb884f143d126e29884af12e22a6c24d4317862e353e27d86d69a9b18b412b86989a9717843624d4986d2056c17c4d47857a013c1898275196a34fa4edca151362276a6a2c84f109a1f2c41e8481146b1b4c1d48a349a870c0c36a4d41862a0dba69fc35112e134f64d886ee9a7702f417b4d398c3616724eec9dd08ad34de3128d310b352b9630b8ae49a6b04a44f84d33953a1bb2698c70d10861b4a697c27d18a934b63f08d2b8f1625c2694cbc919c1349e59981a69a4b0cb41784d238f6e22d2639c8550e220dba419c34904fa20cc63982e49a4307bc3074d1f853a3476194832b003d346e150829d0b5a16bc074841d0436007a68cc5e91369345e36986d70c560c3438c4801895a200268ac41f01da007a689c0db01811c7e3ef84c709921bbc21880fd006a0324119871f0e5224d43a786ff036602b414187e09a23343428a8b0513f6343e19786e097a3132c26380fd019a2f42686c6e30dbe0cc44fd4d0b92820cfc37145e78bce068e0d185cc844f1bb44ef80f7044e24d266accd504fe1bfa2cbc5970f69016602c805f01811f26255805119261f2424147bd87ce1ef43a74d0988d6341e234800a997309d465c4d0584ea0ad41544d0388a613bc40c4c93824e13cc2b147178082018a1c9c29505520aac0cb806f10d50a5647b8c93115502ae1c984948123013c0948295012202ac38b800c9a0303b407082f499ff14e43754cfd881e0fca139c21304e533ee19e8b0699f318944ca4cf7841607c267ac0e3071933ce073813e8f370384060442988521e6a53bc29f05460b3c0c348198a62158236dc3130db508961d783ad0449126609e857a88671264219849682c7265440c8162811b125c53b808c82d305a40b1c163129533c60b28279052133be037808c99db17bc3654ceb8d12323a351c6a30af50a56187816d052933a629f8a0699cf092c1b74ce58a72125a671c35512a9338629c86ee99bf149c24b4cdd89e2120207cc44b0c1103de07b80f90ddd336e1b786d519af20f43d2422f845e335a66cc14f028e0a3266bc22306dd335614087e099a700cc4a54a77823a29da668c4ad0fa5333e27386d68403139c24141dd861e0a34100836e82ab055418781dc999b13c45624ccb848e0da2664c31306a209d415a884f10aa331e3c0878d0e220a3415481b1198931ae273853918d626e2662c31306dd2b2613a82b5069e01cc155416782ce2b2253cc2b5069229e2661c6650dd93306084807e997f17a43644cbd875a1bfa65dc5ef05b11c4e25688010a721c4a64bc9330da91e760d385d282070d7c15581030ddd0c6618c8c9680db0d7c03682aa8e0b1c143ce4cb98b022bba65bc4f90da532d64e1828e99670e541f2499385aa264a658c7050f3a0c7240dc5dd103532be3318c9f8b121c22068c37301a20dba201c40108061202130c2610491323e0f6860a991b0d441544c89907a1b4c4db87e10b2a1202636c4b513d1319e2c285870ded31960e581cf046e09ca62ec4b718b70b5c3634c4b84b220ca549c4ad009e2a4c3e94ad5895a) (ReplayFast.packedGroup 6 0x22da769cb87116529ee47788a314f621c2768c8b7158a228205cc0b900153b3e3128d7a9d9b04144654ecb91da04144744db78a8e36da764c35111493b1e0f5860a9d8b07943074ec3917e2a2c4614dab84ea36aa760c8f9121e3af44fa4cc186ae22e241bc0a3106e330404f4ebf8ce22b5a75ec8b50696232275dc34911890ef623983bc9d733ae4333866512393ae648f867112453ade165829e8a9b151422643bd8a9a106c1de85a708ce322a75ac61711953ace0f3860e9d6323e4298890e986f30dc47a4eaf9cba079c305860f07de1a42756ca8b11553aae282801e9d073a9c74186d29d5322a401188929d473a8c4754ea7958a3a964508acb113d3a8e62f88e89d4303ac07682a29d3f22ac037885a9d3b0dfc2be4e9b82ba002a74cc3090606223a74bc8b113ae2312637c24718dd0ef62a6841b07793a5668e82a29d2722244658cc91141336674583bb003a07c20d8ccd903613a4636b84f111d62d2c4764e8f9d1e09d401188b5116621d465788b69d1f2284446889f10e639bc44e4d239166348c43a4e8d9172008c4514e8b881e0e841dd4295852a21f2744c911121a243c73888809d0f213441e86d511ba3a1630b88da9d0722d430b88b69d03224401188a69cff19c437a4e7d8742002a73dc2d30be139e66d2888c9ba7374c44e4e77924a228c47e892110e219c43468a9f0de939d61cf83d69ce7249433889208f3b17a43ce4e71832e1d522a6c54d12c939be13e8cae9cdb2dfc36a4e6b803600741a14e69918a0c4c44d454d88ce1532733c4a107ad399612c88c49cb32dfc72c891a9cc7090c730c1e902b939664928615124d2a764418915122e317c54e87b68a9b153472c4e5f8dde1bb44ba86671c5d3976123823f0c15396600483bf0776169c2078e591cb7046408884da9cb300bc4f7823f02b915362a68e57805600b41b54a0b84ee282a72ac5890b81394e475858911d137b66f688809ca323b44508a7b10dd393e02988a69c6f38dc473454d88ce1532726c84f0ddd392e48b8671122915362a680090bd60efa2a6c4670a99383e1678e0e9c8f0b3c14e4e3991fa14c44894e359c7223d2717c90d0a6223da4bac8fb0a6224422a6c009075238d42d383bb1c5e006c207854d0a8a348436f89749707231c48688f7110a24744358d8b0e6a38424bac5250bda004c0028e47170612a446f8423068e175471886ef109e1f5c4048497092a01cc0388bf9079225d454388da9c93247c56e89229c8f237c71983471c621bbc722c84f1c871f5c720c4971c7f01bc42f4e3d9532245c2c48914970700b401583691706283416a8065013d38ee690851f089938be23685a700120eec717840f1a42136c28f82ef0b8e057271cc531121538de278890a9c6b00241df4e339c6638d443084af11c938d625584ad10cd38ce47988e10962218a718c8f311c223ec47c84f115c938be2d380090776103c20a84db089a0bbc1ed85c902b938b649c86d3117a38ae27888c29c530cc400f4e27883e1822712c60b0c722d846eacd1d1ba9388e12183689c43248427389029957028c5bb801294bb32ac52e434f8b120d3a532c33d0c9e1b82061c46d08e2038453280c3083e10446904e1f8bc638760ba898a94db178c2e640a7814e29b2415c5430c2a20aa70dc4df1839325e0278c969c3334fc2e74e1788c215fa637c2390d6d25ee225811912f52cfe35c86b1042a09ba38ac259162d003638a800c93230c0c41387a5107a26ba108c21104e11d8621d83d6840705ec1504147828e08a40fe82028b7308b40a685b9033916f620f85bd071a039c00f820f05e116f620f821516c6007a113c2d307120e2c1338b3e83bb0cd44c841b1862608bc1b7828d03ba06c4101c19d0ec205c206bc3510b7a162c06b40d386261e9c420884f198a0dc449c89b90406089c0698c6e959b1e34396858b1599010e19786e1041e1e6c02182f6906318444188c429c2b11d400549eb86de27ac1464b5f865e2d7a709c50f0dc504362bf810d0ae9334e4e985a301d2123a507ca6b141e1b8467d86de81af0c4c15a82750dda213c42688550f021e3441e871105520aac4dc893903ba0a3c66c80d70816334a0fac20d03e92b763388add150d384612c8c949c1f05cc14e4e0d8dc6283c36f4e0b88f61cd46ab4e09906a16044ea4bf18b9a2fc42e74b9788ca23420f5c1eb005d122e0bb833d05450cfe245833d067e2e5a245c2a31c12122c4e986e49c13017c1514e07864a0c8c00f4e058dc61b7c19889d2972f007c4e98b969c07261c305895f0436104c32f4e01865e2c1a6ffc53911a537f615d827f031e32326fdc67f0d0200ba6fcc20719611e6e17b82f102221e6a6fbc2f105e6079c05b801e95c703945714d398b0634e26fac217031137ce06f80c09be32b7c3708219054537be1a888ca9bdb065c4864deb8af215f420b84609bd3086c10c82a493bb335c6a147518ac21d444ee4de786620cbc175801f12c20fb426d4de586a20d5c4668a0d1171378e12281a68a1b1434288801e9bc3335438e4ddf86a21bca0f8c60f0c1209040f84ddd8a12142c56f8b8e9a17342c36f4ced85a633b26edc5e90b99376630b889e9baf139c3694dd5816e0bda6e9c671113d1d863b087589ba3065c0cc816e9b9f0c5412b836e9b9b0e8c1eb481989e214c4255884f109a)))) (q (q (q (ReplayFast.packedGroup 6 0x353e31c80bf1a8106560ca86791ac5350631c83ed0a021082612c2531a810c6e18d8d4e863f254c18f8c251269082e1058d7499c70c5c6714cb3875e18bc2cd442f885e32ca7c2c1070cef036c09e44098cee1022638cf85030625846384f85842e18f40bd8adf07da07c27c1c02b0a8e0e9a7c0c81510a13dfe27d84f90e311c5618187149efb0c2413b82e48b47168c05f4f7b89b6181417b4f798dde1bac6f786671e553dde45d8f75927222427b9c8df1e8b3d144674f7184ea22427b7c32f12c13db60cb87b704ea1e3c6464eb1936234f47178c5f1d61340669081ef02ba0fbc30582450d210ef651286ec86470c8c59983bc8a4734042914c8f8d02323a755c5011d553dae1f7867f0c11368e00e8da28b4f0bcc17b823f03e50f0e10b8344817f119c05f841b0b4e0f0a7b4c02b021237aa270c5050ae2138400f4e5590fa23dc47c81971ca93d9e2688a4e8b4f169c23380bf083611cc6454f659a3a3c0a75ac8df1d6a3d8641d89b111763ae45164eb58dae1b4c7528f6106263ad27b1c19710f53d8644f89b911913d7e22d854c9ebb14c447c420d841a183a724c889123e065c7244f5b9c0e0bd27acc87b11d6239c45e882b11253d5e36988de9eab213c7a9c78d1ea3229c43c88d915f222ea7a7c241047a174a05fc473017d3d3625c857895fb3a444878afd16963c1a7a5c5ed1d013d26225868e9e8f151c0174f4589e223527a1c8ed11f62a4c4374f3d86420b2c79e4f4184260bc279fce850d313cf6178823507113cee4688f39895a217a79bc6eb0ce23c9275dcebb11613af675e86ea9e6b224c0b5887a9e671bbc7928a911bdd3cbe50d88c49e4b286c4644f0d91f22a4c4364e518c36236a71dc2ed0c1d2e0e75c86ea96630d444644ae581760be256eca910cca2cc2242c4470896174a20ace61034a00ba1dec1e302b902fe23383bf08ce11d405f8e8b1cfa1b7c1de43c1923e3cac5c143bd88ce169c6458415003a006c2368f3107b63a2c2f685eb017e0f041de83a90baa121470a497d84ea32ba242c51f08da119c2428bff11be3ae446d8ae512fa02ec17982f905f60744799497d9ca20bec233846d17fe237c7928eb915ca2b7426b88dd05f207444be4add9c763984786818d10822b745a589749ca30bcc59984d71c763982242c46d08ce2a1c2a6802f1cc207a459982f905f60d1426b857b0aea04ec2548891090a23ac47c888710da0adc797448584ea12143ab872d0e1e21047288b4b14f5121613a8e530b12221447b886b056e1212799c8dd12fb185c4be8b4a95cb394c2c4891f15ca2482798c5e1077d3cbe13a84849e5b0c644aa4f2b86a2231a783cf0711d93ca61898b4a964f07bc17c4aff9a3a2c9c74a43c188ce0f0254ec8c506a22a721e0ca5707811b0636084bd15fd3c9e017819f1cc10f061e083be9d37235427888ea9c63135c17c4ded91d221ec45e8db111d52a1e05d854709b50f0605f83bd078211d438283a90b26169c2f585e10bda322c506801b082a3c0c17d8e9b1cfa11b45ff88df1c62237c75c8a871bda2a2c5118e909e4b247c474891d15cb3b6c5724e9b88ea1c1473e846d07b6147c2a682fb141a3a6c2a38a87031a39844b24e9b941a0bec23a84db05da2a1c0c68e9a950f175475c88db150e1bb46f78de506a22d2c610884110121d52543c84f109a202441e88df150e2d2c48f4e619cc200ba73ecd21001524a63048ed90d210f0620783c11a3a169c17882f31d2a02f449481e31cf93bd60298ef31dea22c443a888d114a19944154f2385f61b52087c665116901ee087807a8aa700b42a94f219242246c493888b119a3c7e3338d32817f119c05f4f1d85a61b1a78dc10511b902fe1df8467017e295c36f4f0d9e1a237278ccac115953c5e550893c817f119c05f4f1580462242788caa510e53c3e464891d17b6221a05fc5e10bd6169c1de8c8b14ae02fc00e801b0b4e3c3c78885ed0bd6169c16582a108ea01845148095071e09c411a823702ba2592789c4bd13d13c3e00d8e6b1e1e3c462f585e10bda3a3a787c4751e0520d648a8885118e20d444e4f0d90123c2e46d8e7110f12ffe5ff88d09e133b6c4744ee59dca23f2783c92709e2244276dcedb12413c1627888de9e070a8c14e82d100c136ce6d989d69e03275c5118ad69dff0f642534efd8cce2b5a57cc19715f13bee36b8e99111a26e44524eeb9d323bac4464afd8dae1b4c57e8617116e275c4654ef998fa2d443754ebf921a22bc75f88c29def1abc1c74c35986a229a75ec6ef1d7a19c47774ef5916e008c4504ef3916a008c44f4dd99bb22282778c8b9115e13c44544eef91660d2c463410f822e043c26d4cd98a8e336426d4ec39daa1baa756cec315ae3ab44574cd9820e15ea07cc3ef01f130fe29888aa96a330fc46544fd96a213f205fce8b07763364304860f1db2006c00280bf00561a42303c8f70fa621aa174c8f90fa621b2115ccaf10ad076e17482e70456076a0f2c60703ca136c059801e9ddb22ac7728ac49dd70c4c4524ee9915622fc1a482949dcf01bc4334cf5972a2592074c0e919e93b9647984f111c13b8e1a488ca9ccb39944414ee1805e2e4c0054edf833601c449b4edd869222f276dc4f1121902fe05f81eb0896136a765c8e71d9623ba76cc6090482183a76bc93d11613b567698667170e) (ReplayFast.packedGroup 6 0x278c1104a8384fa0ad45414bf7897a2fda820c78d04fa2c3c39682e518d207fc0cd82b0a03f0c0c13b8c90844309f415e8220a037229c46c88d72036167c361501ba03e406c2ac8a4d097a217c159835704fa40fe2c08d2c955b1b2c25e80110ab240ec46c88d70b02293442f887904fa0d5c03782bf155940f613681cd039e055c6fa8189072208645a3503b84da07340e78157035a091412186b90ae60e3a81cc2b505722172012cc09004a0b9a4d9c8e7112623b44d9887a9443288448847e99226242c3f4890ca06f23dc71784ab1faa12546138bc6a06b1cb40694a8381a61e345414c918586013c64880d2a06712dc36450239e12408a813cf73204d407e236901da03a407a818c03f01ba0182817c4b7205b0b5c364502b92e60a7a814c9370929409644a88a3204a223a813c8a911de238445e90258a6236ca6d8c90b1102230c6d8890ea04722cc4908e2f1b66231a810c819143d407e4538feb11bd407680d82cb05a6393a80cc41f2031406e2cf86c4a033105c35d5017966a026280aca3f11ad167e233859ea02722c443a888d114a20ac45a50119136185444f50058d8e026425f4f8d84321b822cfc59f1f1a401428189c11fae1b7c31e89d3201f037c07283a709b610e42bd50058b3e3e342368c3e9edb0aec7b64c3f8bda393c52285eb0bda168c8028eb911b63d4c4278f33127a30fa802c63d1fe540065848fd715bd3e362cf9001200a140c4e086df1f1a086c5218b0306821964806c0df01ca136c2bd83ef08c1290e4e08503148626fc4bc841919b22a3a802c46d2009402e1c88e57021627ba804c8d5114e224461a885f185222ea802c8d7200a400446c90078cce22442c088a71f2e3afa802d0050bde2372802c59f0be240144e085031f1a1b7a802d0011c9d400e4588cf9113540062cf85d51f7e4004236900311b13efe28189c10dbe2b7c209841919b23efa801c8d7114e25de333858117fe24f442787d7101216fc2e08f9711a225dc24b50018b3e3fa446e4fff94820b2c19b8a0112c2086414e4b6b8c2a2daa78fc90b11023c7c4614ffd84fa065c15d8aa29fd329944b08e0c8b3f167c46c4b1f8612229a3c7ce550f1e0a5238acb1f0e2920a64148d049e97014c4464abf897a04ec16a8deb005600f22cfc59f157e3d2c7f44ffb8cce249a7fbc66712313ebe20f865e957f119c55f4a21910228844614d2f88e63f1a55fcabf1fd217b42ea88db0b1234ba55fc46d11be167c7f48ff70b463fcc5ad88dd0cce190475586130baa229c6de8abf1176113c7d74ff985963642655c2d1097a016c09b8caa9fef3fa42cf88dd0cce168c7f986131feb3e5c7a28dca9fe716c47f8c17b12c91c5643d871511793fa646f859f1e373c6c46b4fe19232245c4858e3711ea2cf659e8d8a8b3f23642cf88de906f017416884bb106d167e23385eb11ae229c2f78fe11fd2167c2c08f511f761e2a77bc7db0ead167e453858108da353c2f785d51fe221e44678fa111221fec41d877d04ee0c240b58ac5052611fc2cf40a18bde004c16a813b097a02842be803d022a3bda032c50500c93fc62c08013059607747f7885f10f22344037827d032e2a141584fef827612f4050803d022a0e2a7f6c15700153fae45d8f451f2e36ca7f4cfe708da229c34a88d5119e23447cb8819170d3f9e2f588d69d5b3b043388eac9fcb210436a4fe18bde17ac2ea8fe09fc70d5c4544fe191b23f7e71e8d2f90f2236c4538d2f0f6d3f7633888f89fb719c446d4fd98ce223aa7ebc6510a121b7a762c2bf0559133e4b084cf0c8a3b127dac0511f69389e2678e2710953f562788da69fa711141fa4fd1923e3f3e4658af911113f3648e88c915f2221a7e5c8f912e221b24cec8f70cc623ea110c34912e103ce1b78371044203cc4ce4fc99136160444e4fc782f6002a5c5c58917153f162c0872a9f870fbc425497787960f244bb4fc1821604540504da19d2e1b4c36b8da10c4a0c0c4654e2787da389a7dfc01b083e2a3a7dec60b19ee16c2609c303107a1e5c6a182e50c26304a7ddc27d0fc13a6e74d89249f6f233448988fd1f6e21c27d0cfa111213ee613e82e69f6f04a46774faf827215ea7c8ce990da9358e0f3860a8cd73e4446f42239016208c3358d6304461a624a6c1e71f5e25340054fb5809608922cdc5810b353ece4a0850b1f63257c371459b932a08942cd4faf83ce34ea133c96104ce0e2275fcbd7091930fe61f8ebe9bbb377468547e9820a244227fc0170fd213fa7d6c1ef02b93bf649388cd1dfa22e27d5c0e301ca0a7a7d4c8fb020a23f27d3c6391f153e960c381591f113e363548f8d13f5315613a858118aa1eda7d1c23f05e53e8613b872a9f3f0fa47cf84209b7f09943408dbe951f2a3c26d4f9f8d4211320f0cb610d0207827cece0706c20e327cdc00500c13e6646c8b2311b53e5e468853111a93e567038df69a9f11746a74ec79ed600bc3408ec69f2722cc4eb88c69f23229c4eb88ba9f1f02dc7558f7b1f1b03942bd4f8b87da34827c4cdd507da183a6eacdd5003d3e1e2678eb29a8311746a0447b858e11ea22bc7c308ad338e6908b2107da381a2b2c35319c5115e49a845702421592714cd1d1bed35d621385be81ef158c2b080f70e4a1f0422b83af080a166a5afcdf716be38a2503cadf0dc90d9e50383670ddd)) (q (ReplayFast.packedGroup 6 0x99c3a0c5031f7e270436f821b14862c0c807834084cf1f44001859f04ce1b7c371846d0d8a297c5228fd72002274c06f83a7005a25940fa874105ae3a3a3a0cdab05660b643a0817506ae05740c68eb91e2d297e001859f0d861b1436f86e3043611b43e8865914be2c0c16884be84cf000c2cf85090a16099c4e98ad084cf000c3e8859f14f6289c5d882671d1d2ec68268ef494f7000c3e8859f14f62a347ff8eb91eaa2cb661a86ec94f7000c2cf8a7b1c9e099e4b08a41042a086428489bf05a6099c80581c694f738f43e8846d1b561d041ab87e1109a397a3e8c0030b3e1f44534cd530a0629a23e8c003148e3fa43e8850313821b7c58189fb01ca037c2bd845b074d1f46001859f0fa229a452386df0dc627ec326847301be1b1426d83a705ae3f4c0168439167d29a6284850b12c227ec370821313791f4623687d0937b2ec435d47d18b3e1e0e25f86c28e8322a445788ab114a216c2988ad489ff3f5c3238ad088672cb4470430793ae335c4de400388da000a182c8dd0bb621e2047c4130b5500360bd8d1a8007167c00189a3001901b613b8ac51a8a210472f8ce90f961cb41ad8c570b16163437d400d8006406c2cf84c11b5640742ac8bf7001a22e447788fd114621c425682b900de33043988cb50f160c1418389b7100229ec20384fe801b167c5fb8dab001a01b447b88e1115623ec44a88630612013c15c828f0efa26c43e8406d801a229c448859f17ee023c6d584c1061201b41848357196a0c64435408f91d2224c4768fe310c2199c3468a9f0dd901b66dc886e801b167c5fb8dab002a003447088ab112a218c1ab8309009e0ae4147877d128a2c7414a400d8b3e2fdc6d58a69116622a444688b510b63294256804f057201bc3a0878b0faa023c03687831ade10cc3928197001936e61ab8cb494d3167c5fb8a691b562244184859f17ee0d5c42f8cb5809e0ae465a4cdd8ce2329442686ec94d336ac47488931fc623ac430868d194a1e2a18cc66706ae1bb44268797107a213c1848a6909f613e418c4bdb895613c42988d451daa2a2a57ec6c3159f1b1452fc2d5097d1e3e47b88fb10fa176c3c744fd91ca224c7f1886114622a7c34642b1848e1a4a001c00311bd005600a8bc08007406c00184fd14be167c15888b3114a22dc33383510dda213c3c688090e9e21d4541c5db0d3b065c15d8acf15490ac62cf901b000613f452f85591506231c46588bd117e2d4413e893d109e21443c688090e5a208c2c5858d0e9e21dc2ed81970562170c039807109260f2c49b86fb1a8a093c3e184f90d392a0e2cf901b000613f452f8a830e9e0d5c57e891f110a09f46c187a50f46304c4d88ada95fb0d5c13e847508e62bf46de86131f8e16b257ec6610cce304c3c58fce9507407c75c8ad71b7a213c309827d12a23f3252fc59f0e02229c381c8bb0e061d3e0c082cf1a351c0e5c08f5306960c0c3d38841109e0dbc6a186ed0496184c52f4701897a0b4436544fd99ba000c80d8dab0e0213f445988a5111a0d4438144fd89823a6427e88c7119622f44478b5106ae24f4534884f109a13ec27c883d0f2e0c6618c8d7b0e321d243b8904089fb167c27e8e991b5623a444e8fa11dde008c15a886b1506034c25e82d700ce1e04558828f02be01142d6809d026e2d6a27ece991b5615642cf84c109fa1d3c450866717b62b5c6de8f0110e6213c309862b0c5a13ec39685ad08e61c642c5858d02ea36e4005474f9b560d2c381c2b501a61e3439680d71a0913f674c88931dba23b43338a69056a034c6de840b0f0218b427e47019b561c0445988a5111a22d41a882b50e9d1c066d58cdd0e02231c5a888c90e0624f2380ccdd1d1e000c80f870111f63f7457e88f88e03167c3809045897a40b280fc91d123e3ae457ec6171b791c0657e901f0e0119de2bd867709b533760018cdd2035407e44e8fa110d52f0631a85ab0b5a3a2c5e04cdd8b3e36ac80f8cdd116623a4463889d1d320d24648886b204f12f4361501f9b56238445588bf112a3a641a48c91056a034c431878d097a40b414a4afd9d5a2bf27d0c34b203d3ab681c82bd10b1337636286c3056612f416c801511762bf66d58afd115222346a3885a95fb3a643808349144208843c5877f194a07ec44f4a2190b221b43a7d04501a51c064498edd10c201bc541400391be2364453859f00061c043a78a8d14411d3e80d800320aa233a380c8a70b3e406c00181db17fe233c07f827d0e9d076e31a85ab0b5a3a2c0c1817b03e103fe278904903b6275a001c0ff114e2ffc80d859f0982233c57e88d51d3213c477d884110761f2c00140ffa036167c5ff80ff0e0223523a7cead121e1c0e652884c8e0313c477d81db907626c442087cb19ba0ea42d586351d5903fe81388e4802b18d42d585ad1d1605fc0ba81f0800717cc2c98cdd075216ac5ad80c50f2a13c44488fa104ee315c2c5858d0e02000c381874f0f5e1de41d980150802076c64180ff015d41565ff859f117613c44eb88410f961e3466e83a90b5e06047a84afd9d3236ac57e88410e5a414e2c488da9f9b1e3439685891f9941460bd898aa09f3a2c76cced919ee183a826c2d70d89412e255904989e222fc6a28a30a08f20ec4d88eaca08b16243965043856e21da413cedd117a218415e88e511c222f4430882713c7) (ReplayFast.packedGroup 6 0xfb467b8c8a8b0f233c46a8003170a154c46e866711b62f6c7fa85a30c263ef20edc015073622442c4858111ae17ac0ed88da884f22cc21a8ed28737229c1b3c0030a4a081613e8bca81ff000c292801509820d9c07f890d11d223dc45988c7113a12ac102891f204631f4427884d10a621543c687d70f2e1fd438880cf092a340c649839b00e2100c48a8b43110a37f462586ff05fe1c72201c58718ce1bfc38c874d05fe31a4587420591ee23a448684ab118e22cc00185250d2a3fa476d892113ae2104422884715ea1f2c3eb87f50e2222141a48483092a158415d8c250806109c3a840ff914e0d9c2c485810d7a000c292801501fe08142c588d7187e2ec475e884f16863f322c5c003170a14944678d530b163fac466458b8b121af41ab858b121e244c63e8c131099081644982051f92227c61f8cd68b17237c255858d0b16160418184f10dae210442287cb0fae1fd46c98483092e1584019840317b103fe001852519d23fa446780ff1aa73c5c47e40ff8b02354c2f580ff1186412c46640ff8b02354c2f585890d7a385c4a880ff1ffa220207fc3570bd612ac07f888b18fa286415d8acd109d385e30986351b6a24926a9c91b118a242c2788db299d3224c10284ff1f910d9e1b388a698733d547bc4b6794ca21da02bc05700152d0e16780030aa630fc0c0800d035a071c139829c958f21a4534c7d315360882530c9b7107a2b1c81543678006149413e8a68840b226445184f1204907fe6a18e2b0da501b62eb8b11100a2a9200ac00300da081400a88a6804b140c31e86de802b151c292802511b2320c2c08589119e00543a28b1d00450056143836711ae17ac00a8b66804b1af42a28525050e009428189c10dbe0bec10d8b03068203940ff8a6111d2231c77c884f0f0207ec43584bd1c2d29862c487450c7a236a0ffc4ff1aa638f2012c6bd0a8a151c2ac852509820094530802f118e248410f8eef1b6636d437784f909f6213441e879718123df4390877903fd29862928545050e16042c48a610046235c2f688df1df2213441e82871f22184c2d58e8b1252236a530c8d70bd6005446d40d781ae3232102c20511b109862f7902c840b229c001806d0a8a151c2928277040a2d0c5228bb3148e147c46e87230fc229844058815109a236c01788d71036261437a8b1310f207441a3818d04c12d0e5a185030dbe09dc31b87e1109a22ec7ed8a70840b000c46f8525040a2d0e73888dc840b0a1c4678277040a3f9c3f0884d11ae00547cc436797ee04ec16a84bd0bde004c01e420584ee1cac3f0883b109a2b1418d820509f20d9a55bc2d3207a33b2534c7e1109a30e227ec8c503f621a2098c2631de9009613b88bd11de0bf46d9834b1b6a31f4205884d107a1e5c012406d800604c446c86bd0a4a0a1c2c0858909fa320c03688ab115222bc45888b51de22f84375866714d222da036c58109fa2d0c292806d11f623f43338ab71dd901b627e858116860a1c02988cf11ae17b446f88d517fe01b2660c66711b901b6278806c96870a1c46b85eb1686014a5b3c92506123c325a1c2d304da2d9c2aa8119168513f627e88a694d317ac00a44fd8aa616242c08525050e29a45c2805309fa3c5c47a88f911fa17b431e855f19ee182a27ec28714d2014c2c4858109fa33042f68cd711b53306674891889fb233c29284fc94d316242c08287198213fc71e90030bde29a2660c287119e014c2f78cc1002a411c4928ccd121d33067f5891a990729145d98e3c8e8b160446b44fd91be160446a8287095613c477d8c8310821f2c3eb87b1092904c646c80031f1e229c467813104ee1d145d9872d109e14945c14131914e0a1c09884fc8e8b3ab446f413185aa014c13685ef16ce155408c813089fb0a1c523852509fa1d1447e8eed14462e1a3a2c74510ce244c1848a928e8b09dc5e1887119820ae43a244fd89fa23827c7c8a70006233c29288d11176235413b8349056a1d1255ec2d715792fbe15a8ab1051e05945f74f6b8cc623aa27fc5eb09fd3cf62f7904c9e2f1b3c7728db3117d3bd62f786b295f71acc57d86b89d5b2f0c46a4a4394862902747c05109e6120a098c131071d39c63338ebe8c5318a40b6899499230d5c82044098bb2102233ac3131921058e2ec81628c4719d43114d178616345a65ac275196916f62de8b3894cb176c7384a618d2a3a3a080c467020129765328b051c19272652e8a61137d02461618090886f10dc4e44829856a20a2701c0191f1d064e25c819294330f2c50c42238bae088a050c0a117ed138628084e08dbb07bc70145bd8dba16f26f8c01d1be11f2627987c89a0712ac6814e9986c23cf20cac5d903292bfe00e8afe99a71b746694e1f8012387a6d4c4df1b51301e0808c0683c300640f04e8f8b6a3ae2733c36d1d5910be1fe842e9b73111c7334d13820e344a67ec3a119f9345610d8d14978709dc2788bc31589157e31e85ac824304842af90288a6714cc68dc1210ac525de2988b228fa318d47b542679852217a001c7d10006099c68d846d12ed346e5d985031f7e270436f8b03201a25024bbc8d90fa2000c133859f19ae237445388d71b3625da674d00711ad335e31e85ab209e16b2638c7d70c0d2ec631e8c710b592b4671e87e094f738cc47d886f12ea1f4a52fc8e1117a088443042678006))) (q (q (ReplayFast.packedGroup 6 0x187c30e884f109a214c3eb87f5092a324c1e48de08e9f2d042db8a8a89df242c48d8e4b09dd1c1614086fe8df309e427f896501f200c419686f9000a142c4b081771e051be613c8965006203e41968e0f0df213cc33880051c7a1c143098b0d1e06057c0ac8d25068e1f4442787ff0e9d1f4629885fe8ee734cc43c47559d721bb23a7c59d11ba175c46c46f9921a3c7c4884671922a246444185db153917fe75c86f289e703e401884f30b7f25942ddc1ef0ab6389433f802f01760bdc7d38d1c8b372484466891b1a66222a2adc68103da389227fc8df09eb3c6c46c44f384f203e4018896503de13cc27a8d0102ba13fc0d58243048a280a27fcecb0c26391c16782fb054201143f487eb11bd13d607c803104f2259427987e903de05cc0bb8fa51baa184c7d78413130e19845c284db0176332c59082fb1e421be436a44f383de00141968d251c1e0bdc05b89411e063abc7d2442f803610ba20ec5ad0b5e10747b2842f8032196a1dac17b1f5909e607c8031085e09e42f583b4878313c456143b589e60ed4004817b131a006c750832b016e375417981e906d200ac1fa8e5a876b13cc1da83c089e700640c1898c8783347400f80b70b4d0ed632483b50b5509e62178031200213cc27a83c104f2239445e88ed11d621ec47785310c2e176c12c8adc84f309e446a44f5859e2f3a174c2e914ca215a13cc5311e66213c3eb84f30a6238cc78287d304f22172279c2d117fe237c46788d51d7213be54584f108af2984426442f806210bc2f586351fe216b21dac3b51c2910be01880f9044a259202dc2d100b509ee2f6874e84f312ac2988ac310bd016e68e8d1f053e060c02d801e844b05ec0f78d010c8218fc6ea41db8b6202fc2d6419189a60bd2018c8d111b2235407c8225032209ec467842f119a223c25586610b2614c433c867116a230ac46486350fa211fc64786090c16076c01783a90faa03c41f88d93092a00c43e385bb126e09e4395442f919e03e41128191085e198422b8dd3189e18d4304860b08ea0fc222bc53109e2115a217c0f9044a064413d86611ff617ac7398b6508fe18d449883ba8323064445d4251949e07ca0c8c89101f208940c8884104f6237c7b989b8832322ec44880f9044a09ec46f842f044a233c46a87cb1b260ea40c885d5062613ba0c8c4ab0f9613c462b8d9306262024279825109ea164c5ec819110f113d61e483970b7d13ce1d485ed09df1e046058ab088ff17ac63d442f91220894467842f11a9035e13a82b501ae28d2217c42f09fe2372217c8df09e21d5213dcb0904b73f5c4ae42518c56114c27a8697162a1b6a092c1250ac5089646b88910ee603e43ec8fb30c26096c26088bb11aa23444678e3d05b608943f988131042237446c85d704f6236c217866304a21a62217c4f309de12ac2eb88db0cc61a6434b825708a2156c2ff427b8bae12ac29988db0cc61a6434b825704a210ba112ce3d0ffe1f2c3c088dd11b212ac7478ae70bae167411284dd08fe1b8c17d859b04f62fd2112cc5704491f6636f8f6f0dc11dce12d87730f93227444d8dc511451dce12d88df0fd23b2c4da84f1122a23d44628ff70eab26e437cca23151517fe3ec8721002e0f243bc87bf07ca17fc0ec89e700021704509859a885f114433185d70b0212ac49a8b9f0ee61ee402887c91d1e1be421787c70bfe26644f3875497632c9c00549b591b204144da8fa896873ed455849db9b463eba12dc0f904b61bf668685090a16257462844579b8e26e212dc69504b6227444a88931132223c44d90211145096e12d88de86a70ad43c687d7159234141558edf0929096e46886fd11ae1a545a1890d118e3c2425589b9108220ec3e5825b1362276c62b89f506a6115a5a1c695136a2352556c6ef0dd60d1c3308ba0946b09d41a882b5206926d627880f790322a2c4fa8531095628642c0827519721cb439585b706ba1fcc3fd80f6824304842b146fd91d2239c2c088e111ca22f413a8bc9143d115e29884ab09e226e442088450f961fd45db8d930dfa115a1f8c3f103de002a381c8e111ca22f44778a1f144626e22c6c0030a8e15147ff82cb0a4a1634017870311d223dc48a8921123e1894769884f109a1f5c41e8cd10daa21ac17d813b072208e41c547519f5223d2381c7450409163646c82cb000615142a3802f155a09942ea85ef1fbe36fc6a7858b83ba0e421cdc4bd00790d9e453889106ce400400185450a4a0e6c77c884d107a237446f88bb0606350c5a5861311b63fcc74589288b0f17b44a844278bda26d21cdc5eb0e021c0c46f43679122000c2928367118e109c1cd8920884f23a448a80030a8e14946d98db509f213ec30986250c3618c438c891f123a3b1c239800b0062319c21343679122000c292836707373fa42818d0b1c7a3ae41ab84350de90d9e00188cf0a4a13041b386bd0b02231448d83031b6636d41a58c7d09f213ec427884d107a1e5c60487190e921dc464841db89e226dc41e8a351b25072e0c0800d01ff073c0e58237035903e600a80030a4a03fc1cd86bd1906224407c890d11d223dc76d89210956076c4db883d1912364c6b289150752184c7f941db909a3b4a07cc0ff0736320c46f80ff0736076c0018b851906154c2c485250e8a161c47d8ee511f2199c6e5861301f224a47de89310c16) (ReplayFast.packedGroup 6 0x196a4b3c4bd0ae9089601882250a0a3aac5ad8f86844b11d42398225016e13645ad8e7c844b00c41508473077604bc3ec84db12ce0d1c7118ccb044a25924b3cb271c52293c17c860512cd0fae2d782190b5504be01887d9017604bc46f8b6516fe38f475c8f611cda1b4c17d84dd08ea2a1c7c183eb0036002c17982f702b20d1c7818b858dda213c5bacf710e592c2e05d8b0b150d2d96097802b00521a4401887d916b2389c23980bb08ea396c70a83f10dba0bda59ec10b0056396c6508576962b09d415a80f4825f00c43ec80bb162a04bc5b28b75068e042c45d8eb90dda213441e88df167a396c7c1840d0af52dd605d847500fa046c2b88a871f063a2c1f5841300160be40ac85b096cb00c43ec802b00521a4405d847315fa06ac5ac83471c2a089645d81ef044a182c17b815d0c260bec0af88df0daa210441d878113621bb45588c4e96b311cc05d847517612bf623985ed131605d470a412f80621f6458a80bb15fa3ae40978347021622ec376884d107a237c59e8b0b1cb52cf626e85051d5626e436b847500c2224417d8183054504be05d847500fa046c097847305f2293c0058eab003e0564543841316b1023e05d8a871f063a2c0474afd805600a434882a115fa04bc5ad8d63003d2c5601884bd005604cc6f54b0b8aee10347c14b0985ae2dda57ec02b00521a4415084610aee14147558b5b1ac51f6628189c10fb23654198895d083225e42bd8575150e12f409e49f793ee3b4232fc01b0032197a57cc80915492b9e7ec88e8959b107c32d4aa186c200ba54ec2b9154d29f62de8d9494c322e44668af91115291e2f7902e94273c0c05b89e79f460bda4e7c773117526d635d86b1047609ba3b9c8d711b23f6c3b94999907626c44a649778dae1b5474d861b1c6d253679b8f2b0ddd24de43088ef11260c4c3854931919e12c442f47eb84ea19d23e8cfd1116d1f364628af911051d3e16890328df30aac3988ec88de722bc47288c310ce226417e81fa8d173b545c38ec90de519ee45e82bd10c1187e2f682cf0395187645e84fb112500c62368030812312c404845ff856a0aec439459b8dca10844ae453fa022228227dc2b514f913e62ff8f2b0bfe2c8c59844f3860a2362277cf6d124510f6285896113a605fc2d644238bda1b0a1f2c21703150d7e10c818a85d32ae47bc42a784360d12145cfb30fb106461a888ba81f3064475940318062234207bcaa10dd903d649986d6810710f460e4031919e235407b8031059603e4190829f008a020c74c8a0d01ea291c25582a705d20bc41a3828b11bd0ba65ba820a854f0c8450685bb06ba061c31d894c81ef03d40188083148e0a9c71e80f711d2243444e8915123a248430d82e8854f00c404180f50d2a291c2f980f711d2243444e891512423c24255827519121e2c3ea87f1109a033c6138a8b16a627d415382310cf503de46788d5010603d40188a4711be235c34a84f101ee22421aec5ef139d020e0418031059603e4190829f008a03d47ff835d1d961fa42558915123e24847848625090627e46b2435d81ea00c40418fff1d961fa425582cb01f20c8414f8045141a057c143836d05b60d7427884830f8e1f343e589b10e1a21041af868b0da618bc4ba884109e21b5c36984ab161637e21afcff715150d7601880831ffe237a174c2751fa9020e07a835f010639643f48ecb11be13c4369835d1075020e46a88cf006203e46ca8a4112c208541af84ab1b2a1374298842305aa16f41a387d1010631c4427408385aa0b4c29884ab0fa20f9442787d71012020c1748a7a884712ac6ca84dd064e0e241c88347023a0f9629889f10fa10d7e07a803117661fa476588df09e212ac1af889d122a247c13a8625191235943ea87f1109a21043e5903686bf13c41af891901ee22821afc53109e2199c0828a8b113609d45f040f5806203e407a8ff114190d764d8853117050a2e27885310dde25a424140f5806203d42f58afc81eb03d40188a4506ba0a2c467435d921a247c48e89211e122cf2145c031148a03d414588991222243c48986170b1209d466e8bbb0e5a369c1af835d0a7e210427c84fb1e590f066ae8b22851712ac2c98eb90a621bac427884d0f9620f446f84f11d223a94241828b17c103d646788d901f200c41508e071bee03e4018836106c60d1c1f280f51cbe2264440802f109e09d415b842315990a861e0896481eb0a84018836d01f203d41a3896519c6115c59340f58a6213c42558e5f109e213442987cb0fae20f43fa8483019e359444888dd00a2013c31680f488af02dc5ad43e5854223542f684ab09e235146608a8a878318fc7c542a18062291446f40318062234213cc7cb0e5a1204140827f197900c613c84f308ae00c46f688e68063115c13c80310df23fa434a84f3098213bc15088c7122a0f9448e42a189de36c415082d1078213c42cd86d3107626c429889771e49166e30d853110323c92277ce730b350f0625588c5123638d41e0886888af00c457a86f887cb3c24717861b1b910a8671e84ab09de115c1f284f114c21b4c42688410ffe1f2c24180450542057c3a7859c87cb12ac4668e39124a287c7398a191776213c42687cb0fae1c6c5db84950bf60f241f28cd50f75115e25584ef0c3a186c278853108ae3c9230ec4ab119a38e44928a1f1776)) (q (ReplayFast.packedGroup 6 0x11cc01880030bde411401e8d110d861b1415981e504d206fc0de8eab08ea2a1c70a83f102b907960188473077e35041a380bb0d661aec2b78e1503ca0bdc0e2c2fb011f023c0e288e9117a239c44982258b0228d20e2c1c5117e22543f58862838b3dc40e288c7113a19d443541c591ae40fc42f408f91fa23bc4518cb510e1018e05d802b0bde411423a8b5900fa1a4c08d86c30ae215cc66c8f8308261ac201ec031000617ac01e85450a8e018c047802f038a08946658239047e27f4359864b1ba9089611280b72062195c57f801f08ba28e44fe422585e60be468e823513f9023e018808f000502360048c0c80c700c401e85470a8a000c2f59045002200bc13189fd011a02dc14580030062344401e85470a8a17ac82280110c3e00bc03182630a4a08941648ccb1c4604c40e6861304b50b260018031007a17ac82280110a8e1514017826313fa023405b82c884b70acc12d86bd06d622f451a889286d709d442c889d112a227c03784ad07810b2601782630d8615ac35c824105f1096e112825b117a0d4449b8a1a84b7096c44a8c9710c5096e12d885d1526223a12dc35115aa28844354225919a0d4473b40638c6a323a01ec0030bd600c401e8063005a116c1b4847504b6023c0fb85010a0a3aac112817e84b7116c2f5904503ee1414755865704d22d520fbc57b1f0a04f407282f280c700c4001803d00c6023c0fb802f04b614042828eab08ea089212dc47504b634bc509425d88ea07a44b1425b9a3a0cac22e849883ef023c0e2c5eb02ff0b64362408f8bd6409a031c03100c617ac8228011005e098c4fe808d0a0a02dc1d3408d84c617ac32b801f026205fc69f81c880c711fc745847314ae0eec22e8575097a19da01ec5eb006200ac01486c3007a023c34985050ade195c358403d88fe11cc5ac8e8b14ae396a001c031007a00541b38891000616347ff88b1116622dc08288b8800700c400a836711220b2c00185470a8a1494522839b0022364430f84f3119e018c75c8db711be02340e2824b07120d1c37a884f0fae202472a8f3911b6334430387b710ad071675c88dd195221444118f3e811b3ae428f84f303520bec19981f7011a092c12483471d0e1bd2046ceb911ba3a1458b406380c602340e282391cba0e4409c8b5a838b0e2c1c48139047608d45ad860a811b0dac3488b790711018e0ee833307da18fc0f8403d806202342a2854704b600f42b485011d5600bc12e8f9c807b00c404685450a8e096c2928d9500c600bc76583611d32237c3a8803d08b233443ea89b70efe22443e78275009e0ae43f082910b32235a01ecbf705aa04ec25e803d0be207141c740638062096c04680631b6e3a64164439b97ee0b5409d84bd007a17b400942c9963a115a150c2d502760e6a031c25b0542381c0318a0d05960b2474c818304220a7c00f84f981c60e42031c03104b60a84703808d163a004c17484d50542381c2a284751252018c26b8b5b027203ba174c2d51fdd096e018808d0a8e1514292825b09ba1334281802f11be0ba4145c2fb13cd096e018808d0a4a096c1458b7f1d96396446f875109f22afc5504b7f811a149412d80310dc60bec1968b65119e22444688a9310bd2d9625e8c5b0da317c4361428b811a149412d803105163b2c46f86d10ea23de455fc84f0fae334422c8959897a28a2368cf79109e213441e889104ea1cb43a288c7122a24ec48f43eb8efa2ac212dc03104b602342a3852512b200441f588cf1d722e0c42787d710121b4430f84f31c92395479c8f0b0c0d1b465c1884d107a237c4678eb5154237643688f4316963c32550cb83149f213441e8f7692b300c412d808d0a4a12f44ac8b0909e6237c27c8e49117628a4426883d11223ca4664888684b7096c3714959806202342a383eb88e611d426b84d50016261c6658b26811b00c404687d909fd04be1f589590b550236018812f163a004c0468abf12ca3fe422bc8d9112221e446e837f84ea32bc46d408d825e00c43ec8457011a237c26e85011d560d141b18361005e0d1c7578fc30c2619841de408d80621f6422b8ecb11be04bc23a84730016293c1a3836306c200bc1f784db130e0bac21f857b02760dfc8188459053e1d4404688908ea31d4447b4a4f88ea11cc00580311d96237c7ca8ce31642106430982fb064215d425e84591fca1e0444885a384ea361222cc86b10de04144344457806204bc22c845707de0a847ca84d386c62a8222bc47308ea39f422b84da88b30a842828eab16b6079c7578eb309a63d6a112c1831ec904be09780310fb2089446f85a31cb23d8473682fb0a9a11644b288bb1c1e1dca2d1c8df08e611d400581ef0b46332c1b486110dba13644f345a388ea11cc5938ba11642136433082fb1cfa184c36a883b13621bb42a6cf2b1bde0d4408288c4844b04bc01882251d5615341b4896502f2398a2a6c031044a0d167b38eaa844b00c43ec8225025e0d141a3896506d2398c0bd81751d72237c22c86ed1d26213c30b878d123a232406b889e88b33ae4376884d107a22ec7ba88de868b11cc1ed8475044a147c09780310fb2002c52780b709b20d1417881e303d2007c01784590a990d1623982fb0b460d141e182a7003a322a2d1c17b1882168c2d8861311be3d8436a4a4f89b6293c17c8e8b03d2056401785b107d2) (ReplayFast.packedGroup 6 0x1b7a38bc6650e050506001847506be002c4c1801300560f6c1fd85cb031a2ccc26d866100fe0cb41988b3502824014159870391760d4433bcf7101ed082623a868704110d7e22c835f0516276c33b88df1cb21374354c6d3107626c47cb8f328d271c0c4494677800619d65ac8ceb005d118e2e785cb048a1a3a145c28b08e60f5a145c46306be116433a865508ea11cc12ec00300160efc285868f0516097467a80b709b20bc42108a2e8ceb11d40018b5908e616fa2c6c58d1741192e70c8ee08b7f0f5c2cccee10b1b1a24017435f87860d7a2b5c66511b5147e1a880f686bf000c2b584750a3e1164231847307ae0efc005850b0d1e0a2c12e8cf509b2166c692835e8a17174c770815b15c9079e46d866511b903e6284895d12c2142c4a081e701f115ae5af864307da1b9471d84da8ad31914372451f8a3e000a2adc61511b5147e23a8473093114162e78d3f0b9512661eb89830015116623680030bc20fc423a8458883b17847e3841c88b3000c22bc5e108e60f061eb83c113150fc61f883da87f7111422085ca87e311d42398fed18810f6e2e684490b9d0f0e7b3896087833fb42e7436b9fb623621b3c5ef208902fe05f8e68800711b400142eb82ee002a174c1051a662222134c5890bf9098e2ed8a9684bf246c49388cd11162dac492424992422334451888b1ff617fc13a823f832e03da0e6c54702162c2a05fcecd118d023e13a8bc880c722fc668885c807b10bc15340158cce03da001c031000600f400a83671122361c2c688a6807b00c4001803d011e283419082cb053e361c05f801120620bdc10585ef00c502fe5fb82e90bde004a047c03d000600c4047836306c20734077802f1b6e116c124867f04c602fc07441cd806217ac017845b0a8a03a40d48b550c96195c75581390d4503a622d85450d7209ac1c08eab0af5023e0018031007a023c07480ef039a1a0412441cd800600f404780e9006203bc0e685d504be08fa0e6c265168a1ae47ce85730d8503a613280310bd627f47ce81390cae2d1c361408f800600c4074803d039a03bc047802f0cfe092646b8a3f047d073601885eb17ee00440318bc10d26116c2a281a913fa2d547038b3b0cad06a61358eab0af60e1c36240e9800600c401e80e901de06a42ea81cd047f224446c88db11ae315443c40bf88b60fec05f8eab08e615ec1ed81391f3e007a0e6cd4f1f2906a601880e91a222fdc6db8475035201f458c802f08b61ae4358826b0cba11cc1f48268835336dc5ac802f08b6098c35840ef8bde2adc822801081d300c42f58bf70022018c0d4845d1c0e03a44cf882d05e103a622e8e070c96195c3568eab027202dc07480ee83531ae4358826b0c92195c7558e07027202dc38b80ee80c70b4c81d8cec807b000c0e681a9007a018c2ad89ce83ef34741758d150826136a05ec2f305e202dc05e820b1e0506a60e68063000600f40d48681139d06a60e68063000600c4688803d035214941248347048608fc46f86ef109a20f41b586130daa0bec69d81f7139d0e6e59486ee84bf07b43058b61016e0be20d4c1cd00c6000c018803d0352092411f825f0d520dae30589ce84bf0dac637424980c600f423a8209139d08664638877111e315446441a9839a018c001803d035208e412186b3139e11d40fbc029005a11cc31d800b031639820d4c03103ee1174688825d051602dc00f825f0d6609241538b33035108265d0896283ef00a435c823904be3aac0fb41cd8062000c6db81cd0432082435386a106d200ac08586930af63e1c7554209843200c4001803d00c636dc1b480bb02160f042bd839b1d56084c10482f68783018c01e8003006236dc0e6821906d2117435483c11d56358c4e743c1817611d45438f8307e2182a1cdc39b00610866001803d00c60864047802f0cfe273a10cc003007a018c10c81c500620f0422d802e878300c46db839b8d6e0dae13189ce83ef259c0fb426987b63d7a131ce0316c10866031803d16b2273a0e6c063007a000c0188d11039a08641b4802b0176098c2df869284c72cfc22e8d1d05ee370c1078eab1ef6197210cc031000607343808063007a344423a81c50432023c017845b16aa19fc0fb8ae11d56018457f4219968a1acc68e8e290cba2b8410c8f02839b018c0bf90270061071613782091e81023e0158b590d25018e00180310bde411400880630a8a151c0178263011e0b3c36581cd0ad6091435c408f800600c42f7904500c615142a3802f04c600440478ccb0d7206262b586c2811f098c2f78d110d8615ac04786b8826308640c440638062000c2f790450022018c1318131059e07340cf89648263000c0318263005200c42f79045002200f46888269068e332c7118131168a07240e6821905663aac00f865d016e07147bd42698006018c0188d11051602dc13482a704ba0bc2164c06f10b909a613180310bde411400882688517097417c42698262023e014802d048234fc17c82f1039202dc1e1406380062bd401880030bde4114688806306d200bc22d81f70a0a3aac1348b55041e0a9c1784063800617bc018802b0176018c085808f0d26079412d857b0d621ae410a8eaa84b711742b78f8283cb17bc361408f8062000c0318347017617bc822803d1a22079431d8eab1ef60bec36282b3011d0796018800300c6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24032800307ae07340fb8415005202ec34782f702b6174a0fbc15702b20c7c2e941cd88da2594004800304a60f5c03280f90fb2178472c85e9000a0bec0fb841500521a3c28585d3068e063408a86d510821e341268d1d0d8214040e6424d8136093462641f785f611b44b280090006094c1eb80f90fb201942f086551cb217a42ea800502be055c10b85d31d56198422c825d089e045436a8841108620ec3ff882313621a5c6f781f6863f11641784253800611b44b2800900ca0fc2126c35f0cca341446541f78dda2ebc0e2cd3911b505063748f32822b23341a8825e80cb000c4b28005001211b41eb8599000603e44b2811508da17842f487d9028207bc004800501760d8c17b82fb0dba19842e3806502ba07dc1948fa4822b000c07c87d912ca05040f7846d08c60d8c05d82f705f60714330824d022a07dc7c58d1c822b000c2318009000a019204dc09b022a226a04dc09b022b1bb44268e93107a189436a409b918a10844414065821604541a380030932004c12984bd167a019404d425391be1bb44268e93107a1b5431288e711ea226c65a8868849b000c23683c0838b11b4004814587ae172a0a0cb590b1903e600181c50bca03e44b280050012298c0a0802b0d0628dc1ed85cb0342055c0ad876100260da403f8a0d0d720e041be83790d960bdc80b84be828310fc00181c50bca259400486fd01f20d1c2318363017611b40a083d7050e05142f282db0b96260c2e7866102ae056c17b82fb1a3a0cac1fc898d0dda213c426885310aa1f5c41e87f50e2225dc71c891311fa23bc44588cd1b2e16ec649849505760dbc038824d04a60c7c38c83c70ded05064b280f9038a1bf400185e508c60d8c23680bb087e00241d3814105ed16ee35a88ee874f2dc41d3855d80362dba21fc965038a1bf400185e501f20d1c2dd867d14b607bc5c883ef0b9a0f1430580b708c60634309863505ee0d8c17d846d0cee1a4c21f84a919360acc35a86d307362104423878d0e2219d4298855d06e222fa35ac913095623f221fc43f0da60e6c4208e350f961e043c68483090219d42988895168622fa21fc43f11f919de7728677122623bc255843e8cef1b541cd88410f1a14c433ac8c31a0a226221fce391146233424a8a9b1a09108666486ec838b071407c83470006259400486770cea11b41f786b50bc23cc432a86a9087e28340bb815702b20bdc6ea84d909a2108235ac00307de11b41ed8157141a310421fc43f11be3c1c74d8fe10b0619945c243ef87de1ad2381c5830cca0a2a21fce59087d1ad634389868cef259433a8d9509a216fa33ac0f9038a195e016802b06d116fe284896112ba133e0f182f6838b071400184cf0bc203e44b28009000a0d1c2df84591cb2237c23683d71dc2174c05d815b05ee0bec2e4cf97073516fe00184cf0bc217a44b28009000a03e40f7846d0b7e02ec17b86dd0b8e057410b818b03ee3e22267c0f912ca0024001846d07e2000c23180bb068e07bc17b84cf1cb6345430744cf80061b14159846d00120fb468e83c10dba19841eb85cf031a19da1e0c009000a0f02231c50513de26242e641c581f2000c23a8965001211b40e2845907ae3b842e980bb02b60bdc4ae850912f2136a22cc2470d1d0a2e2fd8f810dd907166f384cf03de1b944ab82f681f311b407c86fd08ea000c2f2828b005a1a0c1ed85cb07a210ec0058ba10342056c59982f9016e071435c83830d89071617d83c50bca071435a86130cae2ffc22c8977107626c423188d50a472d04468446391c2239450f88bc88b338e448988fd119a354424a428b800617944b2800914c600bc05d820985f205060ad83d70b9d03e62368003028229f423a82090516116407c86a909a20bca22cc02d1b4617841ed8459159a16b42d58157083607cc29144598d0e2e845de83d100150fc61eb846285170a2c001814114fa11d41048da3159a0fc472c84dd087f237c2e486d287e317842d685ab08c60e7c20d800b1c0e2d3a145c2090006050453e828b13b619d2145c6750c7e3e52104c141000611d4145820908e6002c1f8845909b602dc6ca8655077e1aa459982f103c6007c210c421087e10ec2e946a991be0bec4bb85c9907626c446888d511ba362c46d459b87b62ccc7038421087e10ec2e54459805a11141fd83e9088217a47038d270ba50fc600185e107e10f0e2d18866828311b40a0435f913e23244918b31110e0964414414186be1164001814109ba03e41e18e590d52237a07cc82501f2276a0a0c35f08b2000c23a820908e6002c1df81410caa166c2e487610882108468e87028b93237c32a8e590006260c52580bd05f634744bb83e90842210c41d844f104626c479989750d2e31243328f5c8b371164001835f0412237c7f08e590b36313413a8e2d108230ec396459b9cb23fd446f414180060d7c104847508b2002c1df81410ec211042cd84db0b920cb4381ce0f017917261e287030bd217243f5471784ea226a381c3db031a068459982fb0d8a0acc586861317fe1c0c6268bb90e2e23ec4ba8495134a3cca38bc7cf0e2e2cc461788868f9f38d413a8aa2828311d400584590006260c0a0832d017905061af84750006002c0a0898308b21f3c2e3844509b61fae371832f05da35823e7c35f08ea000c00585d3166625741f4844d0832) (ReplayFast.packedGroup 6 0x2354244847b008a40c424284470a4a136c5d444478dd6213c42687430fae20f40318d65088e2382242cde51c723edc69e873e88f70a8c74a82fb090a2cb44268855107a1c446b2847a904b30444c548058bca1f3c0bd827b14c600244d1898b18221d841eb87eb8d062cfa3e7c7eb0bca2a341d287ce9007218c4798aa9117d1fb646684e711791fae2f2827b125a1f3c3b083d70fb2069c1ed47d9817a29223e7ca5109f911ee438888b119a11ec45c44218a1e108205dca1b06a202ec42744fb9132230c1a884fa8f8b240c295890c8edf1cd45b947698bde30423afc06f095e337a38ac6e30c8a2c1237ec4b90d851ba60ab8bf089cb05ac2ee86250fd9021613a87fb100625143b787871ade06dc0428290824b139409246dd91ce240426f890a8db72acc484891309be23ba360c93111a90cbe37086df065e2c1235aca97109224f2354cbaf1dad0fd61fd83f48d27107c28e42898ffa34e441e858315020a243f046858dbe10642bf467785962e72051c05f05a212ec57180a28cd709bc11a823905e1195615d81970ed22a9231dc3370dc1186637086df0a5f144c56f43c789be2b0a013c19d0ec61d9c37d80270a5e0f1c24a45df9712288c77d45d386260d444dc80d3198e211a1e6c78d01a507c65ad85b1030605ec1e681f08ba306342e845c78ebe1f12280c8c510ba09f428045438a8623b22dfc0b7114d16ee31d8a890d65166e0c185ac8b33178c4a8458d90b6168c446456d8c5632da2b5ca2b055115564d988a88a9f17a454645438e2a23ba285cea11e05140645f88c90a0225c2282c8f3121e230c433890b04fa0884280c583150913f62ef85ca86170c2c7bf8d1689af056c0d3425784ae186434c44d18252217a267c1a107b5111e2238860899b160c5774499860635da0d1c5e903451216454882711dd118e5d188c488b31e343eb82a9146612521f7c3ef115d112e487890b1132150c44042dd8dc60b7436f41418282226a223c129057a33ba203c407080215820a0cebb0281110644f88a11696228a21fc01103910266009809882f305e42d6442f93a6007c37282170b590b7658682dc884329bc371412f87f62bcc2d5842f025d1076493888b152e233220ac8bb189621e21f7caf71185049e093837087d30e8c2e543c18bd21b121dfc2c110ad0e9e1898b1487030c4c36d8275056a24ca1bcc4bb16110d7e4028262868b177469b432993c63672191c83d0cd50c7e25d8c5a85db20d445941a38d12068a12ec3d70a09096e4c58c0d030a00741dd425387f60e8c2824251915622a4668885a80c7018c45e424d8c2616ac72c423b8d1218420fbc1f7113505de0e2887902d6224208ace6506dd02ee3c684fa816f000c04d80b7017601942a3854f0bca2b3c4f640bb8006019405b85e5043a02ec531802e8177026c00180b70bca019410e8505017615541e9846302ee08ec00540bb843a3d1c342826514922d142b68f9c816f019405b80bb02320454593896483c72ae4375411580ca02dc08c80bb0a9e00a404d8003022a00ac00483d704a502de0328003016e11cc23a846d03c6002c1f7855483c7135c2368473000615140f189648483082c17b40b78136019400180b714fa36541b084cd005e3d242df84470f3a087205bc065000602dc2f0847308ea11b426b800b03c612142a2815b0d520bda104c1a7090902de0328003043a00bc23180b71c61026e03280030136179410e89650012298c017854f01760464104423b816e281210ec4470896172a04dc0650006026c23a8965001211b426b81e300520464593868f07ae142a0f1c02f03d20be412381cd87ae2e4a0d4c6d70c4a39a20bbc5551862141208ac25105f103e625e8b08817b08ec11b85cc816f08f412085cc813701940018485005a00ac4b284d71a91019607c800300ca026c2f2868308b60fec35c86b1042a3aac2bd857509b612f40d48f848137000c07c8065039a00ac3ec8965001211b404d89d1016e17847988655002602f41a382a1022a096c0f18a0d02b205dc6ea41e38caa396446f88dd0ad6381c2ea86ed109e21443ff878d10461a5c34c844f049615ec09c801f03c608740af81c51136050647a868d10d104562808eab09a2381c26740bd868a096c703824c816f002400183db0d8a055c0ad8c41077e195405e837706fa087417b8eab016d02f61ed815707f60c8c755859a81372594004800301f201940e6802d00561f6408a85e90bc23cc432a81410136096c68e83690179096e1f48a108137000c07c8065005600b44b281410fb2073408a85e10caa002479885e906d2026c12683e502ba0bb426d8441088a174a126c2f105e6078c05bc0b709b2284400f409b831a026c59941419d560da47b3411592ca0024002800301f201940e6802d00561f641ed83fb031a06840ab815b06d20be459984d1022a107401e85ac822b19541df809b1422347204dc2fb1cb2045436a88410f1a093436a883b136205040c8809a83ef239c38b84fc839b0fbc4b2406581f2000c03285e5039a2594002800914c600bc05d846d0d8a1b0c25e825b09320f5c2e7815b05ee0be41bb810b05b215ec2808d1c839b179452d847308da0f5a032c00300ca2594004846d039a27441f885e107ae094c01784151d320f940fb42538012001401483630d1e142a0e6c46d12ca)) (q (ReplayFast.packedGroup 6 0x146c00c8b39083e0c9c11383471c9a1f2c378ce1b1121147605b851b0032274459c841f064e089c1a382d30a3a039c1c8826d11b224dc43788590cce09d429586f11776213c436872d134e16044344937816e146c4e88b39083e0c9c113834711b2251c5d58e4d00322dd42c0858911ae269c46d49338a56372a496c275153902fe18980be9253375c492c9f9040104fe7d5813e917307bc17b48af89c611f459748498b5a16ac0c189d884130824017483591a620a629588d48ce7242c295890082e705cc68443c785aa40ca146c5ef09762db2128c4bd13d908c611886730e51033e5d58e330a0e09d41438b89109e1e043eb872d0de6018c1288581019e399c28a83c681ab09fc14086ff07c62f4202acce1134a3392000c165000233c414680d500a9209e3d5883a84671bac11986ee8a2b17942f4802286630cbc4e9851506621b8a402c339195a0bec22c82750b461df44a282870ab2229c45d8805044229343614805928a02041108a4d0d8e0b642f48fc511b11fce4608c9d10fd1fae4a28f508f373dac476450791ea231456388b0865b34f43f7420f895e2b0a067c86b11ee23a4067890c807f16a42474019865a1b8c00c820f0a0e02da00cc32d0dc21b8c20f85a7000a00645c7801f137600fc6f84019803203ac53b420f865a1b84371841f0b4e1e6c1078b07003e142c075815914ed070e0e18fc106d1169e19686e10dc6269c4e9865301c23a840bd85a68f9f2fc41d285ce8743229c468885f0742233a3b6c625165d1d0e19e86e08e2b156c46b4627966e239a2f1c63d18ed14162f185ce88b30cbc4af871488a7065c37680f7061f213c35e8af8852309dc704425599ca14e45fd40cf80de354406741e38a62078a127c539154506e61678a7e836f156447e8871095e14120c7c0ed0a4105a60b484b7024905a64d488d702d227b446e416988f2156445d8891024a12dc36185e910f233e445380b711a614ac160825902d60d4450d82751546213c4f5818f0ffe1e04396830f0622189c1488585129d049644888bb08f2156442f9009016e234c26f852b069902262a7808911ad047e026848281131a5452584df155e24c442f88790a561d0c2b18561024a04a4229845111760b2c09488bb023a14ac044884d170e1bbc45383471635022615f811f0a56137c4db848109060eb4024808902d21164427876d037206dc12a824f18891d0e29584df0fe61fc43f787cb13621cfe24084830e3f0eb422cc71f0dd50c5e22c83168e0327745d24683977a13f66f185ce896322ac27e878d109e27d21d0c4ad14d104f62ba857d01ce04f2106cd1501da16c420d83a1041a007a191c73710a5078e25784b0801b17944d1845914fe0b3c367800d0646119c032846b0d06298c0048465190e2fc40ad870100560f5c2e5866108ee0bec0f1470182b60da459982f906560302373cd5711751a0e53f82cf0d9e341c00646498ebe21a2191ca7f059e1b3c006846714fe17944d182cf0d9e003422c806508ca1b3c5d58b8906462132282c50510e1186e4618867044222ba282c505119905161f483fb028915c647988fd09c623c22b3c47308ea002c0d08bf08a0b38e45958a1a89632cac50f445995ea27b42f289a300ca137422c8e0d11be235427184b108ce2302258c4b3097612a44688a1f0a62391224dc4e3088e0e6a242c8c312260d441cd426f817a09ba22cc4dd1c1a0032202c8bd10c222a470588e286eb14144574317890a00344f684a91fd217943a78491134622ec526885f11a604a4324400d8bca12143a780651346126c2b886db0d0617944d188bb00ca1b6c00685e50e9e0c5c43488650a56355c6ac884d0c26186c3ef845910d90c5e2f2874f1702019436d8129062e238c2958d5710a61fd44988562862f0d4409484b1062e355c4694317909a214c42a883d0fea1c4418b86d30ac6159c1b9840506ea14ac29a85370e32356c43f468390e223344778909025212c4324c52b13e2355a2b8c46d0909126e03288d488b3131c33e8c748483343419686e113f63a840708240878f11645d58e33186a126c45588a9114a0f1c456449b9c6615c445f850104fa296c1e2849a8ae32eac534827d040a286c61b884f0cfa1e342b54459975638cc61a885b10ce2174434886310ca09f450f8d29109e160c22c867d10d9121624282d114fd121603285e50f050a6630986d480cb01942f28a8d00120e9452940658bca2a344e589a3053201946c685e5151a268c4e5829914a511de17b82f10222332a14cc3d70ec200b43f540658bca2a340328a528137213459640658bca296c36282b30d8612e454689cb0e0200344d1800500fa172c2e786831a7e063404d829908ee151c0328365090a0a8c17d8e6b07ea15c40528c3509fa1e2c41e87971f7222c445c8a81116915c62a384db0ae2046a27ecba71d3e0aba242d03100c2038c08d44778bca1b0c25c8005139611da1a1c4e707790a6614c82a3067a2b7c22e89b485330a6403080eb0dcd026e33085e50d8612e44e5800d13462974309800515c23c0c17d821b0686026c46f86d5107626c423dc6ed0dd6111c29c88d0888f0d44460400d8bca1f3c004817b0d86003425c898a801b201427e85e50f9e0034004817b17ba209436184a90c8e18d4330864907ea263430982d105663a842d7827b1346) (ReplayFast.packedGroup 6 0x1f84403826f1136227c439889d0bb21eda137c8d70e461c340f9c879143a23620bfcdab0cd6279c17982f706fa0d8c0f986cb000a01fc04c4169837e03b431b864f14b2258408c8b0704321a9426e8a7f062e2ffc13782b317560df416a8a7d1b5605a46d5817f0fa61f543ee89b70fc21e4c15888011fc615aa158cc53113505fe42d886910da0d5c2c184cd090a0f142e84169912a23844798863186e020a08cc0ed04321ab435289fb01ce03843278b0712c206fc31b8a5909ba193430986c50d86145c15984b702d20d74132837d14fa046452a817f1b72172a08ccdab02320ac446a411991263f8c08c42b19122405471e80830b4221a20bfca5507ee2d74017811b0946172a0b4c51701da193c5838961037e18dc52c84dd02d21b0c25b851702fd0866076864f160e25840df863714b2137436184a90a2e086479e815506ba033c0b4c83502d1033e067882a823323a4473811910f508660768637037e13f428b86c30d8a193c58389fb01ce03844b08a591a2a1374309901505620b5425b8bab112209d446b843f06a2086221fce3d06d636ea158c6c505b20e341588e57068e0acc21f867311aa14ac44b8903023221fa158c2b115f510fe1c683471c7a16cc17b81d1087e0dac37a443f909a1c6c13a843e8b67405471e87e1109a23542d08e4b0ce61bd22d0c7230e1a16743238f3489fb145c36282b30d8603b44fd80e70c9e2c1c4b081bf0c6e296468a84dd09fa0b641c68347097e12442d9866113020d8c6d588d5119e191c44d86730b421bd44b48c1c8c8f2244323888710ae160c041464782d61d4c42f45b3946e2bea29dc5831f9513f636184b70a7600241d284fc8a771a0456984fc8a2f03b43278b07037e18dc4fd86131346006457a83171d42057c80a8e3d11ae16743f587fa8a270d5c453443f913e374c2fe441b86ae39fa04cc099097d105e47b853912050d0629d890084270d9c21f40ed8dbe1b8407686c30682007c10986bb0ade26f21a0c6c501da007480c85130a2e105c1c189b502aa2bd41a041bf8bd6191c40686c50dbe1b8407682130706007c20d84170b6606fc4da482b90b2223c44b888d112a14e4534480d8c8e17ac35d86c30dbe15bc80c89bc846f091411b86b282a720ac448413b8276054a39ac8b7120e23ec29c8c7c89fb13f42e5469386961ea439a8c948a4f149c56145e38dc61a4c3704323864631f22ccc06f057e1f4c54d8730841b178c10641cf859e06042cc81cf042a060463247f780124142268c56309a222ea27cc33713f61aac27c829e8b4f1b7c60286e083e3169c31e8d0b134e265c07681f08b371b84371865316090f46329859a84b73034341825b07a239d23ddc2d1097a31fa3c4c39f0d051a8631a899e839717b400881ca81c7038c34bc38b072208e4138420d8c7a269c36f80ed003e085c1068c8a8c8717a481745e38c861b7c4bc841b0bc51a061eb876113e519fe0048bf0811b0f6c2e78bf11cea0232334c5e1159e26a223ec47d0da5126e2eb86691aea1a5a146c86f11f601bc2568054835b225c4478895112614e42738dc882632dec4a488c082330adc1bb40858c6a18e45b086370c260d1c34086030cfe19f435086a50c0200bc088810b0232021448d8921051a228c3c48365119a22e415a81ad02620ddc445849b038d1e2645189211236042c1a3839105660ddc169888a86ef09d450e878912dd0a3617b89ab06c9021633e863716c218d430086810cfe00bc31c81190222180c1bb80850519126e16b843e810b042c3528613068e0d8c1c8849b1b5602143dd88410f1a1fdc2c0872c8fef0acc4b782d311051eee30987bb1af6226a3ddc2b305a6198430987f70bb21eea3fbc6131af621ca3ddc5810d463c4418487f68d4720343c9896e810b0acc458888d05a60b546d2887510b6176450e81970109126e352810b1355121613e8a85174d0dde08581110d4a24541468363072222cc1bb82cb1166184c6bd889c86ef0acc420878105960b4c44e883f11090a3617b83648233042c08c86a50d4219843098d151cb61a8c17d834711be126c2428e0706ee1b2c3dd828d1c9d1ef627188d4890b0d1c24287bb8db6359a24dc32b066a0d92242c34708ca2eac24288df0936359a297c60b088a183a123c52f005a07b417882470f4311bc23685338c16184420983f28a5f14bc1b481ef125d14be50683210596082c14f82f708ca40c228ec08f1435053e4ae85171a19027e25d82d100ba027a01dc581075a0ebc4048b130cce1e8439686eb029e21343ef871b0992131c01d842d0dfe1dd43dd83e70c2a2b744c28a75131d10962f485ed084a146e685852f1959109625c8003097a12a471e88d310be0064453853912d50da617b82f102220da21a6c66719fd089e2998561015a10943de4155816e137428d8019044e14740aa81690bde1e0c79e815482d317bc62e86c3095205a445e88e511c6218469a8d5682d3317409288d482ab233c28e8227016e146c00c84dd02d20d344488c5d11aa236446e88d311760554468434d919e147411380b70a36006426e88d510be22441a688ba82ab09d46ab815517c105a62f483c10d860b5c0b484be929f22644798867100225b46684169816e146c4678227003205a446a4937983a217a28ec0b71069089e05b88d311aa14ac467851d016e))) (q (q (ReplayFast.packedGroup 6 0x37ac1c286e283d3062c1f28f8c82ef12d40cf82310d8e0b4c15989cb0baa1194236847108de24bc0f485e106c212942a4802f1dc20704344817686c3119423880790baa11b449784a704da1714017826f038205de72c88df11a615546eb884110761ffc4d881770d5108c601581350a9637aa0f4c5f108da0acc2ea846508e211bc03c81e9094e35541ec843b1d3a15f42ba83850272344c26e8a570a420bcc20f8dab0b623b640af82311d1a3a0c1b2884110761e0440489b1154e348c627893c83d317c4236846508e224bc2928549005e07040f4826f0cc22e544698e8d1d52139c1b085a5098e0f7476c43618fbe12320f4c1e9113a0cee01188b283d336ac5dd8ef2838307a41b082f91be60bc20cfc9cb067615242a5802f096a24bc1be85e90bda17bc0cf84ff0d8e07040ae8f2703d6077c58282dc867712d41bb89cb077e12d4238846f0bde0cec2538f6900f10fbe77e8920877f272c25a85e906ed0df625a837785b21b1a136c02b04d90b0e161885d077e2162161c377058a0b0c43b4377911e0b1c439436590b2008c42d433b87b210ec015813c85cf098c43c42a18d8632ec36342958baa0c146cd8e1d11ad0a460fd885e827704ec48742839102243c4be891084df24bc0f587a084db0f5403c84a68483224446988cf1c36217a09dc13b11d508ae436822b10d508c6476887b11d632bc4744213913a07de4398caf113d049609288ce83e704040f8c1f10419045e23288cf0bda272c46a8b1d022e17b481780110c3e04920dfc89904ea050437989c307dd064e2f68e1c8283399c81c888e827721b44828e1b113d04864358903121a386c44e411788ca11c42378e1f0015028603a84b903261b1a03ac0750bde004c2f281bf022e02840908141027620dc0bf40a1822e02840b7cbf3119d04ee0fb8117822e283c090c0a1119d045e05081170282233a08bc0750bca236405088cf00ea17bc43c8465042616046d5819711a2224442f806f056e2a1415640a182de01d42f285ef0baa06fc090823103e6344419c8dab15a21e2c4038d23014223644698117096a1b1c159835712de21e208bc8d911a221e479c85390f6e033a050c1f3024201d42f78013128e0b5415084bd0142045c09d41f384620484120894703e509061188f7100ea179446c82130b0208c40b78240846301d409082cb046109063ab870f11aa217c37888d2846313e431d41f383e6224210cc6e11606169a0cac3490909048623c816f1176234c090885f032a1b0446a882909be04a4092856300321fbc453819d93621ea20cac0750bde17940df8d1114ba05fa090c0750bca17bc0df81211a2225640bf412180ea05bc46985e5037e17bc23c88d51052137c09082410339048645d88d511b2235c2c08879114e05fc63e8aaf109e214c4688bff0fae202439687f5064606541428283024107de55781f683e701d42f2827503ee17bc2ea81bf03e62f9c0a08ad10f16201c5f98d2304ea217c1ab82b918f20a520f9c0750bca09d40fb82190a2607cc2f7827510f20adc4b788d8843305bc03a85e50bde06fc6888d95167216f426e86130c6e1aac1a389e505660b542d941f3842607dc03a85e50bde1e2c3fe82191672184c0f94219842601d43c5877f136e179413a81f70bde06fc568833917a62da45ff88cf11aa137417d88a710f2315c7478bb709022f5c15b839718b1084e0df88d683ef06fc03a85ef0bca067646b889110f222ec46c827502d60adc0cb8351191a0ddc3c586130efe2a54370417f91ae2244453887911760a4446c416f80ea17940a7c467000505060a78a6a823730d445588f310c6225445f876f143503b661b8583019f22d4443859910d9024680488ce80eb033c3718e0d00ea03b431b81bf0d8627ec19d8d0d012212f48018dab02361cac44888a710f22f7c45d411b8562160c67c88b4812301d40678e0d0d8a03b44fd86e306760b6203ecc350f1a393203ac0ed13f6033c371833b1a1a30d431b86c30d8a0acc79e8e0d01ca0bec06281bf00ea12d425c809100fa1df2048cc351b5607dc0b480910e5a1afc3cc879305ca297c0bf815f029207f4396879905ca0b9c35f8793035e184c24282ab1f96063407d803904261ab42bd852517c636ec3bd82310eca16e203ecdab128a1cac29d814080eb03b44fd80cf0dc60cec6868c3506ca18dc36186c505663cf47068dab035e039406f82fb018a06fc03e84bf092201d471e8a370bce00bc048877d128a0aac1548067031a046c25085ce81230ac40fb8583119221b40fd88ea80eb36ac35f878703ee02442da8c351b561cb435f87570f321e1c3c9870f0de605a415582a905ce0b9401c80fb029a08a40ce87630ece1d2c3ad873d18d201d4260840502fe386c0fe816e812336ac00186bf0eae1d1c3c3870f0de61014448885f012222ea0bfcaed112101f607689fb019e1b8c19d8d0d186a0d9431b86c309521b141598f3d1c1a36ac07280df037e119c3b48bab0aa211a4235800b00fa046c10c8e3d02fe229a10cc4cf04b905fe39686bf0eae121442787930fb606347e5867f0836181a0b4c58d1151046628088a4819f0864076864f160e25840df863714b204640b4815504da1b0c28b8f3d0952033a0b4c1bf01da18dc3278a5902322c1c10c89fb01d6039c0708d150c2605a428b817f1c7a) (ReplayFast.packedGroup 6 0xc092806081db30d40868583179203b2030c467016e01845008e4e80c301d423380b700c2229c800805280c330d403088b5116e22c44528b6b10e9018646b8c3500c2043649189750b060812076ccc31d8101ee46e8c3500c322ec46b88db16d621e2007c47508ce000c05b800f148a27443718a0107ca11cc0058e4f08e611b45218db70a8a2e540e6400f88ce000c05b800f0bc201844e9842f0dca16b47f88b0280c3119c001800f0bc205dc05b806112ca002403d821d07b61d0426d818d1fda11b406e80df186a0a8c02982c3096206fa03dc46d08ce000c22b800e80c3119c57e400f80ea119c05b82dd00ea119c03d8061001e05fc4b1407b80362c34503400f92c61b8c2338061000605dc05b848b003e11b403d800903be175400786191f7e184c20c85250a8a151c08683d7005e3b842548c3519ea1984283815f0dea03b44ff400f88ce02dc236800f028638cc0f08c3503ea0dd480282b3052e05740c6819f096214c424280ed0a0d07860148553151d077e2338003016e11b400486df08321b0c0f08467016e077c1ba41e19f7e33642a2825c83bf156425f419f986e1214455417f859e24aa0bbc6df00ea119c001841302ee178432c821b0dc505de0bb83e907e905de222868f1fa600a4129413388ce02da092c2d70781030e7028b070ca6343a03bc88f04ea05da021c0f5128e03d425b8c5b0186010c2da80f5096e119403b80751142232c1828889024a13ba03bc0430186119423688d500ee228448388cb11da249c0ef888880ef03d425b89cb0bd61b1c03b8873111621dc112888280ef22ec0cb846d0b6a0acc237892f00ee226c7e483511a6612143308dd3111a2e445d089870036195c1f94077856609d40cf80771bf61a9c09989a080ef0acc2da8275033e11bc0bf83d904de01dc2a584a682ff0acc2da8275033e24bc32b8ba102fd067e0cb85b51c7a1f843c58c8c825b17ac36140c381ea12dc62d80c3125e11bc232869500860a542da80f5096e23543638b65024a0acc1988dab02ee04b4068417790ee32bc464412d8d2a043c011819710e90496361820d0be1043e333851e8187010c46a80f5096e316c36382b3125e11bc2328695052a11b423880d104ea199c011808110ee22940cb8caf01ee23241a38b271642344c06f80c3173615e2068c5b5111e21cc627835108a5020613a85b5056a0d4412480f706263d8c0cb8d6709ce21fa021c0f50086190c46c4043824a2354040807511ba21e445d889101ea12dc36382b3139611b403a80430662178419d404384ea0d4401180d105f632b43718b050086043c80940d184b227ac1b7816b1cf21e8c22c89b11986245a040c0f511aa0494040846508da11c4237892f02ee223c44b889d10e6228c15d82511142096444984e7111e034436b86d31df60bec312826d113503461a8883b108e26c43888a1b13be1bb41b980d10a7a19bc096417790f203d40f481e108ca11b40bb88e9118e248471081c082ef22ec15b80f501021194238846f125e09641a881771d1a08c40cf82fb04da097c59081ef0cae11dc3d0426d8bc2262c7f6815908ee2b62118c15f02d6246c2f0898a82ef0d4412c82b704ea12441898177199233140cf89df0dda1e9c0af86610f021e34623828f02061cec02588e683d3094446c41e188ca11b448388cb11da249c0efc4e7038309d40d2c2c10ba5067e13a835113d505de160893b062613944204125928e03d60bb88d508ca233c23688d3125e03d4448812502ee067c295885f1c361f1c4d888dd00a62a4446d8aad114d067e26f82d3126e1f1c4d8819f0a56236466086ea833f24bc4c1849f197d0496232812502ee235207ac17708ca11b403a86db01ea224409288c310ce239447f89131372013c360892481eb05dc236846500ea1b6c238846f125e0d740cf84a9093e03d42f588251fda173c0d288971132224c451889d0a5635147a58b23155a227a0d2c0f50bd61b14159846f104a057c0bb846d08ca01d436d81c110e2244c0d288ee838311b4232817701ea11bc2f5882502be1b14159819f093e11c47f685cf095201d436d892f031e233c46a8d45034a2194435885b0a562c8c556886c834b09d43a9418f86ba014a07ac89108da0d7423288d302ee01d446f86db031e03d415b8875135a22020c7c46d08ca234c0bb807511be067c24f86db08e211bc497818f11b2179451b8a5b0c96173c1b1815b16660be417d80a511aa14ac4bb88270991063e236846511a605dc03a86db125e23542da818e833f0d740bb846d08ca01d436d892f0d8e27b415988d3112203d446a818f8a56063c42787cb126e233a0c7caad1f3103d646f8b1f1b563d2c0298c0301e905de236847108de24bc25a819f1396175436382b305a605dc03a85e50bd6237c0d283d9031e14942a5802f038236ac0ef815f031600741f981e11c7a2b4435f878b100e1e1c691899b113a1b3443941df9b5600bc4978b9504de2b4471e8807109a1cb4691879906ae121437a818d1ba605740e88f7c831f01d44e584b508ca11b423884a71ad204242bc857d08ba1abc0c78a3c834b119423684710056152422d8079094e15f42ba8449070e04e4290841f0d6d05de0cf84b50d8e0b4c4e5847102ee27242f881e9034a152413641a5846224bc01781a502ba3d3c0ef84a5160a)) (q (ReplayFast.packedGroup 6 0x1202118c4bb0d91089e19f817b82f63422108cc17086d06de15a81b6811311e404441458d9e05120ffc105103106e62c0849a80db160403641938012064a0d6c46d0acd05a62eb8628818306e418b4025804a003a020cbb3001d002e020800a800f001c0604005800a030203cc00500f1039647488a90f36150a062c86110ca333c43840b58fda2302055cb5b0a5d020626f8d1a80bf00c45ad80c50c7e18f431a86130be6005404081f503fe02ac46f85ed016a23745fb81ad00be199c0728939107626c451640e5918222fc3f685391b9502d64678f3b016a039447888631252013c44a40e5868e0394169813907160bec70386d510821e041ab8168816b08ec42f804f016902ae4678bab0db63d5c46f8b1d0db6235442087cb17fe120c24088450fea20ec3d587d70b26158420388bb11a22244469849518c202ac3d8821109922f0c11341ff8c7a237c31e803103ea07fc04080150c6a184c36d85ed205e1b4c42087cb119e1b0442f88d30402013c62781bd113107fe04084b5084507d604085ed182202041bc80810bda1bf4018863d03ea07fc46841f5963a0202098c4890d85039607285390262225a072ca4f1ef1036e07280db117102d649488d2810308d4040863d006200545ad863f0c6a184c11c823103ea08ec05a88d88477225c6278343112502d666081f50dda213c426878d107a092405a4239846a18f400a8635047208c6451892111163fec11842398c7a18d411a8031002a184c11c8c870dde213c426878d107a08ec44c890d1102092613a8bec84772cbc46942398db621e41de86d3189e210441d878d13621bbc13a82b712de1f1211ac347010200543208b5b0c7e18d47408e07046a0e3406d82f282430484474423584e208d417841f58a2212e409c8ca2810318f43098635006200542798081032209240fa8b51118e223c43b823184ea0adc11f41f591ba17fc0fa80d1113907d649c831310760e6c4d886ed08ca07d2040c4f311ba064412482310bfe0204627866704ea221410685d2810308c42ff83bd041a0204068423196a223043f683bc844b22144638c4b1165086e47b85db10f9084645788d283ff237c0f6c8d511a6217c45d84e303d712bc29341e9869226420e6cb8110ba0afc43b4143924e244445b886f11963b8c4c8890681c7096438040b1882a229a01fc8ef11c622a443088bd1322239200ac0e3002a09ec31f805b1a3a00c45ad863d0c6a184c0e6892f016200fc0a1844703d214e41a888be83d3050c6f7805f0cce3de4427884d10a21f5c41e882300c6098c05a414383c2017c33386ed109a214441e8823016a176c131841d1182375c45e40b5911621ec6eb887e80bf248446388e91c42105c6e4403f80be144425c803f1d2902c600a863f1a3a038c0e6892f00b600c45ad863d0c6a184c05883471a1207ac0a140b182862eac2a8861305e60bc405a80b103da1814301800b005e11a41d286db1c661134369844f108a1cdc46a41cd83de05ec5908e6306d1038e00a827b0c7e34745ad8635059628347d5809e802b2d6c00a8677002a00c431a8c3501c609ec23281cc8397247c4598903110a21ac463890d04b21a4a071c1cb08ca22ec46c8c351ea6213c37686670e69005631e803116b618d430980e3186a086c2ea85ed03d207fc36d820d19560844273867b0029086e13d821b0d89072e16781cb097a2dda071c63f03ba0b2c3208b5b0c6a268c2f685a501c60a9210dc2b3059630d40f481ff041a0054273890710fe176c10840159ec60052108c90710fe22b446086670d69083671088e883ff1b4c1de8841108e2d443c687110fa2199c4598d83110907d63338416813f0e4404f838a83d7397c36d8a2483d324845308a9f07dd0786476828d120d07367aa8e5e806302cc0e684670061073623385e108da02cc0be8782828b3bc46a181ff1179005645488ed1fc623a413e8014816711d44b1814502662d6c05984670006178426c81cd0d0e20c41ed41458c823aac233846d000617840ef84db0c0205120efc5470a8a13540e6c02f03d608ea0dfcb2712f6261a04fc239042101fe009809f05a212ec55d810908d6119403f41bd89c624ca0dbc3cd1a0905de15d827502d605da0cfc72b07d505fe13a816b187905f64d48abd0bc212ec513817984b63004046417781a60c4c408412b80120f4c34140178f5a1ebc3b88725002e263c296812a82bb017460f40bf8a9a02fc1cd414788ce01ea0a1c1b7122504364478859112a078c44c409189760b5c65f407b800611b42f4856680c317340de86b8801f003c4b08061067a01ec0be8e4680f701d42338091021a02dc03d4091801e258423380030bc2194c0bc896480c30434007850300c2119c05b8090821b018400785090a06258452089bf042a03b4165800f0a06119c00189d1016e393a076c3910712042c6794061801e1424281896108ce000c05b806101da290436389bf042a04941c880951bd2393a076c00f12c203b419e846708e611d4175850a81db003c281807508ce000c2da80b71c9e06bc32185e9087a236c07688b7021a2462076cdab1122229c61a88bb1986213c3c68d05109a1e5c3c082fd15620b94076814680c3003c2818467016e0b5c1688e4e801f01d42338003016e003c03084bd13521b1c51482d505b901862368467001e) (ReplayFast.packedGroup 6 0x1d0a162c321053d0b06273862508fa1b4c41d89b10f562a441a284c8842b0e4410a86968573017c23f86b108b633f4304427184fe1c1212fc4c905be1bba109c213114108b614188988453238426f88f2841b24841068f9283fb00a41b441a998ae01c41bb41758b963f0c6e6884a816b05c4426883d000216fc023c173016a24ec023417383521b4a0b8c47b016e2cb20b3c5af073e262a079c76d11ad03360b98d7c818f157c1e8863d0b563b642078e8b160e281a057c0af0b5902f63fd883b0b3a1b540af82fb1c8d02be0ba8d08814f1894473404791ce139c48040218d621acc2e685cb08b602f46b681a6800303cc06680af000212e436382d30045000605780f30002011c01081611189008607980af04a600040238021118d011e07980af04a612e43cb877f061209dc6768bf304be266c0af8467008e20fc0b08901018e2c3c1ab80a71ef9058625c812c818f1cbc60789150d422472053c77f097233b45f9825f051e00d4064816102be20f40b386ff09d61dd436c86130c42031c114822d05521e3442786f5133e119c2328340808f1dfc184827704be0a3c4cd8797107a215c442887f161e0d5c023872f1efa07f40a480a70dee13ac3ac86d90c5e05c212fc28704e20ae442b40f391aa20f418480af135e031623388d2815f1dfc41e8309015e000c06680c501e6097c66682c083b70d3482781da8583242c6a582d50785097e41e80c51d9e097c3678f071589097e0578003107a3b3c6cc8593018a0c2436782db1af625dc309867d04bd03ce06280af000620f418486cf05b635ec30980f30b263b3c4bb88ed0cfa179412fc25f0c1503ce41e83091af6184c001877f11ce17842d6815f15da0acc6a540c5819a02bc0018287018a03cc47389d1052717844e5817881e7031406680af00061dfc41e82870b263b3c47685e517ee03bc4308293058a21ea062c0cd015e000c41e82c11d9e1dfc07980c48583033405780030efe03cc14382c10bca17a478a42c19a962fdc1b0886881e70c2413b82b305a60b544cd828f0526057c02782c110d102be05780cd800222ea057c83d0d9e0334057877f132603cc15982d31336057c14988d7058317842d7898b00121e22149c30904ee0a3c4cd8287107e306479a40f3907a02bc6a588d71d9e031653f88dc815f00043bf883d015e0314471890112062304079829306c22192149c8e317ee17ac18c890681e71b3c066c6db15890316467883d0612333a057c8d9004309dc5da40018f2e20f413b89390696184c7be81d1004202bc2c98263018a0cfc0008bb511d10006233883d1272184c3cb834b1efa074401080af0b26098c19f836d0002164c3bf8277050e0b6c5da82ec800300842f784650dfa00842f7883d13721b3c5d58571015e20f449c82770efe0c2400082b30b2e1f82000cc7d10aa1c4442787d70f1a20f449c86130f2e0d2c7be81d1004202bc2c98263018a0c2454089b914160334205827718120db43bf82db0d9208c425482b50c361f4c3bb8001190203ca062c36d0efe20f4184827708f233340fd8ccf018a0cfc00140c58efe20f418486cf0fe623fc1b380c4815f20f449c80210d2a09dc3cb834b181226e42058a0b019a1c8440b86331efa17d45eb4021907a26e43cb834b1416033449c840b1efa09dc604877f06120a4c01a87210e321d743bc874911ba24ec01082b515d900860a48171137203341a588dd1e522ff406387a3004219bc4d880af098a29c2149c28f05260b040a488dd0e4224ec202440788a214a42b040818a5a0202202c75d02e10fde1fa8e010a310fd67d886de87df00241c743eb9b42288c5c443e9868221a466888f487b718bc6988cb287a71d441a084170a72041448443458c4a1b4c41d89b110821f2c37586ef046619b407e89350f720d141fe83ad07cd0d161a28487006a06ca0f0cdef03c10f3639388e0847f21dc4638b51047d0f064a788e4877f2224437859911f50e960888004873734240f7895b11710e3e305860f088a0fca1c6c02d0052155a1acc35106b23ca2141c2831219086e10d8e54871312543ea89b709010e1630b8b2e82af16bc0ab8c0c8163211c38880b086fb12dc36143778f8e2854672409389721b1c28784211c26024c05043759abe233a1b2c8dd11b621e446b87151122160c0bf40ed960e345410a80ec86c7160c46b415d897227a2051c2d10976028c0ae4177918e3cac0bb412b8bc204aa1b0c3090b450d362f085aa868712cc25a8f44867f19f4305423f84fa08fa068c89d10e622842ed80d0867b3474123433b896a28a417c4317862e3cac1a88b311e322d9a18bceb90eaa0ef442786170f1a2024464891d1506221a182c515114d0346447889d0bfe034217cc55900850bae47c899d0f1d038e43e80e311f50b763128d428127257424780930d090b0e27389d6857f414c3f042a590f209c615b82bf10b104d609a838b071e0ccc13842a3832e065214dc841109e2d4c311429789c622bc2fb8da6852b09d44ea85a2851b01d446f426d953e28c2131ce5111ad007e0ee838b071204e4135801e84bf17e42dd8c4284b714f41aa86ee84a712e44f64249812201fa0c1c4b90536060c2d4850d091d05ee0bd85ac8477176c4b786bd154908e64008969069908d628c8cfb1a1500ee29584df0bae0d3442787cb0076)))) (q (q (q (ReplayFast.packedGroup 6 0x20f429584c10dae0bec42987f509fe22ec46c8313155607fc448885f11a2291c16880068103266420d40318062076a034c34909be0db423c8011057a264446f8075010201a40f58c290326045c07f889481030af41a48991051901a623c83490d8230a444888d700d2153c46c406982520af41a4827d09be16047dd8757032a1e2c3d287f10e1e066c0cc82ab06e20204203806905fe0c041d540a19122217c17e814105b636ac36088cf009e07ec407877d1f8a1b72012c8df004a02a409b811f051a0284453834b1122146c46d81a111b2162421a8c5e8343146c00788d311b6229c1a580250ab2153c43c8b6b11ae17844d489cb149a14e41d0415383be259208fc1370152237c08f88a705fa09dc1b6802500ea080c0a981a119ae079c56b884f0f021e341488a5e834317b40114153914e01d408b8022823f02a409b88df004a028446b88a700ea047c0f381531c7a09dc5e48ad682a7003c469827706960db401281531a5233842c1884f088a21b20a9c5151396234208fc11f119e229c17e828706da0094402814110c6054c0a783d082a701d40118cad04ee0a1c1b68025002214540d181a104e637d40e4818d049e06b4469411f850e047a09bc0a911be01d400c84590662079c44883510dda236c426827506c61f82067c4b510c502a646f80cf00323dc400c889101261164467813311a600942ac8075026e237446d88bb10be206c6ca887909ba0b4c38980a8826f04cc4698331004a054c09b88f482a723144348d9509ba1c4a09bc019023f009407a40cf91be22ec06789c911ad034658e85e10dfa05e2067c04111a60ce4453811f02ba27a44d18c6d04fa2344254807503ce229c0128539084a033c1df85830c2a1f843918dbb109a20547f180d110bd047e2c9833900ea047c37e84b90baa1b1c1698364823f229c467802510be0104469859300ea0ce40f388dd1122236c38a82770b06047c40d8878823f0b4c4e886c711b212a46528723109a2054068c5fb0bfa0f841f183df03aa075c0e980d10e561f1c09b895309d2047a09bc35b126a14f46dd40d1850a0b8437d86f50a7a24d2012c075097a256419d88dd18b61b1c15982d5004a0c1409b88d301a221dc44788bf04ea05ac29c881b119232b422c82fb114e30d4576877d1362251439586f50df219bc336807300e22eb209bc4bd0d8e0b544ac80750a06003c09989c10dbe2c0c4a081370af215fc2a2846081a301d446e802516ca12f436382d505660cec81385d518b62564068845906c9034646988a7186a14544398153112a096444f8cad19c20bec6394025897a1b1c16a82b300ea0cec62d88dd12b20cc401289a903e6229c61a82eb11a6034421b8539182a21e2182c4bd0d8e0b5403a833b204e175462d88dd12b22d94732889b060a11641978133122e184c1a08adc82a7199444d8153111d10de46488cb118e21dc13e843688a31f543eb89b7109e1cfa226c6610b9510ae215894284db09b439844498bae16043f087230eae1dec403881f102a088c3f28b250372095c00b4405847a135a1d8c9c51cf630421afc67d14b617e42dd8c431b5a25fa166c617102621045c584c30da501462e08d4d1ba1012e0258051129508c61f6883083fb2434488888106be3a2200bc663171609a45048699002e0ec206ec6e1161a178a02bc62504b2336a003c29f053a082c17b81fd20620374002800700ad085603a82cb066e085468580e70bc5073e16b8230812f064c0c0842701fe004404b82cc81ff06042f682cf039e03fa080c1010809111e37485ac8653217c46888d5065222ea222c78d15d622ea21dc43b10bd110e25989a8887f07bc684443d860620ca02ec2d100b910ee2578e40886f1a8c532442f97aa2072101c50f09721bf42cd8cd30dbd017602e82031a110976016802904b910b6324890086c3223c1b088948847219c479806f09f5108621085dd1071108644485d9123d078e42f88d51176078c46841ed83da234220fca1b10ed06860d0867e883b198430581e68837098c369406b8fbe20f436d8acb0da61b5c26484c70c5a18ac0658399085a01aa20ac0191121104e5d58f79109e1f5c468872d10a61fd446e8bff119e235424a88d309be101c448884f0f962f1c5f04411892e13ec25588bd06a218721a2c34511a1049e1888126881701d4367891f0b020f6a202cc070bda07c21c4c1af09e60e221f3c8f711f6199c1bb40d3856a034c3c680d6851b0a3446e43db923201d448d43d386a201bc6a38055112d0f461a88f39105632d442f430f8d3a21e211dc8dd09e6236445d810f86a2199c11d887d032e0aec087830f0dd908ee43c8667057637fc6ef884f0f1a202411d417782ee24521e4c19710f10f0e79588c7110a240c6648ce0873f37fc468438999820dde0cb86eb109e1e343eb88090b82170c35e88d1032e390442f84931d890d9e3a8853907a6241a1b0c1e310b10d1642f81e3117500ee255803a84b7286429c84e719fe1bbc591823304b61c1c3df8345142e12541c4871f0fa90d162c0853909ce16dc1e483db07ce11f426386310fca21142b241c1912a21f445f81c111f90cfe44888df10f2070445d41a591361c5c4628883034a246a0bbc89d110a05dc4904145828a1b4a18ccd2108220fba184c5f10d890bb630884430a65085619b8697042a) (ReplayFast.packedGroup 6 0x13e04d847900d6011c07786cf000602dc4f685e514fe229c25a82b306be01845338661009d01861318dab1af60ac442c889506ae34b2027c5e513da12d41af8a7f0b9617340108ae1009e00241d181a700521f646c481890ade136a027c4b51b720f5c3b0868101d20e0c1c384e10af5011e23c806b00f6011c05a82a1096a013c46980030bca29fc33e8a5b05b201842398760816b01ac02386cf08f212f412882610006234c273833e808f224404d86cf08f201ac46e80b5097a0cec07c80b711a6011c090883b05ae26c465f83671ef103e6035809b112202d419d84bd0d9e11e44538e8100020b5c4268cbf1712000c1b340b588f2050407c8003016e229c6d58c3500021e2c42682a9127a02d401140f980d615644698043009d02d6330818d1bb501ee448807b01361b3c23c806b01f20cec46e81e7016903e6035807b097a026c1288261139d01ee23c80f9009e234c00180b700f6229c44882d90a2a1b1204dc09b01f30be403540d589ce1f8c420884f01a9026e04d88d309ce01ac07c812d095212f446885391c821f543eb883d0fbe213c66780d581aa1b4a07cc4790136234c07c812f026e13cc09d40f980d62c7407c804e826f056c0b3809b08f204bc09b416789521b0a0adc09b11a6139c36785d50bc217b409d813709523ce45e6833e8277234c27386cf00d621f40e08993073e0f9a09bc8dd0026234c27386cf00d6224446c86670472095442f833f00ce28ea04dc06b08f2000c04d8292825f17840bc40d18bc2272c068409b80d62c7423c80b7114e000c2f0809b04a2272c53f81370cc204bc49e41378bc229b45de81bb02cd026e23c80b7163a3bac453803103ce026c367883d00021102097c84f109a1e34000888f112a088442c404f8982013c447889510b212b41e9404f809e218c42e835118d5013e273804f074e1c4c45f412b91a6139c46e812b10821b4c31288f50e2621a2095c7810fae0fa4095853910c621f40b5892c8257139c160887d0e26215a090c4e702e620ec4d886cf0382069429c82c1083d047e49781ef076a182c12281aa81ff0f7469040fd874a0bda079c8d910f239bc46d40cb90ae07a443b40c9885a23d205cca4b06c902a625584950f6236a2035c47911aa01ac46980b7114e000c27880a90182014c1ae85df1df63bac1ab8f97108220ec4238d67148e1e043ca8711028208446cf40a988f202a446a806b11a600c405b88a70006178427886cf03ce02e41268357077902e623c80a911aa01ac469803103ce02dc45384f10172299c75340b991aa03247cb852508f202a403588d30062079c00185e10d9e04bc05b88a704f61fdc09586830776295c1ea83f909b602e4017821f127a14dc29a84f1109a20f436986d709ee081c4aa40c988f202a446a806b11a6000c2f080b7114e03240654031800602dc01840cb89e235145c340c989522ffc4988b090e9e014a035c0a911aa13c4064806b0bc2351425489a880d7235427880c9109a20f4369852b0fbe131c1ff86d7040e132406580a90b2603cc07e80c9109e20243e5884d11aa14ac26080a90d9e11e42788481095224c458488d911ba21e4279866700d61f9a07ec0c9109e1f2c42680a911aa13c423c86cf0bd603f424084a917fe24c458483c70e9e0cfa07ec4f1107a1b4c29587df098e0ffc36b82070992032c2c980f3872a308a064c8d50a561304054847909e203cc06480fd0402120402283a901fe11fc4a68d87185a0b540908b23027503fe37586611ef22e0c761805f0b5616c430585ed105a0b2c16240fd88f22ffc49889470dcd032646a80a901e6164c23c84f10bc20324309834d075212045ff8931078e1b9a064c52b04661bac37784f1165e22bc41d84310f56132407e8725126a1eb43a58b87006a121c1ca83fd076500d601a80c9015903ce29584f10f8e1f2c3d588410da61b5c06ac2070992032c26383ff0dde1bac11980fd08622552054c0a901fe234c06a88d50a560db427880f3109e213441e87df0da61b5c26384c907fe032c10388d711b21c842c0879f0e5a081413a831c81e7235429586eb0cc213c41b580f30fc6210426386d307ba184c30440f391aa13c446b8b530a5608cc23c88d90b0235fc394827917fe251c49840d591aa03fc469852b015213c42da80f30d2a047c420883b13621eac26383dd026e098c5a98b87037a1bbc1198daf086217dc39480d50e5904de2f2835d0cfa296c2fc86090c720b8c3ec81a7130e2e6208fc5e50da6106c309835d0cfa17e4358823708be069c0ad860c81e703cc295811f0dd608cc09b88dd09e21b5c36982070cda1db42b6889b16a62d5c4aa41378a56047c11986eb0dde13c407985b5108220ec3e587ab11ba132433680fd11ae224439482c10c4a09d449b87b310f2369c16a85e9197e40bc2c284a9079e148a079c52b08f213c4060811f0dde0d1c46e80f310761eac26480a5127e144a08fc84d107a03cc46e40ff88da11e407f80b7114e3e5c5c340ff91ae11e405b88a701522354278884d107a1b4c31280ff031e27da07fc00301822372054c8d508f202a407f88d3016e30d44fa8c3281ff1b9c054c4f1109a20f407f80a911a503fe23c86d7000602dc77580c11b4102a623c84f1109a20f436b852b11ae1db445d88dd062636cc44888a701821b3c23c84f1109a)) (q (ReplayFast.packedGroup 6 0xa3a019c037006501e65908b270226037c00240658b0a100a028c313036e09d40d8404f8b02150402884010b8e1152026c00711bd01260118872808f384416f882e805b17bc0e740299016202442882cd1705008645d801f09720a1c3678029004224540bb81e5123e189423380bf08ca105a015c9a5169900a600f8029005617b40fa80ae8057007c014837902c20c4c016886f1bde00aa016c313003e05840148379005a079c1ac402d966221b4015c70b0ea900a600f846700420f0c23288f680430d44069401f800e233a00ec3fb1b99001e010806b08f2001c1658f1318da3cec00e8d4b0006234c00f88410fae234429c8e40803f11e40108007059601ac00e8d4b0006234c6368ccf11a211e4010806b000e31b4165801d1a96000c4698f131e7614e472180d4803b235c0358021000e31b400e801f11a613d44e888dd11a221e429c82c0803f001c00e802100d611e401481e7003d00a600189d1016e3c4c1658029053a027c09c8eb71f362592014c33303ba0cd475583ed02a62a3c0148e5b0269007e23c80b7114e00844d185d50596098c00f87ff038a057c14e82fb14ce1b5200fc479016e00ac4534007800e007c23688d28057213c49e401f80d6001c19d84b5003e00ac4208843108e1f2c411871111ae22ec00e802100d613d468c8a4b0ab2217c46e88790c4a09641638b110d3e048c337866d005a0ebc22a87c10f861c944a983551b9d00b6163825909ce12042438d370092022c0d9837308520b02015c4e70042007403580070676007c667841b1b420bec1238e0f125d001e00f802108f201ac015802d097a0b440038003197e11e405b88a7003a011c46288831cca0aec6c1843d0e021e8c0e88613136210740b8404791760c0c05882dc800f001c468403380660aaa003c8d309ce01ac25e802105a21b2400e853907d6001c426819119c1001e2738479107a1f7c66784c905f60294003829d13ce070c179402d9e7600b446988d1032238fc02a402d803e007423c80b7114e30d4016826303ce051c6de81cd023100b645d8479016e229c13e8c35000600ac00f801d0d9e00b43308c130f161e946c18047039a215c4b8887c808f17a46ed823102e900b613e847902e236f442786250f1a21a457588f48057007446e401f803a2374010802b0bc211e43fb892f11a201ac010802b0f7611e400e8097039a007c46980b70062229c61a81e7127a213c426827d0f1a20f439686f91f960c2c2c8858f0e65007e035802100561eec79d85e108f2007404b87f70d06073400f402b804211e400e809700d6000c279802b067608ea015c8bb003a008423c80970006234c01588dd08f2000c46984e70042007404b8317005a229c16183031e02211c3338711044900b602f811e805711e479d81e1117600ac08788f6805714e472089a51ef1007e23c80210fee007404b84e71a8a05c433081e715b2069c121823d005a280c73a88a7186a0d34670861301c622fa00ec02108f201ac032800311a6139c00e812d1b0e17ac25484b51a8a05c433082b9129a14e47ee8416803b11e4010806b00ca000c46984e712b22bd401589a3059627a463684a9009e184c131804d0fc621044278ccf05f6007414f8047030e0a7200ec01d04d6007c040834715b61ada023d03105f622e47cd88a7027203ac12f83910a4a1abc2bd402b805601ac0108065096a12a423c800311a6256457a809b009d00ae010806b15ea01944ac802b08ba01ec023833d139d011e035802100ca00ac03c845b005e03c403d80470f1a2bd47a84047804201ac03284790006234c273895915ea1b3c420884f1bae333c20d82fb040e091c4538c35041a3a5c596830d13be18bc33c8954805701e405a802100d6019423c800311a6256457a802b1e76273c0278613008d02d6010806b00ca1b0c23c800311a6256457a86610d4e00ac79d8171009e0134427402b816a00ac2a5857d021211bc77f40b5805e152409e4079804201ac57a8065202a11e400188d309ce256401480790cc237ec20d8841107620244d886eb19fe149472a84b5139631b4353813c80f311e4010806b00ca000c469895915ea01e416589e918da099425480810d6e184c02740818ae611742c5407988f2008403580650006234c273895900f612d44978029005a002403c83d9094e09bc292808080f701ac01089591e7611e4032800311a62bd4027806b0042019423c800311a6256403d409b80d6008403284790006234c4ac84a900f70134427807b06823cba03dc8d91176096c468404d91a6139c3e587d7090612041f4885f0b2a18c4024804d0e5a09fc5f1404f89ce375c49488410ffe1f2c3eb848107d2217c1d683af0092013443c816311b1011e3058dc10d6d008603580471326011c04d86cf0042013c4e884fe809f0084035809b08f215644488023114e02dc021812a8043011c04d806b01de0a9402788d309ce026c035804701de0084420883b0f021e345ba889111ae1af44d886950b06160443c810311b205ac6d789ed125a14e406740218136011c03580ef009e234c273841b1bae333c309820700f60084448831b11ae09d4396872b0e461afc42787fb10161e4c0818879202a23642048aa480f701ac02788d31bae184c04d84e70836011c077802100c31d1446c402193da179433e84b50041) (ReplayFast.packedGroup 6 0x111c01e836880f7002401a8253000a00dc03d85d506c901ee37e803480b3119c01a4005806a002400c88df00b2001406240598c26098c2f0817a800b13040428037006a01fc0ae81cd0032094c00481e70972237c14382db01363ccc427884d10a221543c6883d10461c446e584dd09d613b40028087012e01642f08c7f08d205ec5f88183031a16bc1dc865b0daa07e46588351055e01bc46e885704b2029202cc035010a094c46e808505b6002401b82870032237c01a825302ba079c04d8f33109a20f442888231b9613ac276805906a2213c3ff8a4b0982137400288550e221c6c03f81cd014a2a5c732807b110d016646488c501562a02002c009006a02140ae82531e66213441e8005006a0214129800908d2178410e8c1107e1001600c88df1e46021401a815d08ca0e344f084b9006e0bcc089820900b2001400d8d6a815721dc4658463190a32c2052c69b06e6113c08e80ce813714e404bc8d1010f119401a40858032237c01a8009010a19dc1658a7f03ce04cc4698087037a2352043c61304c617844244085806a235406284c1006a006446f800d006e01fc004852b03da3ccc221884d04c602ba01bc54f006d01e600488df1f2e079c375884d107a234c03c88f911f615c456540798952021201bc9d1006a17a4608803711be17a401a80910d8612e47cb8087028e01e404b4087806a024401b88df0bd21b0c25c8f9709520504043810d1f2e00d4048800904ea026c4278f250dd6286c14d88c281371e343eb80ab031a14141e28467169a234a043c895117e36044314079806a024401b88df0012234c131809f010e063442287f510821f5c7cb85e90136173c1e280790939026e0048035012200dc46f88d304c6027c42287f51f2e17a42b881671005021e00488df11a6098c04f88450fea21047cb8141010e025e469888f1132225442c84e3041d021e3c68d6f00f301e477388f280f309d43eb826311a6138c0648043117e218c40180870701010e3eb875f0e5a160c43640378012003c01a8465012602442f480c30d8612a41a28009121e226448588f310ce09d42c1806f1756002a01ac8cf000e237c00c8075004a02dc0048035064e03742f08669078e03d201ac8bb119e001c46f80750012079c00c80b711a60b6c1a886ed109e00dc26f852b006900de467800711be01d400c802511ba1ffc01b80090896010c0974037919e001c4e8802511aa02dc00388df0032234c26f852b006d00ae1a88025000e12a425a802a80bf007c012402b897a23842198054801300ac01280070012233a015c02b0012022a015c05f125e00ac26e83f48077234c01c8a1b10aa1c44427878d0f020d4401d8899084619d413a8ab1056a104c16b818d02be0dbc2f48790807706bc46982290072286c42787d70f1a1044038807310aa1c443c084df112609d455882b50a3a35e401d814b045e2ffc0134039917a137c4614037816e234c16d88bb006b00d4448402b882a026c00480b711a60b6c01a8009016e234c20a8275012e026c0158b3900be0b6c45e88bf1186231c25581a919d600dc3ea884d169a05c41e2866100f100de25589b70fc22c0474783a9072e0d344628451177d00d613a82b5143602ec28e8aa3109e21340a887810fbe1324263803901f60e7437f874d006a00dc0564097801202dc0158b390032025c448409b801202dc5d5409780ea09d401dc5b5082500ae00483f502aa18f403a801900be257c322894109ba039c07080b70136279c49782f70c0602dc01d84d3005500ee5d583470cae1a5c16a83c1012e1bba015c8d30056104c13a87171126225444c889d00762282015c079078a2ffc4688191005501e63ce85ca80bf017c4af8941117203841fa405f801202dc0f783190dbd00261fb807908ca3e5c23388d3001234245938b21014a0bec02f86610dd6213441e87df017e03fc26540798012342459384671642037c002810701a601e47a640ab991a0ab416488be810b00bc12a405f80122e84684402f80de318a005cef7092d0026684800908d20bbc23383a500360e3c0058be709a600bc042868700be197a017c4650016119c00483a509a6038406d88d308d20bbc052898705da0f7421c80cf1756132c3ef884d1559002e00482ef08ce11a40888ccb0cae14ca004c34708ce002c68481ef1172119406980ab07de34846b98e5d0a5e103c206866112f600bc269810b0aba033c03a8bab0d221bd41a6884f0f1a002405a818d112209d46bc904305510026232800907ae260a055c4671a1222e406981ef11a6184c4af88df01aa134c1928e0706f602ac4ad8b61083219844bd86870af6038e0de87e881ab342445c895f0c260bec232834701aa172446f40d59a1222e44af800b054e036c2ae846701a607bc004865707e614cc0df808508c2033a069c1ef1a2a0c62005c46901a60c8475b88b90015034e23388d30032237c1a38d0908ca10fc45c82fb1a3a0cac1cd866112f6332c08586ed109a20f43ef80bf063234841ee840d019e3e5c3de84c6819f12e42bb40bf8532237a05acfad07ca15a40c540b191be01d421083db122a176c44140af907a2cba04fcb2f0daa226418988c2805700ac670409b96c6178a04bc84f0f960902045c01f11bd020607e82f080f7160c38189850b3a0f8c0a48dbb131e09c43ba40378622))) (q (q (ReplayFast.packedGroup 6 0x2244506802b03020162015c0090036001446f8f97000e079c467807f005321e446c84f306ed006604a813e802f006400b8043005e164c0144019802e02dc469802f0b26001400488eb11d200ac3678075003200940f388ed1126239431380508057005c002802f0b263b2c004802f11be005c00288eb008602dc469801b15ce0f3457486db0056079200bc043002e00b400d803d06da078a021c009005e164c0028772807b005c017859306da001400484b903ca273a00bc02f0b26001400b809309fd005e00d88d1005e010c004803d028e23742eb805b11a6079c23c80051532006c03588df1f2e005c05e8a1511aa033421d40178bae0db404f8841108620ec3ff88090e5a208c40a82230f5626545a48b2504ea35340dc804f002e227a035c02f0012010c46e85d700b6079c0028a9905b60064035890f113209d439687e10e460d3c40988210f16201c11183cb04d2095c5648b2517ca0762035c019005e002401e814711a6237402d81e7008611e446d80511121016e46e802f0012156a01ec00903ce010c002802f1532164c210806b00b6396400c853f04ea1c2401e888880d70ba4012405b800a00bc210800903ce07f446e8043005e016c08288de80b70024017804300da221c23c800f0032234c439805184ea1122025c075011500be0178043800a2362017c009005e237c002801b004a0d4403a8e5f109a105413a82be805f0d441b68043109e21543c0878d0e2200bc00f804b00b60ad406b805080b70024131835106da006c002889d1bb2058444c836106f221cc2ff8f7112dd012e1b683510086213c017801f0012098c02e80050036004430f804b03ce13cc03581e280970024017826306da007c02e801b02c2078a017c36d06a2010c426883d109e2024003800500360024017804b00b602dc47188eb11d2238472986d30daa34a4592828b09da0c541408a7280b7235c1b683510086213441e8939009600bc427805b112201ae25c88090f1a0d440028427061e236202dc36d06a2010c426883d1272012c017884f0036016c02e81e280b720243c6835106da006c002889d11321a741b0837910e5012e00380050012079c5738e4b02c21e1405780c48087001c002801b00121d543768ea3129a392c0b08f96806f245c02e886c805f213441e800706a2001400d80090da61b5406c8315005e02dc57388e311d62384729828b09d60f8c69482710e3900be426883d0daa0bec49c884f00362244578802f095212e47cb801b1c862342017c5d50d85006e2328009003600bc03a88df04c6001c00280431c7a02dc57388e311d623a443d88e7037a17645528ded11ca201c6368289112500be00d8043000a00bc25986d0805f016c021801b000a002401780250ce2001c6f6402f816e234c02180050012237401b88df000e23ac474887b005e239201bc8dd00b600240f38043003600647ac8043000a002400c80b700361b3c05888dd006e016c0f38e3d11b20374363807705f6257415983f9009621cc29f806d1135012e13a87090e461afc44388830e1a202c40a8787069e18540b4828f164a2e2c1cc804a806f010c25a84b7006d016e00d80050012016c367800f064e00941d880dc80b7006c00288df000e3b2c00d8005076101660a388d30012079c46f8263000a038a021c465119e001c46f802502aa00640028009003638f462e86e305f6224414a885e8053001c46f802502aa365400480750032001471e88bb06a2224404787548037119405b88d3000a002408b801b004a12d4003812d11d623a4729887b11da2b9c27980291549006e08b801b08ca00dc03a88df00d6233a01bc0b711a6001400481e709e6022c00c889111b209d401b8923193e222201bc89104ea233c116822b09be020c02c8589110d00be1c28ac114c9006e19d801b005e237c02186511789006e01b801b006a010e02d84b708ca251c021800500ea237400488d900b30dfc448404380ea237400481e700b62c2405b800510ee221c44288730b1209d4395881d0b4e184c1734037896e2c2423280b70b260014004803500ea00644e98b3911ba24bc2d885ab1ae205640af85d50102004c17d8c1f0566010c01b8887110a21cc2c48275033d010e0048077184100de46e800903ce001412c88d9032e19540da86bd0ed6084c3bf87b4806b237c017c00708ca233a005c0211121001601b80050016184c01780350bc20d341db8465088e023412e81a6805f00bc00586130012098c37088de805f002c3098035001200bc13188df139a257201ec615110d00be0058613000a00dc01a85e1069a16b41db8217030a1194223400b8016178401a8005006e11943e7813102ad002e005805911a5002e017807b00ea237c00586d31082179401e804306da021446a40438f1a001401b803500120b6444881a5138e09d4211804303810216004807b00ea237c00586d3108a1fd441d89b10bca1a5429581bd16a608cc330808513da12a46c78ab5089e09ac358865d07f210aa042c00500f601d446f81bd0a56002444888c904ea0a5a017c07b0bca00d425d86c28017130401e807b00ea237c5be800509c6226413a8009171a160c2f2803513da30445d584a90ae200bc005407b8012001401b80b8807b002401a82530126001401b807b0bc2034417c808d080a055c1db8d0904ba) (ReplayFast.packedGroup 6 0xdbc0a6824b003e00843eb8018804728c442a8711056a0bf4117884f0fae09b40388073069238cc00c401f8bda001445382d7038e057c576401986a6009a00bc017022e008a00bc02308ca00642da8003001600146d580110012229c00f88df0202005c0f3861311ba16d403b81f705ce0bf47878ca5103d008e00c85b50022002c01183090be20df416c402398ba22ec004800b000a229c23280190b6a000c050401991b2003445d800b11220014453801b08ca30d43218267119d00561a58bea8027002c448401180ea237c025800d005a119401b400d8012002c0028e4e8017002c03a88df0026007a005c00b144e003400a801111ba001407988a6802b17b4014401380160024051831f0025002e006800b059e00d400a89c50045005657a800a801f00247cb400b801a00440078015001600240028f9700623af200ac00f11be001c008800d000a13cc0728465001a0062007c005114e09f40e68011001e003403a81e7001230d407b83c90395004600a801110be22ec15e803880230054008802f001a000c015861f03e100e645d800d002a00bc00188d310be00e40158005114e0d2400d807504fa002403488d9007a1e9c01f840b0546222201fce1110f100f63c6872d0b021f3201cc02f119d00ae46f802b000e19ea011c00311a6006c0048005114e008c295893109be00e4430834b02520cb41ba40238036000c469852b12620014345802310a500660048f97003100be11a802e806b0d1400d402f805e00d201bc009000a0ca4453402f800a229c00a800d138a0acc167800b186a08fc233802f11a500d600288a711be002400a83288063237c00d8005114e2154388887910be326445d4019800a30d40e6807d0031008e3fa84d0802b006c0048005114e00a402e803111a614ac011800500360034014805d002a161c018807511a614ac61c4029800a229c006801b029e234c29580610409008e46f86db000e36cc45e400d8046003401485e1044e1fdc4974029801a01d446e8029004611b4469801b0112233a014c4650047008c468400d8046234401485e1001a237c23680050036234c271852b07d500a62a7874f039a00a2017c8df0036138c0e68009000a229c0a180cb0932275a015c8df000e002400288a71dba00fa014c8df000e006c00288a70d8630441a188bd060e2182011c023011601d446e8491004600240158e33000a229c01488d3003614c425f8d19119e137c26887f10ff21f7c38884c910be21e402388ba805722ec248802300122ffc01488d3003614c400288a700560dd40ce87ee805712440be812500ea2374011802911a6006c00288a7023a00bc1a5802a805f292c2988005114e079c46784df0e2a236c43c88d7152e160c217402b94520494011800909222ffc168802911a6006c2988005114e342c26e8c7d00aa233c42780670f9625cc04c40298046030401488dd000a229c004801b0a6212445c3884d107a00ac46f8007028a05f4053402b9bba003a014c0230182002400d8531092200144538b870052213c3eb8a7a8053214c3fa884d0f2e213c3eb878d0922008c0048e330982006c2988005114e297c0318007092e33446818c9311be08140388065001e21a42f080c680470024124849103c50086257885e801b003446f401b8012235200bc009000a0862005c0750069002602f8005114e12e400b825300121b0c36382b300160b4461a846500321e344278b870a4a167c1cf4019800a229c13e83930e62306c774400b804a005c129800a802f2e5c01286cf0972006400b84271a3213fa00bc0190972009400288a70042005c65f8091186a36ac15981470035008600c8025000a229c1bc8c351b560504233801b91a63384427884d0f1a00044b8885880330014453802311222e5c45d801910f2237402e8491000a229c01283030696164c0e6827d18961e9c3d1878d13620e4c110873919c2178401b88d3016605ea00cc8bb11ba00642328005114e00941a5830308ce234c00d887d00ae23d200dc303069614e46708db510aa18943888114803322ec00288a70576012403f81cc802f009436780210f91002625c81e4800b006c468801710f2001446c802b11be001c467802f17e6217c0cb8019056e00a413a8005001201bc156878d109e0dac545402980522352015c02f002e00a400c8275000a006c0048075001e365453e81e711a613745d5834711ba1bd442788530f961e343eb88090fea086c346822b1b760a0c5f98e53153202a200bc017117600a40158155119e3654026402b8052005c00d802b007a22ec1ae846700f100f601584bb0052005c45d82d31b2a03b459c402b802e3c7445d4029803200140128021000e00a446782d3194d00a602f8467000a009400c805f0dfa1754004803d110a00a471e826302fe2452014c005003600f420b805f0dfa00ac00485eb03ce00a201ec0050032017c37e85d504ea002401e8e3d0e46202c46d87b710f100f646980050032017c37e85d5005609d400d80090bd6079c43c83890e1214e42c488f8805700640128007000a05bc0104019803200bc4488025000e05744674019805600bc448835d00ea237c00d80050012283419082cb13d2361c4d1815f1d6e38f4131820b0baa235c2ce87fb1d620d1c1c582f5020e0062017c017117500ae00b88bb082a)) (q (ReplayFast.packedGroup 4 0x236433380531d7e2c743a2400b800a229c0048001119e001c012800313a2014a004c0030002233c00388df008201d401289a3066e002446c8bf90bd2085406e400980060004467800711be27a425483370596009446a807511ba0104469882909be199c375884f0f9640aa000cb9700060014453800911aa00945f9815d09721b1c42f8dab11220d5c15980011a5500260018bf3000a229c298802117d2217a001c8bb0026001445382fd0692005c0058dab002200240018799109e0b9472f8ad703a2145433081e7089a00743084003802e2344009800f056a001445382fd0f022bb40b283490f1a002c6d5828f0066323400d800d035e005c0048531002a28c442688550e22049c001802308f22fbc2c28bd68007004c15a8005114e0d2400d801105fa28c442a871106de092c53c811d0f02003c576816d0f1a2b240058dab191a08bc46e8127173e14c40c6873100ce057c1478045001a005c00482d7013a071c25484bb0bd20c8c001803a801f235c00288a7001e2e1c00c884e801f005c007401980260ad400580051b561e34646818d0f02006445382fd0692003400b8009170e046c42a801f0e22339a00cc01b00260ad400288a705fa0d2400681af001636ac2988a3104da213c426885500e601c455187810f2e1c440c6822f05ca) (ReplayFast.packedGroup 0 0xc00288a70002233c00388df004a01d402088dd11a620a400488910016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1825502 : (runProg 6 (evenMask 217) (s1825502,get4 s1825502 0) p1825502).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h36 h58 h59 h60 h61 h63 h64 h91 h100 h105 h122 h123 h125 h128
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3915 u36 36) u100 100)
  have u66 := (R (R Z3916 u36 36) u100 100)
  have u3 := (R (R Z3955 u36 36) u100 100)
  have u67 := (R (R Z3956 u36 36) u100 100)
  have u8 := (R (R Z3991 u36 36) u100 100)
  have u72 := (R (R Z3992 u36 36) u100 100)
  have u27 := (R (R (R Z4065 u36 36) u91 91) u100 100)
  have u124 := (R (R (R Z4110 u36 36) u60 60) u100 100)
  have good : Claims4 f s1825502 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3780,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1069 6),(R u6 Z1918 6),Z2729⟩,⟨⟨Z527,Z4040,Z527,Z527⟩,(R u57 (R u27 Z1232 27) 57),(R (R Z2138 u41 41) u58 58),Z2836⟩,⟨⟨(R u7 Z703 7),Z4133,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1484,Z2357,Z3323⟩,⟨Z886,Z1621,(R u57 Z2490 57),Z3566⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3828,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1113 7),Z1952,Z2761⟩,⟨⟨Z578,Z4059,Z578,Z578⟩,(R (R Z1319 u89 89) u122 122),Z2201,Z2886⟩,⟨⟨Z749,Z4156,Z749,Z749⟩,Z1508,Z2380,Z3378⟩,⟨Z928,(R u65 Z1673 65),(R Z2567 u58 58),Z3613⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z3876,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R u71 Z1152 71),(R u71 Z1997 71),Z2786⟩,⟨⟨(R Z628 u69 69),Z4093,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1386,Z2276,(R u124 Z3098 124)⟩,⟨(R Z789 u72 72),Z1528,(R u63 Z2401 63),Z3433⟩,⟨Z992,(R Z1744 u66 66),(R Z2616 u59 59),Z3689⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4021,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1194,(R (R Z2060 u72 72) u100 100),Z2806⟩,⟨⟨(R u70 Z668 70),Z4113,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1439,Z2331,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨Z847,Z1562,(R Z2456 u64 64),Z3498⟩,⟨Z1034,Z1866,(R u124 Z2675 124),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3787,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1086 70),(R u6 Z1924 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z538,Z4044,Z538,Z538⟩,Z1274,(R u105 Z2145 105),Z2845⟩,⟨⟨(R u71 Z717 71),Z4138,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1488,Z2363,Z3331⟩,⟨(R Z896 u66 66),(R Z1635 u128 128),(R u57 Z2499 57),Z3572⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3835,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1122 7),(R u7 Z1967 7),Z2766⟩,⟨⟨Z596,Z4079,Z596,Z596⟩,(R (R u27 Z1344 27) u59 59),Z2223,Z2897⟩,⟨Z758,Z1512,Z2384,Z3385⟩,⟨(R (R Z948 u67 67) u91 91),Z1693,Z2586,Z3619⟩⟩,⟨⟨⟨Z425,Z3880,Z425,Z425⟩,Z1158,(R u71 Z2003 71),Z2791⟩,⟨⟨(R u6 Z638 6),Z4097,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1412,(R (R Z2299 u41 41) u61 61),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨(R u1 Z798 1),(R u27 Z1535 27),Z2413,Z3441⟩,⟨Z1000,Z1760,Z2630,Z3708⟩⟩,⟨⟨⟨(R u27 Z477 27),Z4025,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1202,(R u121 (R u105 Z2098 105) 121),Z2812⟩,⟨⟨(R u70 Z676 70),Z4117,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1453 u61 61),Z2336,(R u63 Z3231 63)⟩,⟨Z858,(R (R Z1585 u91 91) u127 127),Z2465,Z3508⟩,⟨Z1041,Z1880,(R u124 Z2682 124),Z3749⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3803,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u70 Z1095 70),(R u70 Z1940 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z553,(R (R Z4051 u36 36) u100 100),Z553,Z553⟩,(R Z1293 u58 58),Z2170,(R Z2857 u127 127)⟩,⟨⟨(R u71 Z726 71),Z4143,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1493,Z2368,Z3339⟩,⟨Z902,(R Z1639 u128 128),(R u57 Z2506 57),Z3578⟩⟩,⟨⟨⟨Z368,Z3841,Z368,Z368⟩,(R u7 Z1129 7),(R u7 Z1974 7),Z2771⟩,⟨⟨Z609,Z4083,Z609,Z609⟩,(R (R u27 Z1348 27) u59 59),Z2236,(R Z2906 u128 128)⟩,⟨Z771,Z1517,(R u63 Z2388 63),Z3412⟩,⟨Z952,(R (R Z1715 u2 2) u36 36),(R (R Z2592 u113 113) u122 122),Z3642⟩⟩,⟨⟨⟨Z440,Z3884,Z440,Z440⟩,Z1172,Z2019,Z2796⟩,⟨⟨(R u6 Z647 6),(R (R Z4103 u36 36) u100 100),(R u6 Z647 6),(R u6 Z647 6)⟩,(R u124 Z1417 124),(R u105 Z2309 105),Z3178⟩,⟨(R u1 Z808 1),(R u63 (R u27 Z1541 27) 63),(R Z2429 u127 127),Z3469⟩,⟨Z1004,Z1784,(R Z2645 u123 123),Z3715⟩⟩,⟨⟨⟨(R u27 Z490 27),Z4030,(R u27 Z490 27),(R u27 Z490 27)⟩,(R Z1212 u72 72),(R u121 (R u105 Z2106 105) 121),(R u63 Z2817 63)⟩,⟨⟨Z686,Z4123,Z686,Z686⟩,(R (R Z1476 u89 89) u125 125),Z2341,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨(R Z868 u2 2),(R Z1610 u64 64),Z2474,Z3517⟩,⟨(R Z1051 u69 69),Z1895,(R Z2696 u100 100),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3823,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1102 70),(R u70 Z1947 70),Z2757⟩,⟨⟨Z574,Z4055,Z574,Z574⟩,Z1307,(R (R Z2194 u41 41) u59 59),(R Z2881 u64 64)⟩,⟨⟨(R u71 Z732 71),Z4149,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1499,Z2374,Z3372⟩,⟨(R u27 Z913 27),(R u1 Z1653 1),Z2551,Z3593⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3868,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1144 71),(R u71 Z1988 71),Z2782⟩,⟨⟨Z619,Z4088,Z619,Z619⟩,(R u27 Z1378 27),(R u124 Z2261 124),(R Z2910 u128 128)⟩,⟨Z781,Z1522,(R u63 Z2394 63),Z3424⟩,⟨Z977,Z1736,Z2601,Z3663⟩⟩,⟨⟨⟨Z457,Z4016,Z457,Z457⟩,Z1181,Z2039,Z2802⟩,⟨⟨(R u6 Z653 6),(R (R Z4107 u36 36) u100 100),(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1422 u91 91),(R u105 Z2320 105),(R (R Z3183 u58 58) u61 61)⟩,⟨(R u65 Z824 65),(R u63 Z1549 63),Z2435,Z3488⟩,⟨(R Z1025 u5 5),(R (R Z1795 u67 67) u100 100),Z2651,Z3721⟩⟩,⟨⟨⟨(R (R Z521 u67 67) u91 91),(R (R Z4036 u36 36) u100 100),(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R u57 Z1225 57),Z2117,(R u63 Z2824 63)⟩,⟨⟨(R u7 Z695 7),Z4127,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1480 u89 89) u125 125),Z2346,Z3318⟩,⟨Z878,Z1615,(R Z2484 u128 128),Z3524⟩,⟨Z1057,Z1905,Z2713,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3783,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1073 6),(R u6 Z1920 6),Z2730⟩,⟨⟨Z528,Z4041,Z528,Z528⟩,(R u57 Z1234 57),(R (R Z2140 u41 41) u58 58),Z2838⟩,⟨⟨(R u7 Z704 7),Z4134,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1485,Z2358,Z3325⟩,⟨Z889,Z1624,(R u57 Z2493 57),Z3568⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3829,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1116 7),Z1958,Z2762⟩,⟨⟨Z579,Z4061,Z579,Z579⟩,(R (R Z1320 u89 89) u122 122),Z2205,Z2888⟩,⟨⟨Z751,Z4158,Z751,Z751⟩,Z1509,Z2381,Z3380⟩,⟨Z931,(R u65 Z1679 65),Z2579,Z3614⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z3877,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R u71 Z1153 71),(R u71 Z1999 71),Z2787⟩,⟨⟨(R Z631 u69 69),Z4094,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1387,Z2278,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨(R Z791 u72 72),Z1531,Z2404,Z3434⟩,⟨Z993,(R (R Z1745 u66 66) u100 100),(R Z2619 u59 59),Z3690⟩⟩,⟨⟨⟨(R Z471 u66 66),Z4022,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1196,(R (R Z2062 u72 72) u100 100),Z2807⟩,⟨⟨(R u70 Z670 70),Z4114,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1440,Z2332,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨Z849,Z1563,(R Z2458 u64 64),Z3500⟩,⟨Z1035,Z1869,Z2677,Z3737⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3789,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1089 70),(R u6 Z1925 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z540,Z4046,Z540,Z540⟩,Z1275,(R u105 Z2150 105),(R Z2853 u127 127)⟩,⟨⟨(R u71 Z720 71),Z4140,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1490,Z2365,Z3333⟩,⟨(R Z897 u66 66),(R Z1636 u128 128),(R u57 Z2502 57),Z3574⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3837,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1124 7),(R u7 Z1968 7),Z2767⟩,⟨⟨Z599,Z4080,Z599,Z599⟩,(R (R u27 Z1345 27) u59 59),Z2224,Z2898⟩,⟨(R Z760 u8 8),Z1513,(R u63 Z2385 63),Z3386⟩,⟨(R (R Z949 u67 67) u91 91),Z1698,(R (R Z2588 u113 113) u122 122),Z3620⟩⟩,⟨⟨⟨Z431,Z3881,Z431,Z431⟩,Z1163,(R u71 Z2004 71),Z2792⟩,⟨⟨(R u6 Z641 6),Z4098,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u124 Z1414 124),(R (R Z2302 u41 41) u61 61),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨(R u1 Z802 1),(R u63 Z1538 63),Z2415,Z3443⟩,⟨Z1001,Z1763,(R (R Z2641 u113 113) u123 123),Z3710⟩⟩,⟨⟨⟨Z478,Z4026,Z478,Z478⟩,Z1204,(R u121 (R u105 Z2100 105) 121),Z2813⟩,⟨⟨(R u70 Z677 70),Z4118,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1457,Z2337,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨Z860,(R (R Z1586 u91 91) u127 127),Z2466,Z3509⟩,⟨Z1043,Z1883,(R u124 Z2684 124),Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3805,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u70 Z1097 70),(R u70 Z1941 70),Z2753⟩,⟨⟨Z565,Z4052,Z565,Z565⟩,(R Z1294 u58 58),Z2179,(R Z2858 u127 127)⟩,⟨⟨(R u71 Z727 71),Z4145,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1494,Z2369,Z3341⟩,⟨(R u27 Z903 27),(R u1 Z1644 1),Z2541,Z3579⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3854,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1130 7),(R u7 Z1976 7),Z2776⟩,⟨⟨Z610,Z4084,Z610,Z610⟩,Z1375,(R u124 Z2252 124),(R Z2907 u128 128)⟩,⟨Z772,Z1518,Z2389,Z3415⟩,⟨Z955,(R (R Z1716 u2 2) u36 36),(R Z2593 u122 122),Z3645⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3885,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1174,Z2025,Z2797⟩,⟨⟨(R u6 Z648 6),(R (R Z4104 u36 36) u100 100),(R u6 Z648 6),(R u6 Z648 6)⟩,(R u124 Z1419 124),Z2311,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u1 Z811 1),(R u63 Z1543 63),(R Z2431 u127 127),Z3470⟩,⟨Z1013,Z1786,(R (R Z2646 u113 113) u123 123),Z3716⟩⟩,⟨⟨⟨(R u27 Z493 27),Z4032,(R u27 Z493 27),(R u27 Z493 27)⟩,(R Z1213 u72 72),(R u121 (R u105 Z2107 105) 121),(R u63 Z2820 63)⟩,⟨⟨(R u7 Z688 7),Z4124,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1477 u89 89) u125 125),Z2342,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z873,(R Z1612 u64 64),Z2479,Z3519⟩,⟨(R Z1053 u69 69),(R Z1900 u69 69),Z2700,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3824,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1103 70),(R u70 Z1949 70),Z2758⟩,⟨⟨Z575,Z4056,Z575,Z575⟩,Z1309,(R Z2195 u59 59),(R Z2883 u64 64)⟩,⟨⟨Z735,Z4151,Z735,Z735⟩,Z1500,Z2376,Z3373⟩,⟨(R u27 Z916 27),(R u1 Z1656 1),(R Z2562 u58 58),Z3596⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3873,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1146 71),(R u71 Z1991 71),Z2783⟩,⟨⟨Z622,(R (R Z4090 u36 36) u100 100),Z622,Z622⟩,(R u27 Z1380 27),(R u124 Z2265 124),(R Z2911 u128 128)⟩,⟨Z784,Z1523,(R u63 Z2396 63),Z3425⟩,⟨Z979,(R (R Z1741 u66 66) u100 100),Z2606,Z3665⟩⟩,⟨⟨⟨Z459,Z4018,Z459,Z459⟩,(R Z1184 u8 8),Z2045,Z2803⟩,⟨⟨(R u70 Z661 70),(R (R Z4108 u36 36) u100 100),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1428,(R Z2326 u125 125),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u65 Z830 65),(R u63 Z1550 63),Z2437,Z3489⟩,⟨(R Z1027 u5 5),(R (R Z1796 u67 67) u100 100),Z2654,Z3722⟩⟩,⟨⟨⟨(R Z522 u67 67),Z4037,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u57 Z1226 57),Z2130,Z2829⟩,⟨⟨(R u7 Z697 7),Z4128,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1481,Z2348,Z3319⟩,⟨Z880,Z1616,(R Z2485 u128 128),Z3546⟩,⟨(R u6 Z1060 6),(R u6 Z1909 6),(R Z2721 u61 61),Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3784,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1074 6),(R u6 Z1921 6),Z2736⟩,⟨⟨Z529,Z4042,Z529,Z529⟩,(R u57 Z1235 57),(R (R Z2141 u41 41) u58 58),Z2839⟩,⟨⟨(R u7 Z706 7),Z4135,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1486,Z2359,Z3327⟩,⟨(R Z892 u66 66),Z1625,(R u57 Z2496 57),Z3569⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3830,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1118 7),(R u7 Z1962 7),Z2764⟩,⟨⟨Z580,Z4077,Z580,Z580⟩,(R Z1321 u122 122),(R u105 Z2207 105),Z2889⟩,⟨⟨Z752,Z4160,Z752,Z752⟩,Z1510,Z2382,Z3382⟩,⟨Z937,(R u105 (R u65 Z1681 65) 105),Z2580,Z3615⟩⟩,⟨⟨⟨Z421,Z3878,Z421,Z421⟩,(R u71 Z1155 71),(R u71 Z2000 71),Z2788⟩,⟨⟨Z633,Z4095,Z633,Z633⟩,Z1389,Z2280,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨Z792,Z1533,Z2410,Z3437⟩,⟨Z996,Z1746,Z2626,Z3696⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4023,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1198,(R u121 (R u105 Z2093 105) 121),(R u63 Z2808 63)⟩,⟨⟨(R u70 Z673 70),Z4115,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1450 u61 61),Z2333,(R (R Z3209 u122 122) u125 125)⟩,⟨Z854,(R (R Z1582 u91 91) u127 127),(R Z2459 u64 64),Z3501⟩,⟨Z1037,(R Z1874 u5 5),(R u124 Z2678 124),Z3739⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z3792,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,(R u70 Z1091 70),(R u70 Z1935 70),(R Z2750 u125 125)⟩,⟨⟨Z550,Z4049,Z550,Z550⟩,(R Z1291 u58 58),Z2154,(R Z2854 u127 127)⟩,⟨⟨(R u71 Z721 71),Z4141,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1491,Z2366,Z3335⟩,⟨Z898,(R Z1637 u128 128),(R u57 Z2503 57),Z3575⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3839,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1126 7),(R u7 Z1971 7),Z2768⟩,⟨⟨(R Z601 u5 5),Z4081,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R u27 Z1346 27) u59 59),Z2227,Z2901⟩,⟨(R Z761 u8 8),Z1514,Z2386,Z3388⟩,⟨(R (R Z950 u67 67) u91 91),Z1701,(R (R Z2589 u113 113) u122 122),Z3632⟩⟩,⟨⟨⟨Z434,Z3882,Z434,Z434⟩,Z1168,Z2005,Z2793⟩,⟨⟨(R u6 Z642 6),Z4100,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1415,Z2306,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨(R u1 Z804 1),(R u27 Z1539 27),Z2419,Z3445⟩,⟨Z1002,(R (R Z1768 u3 3) u36 36),(R (R Z2642 u113 113) u123 123),Z3712⟩⟩,⟨⟨⟨(R u27 Z480 27),Z4027,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1207,(R u121 (R u105 Z2102 105) 121),(R u63 Z2814 63)⟩,⟨⟨(R u70 Z679 70),Z4119,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1462,Z2339,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨Z863,Z1587,Z2470,Z3510⟩,⟨Z1045,Z1886,(R u124 Z2688 124),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3806,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1099 70),(R u70 Z1944 70),Z2754⟩,⟨⟨Z566,Z4053,Z566,Z566⟩,(R Z1295 u58 58),(R (R Z2191 u41 41) u59 59),Z2859⟩,⟨⟨(R u71 Z729 71),Z4147,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1496,Z2371,Z3351⟩,⟨Z905,(R u1 Z1647 1),Z2547,Z3589⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3861,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1139 71),(R u7 Z1977 7),Z2780⟩,⟨⟨Z612,Z4085,Z612,Z612⟩,(R u27 Z1376 27),(R u124 Z2255 124),Z2908⟩,⟨Z775,Z1519,(R u63 Z2390 63),Z3417⟩,⟨Z973,Z1725,Z2594,Z3651⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3886,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1176,(R (R Z2033 u8 8) u36 36),Z2800⟩,⟨⟨(R u6 Z650 6),(R (R Z4105 u36 36) u100 100),(R u6 Z650 6),(R u6 Z650 6)⟩,(R u124 Z1420 124),(R u105 Z2313 105),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z814,(R u63 Z1544 63),(R Z2433 u127 127),Z3472⟩,⟨Z1019,Z1789,Z2647,Z3718⟩⟩,⟨⟨⟨(R Z496 u3 3),Z4034,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u57 (R u27 Z1220 27) 57),(R u121 (R u105 Z2109 105) 121),(R u63 Z2821 63)⟩,⟨⟨(R u7 Z691 7),Z4125,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1478 u125 125),Z2343,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨Z875,(R Z1613 u64 64),(R Z2482 u128 128),Z3521⟩,⟨(R Z1054 u69 69),(R Z1901 u69 69),Z2707,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3826,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1105,(R u70 Z1950 70),Z2759⟩,⟨⟨Z576,Z4057,Z576,Z576⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2196 u41 41) u59 59),(R Z2884 u64 64)⟩,⟨⟨Z739,Z4153,Z739,Z739⟩,Z1502,Z2377,Z3375⟩,⟨(R Z921 u3 3),(R u1 Z1659 1),(R Z2563 u58 58),Z3602⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3874,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1148 71),(R u71 Z1993 71),Z2784⟩,⟨⟨Z625,Z4091,Z625,Z625⟩,(R u27 Z1381 27),(R u124 Z2268 124),(R u57 Z2927 57)⟩,⟨(R Z786 u72 72),Z1525,(R u63 Z2398 63),Z3428⟩,⟨Z982,(R (R Z1742 u66 66) u100 100),Z2607,Z3666⟩⟩,⟨⟨⟨Z463,Z4019,Z463,Z463⟩,Z1191,Z2051,Z2804⟩,⟨⟨(R u70 Z664 70),(R (R Z4109 u36 36) u100 100),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1430,Z2329,Z3204⟩,⟨(R (R Z840 u89 89) u113 113),(R u63 (R u27 Z1552 27) 63),Z2442,Z3495⟩,⟨(R Z1028 u5 5),Z1852,Z2660,Z3724⟩⟩,⟨⟨⟨(R (R Z524 u67 67) u91 91),Z4038,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,(R u57 (R u27 Z1229 27) 57),Z2132,Z2833⟩,⟨⟨(R u7 Z700 7),Z4130,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1482,Z2351,Z3320⟩,⟨Z882,Z1618,(R Z2486 u128 128),Z3563⟩,⟨(R u6 Z1063 6),(R u6 Z1912 6),(R Z2722 u61 61),Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3786,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1077 6),(R u6 Z1923 6),Z2742⟩,⟨⟨Z531,Z4043,Z531,Z531⟩,Z1269,(R (R Z2142 u41 41) u58 58),Z2844⟩,⟨⟨(R u71 Z714 71),Z4136,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1487,Z2361,Z3328⟩,⟨(R Z894 u66 66),Z1630,(R u57 Z2497 57),Z3570⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3833,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1120 7),(R u7 Z1965 7),Z2765⟩,⟨⟨Z590,(R (R Z4078 u36 36) u100 100),Z590,Z590⟩,(R u27 Z1328 27),(R Z2221 u123 123),Z2891⟩,⟨⟨Z755,Z4163,Z755,Z755⟩,Z1511,Z2383,Z3384⟩,⟨(R (R Z945 u67 67) u91 91),(R u105 (R u65 Z1684 65) 105),Z2583,Z3616⟩⟩,⟨⟨⟨Z424,Z3879,Z424,Z424⟩,(R u71 Z1156 71),(R u71 Z2002 71),Z2790⟩,⟨⟨(R u6 Z635 6),Z4096,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1392,(R (R Z2297 u41 41) u61 61),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨(R u1 Z795 1),Z1534,Z2412,Z3439⟩,⟨Z999,Z1757,Z2627,Z3707⟩⟩,⟨⟨⟨Z474,Z4024,Z474,Z474⟩,Z1200,(R u121 (R u105 Z2096 105) 121),(R u63 Z2811 63)⟩,⟨⟨(R u70 Z674 70),Z4116,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1451 u61 61),Z2335,(R (R Z3210 u122 122) u128 128)⟩,⟨Z856,(R (R Z1583 u91 91) u127 127),(R Z2461 u64 64),Z3505⟩,⟨Z1039,(R Z1875 u5 5),Z2680,Z3746⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3801,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u70 Z1093 70),(R u70 Z1938 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z551,Z4050,Z551,Z551⟩,(R Z1292 u58 58),(R Z2169 u122 122),(R Z2856 u127 127)⟩,⟨⟨(R u71 Z723 71),Z4142,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1492,Z2367,Z3337⟩,⟨(R u27 Z900 27),(R Z1638 u128 128),(R u57 Z2505 57),Z3577⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3840,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1127 7),(R u7 Z1973 7),Z2770⟩,⟨⟨(R Z602 u5 5),Z4082,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R u27 Z1347 27) u59 59),Z2230,Z2904⟩,⟨Z769,Z1516,Z2387,Z3390⟩,⟨Z951,Z1710,(R (R Z2591 u113 113) u122 122),Z3641⟩⟩,⟨⟨⟨Z437,Z3883,Z437,Z437⟩,Z1170,Z2011,Z2794⟩,⟨⟨(R u6 Z644 6),(R (R Z4102 u36 36) u100 100),(R u6 Z644 6),(R u6 Z644 6)⟩,(R u124 Z1416 124),(R u105 Z2307 105),Z3158⟩,⟨(R u1 Z806 1),(R u27 Z1540 27),Z2421,Z3446⟩,⟨Z1003,(R (R Z1769 u3 3) u36 36),(R (R Z2644 u113 113) u123 123),Z3713⟩⟩,⟨⟨⟨(R u27 Z484 27),Z4028,(R u27 Z484 27),(R u27 Z484 27)⟩,(R Z1210 u72 72),(R u121 (R u105 Z2104 105) 121),(R u63 Z2815 63)⟩,⟨⟨Z682,Z4121,Z682,Z682⟩,Z1468,Z2340,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨(R Z866 u2 2),(R Z1609 u64 64),Z2472,Z3515⟩,⟨Z1048,Z1892,(R u124 Z2691 124),Z3758⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3816,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1100 70),(R u70 Z1946 70),Z2755⟩,⟨⟨Z568,Z4054,Z568,Z568⟩,Z1306,(R (R Z2193 u41 41) u59 59),(R Z2880 u64 64)⟩,⟨⟨(R u71 Z730 71),Z4148,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1497,Z2372,Z3352⟩,⟨(R u27 Z907 27),(R u1 Z1650 1),Z2548,Z3591⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3866,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1142 71),(R u7 Z1978 7),Z2781⟩,⟨⟨Z616,Z4086,Z616,Z616⟩,(R u27 Z1377 27),(R u124 Z2259 124),(R Z2909 u128 128)⟩,⟨Z778,Z1520,(R u63 Z2392 63),Z3420⟩,⟨Z975,Z1727,Z2600,Z3661⟩⟩,⟨⟨⟨Z450,Z4015,Z450,Z450⟩,Z1178,(R (R Z2034 u8 8) u36 36),Z2801⟩,⟨⟨(R u6 Z651 6),(R (R Z4106 u36 36) u100 100),(R u6 Z651 6),(R u6 Z651 6)⟩,(R u124 Z1421 124),(R u105 Z2315 105),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u65 Z821 65),(R u63 (R u27 Z1547 27) 63),(R Z2434 u127 127),Z3486⟩,⟨Z1022,(R (R Z1794 u67 67) u100 100),Z2648,Z3719⟩⟩,⟨⟨⟨Z507,Z4035,Z507,Z507⟩,(R u57 Z1223 57),(R u105 Z2112 105),(R u63 Z2823 63)⟩,⟨⟨(R u7 Z694 7),Z4126,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1479 u89 89) u125 125),Z2345,Z3317⟩,⟨Z876,Z1614,Z2483,Z3522⟩,⟨(R Z1055 u69 69),(R Z1903 u69 69),Z2712,Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3827,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1110,(R u70 Z1951 70),Z2760⟩,⟨⟨Z577,Z4058,Z577,Z577⟩,(R (R Z1318 u89 89) u122 122),(R u105 Z2198 105),(R Z2885 u64 64)⟩,⟨⟨Z746,Z4154,Z746,Z746⟩,Z1506,Z2378,Z3376⟩,⟨Z925,(R u65 Z1670 65),(R Z2565 u58 58),Z3603⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3875,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1150 71),(R u71 Z1994 71),Z2785⟩,⟨⟨(R Z627 u69 69),Z4092,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1383 27),(R Z2271 u100 100),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨(R Z787 u72 72),Z1526,(R u63 Z2399 63),Z3432⟩,⟨Z988,(R (R Z1743 u66 66) u100 100),(R Z2615 u59 59),Z3670⟩⟩,⟨⟨⟨Z466,(R (R Z4020 u36 36) u100 100),Z466,Z466⟩,Z1193,(R (R Z2059 u72 72) u100 100),Z2805⟩,⟨⟨(R u70 Z667 70),(R (R Z4111 u36 36) u100 100),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1431,Z2330,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨Z845,(R u63 (R u27 Z1553 27) 63),Z2444,Z3496⟩,⟨Z1031,Z1860,Z2674,Z3733⟩⟩,⟨⟨⟨(R (R Z526 u67 67) u91 91),Z4039,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,(R u57 (R u27 Z1231 27) 57),Z2135,Z2835⟩,⟨⟨(R u7 Z701 7),Z4132,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1483,Z2353,Z3321⟩,⟨Z884,Z1619,(R Z2487 u128 128),Z3564⟩,⟨(R u6 Z1067 6),(R u6 Z1915 6),Z2723,Z3778⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1825502 ok1825502)
