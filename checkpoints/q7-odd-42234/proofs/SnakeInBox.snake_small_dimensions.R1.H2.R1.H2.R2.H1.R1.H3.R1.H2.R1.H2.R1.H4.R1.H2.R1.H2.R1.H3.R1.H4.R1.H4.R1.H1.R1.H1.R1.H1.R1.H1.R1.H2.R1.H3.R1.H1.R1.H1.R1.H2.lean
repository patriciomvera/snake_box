import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3244321) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 100065759117336) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 141300197744817) (lf 128108474425541)) (node (node (lf 1695903) (lf 3490121) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 16107651184) (lf 12819243183) (lf 12819243183)) (lf 1477224663142154248) (lf 131407411962059)) (node (node (lf 87421443301523) (lf 3408249) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107859607) (lf 16644915320) (lf 101717107859607) (lf 101717107859607)) (lf 132505178595529) (lf 132507192107241)) (node (node (lf 6375596059) (lf 12214255623) (lf 6375596059) (lf 6375596059)) (lf 855787295844221082) (lf 1117015867118911640) (lf 141304224751841))) (node (node (node (lf 73735) (lf 3506473) (lf 73735) (lf 73735)) (node (lf 10920724715757726105608) (lf 105564391079976) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 46734143692867) (lf 196819494158374)) (node (node (lf 10403094675) (lf 3539285) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446953) (lf 14631370824) (lf 62126769446953) (lf 62126769446953)) (lf 129207314800843) (lf 132507057873069)) (node (node (lf 13745439023113) (lf 1089543) (lf 13745439023113) (lf 13745439023113)) (lf 31339772715033) (lf 14698569875) (lf 9445818464107210014928)) (node (node (lf 35736342749209) (lf 15301640199) (lf 35736342749209) (lf 35736342749209)) (lf 139100906021037) (lf 6510338135) (lf 3195139))) (node (node (node (lf 237585) (lf 3473719) (lf 237585) (lf 237585)) (node (lf 129205167038635) (lf 116560312827956) (lf 129205167038635) (lf 129205167038635)) (lf 954875284611965060) (lf 9076870067985174806694)) (node (node (lf 46732801155093) (lf 3440993) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170899) (lf 16913170516) (lf 12148170899) (lf 12148170899)) (lf 15906513101) (lf 1957999)) (node (node (lf 1269787) (lf 12885991488) (lf 1269787) (lf 1269787)) (lf 136901614297269) (lf 14430134423) (lf 16577781975)) (node (node (lf 7084274890716363292816) (lf 12080021521) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 4362592287) (lf 1008928926440472734) (lf 3326217))) (node (node (node (lf 1679517) (lf 3547567) (lf 1679517) (lf 1679517)) (node (lf 12685025453) (lf 123157516910646) (lf 12685025453) (lf 12685025453)) (lf 118211393167559) (lf 128108474212521)) (node (node (lf 7822230218758660702340) (lf 3539303) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103915996881045) (lf 125359358771296) (lf 103915996881045) (lf 103915996881045)) (lf 16040714443) (lf 1080995317913796814)) (node (node (lf 6241394717) (lf 1917061) (lf 6241394717) (lf 6241394717)) (lf 136901614182553) (lf 16711868569) (lf 141303956185273)) (node (node (lf 125905692598437) (lf 15033171985) (lf 125905692598437) (lf 125905692598437)) (lf 1581121) (lf 17248821457) (lf 3195157)))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 116558433779736) (lf 127005875314855) (lf 127005875314855)) (lf 106115288670369) (lf 130307766132901)) (node (node (lf 139273) (lf 3244363) (lf 139273) (lf 139273)) (node (lf 16040452267) (lf 116561118134336) (lf 16040452267) (lf 16040452267)) (lf 15638012103) (lf 1071986469458690218)) (node (node (lf 118208171548823) (lf 3506553) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653869361651925142) (lf 16913465464) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 132506252353741) (lf 132507192074449)) (node (node (lf 10805829787) (lf 12885426183) (lf 10805829787) (lf 10805829787)) (lf 1548349) (lf 122060489244874) (lf 141304224555201))) (node (node (node (lf 1122439) (lf 3244337) (lf 1122439) (lf 1122439)) (node (lf 128104447402149) (lf 14631108648) (lf 128104447402149) (lf 128104447402149)) (lf 55531042021443) (lf 128108608643239)) (node (node (lf 12013723795) (lf 3473751) (lf 12013723795) (lf 12013723795)) (node (lf 106114751783081) (lf 15705112648) (lf 106114751783081) (lf 106114751783081)) (lf 7315497035) (lf 139104127639757)) (node (node (lf 10330428900450345598996) (lf 1187973) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 35737953542169) (lf 186923151433748) (lf 9445818464106941382832)) (node (node (lf 53328528777241) (lf 1916935) (lf 53328528777241) (lf 53328528777241)) (lf 139101174472885) (lf 6376054863) (lf 3326211))) (node (node (node (lf 368645) (lf 3195197) (lf 368645) (lf 368645)) (node (lf 1417261) (lf 125356405981236) (lf 1417261) (lf 1417261)) (lf 1630279) (lf 128108608659625)) (node (node (lf 86321931657363) (lf 3539297) (lf 86321931657363) (lf 86321931657363)) (node (lf 837769598330101906) (lf 126458199326806) (lf 837769598330101906) (lf 837769598330101906)) (lf 5436465223) (lf 7584211023)) (node (node (lf 102814874558611) (lf 14228168788) (lf 102814874558611) (lf 102814874558611)) (lf 101717107875993) (lf 122609976631447) (lf 2039929)) (node (node (lf 1306066984232058915) (lf 1523729) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 106115691405495) (lf 53332690051105) (lf 3260685))) (node (node (node (lf 385041) (lf 3227973) (lf 385041) (lf 385041)) (node (lf 15906349229) (lf 131953610063926) (lf 15906349229) (lf 15906349229)) (lf 963883583378350214) (lf 136904835670185)) (node (node (lf 30238247673875) (lf 3342701) (lf 30238247673875) (lf 30238247673875)) (node (lf 828761849185206420) (lf 136354475212896) (lf 828761849185206420) (lf 828761849185206420)) (lf 8781650092566125297862) (lf 1076488969238724782)) (node (node (lf 10805813403) (lf 16644087928) (lf 10805813403) (lf 10805813403)) (lf 9150449853405433495704) (lf 16711852233) (lf 141304224653501)) (node (node (lf 1026915284316102788) (lf 15435874321) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 35738221944865) (lf 15504023779) (lf 3211543)))) (node (node (node (node (lf 172037) (lf 3162407) (lf 172037) (lf 172037)) (node (lf 1035927981128999046) (lf 126454038577176) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 9445602264933595545776) (lf 1062977070778040484)) (node (node (lf 1187977) (lf 3244369) (lf 1187977) (lf 1187977)) (node (lf 8781505959783715651750) (lf 125357211287616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15638077641) (lf 1941613)) (node (node (lf 118209782145171) (lf 3416479) (lf 118209782145171) (lf 118209782145171)) (lf 1515577) (lf 8855446076609906966672) (lf 141303419347177)) (node (node (lf 10671579287) (lf 14227767303) (lf 10671579287) (lf 10671579287)) (lf 1423171020843745308) (lf 999919527894007962) (lf 141303419248833))) (node (node (node (lf 1122313) (lf 3391797) (lf 1122313) (lf 1122313)) (node (lf 128104447385737) (lf 15704850472) (lf 128104447385737) (lf 128104447385737)) (lf 55531042086981) (lf 135805324288199)) (node (node (lf 7748434236364146507923) (lf 3244381) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030833321) (lf 117661971955796) (lf 132503030833321) (lf 132503030833321)) (lf 6241755205) (lf 132507057823917)) (node (node (lf 10268893333) (lf 11275378728) (lf 10268893333) (lf 10268893333)) (lf 66524279119897) (lf 117112082825364) (lf 2023603)) (node (node (lf 87046200935750735069642768) (lf 16643981319) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139100905971869) (lf 123710025195727) (lf 3482023))) (node (node (node (lf 9887797121271134814212) (lf 3277119) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 4094009381) (lf 136351522422836) (lf 4094009381) (lf 4094009381)) (lf 56630151028807) (lf 136904835915977)) (node (node (lf 117108525670547) (lf 3457381) (lf 117108525670547) (lf 117108525670547)) (node (lf 1387141674337476644) (lf 16913186902) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 7449731143) (lf 13503521126143398363182)) (node (node (lf 120407194820755) (lf 1785989) (lf 120407194820755) (lf 120407194820755)) (lf 106115288703129) (lf 14430150857) (lf 25233924152)) (node (node (lf 55528894275619) (lf 13422362641) (lf 55528894275619) (lf 55528894275619)) (lf 106115691372703) (lf 1585320401457348640) (lf 3211535))) (node (node (node (lf 9961593105864873607174) (lf 3211591) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4228259887) (lf 13423296584) (lf 4228259887) (lf 4228259887)) (lf 1035945575865442438) (lf 9150634525732254580904)) (node (node (lf 47832447000599) (lf 3375473) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638307581975) (lf 131956697071716) (lf 34638307581975) (lf 34638307581975)) (lf 62128917192783) (lf 62129856716849)) (node (node (lf 12684894365) (lf 1105937) (lf 12684894365) (lf 12684894365)) (lf 105016045559963) (lf 15101141145) (lf 140754468831420)) (node (node (lf 56627600613411) (lf 16107044881) (lf 56627600613411) (lf 56627600613411)) (lf 11806208975238779502624) (lf 1876069) (lf 3408153)))) (node (node (node (node (lf 1220741) (lf 3375401) (lf 1220741) (lf 1220741)) (node (lf 22542605918217) (lf 16912678936) (lf 22542605918217) (lf 22542605918217)) (lf 9445602263833815416992) (lf 1892455)) (node (node (lf 1204243) (lf 3391829) (lf 1204243) (lf 1204243)) (node (lf 62126769446959) (lf 136352327729216) (lf 62126769446959) (lf 62126769446959)) (lf 181424653688898) (lf 1639370194458083372)) (node (node (lf 7896026202252887867526) (lf 3473791) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 66524279136309) (lf 14698586323) (lf 141303419347121)) (node (node (lf 14966579351) (lf 1785863) (lf 14966579351) (lf 14966579351)) (lf 139101174472891) (lf 1567305453124812828) (lf 1157563658807279808))) (node (node (node (lf 79791760605864921497911300) (lf 3522869) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118005452542083208) (lf 100067638165556) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 117111747322053) (lf 9076870068535266394278)) (node (node (lf 46731190509587) (lf 3318163) (lf 46731190509587) (lf 46731190509587)) (node (lf 8855234388183685070992) (lf 126458065109076) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14027432139) (lf 139104127590573)) (node (node (lf 10805780629) (lf 12214902838) (lf 10805780629) (lf 10805780629)) (lf 66524279021593) (lf 188022797295638) (lf 135255098540210)) (node (node (lf 106113677893785) (lf 10200743953) (lf 106113677893785) (lf 106113677893785)) (lf 35738356211759) (lf 122610245099679) (lf 3178761))) (node (node (node (lf 1286277) (lf 3440961) (lf 1286277) (lf 1286277)) (node (lf 11611234469) (lf 109963377180726) (lf 11611234469) (lf 11611234469)) (lf 56630687948871) (lf 132506789388489)) (node (node (lf 117110136316053) (lf 3408231) (lf 117110136316053) (lf 117110136316053)) (node (lf 11363464596172608667668) (lf 1917146) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14966989007) (lf 132507192058063)) (node (node (lf 981871590655615122) (lf 15301910628) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614280857) (lf 16711950551) (lf 141303956299961)) (node (node (lf 55528894341157) (lf 14362001425) (lf 55528894341157) (lf 55528894341157)) (lf 864796144299327646) (lf 17248821471) (lf 3326223))) (node (node (node (lf 1302663) (lf 3375433) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 15033909344) (lf 7449468967) (lf 7449468967)) (lf 1477224663142154308) (lf 131407546245323)) (node (node (lf 47832447049751) (lf 3482023) (lf 47832447049751) (lf 47832447049751)) (node (lf 11437260579666835849238) (lf 131956831289446) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 62128917192777) (lf 13577312605488510795824)) (node (node (lf 2214846487) (lf 11274616839) (lf 2214846487) (lf 2214846487)) (lf 105015911276699) (lf 1008923978503880856) (lf 778303)) (node (node (lf 30239724199971) (lf 2064401) (lf 30239724199971) (lf 30239724199971)) (lf 106115691421857) (lf 195719848296484) (lf 3522841))))) (node (node (node (node (node (lf 548899) (lf 3277089) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 12483493912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 141300197728441) (lf 128108474425509)) (node (node (lf 1695919) (lf 3539273) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 16644522104) (lf 16040468655) (lf 16040468655)) (lf 1477224663142137864) (lf 131407411765419)) (node (node (lf 100615582834835) (lf 3424633) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642742935) (lf 2064618) (lf 105015642742935) (lf 105015642742935)) (lf 132506252353743) (lf 141303419363565)) (node (node (lf 4228112407) (lf 12214919222) (lf 4228112407) (lf 4228112407)) (lf 855787295844155546) (lf 122610245066955) (lf 141304224751809))) (node (node (node (lf 188423) (lf 3522857) (lf 188423) (lf 188423)) (node (lf 10920724719606218145800) (lf 109962437656616) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 55530236715075) (lf 1612349146650951718)) (node (node (lf 12013707411) (lf 3359063) (lf 12013707411) (lf 12013707411)) (node (lf 91880723694654925561987088) (lf 123158724870216) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 119860593524939) (lf 139104127639781)) (node (node (lf 18143619768329) (lf 1106053) (lf 18143619768329) (lf 18143619768329)) (lf 66524279136297) (lf 1744981) (lf 9445818464107210014896)) (node (node (lf 53328528793625) (lf 15301927012) (lf 53328528793625) (lf 53328528793625)) (lf 139100906021021) (lf 53332690001951) (lf 3219847))) (node (node (node (lf 368657) (lf 3506487) (lf 368657) (lf 368657)) (node (lf 129205167055019) (lf 117659824472116) (lf 129205167055019) (lf 129205167055019)) (lf 1026932878649892996) (lf 132506789404901)) (node (node (lf 46732801187861) (lf 3473761) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550856883) (lf 14631485526) (lf 12550856883) (lf 12550856883)) (lf 15906480325) (lf 7584211047)) (node (node (lf 155033153011739) (lf 13422362629) (lf 155033153011739) (lf 155033153011739)) (lf 106115288719529) (lf 14967038151) (lf 16577781943)) (node (node (lf 8264866511433774596240) (lf 12080783412) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 4228309039) (lf 1004422578034032798) (lf 3178765))) (node (node (node (lf 1679533) (lf 3490115) (lf 1679533) (lf 1679533)) (node (lf 15906250925) (lf 125356540198966) (lf 15906250925) (lf 15906250925)) (lf 127007486189767) (lf 136905372803273)) (node (node (lf 7822230220957683957892) (lf 3178861) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 6936804533563976614036) (lf 126458870415456) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 14966972615) (lf 1080995317913796782)) (node (node (lf 4093878293) (lf 16107044869) (lf 4093878293) (lf 4093878293)) (lf 7084382990303170461848) (lf 15101239497) (lf 17249018041)) (node (node (lf 125906229469349) (lf 15033573472) (lf 125906229469349) (lf 125906229469349)) (lf 35738356260913) (lf 15101206689) (lf 3227925)))) (node (node (node (node (lf 9798992004) (lf 3227941) (lf 9798992004) (lf 9798992004)) (node (lf 127005875364007) (lf 117657945423896) (lf 127005875364007) (lf 127005875364007)) (lf 141300197695665) (lf 128108474179749)) (node (node (lf 270353) (lf 3457357) (lf 270353) (lf 270353)) (node (lf 12819226791) (lf 117660629778496) (lf 12819226791) (lf 12819226791)) (lf 13490512009) (lf 1071986469458493610)) (node (node (lf 118209782161559) (lf 3539321) (lf 118209782161559) (lf 118209782161559)) (lf 9076626847213796245654) (lf 132506252353737) (lf 132507192074417)) (node (node (lf 10805829783) (lf 12886007872) (lf 10805829783) (lf 10805829783)) (lf 35738221977645) (lf 122060489244826) (lf 141303956250849))) (node (node (node (lf 1237127) (lf 3309873) (lf 1237127) (lf 1237127)) (node (lf 128104984289447) (lf 123156577386536) (lf 128104984289447) (lf 128104984289447)) (lf 46734412161093) (lf 135805726957799)) (node (node (lf 14161207443) (lf 3490135) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849705) (lf 131954818023496) (lf 132503030849705) (lf 132503030849705)) (lf 5436448837) (lf 139104127639725)) (node (node (lf 10330428896601853558792) (lf 10200743941) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 66524816023605) (lf 186922681532436) (lf 9445818463007429755056)) (node (node (lf 53330676293661) (lf 1917063) (lf 53330676293661) (lf 53330676293661)) (lf 139101174472877) (lf 6376054815) (lf 3350935))) (node (node (node (lf 368669) (lf 3277117) (lf 368669) (lf 368669)) (node (lf 3288703013) (lf 126455917625396) (lf 3288703013) (lf 3288703013)) (lf 47833655337027) (lf 136905372803303)) (node (node (lf 99516071190675) (lf 3375461) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482805) (lf 15705227350) (lf 1482805) (lf 1482805)) (lf 6376005711) (lf 7584210991)) (node (node (lf 120407060603027) (lf 14362001413) (lf 120407060603027) (lf 120407060603027)) (lf 136901614297257) (lf 122609976533143) (lf 3080313)) (node (node (lf 1351717) (lf 1523857) (lf 1351717) (lf 1351717)) (lf 106115691405487) (lf 53332689952801) (lf 3293453))) (node (node (node (lf 647185) (lf 3293509) (lf 647185) (lf 647185)) (node (lf 8707709976289488486564) (lf 136351656640566) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1035941177416278150) (lf 9150666052579048063176)) (node (node (lf 47830433718291) (lf 3285391) (lf 47830433718291) (lf 47830433718291)) (node (lf 846776247694688404) (lf 16913268832) (lf 846776247694688404) (lf 846776247694688404)) (lf 1712209) (lf 1974385)) (node (node (lf 10537361557) (lf 2064389) (lf 10537361557) (lf 10537361557)) (lf 9150449853405299277976) (lf 14295834777) (lf 17181941996)) (node (node (lf 1026919682631049348) (lf 15436226662) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 35737953509409) (lf 15772459235) (lf 3227927)))) (node (node (node (node (lf 303109) (lf 3211559) (lf 303109) (lf 303109)) (node (lf 1035927981531652230) (lf 15704719384) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 9445602264933595545760) (lf 1044961022799544484)) (node (node (lf 1319057) (lf 3260753) (lf 1319057) (lf 1319057)) (node (lf 1450033) (lf 126456722931776) (lf 1450033) (lf 1450033)) (lf 15638012041) (lf 62129722662989)) (node (node (lf 118209782210711) (lf 3359103) (lf 118209782210711) (lf 118209782210711)) (lf 35737953558581) (lf 8855446076609906933904) (lf 132507057856721)) (node (node (lf 12819095707) (lf 14228185172) (lf 12819095707) (lf 12819095707)) (lf 106115557187765) (lf 53332555767885) (lf 1157563659344281824))) (node (node (node (lf 40134926082057) (lf 3424565) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521225897) (lf 131952670539816) (lf 128105521225897) (lf 128105521225897)) (lf 97926090784102505085681668) (lf 128108608413863)) (node (node (lf 1220629) (lf 3277149) (lf 1220629) (lf 1220629)) (node (lf 132504104607917) (lf 14631469140) (lf 132504104607917) (lf 132504104607917)) (lf 7315497029) (lf 139104396091597)) (node (node (lf 10805780631) (lf 12080021509) (lf 10805780631) (lf 10805780631)) (lf 35737953443865) (lf 1761367) (lf 1859795)) (node (node (lf 106113677910173) (lf 16644104312) (lf 106113677910173) (lf 106113677910173)) (lf 7084401006900703232156) (lf 123710025195679) (lf 3514795))) (node (node (node (lf 1286289) (lf 3350935) (lf 1286289) (lf 1286289)) (node (lf 7315234853) (lf 16912908340) (lf 7315234853) (lf 7315234853)) (lf 56630687899719) (lf 136904835915945)) (node (node (lf 117110136283283) (lf 3506533) (lf 117110136283283) (lf 117110136283283)) (node (lf 1387141674337476628) (lf 15034171488) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 7449862223) (lf 132507192090855)) (node (node (lf 120409073901723) (lf 15033171973) (lf 120409073901723) (lf 120409073901723)) (lf 136902151184565) (lf 16711868629) (lf 25233924152)) (node (node (lf 29140078370853) (lf 13422960712) (lf 29140078370853) (lf 29140078370853)) (lf 105015911309487) (lf 1585320401457250336) (lf 3244303))) (node (node (node (lf 1302673) (lf 3227975) (lf 1302673) (lf 1302673)) (node (lf 7449485359) (lf 14228602964) (lf 7449485359) (lf 7449485359)) (lf 1646665) (lf 9150666052579047833768)) (node (node (lf 30238650327059) (lf 3408241) (lf 30238650327059) (lf 30238650327059)) (node (lf 1396149973103861798) (lf 136354743648356) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 53331750395977) (lf 62129722499121)) (node (node (lf 12684861589) (lf 1187975) (lf 12684861589) (lf 12684861589)) (lf 103916399648939) (lf 16711950489) (lf 16980476092)) (node (node (lf 30239724216359) (lf 16107315312) (lf 30239724216359) (lf 30239724216359)) (lf 11806208975238511067168) (lf 59930162274341) (lf 3424537)))) (node (node (node (node (lf 1351813) (lf 3408169) (lf 1351813) (lf 1351813)) (node (lf 26940786663433) (lf 98967321215016) (lf 26940786663433) (lf 26940786663433)) (lf 4765294659) (lf 61029808136231)) (node (node (lf 1543675923) (lf 3424597) (lf 1543675923) (lf 1543675923)) (node (lf 35737416605737) (lf 16913006656) (lf 35737416605737) (lf 35737416605737)) (lf 120410416455883) (lf 132507057873125)) (node (node (lf 7896026205551489900678) (lf 3506559) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 35737953558569) (lf 14295916691) (lf 132507057660081)) (node (node (lf 14966841503) (lf 1785991) (lf 14966841503) (lf 14966841503)) (lf 103916399665325) (lf 1567303803253391388) (lf 1157561459784024256))) (node (node (node (lf 110512261243017) (lf 3359031) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034123400) (lf 12483723316) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125907840344261) (lf 8781695141208057757862)) (node (node (lf 46732801122323) (lf 3342687) (lf 46732801122323) (lf 46732801122323)) (node (lf 8855301943827497320592) (lf 15705210964) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 13758980293) (lf 8855504637150434525356)) (node (node (lf 12416393365) (lf 1523717) (lf 12416393365) (lf 12416393365)) (lf 106115288719541) (lf 188022327394326) (lf 16712130791)) (node (node (lf 123705863938201) (lf 10201735192) (lf 123705863938201) (lf 123705863938201)) (lf 35738356211743) (lf 1008928926708973774) (lf 3211529))) (node (node (node (lf 1417349) (lf 3473729) (lf 1417349) (lf 1417349)) (node (lf 12684992683) (lf 116560447045686) (lf 12684992683) (lf 12684992683)) (lf 98530627489893313900199942) (lf 132506789388457)) (node (node (lf 117110136348821) (lf 3424615) (lf 117110136348821) (lf 117110136348821)) (node (lf 103916265447603) (lf 16107913328) (lf 103916265447603) (lf 103916265447603)) (lf 16040730831) (lf 132507192058031)) (node (node (lf 1286173) (lf 15435874309) (lf 1286173) (lf 1286173)) (lf 106115288604825) (lf 15101255833) (lf 16712130793)) (node (node (lf 88253503491431971867082756) (lf 14362484822) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 864796144299262110) (lf 141302345490641) (lf 3391763))) (node (node (node (lf 1433735) (lf 3408201) (lf 1433735) (lf 1433735)) (node (lf 7449600047) (lf 15302344804) (lf 7449600047) (lf 7449600047)) (lf 12101424440460528091144) (lf 131407546245291)) (node (node (lf 84022336846697872777953286) (lf 3506545) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107957927) (lf 136354877866086) (lf 101717107957927) (lf 101717107957927)) (lf 101553310987325458780586000) (lf 13577312605488510795824)) (node (node (lf 4228128799) (lf 11275395112) (lf 4228128799) (lf 4228128799)) (lf 105015911211163) (lf 1117015867253227672) (lf 7449862207)) (node (node (lf 56628003266595) (lf 2064529) (lf 56628003266595) (lf 56628003266595)) (lf 141300197744829) (lf 1603340847750348836) (lf 3277083))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3293473) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100617059377319) (lf 105563317338136) (lf 100617059377319) (lf 100617059377319)) (lf 106115557105825) (lf 130307497681093)) (node (node (lf 927837191354318982) (lf 3162443) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11745452199) (lf 2064570) (lf 11745452199) (lf 11745452199)) (lf 13490512069) (lf 129207851638955)) (node (node (lf 118207768879251) (lf 3449251) (lf 118207768879251) (lf 118207768879251)) (node (lf 7010591510958326464662) (lf 136355548954736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 123709085556937) (lf 132507192107217)) (node (node (lf 6375596055) (lf 1523719) (lf 6375596055) (lf 6375596055)) (lf 846779546229620890) (lf 122610245066907) (lf 141304224686305))) (node (node (node (lf 319495) (lf 3178801) (lf 319495) (lf 319495)) (node (lf 10920724719606218129416) (lf 116559507521576) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 46734412128323) (lf 131407277777123)) (node (node (lf 14161191059) (lf 3408215) (lf 14161191059) (lf 14161191059)) (node (lf 91882494582086001678942224) (lf 125357748158536) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 128656686547147) (lf 130307900350669)) (node (node (lf 18143619751945) (lf 1187845) (lf 18143619751945) (lf 18143619751945)) (lf 66524279136281) (lf 51132995510293) (lf 8892402629997261095088)) (node (node (lf 53330676293663) (lf 15435874311) (lf 53330676293663) (lf 53330676293663)) (lf 106115557138605) (lf 6510338127) (lf 3227907))) (node (node (node (lf 630801) (lf 3522871) (lf 630801) (lf 630801)) (node (lf 102266259734699) (lf 14631206964) (lf 102266259734699) (lf 102266259734699)) (lf 1026937276696404100) (lf 136904835916005)) (node (node (lf 83417800140907063963435012) (lf 3490145) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282388627) (lf 123159664394326) (lf 12282388627) (lf 12282388627)) (lf 1062963875027697860) (lf 62129856897103)) (node (node (lf 87421711769747) (lf 13422862408) (lf 87421711769747) (lf 87421711769747)) (lf 106115288719513) (lf 16577716439) (lf 16577650871)) (node (node (lf 8265006124671624773776) (lf 12214255633) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 4228309023) (lf 1843297) (lf 3195149))) (node (node (node (lf 918828892453732484) (lf 3178821) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12684992677) (lf 126456051843126) (lf 12684992677) (lf 12684992677)) (lf 127008023060679) (lf 136905372803241)) (node (node (lf 7822230220957885309060) (lf 3195245) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 846777897163571364) (lf 15705309280) (lf 846777897163571364) (lf 846777897163571364)) (lf 16040714439) (lf 1080995317913600174)) (node (node (lf 6241361941) (lf 16107217008) (lf 6241361941) (lf 6241361941)) (lf 9150449853405433594024) (lf 16711950549) (lf 16712016057)) (node (node (lf 125906229502117) (lf 15301640209) (lf 125906229502117) (lf 125906229502117)) (lf 35738356260897) (lf 17248821409) (lf 3277077)))) (node (node (node (node (lf 1089541) (lf 3309861) (lf 1089541) (lf 1089541)) (node (lf 819750800968704134) (lf 14630977560) (lf 819750800968704134) (lf 819750800968704134)) (lf 141300197630113) (lf 130307497435301)) (node (node (lf 401425) (lf 3178833) (lf 401425) (lf 401425)) (node (lf 16040452263) (lf 14631305280) (lf 16040452263) (lf 16040452263)) (lf 14027399365) (lf 1062978719843958954)) (node (node (lf 100615985488019) (lf 3187075) (lf 100615985488019) (lf 100615985488019)) (lf 9076653869361651826838) (lf 8265082710607389065360) (lf 141303419363537)) (node (node (lf 12819112095) (lf 13422362631) (lf 12819112095) (lf 12819112095)) (lf 35738221977629) (lf 122060489179290) (lf 141303956250817))) (node (node (node (lf 1368199) (lf 3326257) (lf 1368199) (lf 1368199)) (node (lf 128105521160359) (lf 125355600674856) (lf 128105521160359) (lf 128105521160359)) (lf 55530505183301) (lf 131407277777095)) (node (node (lf 12013756563) (lf 3539287) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607919) (lf 136352864600136) (lf 132504104607919) (lf 132504104607919)) (lf 6241787981) (lf 139104396091621)) (node (node (lf 10330428900450345598984) (lf 10201636888) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 31339638497305) (lf 1531274456545656852) (lf 2023651)) (node (node (lf 53330676293657) (lf 16107044871) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472861) (lf 12913153249393488019486) (lf 3416479))) (node (node (node (lf 630813) (lf 3309885) (lf 630813) (lf 630813)) (node (lf 4094042157) (lf 15704948788) (lf 4094042157) (lf 4094042157)) (lf 56629748359235) (lf 132506789404873)) (node (node (lf 117108257235091) (lf 3391845) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339638464533) (lf 131955757547606) (lf 31339638464533) (lf 31339638464533)) (lf 7449747535) (lf 7449927759)) (node (node (lf 120409073885339) (lf 14362386518) (lf 120409073885339) (lf 120409073885339)) (lf 136901614297241) (lf 9076798001593970114710) (lf 25233924152)) (node (node (lf 29139809902627) (lf 12885426193) (lf 29139809902627) (lf 29139809902627)) (lf 106115691405471) (lf 53332555735073) (lf 3326221))) (node (node (node (lf 385055) (lf 3342661) (lf 385055) (lf 385055)) (node (lf 1433647) (lf 16912924726) (lf 1433647) (lf 1433647)) (lf 1035945575462789254) (lf 9150666052579048063144)) (node (node (lf 30238650343447) (lf 3309935) (lf 30238650343447) (lf 30238650343447)) (node (lf 846777897163456660) (lf 126459138850916) (lf 846777897163456660) (lf 846777897163456660)) (lf 53331750412361) (lf 62129856946257)) (node (node (lf 12684861595) (lf 2064517) (lf 12684861595) (lf 12684861595)) (lf 105016045559987) (lf 16711852185) (lf 140754468831420)) (node (node (lf 1368103) (lf 1916945) (lf 1368103) (lf 1368103)) (lf 11806208975238779568176) (lf 15772475619) (lf 3277079)))) (node (node (node (node (lf 565253) (lf 3227943) (lf 565253) (lf 565253)) (node (lf 1384489) (lf 131951596797976) (lf 1384489) (lf 1384489)) (lf 9445602264933595480224) (lf 1062975421309026468)) (node (node (lf 1450129) (lf 3342673) (lf 1450129) (lf 1450129)) (node (lf 35737416622121) (lf 15705047104) (lf 35737416622121) (lf 35737416622121)) (lf 8560226109437932765320) (lf 62129722662957)) (node (node (lf 6715326495144419672198) (lf 3383707) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 31339772813353) (lf 8855446076609772716176) (lf 132507057856689)) (node (node (lf 14966579355) (lf 14362001415) (lf 14966579355) (lf 14966579355)) (lf 106115557187757) (lf 53332555767837) (lf 1157563659344281792))) (node (node (node (lf 79790579942186610048679940) (lf 3473717) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6789194545579406164104) (lf 136350717116456) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 97926681079912863791333380) (lf 131407143297191)) (node (node (lf 29138736029715) (lf 3342685) (lf 29138736029715) (lf 29138736029715)) (node (lf 132504104607913) (lf 123159530176596) (lf 132504104607913) (lf 132504104607913)) (lf 7315628109) (lf 139104396091565)) (node (node (lf 10268893321) (lf 12080685108) (lf 10268893321) (lf 10268893321)) (lf 66524816023593) (lf 52232641372183) (lf 1859763)) (node (node (lf 106113677910169) (lf 2064391) (lf 106113677910169) (lf 106113677910169)) (lf 9298023808193998979228) (lf 123710025162959) (lf 3547567))) (node (node (node (lf 1417361) (lf 3375425) (lf 1417361) (lf 1417361)) (node (lf 7315365933) (lf 12483739702) (lf 7315365933) (lf 7315365933)) (lf 47834057990211) (lf 128108608430249)) (node (node (lf 99516339658901) (lf 3539301) (lf 99516339658901) (lf 99516339658901)) (node (lf 1387139475112755220) (lf 15302606948) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 14027448523) (lf 132507192090831)) (node (node (lf 120409073868947) (lf 15033475168) (lf 120409073868947) (lf 120409073868947)) (lf 101716973658265) (lf 14430150809) (lf 141303956300009)) (node (node (lf 55528357437477) (lf 14227767313) (lf 55528357437477) (lf 55528357437477)) (lf 105015911309471) (lf 1585320401323032608) (lf 3260687))) (node (node (node (lf 1433745) (lf 3260743) (lf 1433745) (lf 1433745)) (node (lf 4228243499) (lf 14362820694) (lf 4228243499) (lf 4228243499)) (lf 40136939708425) (lf 9150666052578913616040)) (node (node (lf 47830836371475) (lf 3441009) (lf 47830836371475) (lf 47830836371475)) (node (lf 1396149973103861782) (lf 16913301604) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 62127843418185) (lf 1657386792662171728)) (node (node (lf 846764701413228692) (lf 10200743943) (lf 846764701413228692) (lf 846764701413228692)) (lf 103916399648923) (lf 16711753881) (lf 909407)) (node (node (lf 56628003282983) (lf 16643981329) (lf 56628003282983) (lf 56628003282983)) (lf 11806208974138999439392) (lf 195720318328900) (lf 3473689)))) (node (node (node (node (lf 1613957) (lf 3424553) (lf 1613957) (lf 1613957)) (node (lf 26940786647049) (lf 100066832859176) (lf 26940786647049) (lf 26940786647049)) (lf 1450199766641705027) (lf 196819964190790)) (node (node (lf 1234000593027235859) (lf 3473749) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 62125695672361) (lf 116561655005256) (lf 62125695672361) (lf 62125695672361)) (lf 129206509478091) (lf 139104396091627)) (node (node (lf 7896026205551422750854) (lf 3539327) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35737953558553) (lf 14698602707) (lf 141303419314385)) (node (node (lf 8191210140627843104918) (lf 15033171975) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399665309) (lf 1826911) (lf 3162371))) (node (node (node (lf 7379382255801213173892) (lf 3408183) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118009301034107016) (lf 105565196386356) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125908377215173) (lf 9076843046387410583718)) (node (node (lf 29139004497941) (lf 3375457) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282405043) (lf 131955623329876) (lf 12282405043) (lf 12282405043)) (lf 15906480331) (lf 9298226494919463764140)) (node (node (lf 12416458905) (lf 1523845) (lf 12416458905) (lf 12416458905)) (lf 101717107974313) (lf 1540282755446259734) (lf 16712130775)) (node (node (lf 123708011454621) (lf 11274616849) (lf 123708011454621) (lf 123708011454621)) (lf 4362592311) (lf 1008928926708973726) (lf 3227913))) (node (node (node (lf 1679493) (lf 3506497) (lf 1679493) (lf 1679493)) (node (lf 15906218155) (lf 117659958689846) (lf 15906218155) (lf 15906218155)) (lf 98531217785703672605851654) (lf 136904835899593)) (node (node (lf 6641530511650192507012) (lf 3457383) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103915996995733) (lf 16644784248) (lf 103915996995733) (lf 103915996995733)) (lf 13893198023) (lf 131407411994831)) (node (node (lf 2214830101) (lf 15436128358) (lf 2214830101) (lf 2214830101)) (lf 136902151184553) (lf 16711868617) (lf 16712130745)) (node (node (lf 88255274378863047984037892) (lf 1785873) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 864796144030826654) (lf 123710025113761) (lf 3522835))) (node (node (node (lf 1695879) (lf 3424585) (lf 1695879) (lf 1695879)) (node (lf 11879702699) (lf 15436562534) (lf 11879702699) (lf 11879702699)) (lf 12101424440460528091144) (lf 130307900334283)) (node (node (lf 84023517438318590189256710) (lf 3252619) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015777091751) (lf 16913317990) (lf 105015777091751) (lf 105015777091751)) (lf 101553901283135817486237712) (lf 1657386792661942320)) (node (node (lf 6375612447) (lf 12080021511) (lf 6375612447) (lf 6375612447)) (lf 102816351084699) (lf 1117010369560772760) (lf 210014103650366)) (node (node (lf 56628540137507) (lf 92369177608216) (lf 56628540137507) (lf 56628540137507)) (lf 141300197744825) (lf 1603340847750348836) (lf 3178785))))) (node (node (node (node (node (lf 1204357) (lf 3522851) (lf 1204357) (lf 1204357)) (node (lf 127005338443943) (lf 109961363914776) (lf 127005338443943) (lf 127005338443943)) (lf 141300197728433) (lf 130307766132933)) (node (node (lf 1187857) (lf 3195211) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 109964048269376) (lf 12819226795) (lf 12819226795)) (lf 14027399367) (lf 1071986469458690250)) (node (node (lf 100615985504407) (lf 3473785) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651925158) (lf 16913399920) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 132505178579145) (lf 141303419363561)) (node (node (lf 6375858207) (lf 1523847) (lf 6375858207) (lf 6375858207)) (lf 855786745484361882) (lf 122610245001371) (lf 141304224686273))) (node (node (node (lf 581639) (lf 3211569) (lf 581639) (lf 581639)) (node (lf 92919941079177) (lf 117659019165736) (lf 92919941079177) (lf 92919941079177)) (lf 55530505150531) (lf 128108608643271)) (node (node (lf 10403111059) (lf 3424599) (lf 10403111059) (lf 10403111059)) (node (lf 97318524526761) (lf 126457259802696) (lf 97318524526761) (lf 97318524526761)) (lf 1679437) (lf 130307900350637)) (node (node (lf 10330320810210796666888) (lf 1089553) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 35737953542185) (lf 186923151433796) (lf 9445818464107209818288)) (node (node (lf 35736342732825) (lf 15436144742) (lf 35736342732825) (lf 35736342732825)) (lf 106115557138589) (lf 6510338079) (lf 3260675))) (node (node (node (lf 237573) (lf 3178813) (lf 237573) (lf 237573)) (node (lf 128654538801323) (lf 123157382692916) (lf 128654538801323) (lf 128654538801323)) (lf 1026937276964839556) (lf 128108608659657)) (node (node (lf 83418980732527781374738436) (lf 3514795) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550824083) (lf 125358687682646) (lf 12550824083) (lf 12550824083)) (lf 1695823) (lf 62129856897071)) (node (node (lf 120407194837147) (lf 14227767301) (lf 120407194837147) (lf 120407194837147)) (lf 136902151184567) (lf 14967038103) (lf 1117028512710705334)) (node (node (lf 2617548835) (lf 12215001142) (lf 2617548835) (lf 2617548835)) (lf 11732417495893667069982) (lf 53332690051153) (lf 3244301))) (node (node (node (lf 253969) (lf 3195205) (lf 253969) (lf 253969)) (node (lf 15906218149) (lf 15704965174) (lf 15906218149) (lf 15906218149)) (lf 127008023109831) (lf 132506789159081)) (node (node (lf 1237015) (lf 3309933) (lf 1237015) (lf 1237015)) (node (lf 846777897163571348) (lf 131956428636256) (lf 846777897163571348) (lf 846777897163571348)) (lf 16040845519) (lf 1080995317645164718)) (node (node (lf 6241624093) (lf 16643981317) (lf 6241624093) (lf 6241624093)) (lf 9150449853405433594008) (lf 15101239449) (lf 1153058410315186360)) (node (node (lf 810742502202318980) (lf 15302008932) (lf 810742502202318980) (lf 810742502202318980)) (lf 35738356162593) (lf 1153045214564843680) (lf 3162391)))) (node (node (node (node (lf 73733) (lf 3326245) (lf 73733) (lf 73733)) (node (lf 1035923583082487942) (lf 125354526933016) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 7121298999747529801888) (lf 1062977070778040516)) (node (node (lf 663569) (lf 3211601) (lf 663569) (lf 663569)) (node (lf 16040583343) (lf 123158187999296) (lf 16040583343) (lf 16040583343)) (lf 15638012101) (lf 1071985919098699946)) (node (node (lf 118208171532435) (lf 3219847) (lf 118208171532435) (lf 118208171532435)) (lf 9076653868811560468630) (lf 8855378520966094717072) (lf 141303419363505)) (node (node (lf 14966595743) (lf 13422878792) (lf 14966595743) (lf 14966595743)) (lf 1423172670715166748) (lf 120410617757850) (lf 141303956119745))) (node (node (node (lf 1630343) (lf 3375413) (lf 1630343) (lf 1630343)) (node (lf 128105521160357) (lf 126455112319016) (lf 128105521160357) (lf 128105521160357)) (lf 55531042054213) (lf 131407277777063)) (node (node (lf 14161240211) (lf 3195229) (lf 14161240211) (lf 14161240211)) (node (lf 106114751766697) (lf 16913072200) (lf 106114751766697) (lf 106114751766697)) (lf 7315529805) (lf 132507057823949)) (node (node (lf 10330428900450345582600) (lf 11274616837) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 66524279119913) (lf 14295802005) (lf 2023635)) (node (node (lf 87045020344130017658339344) (lf 16107233392) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 139100905971885) (lf 123710025195735) (lf 3449251))) (node (node (node (lf 630829) (lf 3211583) (lf 630829) (lf 630829)) (node (lf 7315267629) (lf 131953475846196) (lf 7315267629) (lf 7315267629)) (lf 47834058006599) (lf 132506789404841)) (node (node (lf 99516339626131) (lf 3424613) (lf 99516339626131) (lf 99516339626131)) (node (lf 33538661720085) (lf 136353804124246) (lf 33538661720085) (lf 33538661720085)) (lf 6375989319) (lf 7449927727)) (node (node (lf 102815008776339) (lf 1785861) (lf 102815008776339) (lf 102815008776339)) (lf 106115288703145) (lf 15101255893) (lf 25233924152)) (node (node (lf 55528088969251) (lf 12886089792) (lf 55528088969251) (lf 55528088969251)) (lf 106115691372719) (lf 1585320401457348688) (lf 3162383))) (node (node (node (lf 647215) (lf 3162439) (lf 647215) (lf 647215)) (node (lf 3288719399) (lf 12886425664) (lf 3288719399) (lf 3288719399)) (lf 8486466157489772093574) (lf 8855486620552901755048)) (node (node (lf 47830836387863) (lf 3342703) (lf 47830836387863) (lf 47830836387863)) (node (lf 1499191) (lf 15705342052) (lf 1499191) (lf 1499191)) (lf 62127843434569) (lf 62129856946225)) (node (node (lf 10805813397) (lf 1187847) (lf 10805813397) (lf 10805813397)) (lf 105016045559979) (lf 16711950537) (lf 17181941948)) (node (node (lf 30239321546787) (lf 1917073) (lf 30239321546787) (lf 30239321546787)) (lf 11806208975238779568160) (lf 128658297356515) (lf 3375385)))) (node (node (node (node (lf 1122437) (lf 3309863) (lf 1122437) (lf 1122437)) (node (lf 26940786663461) (lf 136349643374616) (lf 26940786663461) (lf 26940786663461)) (lf 9445602264933327044768) (lf 1062977070777794724)) (node (node (lf 1712273) (lf 3375445) (lf 1712273) (lf 1712273)) (node (lf 62125695688745) (lf 131954281152576) (lf 62125695688745) (lf 62125695688745)) (lf 181424653697099) (lf 1639371844329504812)) (node (node (lf 7895918115861830975622) (lf 3441023) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 31339772813337) (lf 14430150867) (lf 141303419347153)) (node (node (lf 12819095703) (lf 14362402902) (lf 12819095703) (lf 12819095703)) (lf 106115557187741) (lf 1567305453124878364) (lf 1157563659344150720))) (node (node (node (lf 79791760533807327459983364) (lf 3506485) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560081976655523119240) (lf 16912810024) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 97926681115943859833552900) (lf 9076870068535266394310)) (node (node (lf 46730922074131) (lf 3162463) (lf 46730922074131) (lf 46730922074131)) (node (lf 7084346957107568115856) (lf 125358553464916) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 100344827939109294114947140) (lf 139104127590605)) (node (node (lf 88520954912905) (lf 12214255621) (lf 88520954912905) (lf 88520954912905)) (lf 66524816023577) (lf 188022797295686) (lf 1728691)) (node (node (lf 123708011454623) (lf 2064519) (lf 123708011454623) (lf 123708011454623)) (lf 1564735) (lf 122610245099727) (lf 3383707))) (node (node (node (lf 1679505) (lf 3408193) (lf 1679505) (lf 1679505)) (node (lf 11879686315) (lf 105565330604086) (lf 11879686315) (lf 11879686315)) (lf 56630687883331) (lf 136905372803301)) (node (node (lf 117108525703317) (lf 3359079) (lf 117108525703317) (lf 117108525703317)) (node (lf 1387141674136010772) (lf 15436824678) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 14027448519) (lf 132507192090799)) (node (node (lf 837756402579759250) (lf 15301640197) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614280873) (lf 15101255881) (lf 17249018103)) (node (node (lf 55528894308389) (lf 14228267092) (lf 55528894308389) (lf 55528894308389)) (lf 864796144299327662) (lf 15101321425) (lf 3293455))) (node (node (node (lf 1695889) (lf 3342663) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 1786042) (lf 4228243495) (lf 4228243495)) (lf 44535120437257) (lf 131407546245347)) (node (node (lf 47832446984211) (lf 3457393) (lf 47832446984211) (lf 47832446984211)) (node (lf 1396146674501730326) (lf 15705358438) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 62128917192781) (lf 1657386792662171696)) (node (node (lf 1302559) (lf 10201653272) (lf 1302559) (lf 1302559)) (lf 103916399583387) (lf 1117015867253227720) (lf 909375)) (node (node (lf 56628540153895) (lf 16644186232) (lf 56628540153895) (lf 56628540153895)) (lf 106115691421873) (lf 195720318328868) (lf 3490073)))) (node (node (node (node (lf 1105927) (lf 3457321) (lf 1105927) (lf 1105927)) (node (lf 10920724719606218145828) (lf 12483625000) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1613893) (lf 196819964190758)) (node (node (lf 10134659219) (lf 3490133) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446957) (lf 117661166649416) (lf 62126769446957) (lf 62126769446957)) (lf 129207314784459) (lf 132507057873101)) (node (node (lf 1253401) (lf 1105925) (lf 1253401) (lf 1253401)) (lf 66524816023607) (lf 14430134419) (lf 141303419117745)) (node (node (lf 1318945) (lf 15033491552) (lf 1318945) (lf 1318945)) (lf 139100906021045) (lf 53332690001999) (lf 3187075))) (node (node (node (lf 7379454313395251101828) (lf 3424567) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 129204361732267) (lf 109963242962996) (lf 129204361732267) (lf 129204361732267)) (lf 125908377247941) (lf 9076870068535266164902)) (node (node (lf 46731190542357) (lf 3408225) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550840499) (lf 136353669906516) (lf 12550840499) (lf 12550840499)) (lf 14027432133) (lf 9298240007367613317292)) (node (node (lf 6789122479188201341064) (lf 12885426181) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107974297) (lf 1540282755446259734) (lf 16712130743)) (node (node (lf 123708011454617) (lf 11275477032) (lf 123708011454617) (lf 123708011454617)) (lf 4362592303) (lf 1008928926708908190) (lf 3260681))) (node (node (node (lf 1417373) (lf 3522881) (lf 1417373) (lf 1417373)) (node (lf 11879686309) (lf 14631223350) (lf 11879686309) (lf 11879686309)) (lf 98531217821735768159698950) (lf 136904835899561)) (node (node (lf 7822122132367603810436) (lf 3506535) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103916265447573) (lf 2064602) (lf 103916265447573) (lf 103916265447573)) (lf 14966972619) (lf 131407411994799)) (node (node (lf 4093911069) (lf 1916933) (lf 4093911069) (lf 4093911069)) (lf 136902151184537) (lf 14430052505) (lf 17249018089)) (node (node (lf 99517413531813) (lf 1786001) (lf 99517413531813) (lf 99517413531813)) (lf 860289795624386718) (lf 141302345490593) (lf 3178773))) (node (node (node (lf 1433759) (lf 3457353) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 1917114) (lf 11879702695) (lf 11879702695)) (lf 1477220814650114056) (lf 130307900137643)) (node (node (lf 84023517546408279781031942) (lf 3375481) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505339063) (lf 16108044400) (lf 135802505339063) (lf 135802505339063)) (lf 114912858317001) (lf 1657386792527724592)) (node (node (lf 4228112411) (lf 12080701492) (lf 4228112411) (lf 4228112411)) (lf 855787295844221098) (lf 1117015867253129368) (lf 141304224751857)) (node (node (lf 56628540203047) (lf 98966247473176) (lf 56628540203047) (lf 56628540203047)) (lf 106115691323553) (lf 130307766132963) (lf 3211553))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xafc1c982e48fb322ec3d5c0710f561f6240fc0e7172a03c449b873f103e24cc5c98311065231525c9c937103e24cc39f80130022003c16a8831106e1eb43d987f1113e04bc5fd89470aca254c0d68c42903f2e6439f834112d6207c5c98c54903f2fb45bf828b03da00440078bf912a6207c3d887f5025e067c0d68c05127d207e40f887f17ed2e660098011001e2f0c49f8b9912660ca416a88310f5a1fc409781ad189d2e6648f800d17da24ec4a7895f1732128400581551689315e1f986f18de2174a629c4f90ba5310e49f834718a1308e39a8688972b039c4a5873d172a0c44621893718a6308c62acc51127d314e5ca8c43126e247c0068bc3127e0ca44998bed163a24ec4a7895f1732002c2db84a1185b05542c84b95972a15644a94b95985a1cf400a80130022003c2a9855d128e250c2958899113e1eb43d987f1106e04bc16a81ad126624fc1a98b95126e31465ff893a985b2f0c49f8c2d189f2e8c4a94c2d802a004400781ad025e1fc43d688990a56154c4a34c238aba250c2ac895306221cf400a800f066624bc3b386650cbe258c4ab84f9187a308c2414c0f985a14b2603c899122222fa5cac73d172a21ec40d80150026003c6078221090624bc27c8c06989b13e42ce85d298970e7c3b94c4982aa0e1a623c6af00c931161d4876e90471ed4411481d920a2072608cc111039310e39e8015002600441888321063a24bc49f8bc30ece154c2ae865f128e250c4ab8c41978e2de261fc5a50ef9206641d87b71032088261ec015002617e261dc43d0c1d30de357872a983f1acc60f4b9386221cfc00a800f06520ccc499892f16fe08243b3895b0cd2250c61b84531726237a61cc6c30c3930de0f682090cd2256c4a184530c4130d65fd894698671b0c30f4bff87922ffa5fec2090c712fde39f80150026003c5bf834103da1d9c5fe822117ee250a618c4650c6d30be1458084985b226c2ea8c2b8f5e2302614cc2710ad211e423838e97fb004c007866917f91fde3fb87b312121d3a613c91110612e5600980111729303e00a800f181e120c612c4f912c5308e43d8c219222233260fc6b500c930760978c1b9212306646387f6982f2dec45e4c158f5e240a609c9031823241442c4c0f8c9619944ad81f7125d30360cd83dc9817302c1e4893a981725ac49d8c0985860e641c04c078cca258a602c73f068e1e0c3b38925001a0ea415e8b7f05ca1064114825f0572195c0f44c03856a105a600c39f07012ffe161830897fb08844974bfb802a00442954bf9802a004c008800f16fe15942b78947128614ac44c87ad103621ec1108bf788fe24bc5fac4530412256a5f9c90717e32ce430f4bef8a56251a5f6c73f057a0d041844beb8f62207a5f4c5b7094216425f3c51d0b5e162a5f2c6b900c92f8e3298be186ba1d9a5efc3530ecd2f7615e833b06112f6e5c2822097432e8441d4bd98a32162a5ebcbd305a11f463e886cf00e120e63da883897ab2f3c4994bd390621eb4480874e97a30eac0324bcf8ea224045e6c91110620b525e5c2bd067a0c2a5e4c7b3113d2f1e2958bc591a223e444e4bc38f0625aa5e0c89f177f231c41b4bbd90f62eee488889897732d5c41a4bb791fe2ed648a891297670b040054bb18c3a2ebe5bd88fe975b1bf45d5c9031753241447a4ba788a218725d2c87f11f2241a5d1c78112d52e863db8b9f91fe1d3a40ac8fd10292e763c18b9b868e1d9a5cacb950ecd2e66492891f07aa0f4c0424b978026004416a4b85970a207a5cac35305aa24ca5c9c47f11031ecc4404b918d461db25c7c4590a6e134c30e4b8d914e241448b4b8b86a61e343b34b8988ca18f2439c8fd10e52e1e19d8b80970b1ec45c1c9070ea12d8e5b1883097030ea420c4b7f857a1cfc1a0830a96fb20bc5bdc91511ad2de621785f896ef184c30884c308812dc62728b7096eb02cc0e582ea96e71cec39c4b71851e02125b7c4bd04ba01924cfc99f15c92db625e858e96d7235c48a881896d312f43b54b678e6e0dd42c54b65919a2d8e488890096c303e407b8b36968f210459cc8f911b92cde0fe81ff16432c84002499f968e2cdc12189e3133e255459c8ad309422cfc005808502aa0b1c5afc3810336162a5aec1550b152d6e1e68380968f267c4aa8b47167e2b4a5acc4290be92d5e3d888d096ab03c417a4b53885e149a5a8c1f705e52d2e5a588a2968f267c4aa8b4715a605540054b4f8d0e139c2c44b4d8f5a20c41694b4b8f6e225a5a4c6150c1e197c0f34b2f800a07645974b458b1e2cfe290800a966f2cdc59f8733168a2d1e2c78ad2968b2cdc59f873516720e125a1c3a3164d2cfe59b89e3133e25545758ad3167e2ce41c28b41858e002a59ccaeb07462ce259fc68d164e0e8c1c287370b1d2cf6344868f04d212f40324b37966e2cee4aa899f00152ce64f1895515d62b4c1d0849f00c92cde0aa8ad2966b1f443e2c0510f471e8c3e24b338f3e02ec3cec79d00092cc60028b2f80a21e7448687c2965b0bcc47f8b2b922a20ea594c8d70c392c9e35586a900c92c9615f839307012c8e39a873116352c8603887a1121e1f4258fc7d100e12c7628f800a9637082431e4b1983c6184a58bc32b14ad2c5652b8b13866a2872588c31105ca2c3e5868a57065628e2586c319063e28f2585c019014205ac0ab807300c9) (q (ReplayFast.packedGroup 6 0x23ac3f64d698a4e2f142fc4b47968e0bca5dec42f08f22ef42934d6785421bfa59fc92912e62cfa44dc905113535961618738919f24144674d63873e272a3f9c9050fe51a16342859090fb241443e4d1b876e346a422c8611089358636989ee9abf1a141c34d5d8d86356e4f58d598bda27ba6abc0ad02ad35562f48d53857a1ce26a8c6910d821a226a7c6c10de93536217852c976724a44b98bb30e71352e1ad840e9a93029c1c04d4788a6351629b861d1a872ce44544d419a6a216a69fc097012a1b043938d3d8d3a27ba656c095012632b269dc6450c7134e65db874c9a6f1bf469ac8f911ed34ce2298d3189f211e2697c74b0f66149a696c6ad012e02543bf86570e552efe2f481e30c92184a44fc89f177e0b4a695c0f1063a335c1de8cef05e92e0604a809306a62e02694cb2b112d349e324860e9a4b0bd45b082f28fa71f4c0384d2388a614ea5d8cbb10e953486321860e970f0cdc1928331139e271c5c389c29a3f039c09f4d1d8baa231646388c49a37039c17a4d19839617da65bc31106be32dc17a4d178dce1a1a68ac2bf0701344e1c4840e9a23341467f4d0f8bde1ce2686c1d70bed342e04b80950efe192c3944d098702272a683c6910be93416615874a9a07030416a4d0183ee187a67fc4f90b9d20fe482883e99fb245c67dc90511b533e60608c7699ef17b43434cf5866e1d3a5c3c09501262e1a679c0551252079a678c2bf139533be45588c7108533b60fb89be99d7114c21785371696149a674c097012201dc4b98057125211c4223849499cf105c1e489ca98ef31dc3a74ce5866e06b43a785d1185730ac4814ce38066075c6054ce183ae17e266fc6450cae27ac4f981f719bb0a841114cdb8a72336662788fe99af03c429c4cd399a60b4a66ac2a10ded334e627882e99a314840ab4ccf86960c2a666cbf516f1332e1c4877299930d5c3b34cc78b42173a662c1850ba5330e0d185d299832fd42fb4cbf96ca17da65ec1ad18a5217e5e982d88f6b1ed442f4cbb877a0bca65cc095012601d40398767082e1cfc1ef4cb781e226ea65ac4f90de932ce27c86fe99630d2c11e4caf812a02441048234995b0edc20a8cab8732272a654c33b0831329e3c2876a994b107c2984ca383ee1882650c4310be9327e029892905ca0bb416080de922b192c3bf8766907720ec48a87ee993b25bc4928087016e02fc5984ba997521fca64dc55d0aa6274c21789d699330c4417b44758a7611d40954c97834e02f409447a1921e1e8259acb3500e132562d085389927094412583f4992303c417b4b29922a2ca2647c1a507760fca46bc0c10a551ede46b87b711fe1d2a646c96f124a021c07480ed166d322e0f6861e9913195431b47c38f860142643c1d716f1321604a809306220c64641c40f0792271a640c0c10a5131fe21785f498fb2fd42fa4c7b86621d3a3cfcbc70be91e763cf879c98f3114c29b4c7792122f2429447af8f5e240c3a74c7581820b4a639c42f0bea2f142934be98a3a2fa2442c90d110931c625d84468d6b1e1c35a4c378a1230da637c0a9022931b6104823a97a30eb45e844bf898212fc3074c6998d231ae35b876a98d32f943b54c678db61ca2631c76b0d6e1ae46314c658bd2184a35ac76b0d6a1acc631c06518c30eb43b74c5f865a00cc0974c5d87520b9a612c4630c6d20c66128830986b0ad42084c0586561d3a5facb650e95247e48f800d00152fbe60a874a90ff23e443f47b190fe1ec4483874a978711243204ba38f661d4a489c1ed05e5207e13983f28f672eec48047ad8bf624ac4b387b30622207c3d6873f126e24ec4b58c5912660c4c49f88a387321dba3d6c7ad0ecd207e3d9831112ce17ec4958925001a2f0c49f881f0e621cfc49b8313126624ec4b5895f073e0b9c06a8c04903f039c4b387b306222f0c49f891312660c4c49b8327125e2e8c4a985fb1256207c4a58575186a250c44b85a10f6e24ec45182c30a6e2fd4185491392ce1d7c48947b392ce17ec495801300222fbc49d896b18b224cc16a88370f66227c61a4c5b8d862fe262cc39f0edd310e1ac876697df259c3ab89670ebe259c2fd892b002a004c008891312660b5441b87b3113e15b45f7491392ce2f0c49f85fb1256039c00a80110ada15d42b98561128e250c4a9894b0a56225c3db88a31226310c2d0895f0a6e1df422484530d82256c62ac5ed0c6d23460f6830a8f5b0054007856d0aea15cc4a3894312a61eb45fd48998f6e228c29b481f8bf6158449547ad913222743d687b110f6234440f8482986b15b461a46fb8d221bea612c9111035207e40f8c2498a32e3429b48a7920a229a627c9151145310e1db83bd17da24da605c2a104492e665bd88ca903f195c5ea45fb924a003440f8967173203c449b85fb06620cdc499893f181624ec4b5894f12be0e7c0a68c05964e1dca5eacc3d12ad17ee40f89670026004449d896b12be2f5400a8013073e1d3c48087ad119a1dcc34886a30bf6255a428c071078e1f5447588509093243c4244bf988a618725fbc5eb0e712e6640f896701ce252c5cc8311064a0cdc49b893f0e8a31425ccc94b103e259c0738015002600444a7874f0a3a24043d6883111320b542958933128e247c006893b129e0afc00580d302aa02c25cac01300222f3a45bc90d116d2e4e154840e9177) (ReplayFast.packedGroup 6 0x201645c88048f9323ac3e447a991d61ea23d3c8eb0f4d21864758892902323ac43a47bf91d61efa3d2c8fd0f49202e47e880a8fd723f43f547e391fa1f8a3dec8fd0f79202648788e4900f243c45747f9921e221a3f3c90f10111f8648787e08fbb243440847db921a1f9a04ec9110139072643081c88f9b21843e647d790c21fe220ec8c708391f5646388aa896f23e444584b6883b218c20e41c9900e072204ec7db01391f363ee809c80e31f5c03847c98faa01c2028c7cd00a11f1e3e380508f531f2402840058f5200123d3c7a700091e963d2800496c30c6c66f4b3780462d82057c025166d02b605680ae9c0b0cc467c4de58bd6381264bc329192d364e0178d9297c3197c5f04b418e862d026ccc7431b31360e1a28d8298030afc6004d558e8635525cac319172903f601180fc854b023415241af811606ba0d8c08b0361031e00880c68547023415141db8026076a0eec01303b903fe01180fe81f7008c07d4203804a080a100c0250401116e013845a88bf009c22f445d804e117221ac015086910ce00a843289f7023c27d4037801e00da01ac00f006913f604784fc8073003c01c40c5802203126f1c7831bad374e1a988ba968b02545a24db9869e36e25c0c783170131be0158c6e8a27025c2894471805e11c2234c02f08d111b6017846c88df00bc237446b805e11aa222c01d088900fe014803e8a2b025c28a450d812e1432288c0970a21143e04b850e81bb006406e40e18032038206fc01901bd038e00c80e28573025415c42b7812a0ada0e0c093038100f6014803c8387024c0e14b71805e2dc208ac02b0229045e0158116823700ac08d411980560462106c02d04190476015811c8883007422040e58032039215dc0950575071604981c4842300b41084213805a084a107c02d041d111e00e84468887007422141eb803607aa0f4c01b03d1079e00d81e69b67024c6d94dcb8032374a6e2c4bb094931c600e8c709b53077c1234b4584ae0aea5a0c2c31b31264e0d6832907dd240e3c388a289272d044c989d707960f340428b4516823794249872f0792264c4eb83cb079a021448187469b37119c3204b459326252455d8ab30bda1b74250868f06f62d12687c69d0ed9241627384d90e51136e39184db0e55233668c88ba8927378c6d48d9b1682124c4c989d707960f3404283b7119a241258ec4a10bda1b7434349059b362d042e2899313ae0f2c1e680850aee264c4a48b1d12072aec55988f78b6e23762508588919b2afc23186551b8a233446dcbef122d23363be85a115762ac42f686dd1861124e5a083fb09262adc55d8e031581124e6878ab91b362afc5a083c914b6264c4eb83cb079a021426383b707c208544ea8991157a124c54e8da90d8613e43a58907120623e448288f711ba245c37e86f518661df412781ff0b4e2092249cab916822af436183fd1b362afc20083c914b6264c4eb83cb079a02141db8ac10f122ad424988cd120a245c3be8abb0b3a16845598ab10a3a157c2308be90a9a029c08a48cd91b6240c619874d03da0c946e5823a89272ae45a086c31b362afc1fe83fb09261d2c6e088cc9c1b0c5c5aa4e0b83da112431e4c318e8230c25f1c73b17c5368e33f858e9683368c5a04833920a20ca704c7410e712d064a4899316820e0400581551565381e21d86169c0b1a9434384bb0c1d380e35187729c0306541c04dff8d3e1a840324dfd8d221bda6fdc24106fd1f3e3e780709bf309741234df78c360bca21bc4810906106c21b4df584f609e41794df38b42335a3e5c05111721f2a6f8c737070137be2f1872a9bdb1c8c26087289bd723dc47c88c29bd3063c20b4de781e20c5c17b8cef0a7937966cd8de391462b026f0c1bd08291e863d0800490d722e443547a3854601443d188269847308c1bf486991fa21a26efc27104de0bca6eec24306fd376e1c480b305a5219e48788669bb3107c2fa4dd787321dc26eac6690ecd374e050816b01c5374601d813e9b9f067c2074dcd8d82112431b4dcb807628226e4c32505ed2e365c68cd69b8f336c3a54dc58d82315455d4dc383fa187a6e0c6910ee536fe12c81ea9b7b0afc1bf4dbb8712072c1684db983c622ea6a4c2c71a9136864c98da0919b2404483891111f2233447b88dd0bee1bdc30f81cb1b6f0a4c0f682349b6b147439c4db3831205a40e14db199160c126d7c1b702a606726d6c7b70c4136ae2298bb09b532ad43c48ac09b4f1bdc0e582930469369632f87669b470e645604da19292002a6cfc7910a161ca26cec43b0c1d343e3c38ac0967b0e1c1bf816d1679311e34886fe8d631ac462340af815e343a412c2a300e21f3c412486f921a21ba6cdc7831581366610483069b2f018402f86ba87b314643b78bd907af1624134816d16d20192186c3d900fe0f5a182c30d0e620c125fec74317f93656078853a968f2d1c3114d9387aa2dc26c8c59f0ba6363e26485369b1b100c1fd83069b17018403183b29b13066c1ed4d878e9a2ebc3104d8585d20b940b980de9b070f44083830896ef2ddc6c0c01d0c2535fe3328cc8985f00b46174d7d8cae185a6bcc1d71af234326bdc4a50b191f3e48687ce9af32ee41684d7795ba35d62b48aa0973318745cc85f49ae700640b98c1e9ae3006400e85309adf074c6b6c38b05a135ae03880fb0faa))) (q (ReplayFast.packedGroup 6 0x1a5437b4f5783e2187a7aac4bb08853d4e78585309de7191c7794f5188a611e27a7c7bd0f8d3d3679984789e9713dc25986f49d4f072c7534f498bd61854308865908813d1e22585369e8b06ac0b285d09e8702cc2984f41813603f279fc80303613cf625d858e9e77184430a865d08813ce628b85191c5d3cde2aa89d89e6b023c7144f33989e21e2798c73b0e7e2992797ce49035e174a796c3051e5707b46194f2989ba1292789cf130b113c9e34d860e9e4b1854791c9710d193c8627b85ce9e3f148416287389e3b190c2f486ad0c213c6e27c8cff02c2174a78cc7430bda146439c82c5131d2f0e0f68bc29e2f00cc23f4f159e16163a789c1950b1d06be0d788038f92200a788c5d3095a1742787c4b10b9d3c3610586409e1705ac05080dc9cef00cc2408e7709053c2601380211c962632783ca570f0e29a2782ce7d163d3c0e22484809e031a8c30a4eff83ee3bf6596874c9df712e42864ef9835a0fba77bc42b09053bd64e1800911713bce2f48c3a9de3042c3a283089ddf1ea44594b95972a24da776c09b0a713bae32b8b9a9dd31ffc58f81af09db13b42e94ee78022003c2fd812a9dcb10f430b4ee3835e3642770c0bb05ad3b7e05d85289dbb16a429c4edb89a214da762c7cf1d8a2c7a741c76b0ede146474183d69db31cec3204ed788622cd276aca4f0d86292a769c3890edd3b460d689fe9d9f1f3c58f8e7d18ee149c21884290f8602e43d04ecd885e11fa618c64d18613b2e2178d2e9d930754763c7cf163e39f463b80bf016e3b163e184250f413b0e232854c9c871cfc7214ec19cfa320275fc83718322f2441a887f018200cc2178b5318be17342414ebd8bd6184275dc0c301761f0c3e3879d0f7a07c401b82209d73227c2944eb78e8a147475a854d0b6e3a4275ac4671d213ace044808d04493ac61398279043d3ab63a7890117763ab2757c7cf163e1f0c73e84310a593ab63e787d3163e1f0c73e84250f4a3aae05d8c76884b10942934ea985ea37d471f80fc9d4f107c30a4ea5937615844ed4ea3885e17f2750c6c315253a7e4ac8e9d8d46258274dc94d1d3315844964e978182264c61482d29d2b06941f74e9381860b4a748c00900593a3e47686eb0da13a3601984829d171a4c27b86f49d131a8c4f74e8583ae17f2741c3ad17a22da4261858f1d0a14c21ebc76f0ed60f5c2c543d98ede1dac13485191ae20f6474186a30d6e01940b681730b1e14c4743c4df1b893a0e3b7876b04d214646b883d91d0605cc0328b690b1e3a160508e129d07146429885691d03130c2214e7f8da618da73ec5950b261f1273dc87f0fe939c62c98e709cf31a4465948e98d2e01444744e778836117a73ac9e9134a2cd2739c1f503e22c82738c4f30b9d39be0e586169cdb184c307826703cd39ae25f850c9cd30a841f64e6782160c22732c86f10c9398e15089729cc32bfc27c8aa89cbf0cbc3a74899913223fa72ec41f0396319272dc6a30ed52e6e39f8b9a9cb313942344e5799ae29a272ac5e90c8a1cec31b4e538d5a183a728c5e90c1d393e39a83089c9b039c1844e4b89f21202724c08f0116174a4efc9df001221d2723c435000a21b2722c42908b9390e1a687669c831dac3b783ad164d38fe3f587d29c7b130c3b54e3b8d221daa71cc1af0f52200a71bc00510ed38d62c984310a4d38ce71983350656286a719ca21065e28f2718ce3106460cbc51c4e3194360c6450e4e2f95a638b62d08ac29c5708fc3454e2989ee13c459a4e2781b60e9c1734e2581e214f2711ce23143a0ce45004e23864a0c8c4fe4e21867200cc1124e1f8d62019421f86149c3b37fc3434e1b8106137c70cc68f12ee091208dc1990235385e26c85129c2b138c2384e13832a055a708c07f0b7d360600d8d809c1f139c3738dbf80fe17022dec01b00320ba22ddc5bd010216ea677c07d00f2170266fc7070e221a1a634c199022d302629c8cef05ed2d160cc811c936f07a4176403f812200fa4d9ca0d01e2297a4d7c111061126ae15c8263134f095c344497f858225fa4d1c2c9005600b4182499b80c2055a4cbc01b00320bb24c7c02f005a19024c5c68712ee1afa4c3c9710c29260e4ff834d147125fe069897b85d20b9c13281e892ef1a1c12e868e92e706b419983f492e309640f3496d83aa17da4a8c78918d1002e4b2800a921f2534487490d9282243247ec93911f923e64b688f891d725a447548e592c22392463c945118d22e649a88b8915f24b445748ab92ba22aa449c9591125222e498888a910f24f4443487592a221d2494c3c918110216494808490c724a44314853924e214a014c0170051007e490801e9247006c6df491184fa2d1201fc017007d00f600b803c806f022401b4035811200d201cc089007100de0108036806b008401a4039804200e2042c923010900260048084801726bc005490f932e002a486c98b001523f64c1800a91f326dc00548eb9366002a472c9ab0015231e4c7800a917325fc00548af92ee002a455c9a70015224e4d1800a911725ec0054887930e002a43ac99b0015218e4b9800a90a725c4005407b80f6002a03cc079001500be017800a805b00b400540298052002a00fc01f001501f603e800a805700ac005405190a60142002c853000920b6429882c901f214c40747c190a61f02038c8b900e1) (q (ReplayFast.packedGroup 6 0x32ec49c50098e2a0c446a850078e2a0c44003818f11d61d347fa8941000e1b0438a8311120e23fc59c8887058624e480289610d82001c369861d115540162248b2b176a001c3988737077a0bd43be80e70b3a14d42a6890ea007125446350018d5a18527ffc52505a93fd600388e511f2221c34e8dd698631b4c6184fe785aa17cc2964d81835217526a8c007031e1d3c4754715800e1c547f88da08e2b001c0c788eb1fce2d1445c873500b6005c00d8ff51202241c6108b390e2a0cbc18c893111fa0ad47f786670c9e0b0c11a865b128a22ac0f6820512b210bc30f82450bea35444724715800e3f9c7fa890716722404610873500b6005c00d8d810e2a196c15a86670c9e256411a8945115607b4217861f0bea239436086910d120a1412282c304251c560038b4511723fd44808c270e6a007400d888b0e2a0e2416881d71e77256430a869b12c11c560038b4511723f9c7fa89011b02222c38a89091832309c20c819f1e7622bc0608c5f05aa231c0eb865912b13cee7f38007168a22e40c78ff5120236044458715082210640c683b711fe2cac29187310e6a06fc44382c3079624e4106808505e607dc4ae864d0db2190423385768e2b309c0038735003a006c38a861512b2075c16883890eda23e26c0c007168a22e47f38ff511fe2cac4838beb1202309c39a8d8112b23fbc44581d705a20b541c480c1125a3ffc14982ad043e07b4003888b0e621cdc39a805b00ba221c161893903ee257479d86390da613941238085094a21d47fc85889fff001c7f7888b0e621cd42088419076e06d444382c3079624e4042820d05e607dc4ae86d90c713fbe00b801b1fdd3fd6003818f0e9623aa7f3c0071fea0e247f388f89ffb11944ae4ffb83ae32fe65f874c9ff3066c0ca83829feb001c5a288b91282001c0c788eb06562d8c4968ff51fef3f4447e4ff5800e063c4758019002e0ef43a788ff12162cac3da82f507de039c7f9c19f027d3fc639b8d709fdf0ad411e4fed8a7225320c7c18f19a53cee39887350c6e3a6e31e86db04193a6643e8482831f063c74c800711f2063c2a9873500ba006c79d818f0aa6252400388f91d361dfc3c0878312820ca4060855d128a25543b1875f1fd6222c75fc1d71d7e0b527f5c05b002e006c7f4c239047a09fc15d4fe19a0e1dca74dc00711f2063c2a9873500ba006c74d8f3b9e76256274dcfe1128a001c47c818f0aa62524299842f1d3603043b586910f3d3386003866519c2222a7f3c76d0d3a25827f2ce3b0be93f862ae818e85b70a8410f418f800e063c47c42c98ebe179a0c7c18f129a1cc439b80070f0235c43b5876f12921a441c482db0ae615bc4578945059223f415e88b901823f8419689311b4a25647f1c42f0f3d3f8644f842f1d3d0b263b782c919a72d1449a42c985de3f1c4a0831d07121cdc6b88949000e0b2c1ba82c90b3a3f8a16dc00705b621d21bac0c119a6335a16dcfe50b3a063c3c0876f000e0b6c7f082c906ea3f1c4a089390e6e22e4188894d07121dac348805d0b1e16c425283bd0d3a1a8c00589591f4624c41b08d2b115d3e8e0eb82a11f4621641f64fe5800e063c3c0876f05b63f841648fe396ce21d27f0c2db00b60164161834707653f7e34e86869fbb06b46408c070ba13f6e47e82bd126933ae0038ceb085e2574293864b1776002c45f8cfe9e7717c474f8f3a831f001c0c788f89fb33b7c0ec81d11faf030c7eac4311fa710a45984fcd8c2a25625a5ccd7169632020c7cfd1031e1e0c7e3876e831f001c5a2818f11712d1615f893c831f25344aa87371ae225247e889390b422504695892d00b2006400b8007062621d40c78b45027e1d8c3b5876f0d220e247e64b458e6e2d1408e81910b15063e39b81c50312063c2c54fd1858624f27e7c4df0b1d3f3639a8019002e001c09f87650aea0d846c08945111625640eb842f05a22ee42fe4fcb926a3f2615f88869f8f001c1d483990591063e0c781c49f8b1a9c35280649f8703641734fc18a76350c3104fbf83ee03c422980331b2a22a44568beb0fae2114111812d07ce0be27dec45708b22c827ddc3af076201927dcc3d90ede3ede3b583a10746130c0324fb5829a163a44fc0c1113e14aa5a6cb4d10793ece1c0825b070d3ec637a8faf97561d327d6cd15070a0a1c6fc4fab83c618427d4c2a10df93e9e66a8fa5984223ca7d1c8cf0bed3e860f186a70d4a0b94174817300c93e7e4cf8a789f3b278c0048b3a965f07445974e7f8bda39fa7cdc341060d3e6601387c51f253e5e1a888ba9f2b064408a4f93899e061c58f4f9185ea09dc17b4f8f889614ea7c6c209069608e27c5c0b505a53e262118b309dd71e347754e198e6a38627c3c6d30c71348621f8d209f0b023c044848313a13e0e15987269f031e143b74b63818231ec5b182d29eff14e466c874e9efb03040954f7b81761e9225bc4f5096d3de63eb88ac9ebb02ec7ae4c75865231d27bbc26907651f663ec85ac900b07740d8880510193dd6059852a9ee734d437a4f71804200944d081d704413dbe047808d0df92f9635b8be49edb3acc0eb89e49ed725444b08c6292a325447b4c5eb0d46006c00e86149ecf009c011853a9ecb13ec7b1c05111293d8621886931d0925465c883ad12a13d7e197832715313d7607d85389eb70ccc0d683f29eb3) (ReplayFast.packedGroup 6 0x1ea43e187ed11661f3c4aa9029000e063c4758b451aa223fc595901f05ea3b147f88949176a1e4c3be85a9110e03f42cc82bf1c0a22e2814c00705f61b240055025853237d437e4477800e2d146a888ff1656407c48587b5120e34d480882fb001611dc277c299204a404a23bc007168a354447f8b2b203e0bd438789551d8a3fc44a4901512161ed44848c1912022eec17d800b124e24840069029121e156c2ab88af128a13d42778b1f0f8a069c05f83ef025e059c23b852ca0532d146a888ff1656407c17a870f12aa3b147f88949202a242c3da8c4f12022eec4938921001a402481387c30f9e132c6c75027895612b429350099f960fbc0b0815d0a513f2e0b381630a513b1600380f901da4022387d01507c2001c5a28d5111fe2cac80f82f505e60bec0058921001a3b1427c88c7204e3f2c79a80f901da1c3a7e5d01f000e2d146a8890b0f6a06ac1f7838d1f95409e0f6805b002e006c13681f303fe0aec498895d0caa08da762d01f000e2d146a8890b0f6a241c69a901105f6002c76286ff204b0fb4811c69119953b1676285c5000e063c5a28d51121223147f88949124e003480a8e7d0fd223fc595901f05e607b417a8c4f0f260bec0058921002e006c1498ddf054224c411b90230ba606940d68b1f01fa14cc29b857708b219544ae50239d8a001c0c788eb168a35447f88949124e003480a8e7d11fe2cac80f82f512161ed480882fb001624840c285c9163e0fbc26983891b823ec2762c007031e23ac5a28d51121223147f88949202a23fc595901f05ea039c1798901184e2eec3c982fb00161cd44938921003a006400b800d003617542e7819f02fa06b40d5892d027e40946ef82a107d224c41aa88b905a2071c76284d30b3e3ec407e869120461fa2812c007168a354447f8b2b120e34d417d800b0e6a249c490801d001a006c37e86ff1bea134c3488b1f204718543e2869312b1405680f8007168a354448587b505f6002c14f901507d9408648488c5120e34d437e83e70ba9401e8039010a03f001c0c788eb110e0afc45c901105de0ef44868fc7078a0f0c5a28d51120e34d44808bbb18420bec0058737124e2484006877711ca35c43b787731c0625243c4869112b2408c4aa501b800e408444382bf11720f141e182fb0016063c4758b451aa2239480882ef203e24347e38e0312b21dcc34887371ae2252480d878912aa241c69a8901177630844938921001a1ddc811c5f70dea07640e884f11d9d4086003859d05f6002c0c788eb168a354447f8bb511ca4044177901f121a3f1c70189590ee61a4439b8d7112922cac4808c210e621cd4179877d03da1b043618c7f110e257446382bf0c72195445c8ffb1115407e80d818f05f60f8480ec5d90f35406e003859d05f6002c5a28d5111fe2ed4472890b0f6a2cac4838d351202308417790110f261cdc4938921001a406c34886a312b235c43b7894907123f1c4a083bd20260bd4179877d07de17dc2fa86c902f2071c2148b20a0371dac808501986e6091280bc13f12592d161779011000e063c4758311168a0c6448689351f8e265a80ac00707163f2a809c2991bea1bda808c00711f1403e10382a905211e4e00387931fed334e3c4876e8f27001c0c788eb0f260c6466947938f26001c0c788eb0e9a001c4808c271fe2252444382bf117202ec169900d8712001c3b788f8a01732544a647938f2625548058941168a0ef4807900d05e9403e00380f701d24022806c84512163542805c79312aa001c3c488f8a013243c2ad892c9e931f140c28b1e8f270bbc17d8007031e23ac2e287930f363f1c7a483110632265c49a4f49800e1cdc00e80191e9240162988da09e93001c0c788eb1aa223fc59589011776242c17782fb0b8a1e4c3cd8fc7200a14ac63b88751e92401e4ac8e0312c1401605d80b7200324d44968ff586a2265a7a4c5f105f6017402d82ef031e1e4c3cd8fc70ee61aec0038737085e14944638f490f9a0bd40a083b70b1e221c7e8c67f07053d2600380f701d21c3e487855f12590bee003818f11d60bec47c878712822d143a7890111fe2eec5958ff112923fd44ac8fd112720ef417a8f490e1e400407b809b01d2243c295892d085e157c463470f85f6001c47c878712823f4449c83bd168a063c475874f11fe2cac17981ed0e621cd400b801b03de07f4498895d0c9e08dc38786389e933fd44ac8ff11292001c0c788eb05f623e43c289550f0e25045a2874f1202309c5dd8927001a10a42938f49110e209c15f8e7d1fb622e2800c921001a1e944148f489feb001c47c8735003a006c8004f499fe2001c0c788eb05f623e43c38941168a1d3c48587b511fe2cac4808c270dd6017400d88e5110e1a747a482bf05861dcc4ac88b912720e241de82f305a20fb40ec82171bbe0a927edc1d91ad93cee47e82c3110d2d16003818f11d60cac18f8fda8e2b090c34442fb8e6a007400d8f3b0e2a0c447fa8941201223fc595890710fe240461082fb1fa224e41de82f3168a24e48038ff512821c541888007031e0d947f882330cce193c4a48945115610bc2fa86910e4e13ac23c861b20090bee0038ff7000e1cc480387350e2a3fd44a0900911fe2cac17d86391156242c3da8311002e006c1de82f311ca07dc498823705260fb41c48d0f11f10bee18881ed05f6)))) (q (q (ReplayFast.packedGroup 6 0x1e14005899709de40244938921001a2c7c3e787b90ffa00d40d883ef07161f148138ef699f31ea4459859888eb0d9c49685231fe90d9e00388f9000e05644a08939062611d4475836712aa33e47c7838d07160e244938921001a1dcc1de874d120223fc5dd8c2716560bd417980f101d2243c2a7894901820b540e38e9f0a5612c47e94f8f924e2484006800716c636842a78563129a31ec4a280f1120223fc6138b2b189e3e2c16882f51f220bdc29d8f8f19ae071c3d08f9299f3001c0ac894112720c4c23a88eb200233e44a44367800e11d447589390596056408f836712820c4c00b801b035a31ec47f890912162cac60c87b51fda0bcc1f981ed052608d4445821b025e0304802485d8b3e13b223ac00711f2001c7cc890f0aba25147f6847512aa154c4a480c102b225040d6893906263a5c1c4876f1282001c3bf875f0ec6002c7f5888b0542317c1f98c1910b93fb60ac8941077a24e27ccc47512aa001c802893901e205644a081ad0626249c00680c102521fc43f78bbb184e2cac6278c8105a60bd47c885390a76164c2ca838b1f3111d649c815912820c4c0038559129a03c47f6902f08ea40c62b788c688eb030444f82d3105e20dc6278c1908e940be003838911f240b63c0876ea05710bc2954159927a001c47c839902b225a4814c7830edd3afe0608ebe907704ac41d82f6a04b19947f74159800e0564662c935198a23e20acc939000e056447c8007111640944ac8e9f003a006c30a85eb12c140960eb83190e9a24046108c271ff60b54168816307c2249c0068255071e21343e584b30bf1407e1428246a0370f1407682f4a02b10b425684789723336429d41599272001c47c8159172222ba803c00710e9400600390009723001c1f08b91200b3684800c8751fef007400c8e798a3214c25c8c3190e9a24046138bbb172131362ea812f09f200e25c8c0c116c60b5412888f78182249c0068e050a56059c2588515871e10363d4884a82b324e418c874d000e0d6c800800b1fee255449e839912720c643a4815d124e016c02c8019002e003400d890711fe242469a8b391656313c46288f7027e067c0da851505260ffc154840d07020dfc12380851722056426384a1189a08e473c88ab0cd61b0c619861d0abe25342d08457166e14e273cc6550bda1b744a28e790d0d3136149801d002e001c11582130bda1b7434386910dfe13ac27c88c708c6125228ac0072002002c4aa893d073224e40ae805b00b2005c02e801b046a08f40f682f3076e0e041bf8159050a091c04282130942195436e8633128a145462684e8a00324f41cc801700360ad47f78c35046a193c1e58212986b1e1c61a48f791fe2cac1ad893d073224e418c815d00b6016400b80070036039c17a82f7076e07b41c0837f046a064413e811d02b2091c042851d11ed3fde49e83990032005c0038789037e104c09f855b079a0472225c44b16413fd600385671b413fc6485874e9fdb001c2b28da09f9b211417b4fc790e6117274ec0f90a71392e01c812a9aa307dc1918bf397e61d32662c15d0032006c5a2c3a905d51e4e2de89348e1f0e4c1bf447789ba021217dc0e702163fb20c7c33116c505760038ff72022001c1778477121a3f1c6698007168a354447f8b2b203e0bd4398901b08ee039c39b870f121e15340c78179089205741798bb5120e21fc17d800b12aa30fc74e811f02463f34361895d08ca392c4a2418f800e2d146a888ff1656407c17a870f121e24244628bb505f6002c0c7892d0ab6157c4aa8945187e13e46628792987f1b2461f418f800e40441778477121a3f1c08f8cd32036001c0c78b451aa223fc595901f05ea039c39887370e1e243c2a682fb00163f34361895d08ca3fc42c04fcd800e063c5a28d5111fe2cac80f82f501ce406c39b87310e1e243c2a68449120e2ce47f8861d1ffa16023c9c007168a354447f8b2b203e0bd4387890f120e34d43c982fb0016249c490892d01fa3aa42ad855f0fda25544a287c909f2377c37e470f82ba001c23b8b451aa223fc595901f05ea039c1798bb505f6002c07c80f1132e1c3c74ec92d000e243449389210032005c0cf81af027e07cc1ad8930932f1b242d4877c8e1f001c23b890d20220bbc7e38b451aa223fc595901f05ea03c44968ff5117203e40ae8909118a313c5da89011776308439b8927124200343878d710ee61dbc4a486910f1225546c890070b4217d42fb877d0a4a07646fa8eae8e1f001c0c788eb168a354447f8b2b203e0bd4078892d121223147f889491a5e1c3c463857112aa16842e8470fa0221cd400e801b085e3a720aecb451aa224045dd815d02ce058c7f885291291057680882ef000e11dc4868fc7168a354447f8b2b203e0bd407382f32036242460c8901184e1cc439b815d1fe2252438782d3126a265c1a78351111622bc0fb895d01e2243c2a6812f08ca00cc4a2470f818602fc800415d800e2d146a8890117761cdc00e801902c20574294900488ef2d146a8901f12161ed44808bbb1fe22524387900908ed3b161f9815f07d91c3e5a28d511fe225244808c2120221cd400e801b0e1e3a764ac8e9d0c291c3e650800705f6002c39a801d00361a443498fcc88ef001c17d800b168a35444838d3511fe2cac23b9025203e0bd438789551d8a40544938921001a) (q (ReplayFast.packedGroup 6 0x23e23dfcbbb16a51bce2ea84cb09f911d649a844b846624f21b3c6f307e908ce0ae8019003608461cf82ea82b3249c490800d0c42187c2688b1f0f8a10c42fa80fd896a149a02ec05d126a057400c800700360bac47c839f1279017607e894d08ea25542d08159128224e41de8367125a0c4c49389210032005c0068211046630144b4856d0aea25244a2805d107a210c41f8bbb184e1f544628859122e402429c8e9f1ce23b2c3be80e701f21f1409f8b1f033e207a02ec93908ea0d9c49681591282084402e83bd0626016400c801705ea039c09f819f038a0624225891d0f6a2042225c15908ea0164108801906ce24b400b893901fa25344a08313077a0bd4073813f038a06240cf80f705e63bdc4aa8233180a25a42ba894500ba16840ae892712420034003877d110e37d41c088110712216441988a705a23a7c29b81c7089508ce02e8159128224e41de847506ce24b418980590032005c47f890b16561ed417a80e7027e067c3df81c4842303f44a6847512aa16840ac894112720ef418982cb000e08447f888eb06ca1d3c47f8bb51656313c3be82f30d8214dc7e988e50892186c5a3895d046640ca7f8c21101fa253423a89550b4205644a08939077a0d9c4968313003a001c00d875d0ada15d41b08765129225144458ff105e607dc4ae8c6512b210bc0eb902f0d821df448b9035919e17e2817c6390bda25827f8c843107e1f5448b8c790a6e1df44ae84490d8218fa108c0fd129a11d44aa85a102b2250449c83bd06ce24b4189800703da0bcc421883f108a1f5448b890b0efa301436089690a6e23943ae83610eca112462a821080bb05644a08939077a0d9c49683130032005c003902f00fe065c0c6813f00ba07b410682f306c221147f888ea80bb40bc0c68367125a005c00c8197027e01fc0ac894108ea03f44a68939077a25542d0831300b6001c02e82b706c208cc475874f11fe2ed45958c4f0efa0bcc29b86c10c361124472895d206717b431d405da05e06341b3892d002e00640cb813f02ee02040ac894108ea03f44a68939077a25542d08313124e24840068007168e25147e9856d06c21d8c4a4888b00ba1b043be8917123620cc41f88a7118a35bc74982f31d3e39c40f98b34a05f056423a80fd06ce24b402c8019002e001c0e2811d07ba3e4c09f808305020a2c5a38fd30ec601765a389451fa61d7402e4fd381fa11d47e94b4781fa253423a89550b4205644a08939077a0d9c49683130596005c003801b0aea23ac1b2874f046e23fc32a8bb51656313c455877d05e6186c29b405d81fa11d41b3892d00ba11cc234850d168e24c41b08fd3a00215da5a3c159128224e41de80fd129a0c4c1658007042a0d943b2863f0e5222ac005845303ee1b0c5a34ecb87160b443f4c24b07d91f3605d87cc8f7f062440840fd927a001c3df80fd02a621d207ec7bf000e03f40cd88750a3a162a07ec159128224e40ae838107120ef40ac8367125a11d43df85551292250449c8313000e158447589550e9e240461382d301760b4448587b511fe2cac0bb8533124e003440882f507da067c07e824b1d9639f43f4481182b2250449c831302ba001c1f783891fa51efe1b3892d000e1efc2aa8da08f7f0d9c4968561205e05644a08939077a11d44aa8059038a14cc1b3892d06260b2c00c8017000e23ac7558c770e9e030c480890711fe24244858bbb10fe2cac46287b505ea0bcc76580e7071604fc408855f06ca0fa44a282150ba2169c3df502f800e23e40ac894112720ef423a895500b207141b3892d06260b2c49389210032005c00685610abe23ac4a2874f11fe242c5da8b2b0f6a0bd4073813f06ca40bc3be85a70b9216941f783f30716377c782502f927205644a083bd062623fc59582f303da242c3da8909118a2ed400388e508ea2554299801700361dd4819902f034a0fbc1f985d307120a4c27c876f0ee608dc3888964a0671b0461f86cd12ca25743a085ed0c9e18e2817c159128224e418988ff165637d44808c27077a11d44aa8367124e24840068ea9163e02ec73e838b05a5403612183869e9f3d3c01a48118e9214cc23a895506ce24b449c815912820c4c16589270032005c006874f1202241c47f890912162eec613887f165623143da82f505e60fcc07381a5027e157c1b28945042a1efc00080bb1d5614ac16a8593085e1f1c40581dc8f7f249c490800d01fa1fa43f68e7d0f8a1efc40884f31ce210ac21280350f4211ec0fe84cf08bd3b2e23a895502b2250449c831307de06941f6853306ce24b41658019002e001c073813f0ac2157c2aa836511d625144a482150e9e3aac48088ff01fa309c59587e905a20bcc3f3824b038e3b2c0ee447586ce24b400384750ab6243a7f6c2850d113f4e1c088869f3320541014f93851e0f7223ac47506ce15cc4964f8f848e0e1277bc313077603e417a4e93871a3a4a401c74f09df304c1f7447586ce24b42b8894508ea252400388eb127217140ac89410626249c49083bd0e9e240447f890b17762cac62787b505ea402407c84ef1d3e40341f783ed0362377c4014e9f8b52113c29b44ef800e23e416581591272250418983bd08ea252400388eb0e9e23fc59582f501ce00641b3892d002e179409f8365042a03e448587b5176a241c43f8d3512022eec2b889450b8a) (ReplayFast.packedGroup 6 0x42c7e988ae99c306b4094442582ba006400d8935059a001c23b88eb0ea6241c43f8beb1202309c5dd8c21105225648008949128224840068ce112ca3aec49886670c9e2514455842f0bea2de412981d11f1a02ec06080c31fca12bc25a842509061e743dc80349fcb249c490800d0f8a1f0c3dd879d006a113423f4f8d977614aa75dc82912b2001c0eb8ce3118e193445585f9086233ae214882912b2075c4938921001a0b546b780c11d75338e4148c8712b13386166800708ee23ac3a988ff189e241c5f5882912b2250402e815d0dd63384445866d03ae0a843a1821f11ca221c0f685ed060e0f541e980850dba4112670c6eb059a001c23b88eb0ea623fc6278907167220a402e815d00b6005c00d8ce1115619ac6718f2d01ce3cac18382350e8a0aec4a6807f192a045c2b8895499c7001c3758ce11156241c59c805b002e006c81b8f2b0469338602e815d00b6005c00d904088ef20a44ac900112922504166805d000e1cfc81e88b908ee255447c87810ece15cc2b78559115e25144a680c1085e14ac44b889d16f62d5c5f58ce10016338c4988f8d18b622aa23bc007207a22e402e873f200225244a0815d11f211dc3b38ceb115e3f94184830b076e07b482888c70cd219447f85051800e06b4060905318be24c47c686651156002c61988e10f6a4142829c7f310b2414676989929fcb06b4060882912b20b3400380e702521fc43f78c21189e3254487855d128a10bc7f24ceb800e23e402e873f08ee1d9c2e2903d117220a44ac90011292250449389210032005c00685610aea04cc4a68945027e168421780e719d632542c98595114a22a44538c211a6a2304670876b00161a4427c8cb30dea174c14f82990d92069459a4477800e23e42e2903d1172017439f882912b240044a48019002e1dfc23b894d20a224b42ba81330ebe251409f8feb01ce222c64a88a51842321a828c477129a16848008949000e23e43bf800b207a22e44a082cd018206b47ee859520a2174c82981291ef23252829c00709f2231c27585a1207a22e402e873f059a057400e801701ce03bc184830b076e07b48298859114e33ec29b8c33089225743288494a0a706b4490800d13260fcc1c582991e694146800894908ee25342d08007207a22e4414895912823f742ca81ad018223e43bf800b00ba1cfc166815d124e248400688c1117a232444d87f3176a1ed409480e701de0c241db899307e630fc1c582991d5d11de00388f90efe002c81e88b900ba1cfc800894912820b340ae8561115e03040d68477118223243f98cfb0f6a04a4073830906160edc0f683f318660a844ae8f8d126111de4a080070ac222bc0d688f90efe002c829847720a2174a23bc15d00ba1cfc00388f92002252443a851d1282158445781ad207a22e4060877f059a16742e3858b0b1241543fa812901ce221c184854d02a60f4c23b5055800e1584457882912b221fc2ae875f128a3fac2178e8d1115414e00385d520a313e4825c55d118d40961df83c1166915f61668752826701740ae8059026607140c68308859b001c802831100ba0574003857d12d21cfc81e88b9059a236482588af065a0ca4498890d1f1a4094455800b186607b4183904f8792221a825c2cd114a15f44b4805d20a2411c0038311207a22e402e80590032005c4a083271262412c82750518622017439f815d0612039c085894d192a15cc4aa504f80b6005c00d82350472199481b504d80ba0574184830701ce042c0f6894d08a63f02825c303027e06342b981c4859b001c188857d12d240f445c82cd11160c9c486888711f240ee3c188a2859b01742be89690e7e0c4400382cd20763fac47c90438f061d9a81dc311207540fe36a8686a07b05742de503b80ba1cfc00387670efe23e2166c82912b2001c5dd8c21062205743348945085e2de42de88b9059a14aa7c6c05d002e006c3c9c6531f1915f63a5831102ba006400d903f0afa25543c9892d11fe313c4838b39062201740ae8019000e006c81d82e311720cbc4989047000e23e4003815d00ba36644558c3500163cb417dc10b05f616844a64f2d9e5a017281dc0071ed223e23c9c007066e0cc4662890c8afb23fc62787490a460c44003903b12ca1e4c455903d0afa243281ec31102ba006400d903ca007242c3da8907167201740ae801d002e001c00d823d04720a4c15581ed0c4211247f983090216041c4a6808508a6140c8014ff380ba006400b83b706063fcc1f847938622017400b801b0f26250419a89310c9e082411c479386221e4c498864f1fdd40ee627831100ba057400386eb20762574821904b1b32222c1978cc4a0971bac821904980ba411e1e4893ca08b01743a1815d06161904073844908ce14ec4a65043862201740ae805b002e006c4a08335126241061048d99206e08d281dc31102ba006400d903b207f250481ec32b126b0ba449a503b8e92148c18880070afb15f44578331198915f62ad85710af940e62738686a06f0a0415d5033868a40be0858bfe9fe30a2c1074fd3835a03040944f0185423c027b4c39912791e4e0ae8311065e1e4a68fcbff127915f64a28019002e25342be857708a606fc68f853a9e031b0c37b493984ee24e25a3c1c705a124e613783ec9053001c47c8f6912c1207e2f58f0090232054414444b8896))) (q (q (ReplayFast.packedGroup 6 0x4cc4a082cd03ea07c417d85390e3e06840c3812d04360fca38fc1f503e20bec4148959124e24840068b1f1f7a201c05b85290a5604a421881a70b310bee4938921001a0bea254c233129a20a44ac800711161d2c4838b3911fe313c5c789011842242416689271242003429d8d8701de03ac0fa8e73163e10a420e87f90bea12a424b45bd800e22bc119894d111604cc02c82cd1052256445c836b0182108c43d903108ef114c2178f1688971b0c37e4233800e0164099823312aa156c225855906d508ce49e805d000e222c099894100b20b3411988b908ee25a41a68553115e25240d680c108461fc462f904a88ef20a44ac8007111624f411988b903ae04cc4a08059059a1d243a58ffb06d6240448385551842309c5f5894908c317e46718425896633aa119c007046623e2211c82912b20c0e0eb8bcc826720a44ac800700b201741a388eb0e9624045dd833b11720b341a1888b1ff6075c1a288af07c204ca17dc0ef01d63ef2099c2cd000e2f5c43a825511ee118202cc05d0266411c003813305f601644b2878711f1016617d800700ba01643a188ab0e7e23ac3a588ff189e241c59c8745129a04cc79688f901ce0c0a17dc00700ba01643a188ab0e7e23ac3a58907167234d44808c2102ba16f445c8745129a04cc1668017003623e4211893105f6002c61986c303da08d41498e3b0ded108e41489591a1a1a447b4876c85f7005c00d82fb056a251411a84530e3d0c0e3c48c9512a90bee3338fee80b724d41074059800e23e449e80070266016482188eb059a1d3c47f8c4f05f6241c59c805d02ba016c1e48bff12520e641bf830703220a140f684771b66104c20787870572002c1048c331155016609980070846017402c89690cd21e0c2ae8575084a221c1818bfe80b304cc166805d0ea623fc62782fb18aa2554662904700b2070c02e815d060e24f40ae805b07320dfc209840f050a1e1c11582b8998b04cc02e815d07a20c240738113201531560998789059a1d4c47f8c4f05f6017423b83d1036e3da42094477800e04cc211805d0aae045c68f42fb884615c44aa813300ba057482482fb061111867fb8da08847108c80084610aee001c09988f91ed2334a230c94520022524003842311d601740ae84610612042c4578133000e11dc6624935851a3fb223bc82912b210bc166875312022eec46b4461a09204ca211c42302650c0e02e805b000e045c181807f0316083c20b864b0571109602e815d000e0c1c18583d1022d108e00388f90f063da43b742e389d60a4c39242cf884617e2099c2cd02ba0064003801b128211dc47584250266002c7f5888b0ea6241c69a8b3905c611844a282cf12691c7e0f68d8688c32504003847711d61094099800b1fd6222c1668753120e34d459c82e30e3e11242308c391ffa243a38fc01d002e001c24a84eb1f521b0436188e518aa2572230c00708ee23ac4a084250266002c7f5888b059a1d4c4838d3516720b8c47f8c4f00ba05742248c390a76257407384630612234449e42e380ba007400b80070e8a1d0c4a688ab0d8630e42298fa90892231c2758494826724f4212815d003a006400b800700361c7c17188b91c2a04cc48782cf118e155c4aa8ebb11a2140423084949d77001c23b88eb200225244a082cd00ba05742be83091212306475d48d180ba0f541e98084859f1094003847711d640044a48941059a20a44ac805d002e006c21787531202242c61087b519c624c411c8209047a22ac1498b791f1a0304167892d1fe64132099c71f1c2a001c00d815d00320b8c45c842508ee23ac8008949059a017400b874f120223fc6108c4f02662514671893104720824455845311a104ce800800708ee23ac166874f11fe313c38f8e15084a01740ae8133089214ec46880e712ba0c24185820b08c60f5404241338a66007400c8017092a142c2bd813312aa04fc0738c9491a30b3402e815d0a76361c07388d09c2b001c00d815d00320b8c45c842508ee23ac8008949059a017400e80170e5e1d143a1874f129a22ac483887f1fa625547a88fe5118e12542388e1509ba162443a4fe5a0022524166800708ee23ac3a78901184201743a188ab0e8a253421280170036338c22989311b0e07b411c4f5190522564275850b128a10bc7a84fd3859a001c23b88eb0e9e23fc627805d0e8a25343a188ab084a007400b85a111f214dc63c8449118e1dbc3b9871709291c7e212800708ee23ac166805d02ba016c02c801d002e006c1c48fd30e5a1d143a185bd0e9e253445588b9076a23fc6278fe50d82239434e868906de090c3b5878512aa168464a853718f2039c22488c7060a1254107871f04793f964148959059a001c23b88eb0e9e241c59c8425002e006c30f81ed0472222c0eb8bd69fa70e248088007046622e4212847711d620a44ac900112922504166805d124e248400b800d00361d3c4808907121630846138b390f6a3f4c3c289610d3a3f944a28ce3126208e4104823d12ba07b4149861f20061b346c383ed16f21b3c457844d078207443e98f8b0f493f9600e80170a16155c24a872109ca1b4c2384fd3a0022524166800708ee23ac3a7890b0f6a242460c88ff189e25044aa8fd301ce3aec8054fd392aa250402e815d00b2006400b8309076e0f544c981c5202d3aee02e800701ce) (ReplayFast.packedGroup 6 0xc4419b82e701aa22ba448c0070d221a8c3558863164e233448688ff176a224238fc0070d221a8c3558863164e233403c807b05de0f7438f888692631b04361898f115524b617382eb06ae07a2493c007005600b45bf8863164e0ec435586a30d2201e403d88cd07ba3f2449382e702d63004443492787621d8c3b748cd8762233481488ea92430afc1ef48cd8e96240461088cd110d23de2f688d18e821902466c3b1057e23341a781e905d605ac3b783fd18012336466889288eb001c23a4891800e218c44382bf073e239435186ab164e22443be859d10ea05341c2867f0b192246003839f057e00b401583b7077a300447e816b060a0bac19e81e8906b1a8c4724829964e23923fcc5ab07821df238fcc01029a21d2382c43108522cba2dec5190ee6376c29844978bda1b4c31d441d971e115c24b841c8af7108c17d84a90af50bee2fb896d05f515f607785ab0a7115ee7398b1f043e093c3e244a983ea3ac430f447781de14e40be812888eb1e24720421d8bee07540e784750dfe0874097812b02c203ac598447588ea0584094812f01d608743d286f711220a6a23ac0510f8e22543d284fb01d6132429d442383aa0bee0e78b30859b075c16a415d86860f245a04133866203046138bbb0a5610c45b182d51f96076467c408583a20b5202ec343060901660788128802f1ecc295400d818204ca003c961000e20a402e8059001a24b41a4834d110e005c4ae87430bda021417e88d10dba190431c846309ba0bec33a4085800e017402c800d125a0cfc45c834911160d3447582cd0ea624044438c21002e257480384230d222c74230815d010911862f686df0e29057602e800d125a001c1668059069a23ac41489590692222c19f88b903ae221c0ae8153070210961c48bd6884720a4686895885f71a1c34e88f88537133427d400d800e23e4006847484f7064408b42338e0a179a006c007001a40120acc4b30a290036414895900b20b3402e8007018200344868347068623ac445801d83ae2f3a006c0c110522564165811f00b20b3400383e1001a0e2c00d8c2710ae240400e888b06d60a6c4b9813320622552099c42f178e321a006c2cd018220a44ac800d03ae0f8402c82cb023e08541b5800705aa20d45ab876311f21dac34885f6801b0b34498801d1202242460c800c803b001c02e8059069615f4475400d818220a44ac8927001a001c61382d51d2607447c68431085e10a43e288c7003a1eec4878039025e06b42ab8954802f001c02e8059002e0cf445c813312820d2c4758349115e40044a4882912b20b3410a874b1202242460c8c270182006c7498c771f1a20a44ac8927001a10c421787c50f521eec4598039025e06b42cc401d924e248400687c30f8a1e743dd80eb1c95006e1c581d905b10066235854c802f001c00e8461000e017402c8019069a22bc1a088b9046625344148959111604cc4a082cd0182108c0ac887b114a22fc4aa8477035a005a00cc233129a001c475874b11fe313c17d8955003622bc00c8c790af5006e17d8955000e23ac3a5890717d6240461084251fe9006617d8955000e23ac119894d0266250402c815d0032006c08f836b05d60e2413d81a1034e12a4229857b918e158c0ac8948895300744148959000e222c119894d0e96241c59c88ff189e2e3c48587b512023084397813312820b3402e815d124e24840068d870a7607b40fa80e701d62c7c1878e73076e0fb414d82170f8a109c2fc427b803a057400c801b00b204cc08f836b05d60e2400388eb0e96242c3da88ff189e1cbc119894d12820b3402e83ef076e09ec6c3853b03da039c187427b800e23ac3a5890b0f6a0b340ae801900360164099811f06d60bac1c4894107de061c1fa82fb12aa222c119894d120e2ce447f8c4f171e242460c8beb120230842298535118e04b410d85630c3e09ec4a442fb803a001c17d84619b42146443a42fb800e23ac3a582330b8a241c5f589011842148c2bd401d8466001c44582fb0952148c230801d11d61d2c4808c210af710942bd401d8466253425482fb12aa001c445813312820164166805d06820d3445c88af018206b421187f1114a22fc62f8017918e168402c801d002e14dc2e9844909d61d9424a44a9800e4012230c059059a0174003881b17d6241c3a9896906820d3445c88af0182108a212c82912b2001c445813312820164166805d069a0cfc47588b90e963fec0eb89010bf22de4613842485f720a44ac8007111604cc4a08059059a01746b8894902b20d3419f88eb11721d2c7fd81d71202241c6108c2717d611820acc233129a20a44ac85c5000e222c099894100b20b3402e88af0b7a0d04475874b1202241c6108beb10fe2ce4254871f0c3e1b040ac86cf05f6073c2fb821f0d220a4c15089651ea21c9c3c288f882b320a44ac82cd02662504003888b00b201742de834111d61d2c4838beb0b8a22bc38f82950466253459c861f095223fc6278b8f12161ed44848c1912022eec61085390b5609ec0d386cf02b10a5614d81d5043d09ee119894d10522564003888b02662504166892712420034094812d017e02dc14a83f3043e09ec0e78fbc852b20a44ac89271242003414d8295043a3b5c2fc471f895208cc4a6800711161d2c4838b3911fe313c5c7890b0f6a242460c89011776)) (q (ReplayFast.packedGroup 6 0x27ea33bcc9b13e6025c04a8677208a1caa64dcc9b13f51a0634085889937326c4e18d591ac61dba6acd01713b635644f585f1012e024402b875f207a278c6ae85a12052245c67d8c3917f211244e98569088e125280bcd5b0aba274c2ac89e30aa6275c64d89c320621a444fd8ce99ac61dca64dc5f1012a024402a82cb208e27bc2f68ce903d6326c2fa85f90d22075c4fd89bf0ed61d8c3af823c99d3276c4f59047059617c402b8ce913a6110c229904b13f60154029876b0ee640f43c189e30766357461c85a119fa405a825c2cb0e6601d403980770d2219f42fa842f13ae15b42988f0b0b1e277a674c5f10ad233a4334875f137e343434890498ed627ea823c5f112de021c492805711a623545e48839208e41244eb904b13a615742ba856f1376278c64080c10b2a14ac4f789fb0bda218c67480990cd21d7c38289bf0ede0cb4826c38905b1412e02b85f1208e41244eb88d3110210bc82589bb0ac215cc4ed89e309f211e42298d5aa097015c2f890472092275c21788d31792235a824c7330ad22f1a823c8d311022f244658b7b059617c402a805313de17b44f581eb208e274c82485530ada15944ed89bb13c6114c27c8621090207b40198d4f137d412602982cb208e274c059902b13ad411e2ba856901c941163bf89faa07b1e044fd50318d86401a814cd5d13de405c4e5501993be162c0538862a02f218c39a873300ea01cc03b877d076e277c0aa8d5f0b1d40460aa858ea01717ac4f7500789f210bc37a8fa50be934f669e876aa00b308445250038a321ce2800c2c31ffb33ac39c4ff787861b2c3be4ff5989e3a7a31fc72d0c7d3fce3a187389fdf313c63c4fed81ce14e27f5c05500ae1dcc5ec8b0b073e3c2a6c3c74d1b0e241c2298b3913a63f96619866713e53f661e48fd902d62c927ecc33b05cd3f4e15a87229f9f0eb44144fc58e7e19947ddc34b0ecd3ee61cf8dbc9f6f0c2c7f883089ed30ba417281731ed13e8615f82e51ee70e6c1ce80649ed309a40324f51858e23f279dc72d0d113cb61cb814d02e93c66150874d17561bda78bc5210b7205442c54ed78a4223f2760c2bf1f853aee3b7876b074625a275bc82907621dba75ac2070c713ac64e3800911f93a4600a80130bf93a0e28c8fcf17b1392e0618e15180e14a2720c0ab18d138ee4dd8009115d387e18982f29c3b13dc2c98cc69c2b06ac2ca85d09bff1cdc39783070616065c08b4d85814a03826b8c17301b9353e04a8091046e1d9411a4d1f853e2cd2677c41b0a6d33ae03a807300ee14644ef4007800e3ee2671c0071f6d334e0038fba97cb001c5f24cc5800e3f12653c0071f410f5e00383d698c7001c75a4c55800e3a4260fc0071d6d305e0038e8297a3001c78c4bcd800e387a5b7c0071c8101ee003807a9693001c6774b43800e387203cc00700f100ae003802a9347001c4d1407d800e01f2016c007005900be003802e931f001c4c746b1800e1ac259ec00716792cc60038dfe964f001c6c24969800e307a4b2c00718c525860038bd08d6b001c35a4949800e2dba41ac0071691019600380649053001c5934717800e2d0a2edc0c1035a006c0978ec10f7600e2205cfd90a510b760038737005e00a443189490d2220d444982dd081615a447585db00161d2c4808c211bb214c424a8d730e2e1dba2edc007106a224c01782dd081615a447589490d2200a44b2874b120230846ec84950982176a205c007005a00bc398873505ba18f445588c712c21dbc20588eb0aa615b42b2877f0f06243c4578b3b0016243422984f9035a168461c8c170ba5102e00389610ede1cdc4a488351d0214c401682dd11261a4403d80290e96240461085f7039620a402f80db11723434445823704721c6420582ba9053001c4a48863105125860038737129220d4740853110c605cc41442dd906a252439b89610ad215b43af8e8105ba1dba4b0c007106a252439b886312d21dbc598848f0a6235cc0b98b2712c12cc64b4876f106a2524348873710c62f345988b3b0ace3a0416ec53102e60b725e6c7370d6635cc5e3c4430a612cc600388c711d61cc439a802d005e002c33584f90c821d2c3608f73120d25a600388eb106a224c4a486910e621cd4016802f0e221d2c005890712d234d42ec8b3b1662243c2a888c70cd613e46a786409663001c4758835112625a42ec853319dd176e00388351126252403e87170a221e042ed896911d520d641a894892d325a44724b2f8ad603724b4c00710c6252459387370d221d2c4808c211bb214c40b5858b10e9259600385f10dd62524431876f12c22d0c443496184d21cdc35d8d97087214c42b582dd85ba03724a4c94910e9257625d84a292b3096c80c494d84c20aea4a4c0070ed61dcc03c894d0bb2001c03c8773129a1dac4ac8949000e01e403e879b0aa617024acc00707520fec201839913452526003807900fa218c35a8ca7121a2cec3b587730efe0e24475894910ea25342e08555115e255619b81ad10051ebe3d78858929b1cdc2c58b6702da055a4a4c3bd1e7525163608640928309641224931800e24c249ac3a9112322443b9492782de1052466c31917ad2246472871f800e218c59383b1124e23ac7e486910d461aac34e800b119a243449a802d005e1c7c47e874d11221b0436188ab127b17b43a18640926b) (ReplayFast.packedGroup 6 0x1dc4e582c31b6a277a17dc9db0b5e277a002c0051ab5049e1f58cb2800b19dc4fb874b11fe2ed400289fb205227cc09389cf0f0e34f2093d00b13ce19dc4fb85bd13ae1d2c47f8bb5000a40a409389e312161ed448488c518322404610841d12de021c4928e1508e2274c2af89bb035a0cdc6728593091217d42fb84290a4a324c09787c710c61ef404c82fb0071122633b89f7083a27ec2de89d70e9623fc5da80052052049c4f18909118a385423889d30abe26ec19b807500e601dc34887730712272c1cf8b631de911c609389e32016279c33b89f70b7a275c3a58909118a24046108005010e24945bc8c7f1ce2073e12988e8824f402c4f3867713ee16f44eb874b11fe2ed44808c21000a10744fd855713a631fc348876b0f0a40f2082c18f1ac503fe174809f164d00162ce841d2016279c33b89f70c3216f44eb89fb0e661cb403b874b1202241c4858c2116721ed400289d318fe1a443b58773071211ac2a681270ab61e2407f88631376273c30e861f066e11342288104824f107430c85bd0cee01dc2c08f6310c503fe4fd876b0f0a35744f9400581fe402c4f3867713ee16f44eb874b11fe2cac4838b39120230842ce841d00ae111c399872d012e025404880050396049c2fa842908e2073c0e38863137e188422484950a9a224408882351932271a238c907167211cc23884d3083a14cc4b78087124a155c4f1886301321e843d2887108b6188413c85a70fa511c620e853312de249430e861f099e116c0e388711d921e82093c0050cee27dc2de89d70e96241c59c89011776167420e87330e5a25bc043892504a6049c30e861f0892133c0e3854d0abe155c4dd89e30b4e218c08889c7064a07fc7634127a01600144f385f30cee27dc2de89d70e9624045dd80fd09a619dc4fb874b12161ed448488c5083a25bc043855708e2278c2d387d0800b11cc80589e70cee27dc2de89d70e96242c3da8909118a241c59c841d0a661a04660843108520014310861f099e116c2388870800b27ec805867713ee279c66086910ee61dac2de89d70d0210a4218847301fe1d2c48587b51212231460c89071672107429987350e5a25bc043892503da122430e84cf08b621dc439855f0aae1f044dd89e30b4e1f4c0ff81fb03ea271c00280391b1a02dc4e781ad024d122613c84890b4e155c4f1448989a625bc0438b1f08e327ec348877307121dac33b89f70abe155c4dd89e308e227cc3c389cf0ef60cdc77c44718b7a275c80589e7010e249437686951cfa36043e240ffa016279c33b89f70b7a275c3a58907167224045dd859d083a14cc30c87330e5a25bc043807701ce06142a6844908d6122430e86210abe155c26982791376278c3e987eb08e21a042148c8d01fe3b2604c886288e307b42de89d70cee27dc80589e712de02540488087124a072c0e38237137e0ce4764441da016279c33b89f70b7a275c4b78087124a276c3a58901120e23fc6108bbb10fe2ce46278b8f083a274c5bc8c7f085e114c63c82530a4e14ac30e86210a7640540b282791e91107603b861908e2402c33b89f70b7a276c3a588ff189e015c2238733012e024403a8073092a107407385390b3a40627f2c7871889224630c807503da3f94107441d8cee27dc3a589071672186439a872d083a0c44448830b061207b47f28ff091230c4433b89f713f6024c04889c7064a0c7c18c89bb139e270c09f84238752032c448441d93b627ec82584230d221dcc20e8d639ac6270a20ec9fb0d221dcc1c4867713ee10745eb4885849e0fb220ed00b13ce19dc4fb85bd13ae1d2c47f8c4f120e2ce44808bbb121225bc04389250be6094c0e885270a5612d406180bb0f8e1f0c3d288850839108e80589e70cee27dc2de89d70e96242c3da8901184e2eec61086190e6a1cb44b7808700ea01cc49280770bea17dc218842910c60264829830f138e108c8288ef48847402c4f388630132072c33b89f70b7a275c3a5890b0f6a24045dd861912de021c4929055139e415c4df8423077a402282bc67713ee276c3a58907167223fc6278b8f165602540488087124a08d41aa89bb19ae03c42d580af193141564fd900b0cee025404983a9188a103c3c3834f0cd9414e80589e713de218c04c81cb0b7a275c21484310cee27ec4b78087124a0edc82989c320aa26fc33684230d3a40243b5877307f6273a82ac095012201d40398235067a0d3c1ee50538b7a275c80589e712de021c492905188161c14292816705a5412e33b89f70c3201d40f68d87041d411e34886ef0ee60e241f64b65861e08b418445bd8b7a27ba340c74b0cfb2d942fc45bd8cee27dc02b900b0b7a110c2a889db0ac6278c247841f13ce1ccc04b809500ea01cc03b874b120223fc6108bb50bea1a442e085a1205227cc4ef86810e4916f6039807500ee277c4fd87330a6227bc43180cd137619dc4fb807700ea01cc0698ef506621d2c4808c270142163c33e85bca07b40a44f950319eae1e72082c099010e249408281111376271c05783bb03420fba80bc15507093d8e399872d0abe041400c4d598276039264dc7350e5a0d0c184488f9ec613f2380c88f09f919de33b900b13cd19de4f78c9b13e619dc3af8097012a1c046ac87268e03326c4f986770ebe1c048244677993627cc04b809513de19dc3928d598d3a))))) (q (q (q (ReplayFast.packedGroup 6 0x249427c842f090611e401a87b90f7621bc167845f0d863ec47458b530d2a16543e242cf885e04144f18087124a0b3c63f852704a639f2093c127000a01d403980771396277c5aec51d0e722c2e1638862824f271c08289e313b616840938d2b1375049e58589d7020a278c4ed85a1042a271c1de8087124a047c2ba89d309f210bc5b18897117a23c443c8b5d0a4e174c2418127006a1a5473e87ba96c704144f185a1000a2ed4627877d18f214dc36089eb0892194c31b4b5d820a278c27c85a112de021c44b88bd11e2215443c90090ba638742418479034a00d422787b90b2e1f3c36586fc9617271c08289e30ad2274c27c855313b62c2c2b689ba961716841de81ad063a1224458c8bd0ba522460518738820b04144fd488981660b4c06c89c2900b1d146b245c382aa2f622dec31f05f1165e4b78087124a134e14c8d1e899719143b344b7812a024c1a38ce689332dfc1ee441d8686366217fc4d31db50bee2908b5c836300cc1998c0a8267132c26986f4820b01d4039807705f61e043c289f7020a279c0d889de820b0bec3c089f70f12273c09989db0ab626ec67a89011842155c4e9854f13ae08743b98389020908763488c7e82670bec3c089f70f0a10742ce8789000a01d4039805500ee015c4ef81b113ce1d2c4808c2113de04cc4eb856717b2158c28c8589088616f429886910ed219fc7858b0b19e23ee439c83dd05fe3464172413385f61e044fb8785083a01cc03a807713e61d2c48587b512022eec2d485ab0f12273c2e281330ee60e244e5839f1dea0cac10e811f0ef2224210ec2fb0f0227dc03b807500e604cc3b989cb073e3bd41c4818f137504ce10e82fb0f0227dc3c285c500e601d403b89df0362279c3488769096e15c44dd85230e9624046108bbb010e24942fb81cb0932327c0998528843b0bec3c089f70f0a01cc03a807713be06c44f3869119820bec3c089f70f12273c3c285c513e601cc03a807713be06c44f386910ed212dc2b889bb066e11cc3a589011842242460c88ff189e2cac4838d35177625bc0438925039612642958529086210a410e89bf0fa2271c19e813382663bd224cc0b30182126225bc9f70e9624046108c7f13a512664e18cf105d50bee3b5880513ee0bec5c389bb0ae2159c4e989d70e961a444808c2118fe3a244f342fb812e024c2f3807500e601dc25b849905f512de744876a89331dbc6b1880513ee279c04b80930bce01dc03985330b861dbc1c4876b0d2216742e28b9f16c6275c2b385630a3226ec4e987511202241c6108c270bee3e2c6278f470d2225bc49289ef03a2076434e87a513e622247fa849905a622c44eb8087124a02cc05e85310f8e165c20f84b696c720144fb874f012e024c2f3859d189e14e43b783890ed61a444808c2118fe242460c8901184e2eec4b78087124a274c2b889bb01d60304640852b05b20214214870503ae1e840b087bb007204ba58dc6491635202615083f4900b15944eb855913b615cc4dd856f13a61dac34880970126179c2ce876f1d12279c21785f500ea01cc46588d3189e2f2429c8cd70a56039c4e380c113862e041cf83db17d91ff636189ea845b190431b822d0ce916f602b85630a323fac5e341b1883a16740d889d717b216f44e547d1877a2d520d8c41d0f1227cc4f789cf0b8a380c1c481b1138e0c7c1de874d120223fc4858c2716561ed41f683ef053e0a840be831f071217c403a807300ee272c1cf8cbb1dea2d1c0c78bd71d2620120d8c9cf1396380c1c485f10b8a25bc043807500e601dc1cf8ef506561d34480890712162eec69a8b390f6a063c4dd855b0ae2276c4e985ab0b521f4444883b7077e2c7c3e788090ffa06c41fa82a1137e0d245a08bf913d506c61f381b10dee012c0268698912325bc04383ed07de402414c8f3e8fa316a42d5896f010e1dec36583ef20123cfa20ec789139e01d40398077083a279c44883bf077a0f044e389cb13de380c1c4839f1dea0cac3a6890111fe309c62787d10ace275c08f896f010e0b4c2ad857113b6274c7ae8e9f1c7d1f464dd818f13ae153c4ed87d113d6158c7f789d2912310744f38789139e001403a805500ee224448b8c150e9a0c4418f83350656271c4df89c303c632bc15e82e50dce1da41cf82450d1227ba448c00500ea01cc03b877d13de1b0435189cb13be1a24701886306ee14842ec858a89132cac5aa441d8f12273c4f9807500e601dc2ec874b1202241c47f8c2110fe2ed45958c4f083a271c18f83bd1fee1df436186c905ea32ec4ef89eb01ce12244dd80f113b6155c2a7851d0e82274c4eb854d085e31fc22486ed08f112264b78087124a156c2b8856713b6274c4eb80f901ee3d1c6668b1f038e1e8220ec9f30e96242c3da88ff189e2ed44838beb12022eec2ec85f10f12273c4b7808705de0fac4ed841d077e0f04244811f0ae2159c4e989d71fea14e421787d30a561fac77680fa891312244ed47d1800a1d0c80044898e9623fc6278907167214e407389cb076e01d403980770eee277c244872f0cef162c2dec15510c512264e789bb066e0b0c3a4830f061207b430f89eb041226fc1b58f1908e30e7c6e0441d8e9227cc002877d0d821b0c29b853913d611243a186370c8207b410489bf0cea0cd4150857107e6088c09189ba87d71d14002807500e6) (q (ReplayFast.packedGroup 6 0xd144df89c703ae233416a81631dda031c3ef87e10f3a07bc17983c3078a3ba240cc4b70e9627da3aec9fb024e273c1d487730eba049c4e783a910d62064029892119e20bac06f80a11a11248634884b7112227da435c819096e27dc3ae8127139e0ea44358691188a0ff464f889183963302435c127139e0ea43b94819824e273c1d4809501260d44207881905ca072c6e084b7198227da40cc07500e60af4490475d824e273c1d48095012601d4039875d06a23f0c760840f057a0f7a3aec9bb024e273c1d48dc11fca27cc3ae881919e2346240cc10513c6049c25b89f70a461d2c4808c21120e34d459c886b103227aa435c6c30bee30e430f86f70dea3a2c20d826f0496085c15184f9086621ac4154819820a278c25b89f70e9623fc62787410e86276c6f989c68ebb12dc4fb8127139e1d2c4808c2107523f8225bc127139e2e045be89d70aa6276c2b689bb0eba1cec65689d3024e273c0028095012601d403980771dea22442248d5d17c626fc0eb832d006612dc4e380f1103207b431e8765082e10641db8389091220bc168481990320bda448c127139e32345be89d70aa6276c08289e30b4215b44dd875d195a274c09389cf17c626fc01989ef112227cc25b84f9138e12047998e249123025c04a864b0da61ca23aeccad13a62df44eb8127139e17c408289e3000a015c4f58d5d0aa6276c2d084530ada26ec3ae8cb90a36110c4488530997332e45c0cb8113f532e62b6855300e6045c4f589db020a278c2d089d308a626ec3ae807700ea015477a81eb197233b61a38bff139532e64f58075138e084c6f38d4f19d91d7604a809300ea01cc03b873f0eb61d744e38417083232e471283b7072622b477a88451c1935760938c8d139d32b65be856913ad32363c189fa96fb27ec5be89eb024e273c3c18be3137e01dc03a807317023bd46568095012632346ae4cb7865a3a92646c1d7020a278c188834706be271c4dd8ebf1a06274c417855d165632dc4ed4b7d824e273c03a807300ee32344fd8b811dea3584188834706ba0d7c4e389bf137607dc0eb8b7c9ac3049c4e789fb0f0602540498d5d995610625becd0316fa187a6adc033066606b415084f90ba62304461881d10fa34d41128e8d0be632ca646cc8d13f534fe2188d2e9a7b093c12a83f49a7312d425785d4967f12cc1c688e88cef093415244ed8b4a13b21f5c7bb006d049e082807500e601dc4e58b3f024e14cc2e0867713bd049e1f581269a3f2cfc39c43eb87d6276a59fc07500e601dc59f89de9a3300147fe4d0b857a3e6a67ac07500e601dc28e89de970f0b0c431c51d0e8a1ce2424c3350e99049e4e38127137e0c6c4318c9913d621245c389f699cf1a543e14c998636324e0fb861f11c2211465d484993f6324c42489f299273584685484990c6049c4df89c7077a04144f182a11092216c42a8d35176a1bf43be84f90b42274c2ae89da9093049c4df82a110c627ec4e3831b077a04144f1896f010e3b141f983ed034a0e243b986910dee23d447888cf107e2ed42fb8cbb187e07540eb81f30722212458f4c8d8d8627cc3bf8d3e90c7218c4f5807300ea01dc4ef86c1000a323439d89ef1926272c15f8c98992727ec39d8127137e01d4039800500ee3bd40eb89cb19261a243b9837319332cfc39c4c93937e342c4f982a10e7604144f1800500ea1a442fb820d184218e447986511966274a646c9c7020a27ec09389bf06360ef41f089f70e9a242c3da8c8d13e61e6c1508ed307d932364e38127137e0c6c4fd807500e601dc6468ef503ae3fec81188cc991b272c4f78c0b873e2d8e34e877290c701cc03a8077138e277c4fd86c1024e26fc18d83bd07c20f7400286c303ee27cc4f78d3f0d3a1dfc34489f70e9a302c47f8b2b1c3e270c60089ca824f025c04a812713e62d8c360886313ee19948228728978f07ac11e486396c61b0409389f3138e04144f183e10e920c7c3a688ff1656313c43185a10a6e32ec4f7861b178e193c4f5486380e601d403b89c7024e27cc5b186c1063e1d3447f89df1656240461389db13de14744fd807300ea01dc4e389df077a0f841ee80050d3a1a2460582f51396039c60088631dea0b1c0588ddb0701302e03a805510c605541224bc7820a025c04a87290e4a1a743cb4bc383da32ea5cfc51f0e712d8e4e38b6313ee0c7c5c3cd39138e0ef403a8073020a278c03b877d0b3a16844e589df13b6147433b4b63824e27cc4f789fb08bf1dfc167c69d0ed5049e4e383bd020a278c04a8091024e0b3c22f89f70e7a1cec4ed89eb0b421df448b8cfb17f230cc4e981ed0cd21d7411d445f8dd60ef408289e307c21d2418f874d0f3623fc4858bb50f6a1df44fd876b0ede1a441c48fb10b960fba167c72f020a01d403980770d8627ac3a085c113be19dc4e541278dd6271c1de810513c60f8409389f70f360c7c3a6890b0f6a0b3c0d683ef07121dbc4fd42cf820a278c4fb831f0e9a23fc6278b2b176a0ef44dd82cf13ae117c3be85a116c5117e4dd86c10d8627ac22f8b638aaa276a22fc31f020a278c00285a10a6e2f0c65d42cf93ee1d3447f8c4f176a04144f180050a460b3c4ed85a10a6e1df42bb84490d821b0c64489ea859f26ec10a8533059e157c4e942cf820a278c3a688ff176a30fc483887f1a6a24045dd8c21010e) (ReplayFast.packedGroup 6 0x1dc03a8073137e3bd402989d30ad2275c189800513be2ecc4dd80c1035a340c41b89cb183204a407889db0e7a2d725d9c0530aea274a5c0c2130475273e64189ce96c310f42984b0b81660b9a4f5c9ef0c2126fe4fd89ef19d1049e0028d1e80a7014c4fd405786260b42029c0530ffa33a404989e700a634b44fb874b11fe2cac64189cf024e11cc002807500e601dc02b8ef506562c2c32d8643137e27ac4e58b6113b62e0440289c7077a07dc70f4b818a2e1102585c09313ce014c3fe80050c22072c64189cf0126279c0298d2d13ee0cac3a58901184e1ff402acccb05a1014e5c089ef19060414002805500a627ec3b9876b0f3632b439d8ceb0e722ecc58583b2995b27cc4f586c3024e041464189ef13f62e043b5879b13c613e420f8cab0aa6276a655c45308f22ca443c4b81824e015c2398440824f001404989e7024e27bc307421b80660ccc11241278126279c09389db170227dc32b865f0c8a27cc4df89eb08a604144f184f912de021c49285a10d862ca445e88f110f23c6c2e986fd0dea120423c829705420a74259803304361f143118ee9167205ec48c877c9703041409384730126279c3a48b810c9232ac2bb857f19e6036467585309957024c4f380050c2a27be65589ee97df2fbc47a4cab8126279c35189fa970304144f189eb024e276c3a588ff0b423fba5b0c10513c616843a989c39fde23fa093c09313ce049c4f986570cb6190c4fb89bf16c20c4419783390646270c4dd89c7057a1d140858fb696c3049c4f987fd0126279c32b89f70c8627ac32d89bf00ea2d844e1820f170232344e381f70ea6241c59c89ef0126279c002807500aa187c3608689048a27ec64ec39f1c05323615e874502160cfc1854b818126279c00287fd0c2a33d40e589f7137600cc5ed81f7138e1d140028d5296c3049c4f987fd0126279c32d82cb0126279c0028cf30c291ff604989e70d5a27ea210c1f71975049e04989e70ffa27dc32f8645024e23d4210809313ce2d8474489fa96c3024c4f3800500aa20d2210c9eb137e04144f184f90841112e3638f0488432e044e782a10895049e3fe89f70aa6024c4f386450cbe049c21089bf0a663a941998c8c88431ff44fb809313ce197c32285330aa6049c43e881d0fe604144f189d713d626fc39e84f916c2271c75282bd068215840198e8d0856108464f81cb044a08847db829d03e2039c64e812a993f0af407f8fb696c3024c4f3865f137e15844dd803316c232365c089ce824f1fcc4eb89eb137e1cf4299807500e601dc77a8cb7191a049c2b089ba991b26fc03b807500e63bd465b810513c6271c75280c118be00cc0d6812b139e039c67647fd97de04143a486eb0ffa1a446418c858f364122641c9fb0126279c4f78cab1c051ff647a810513c613e437a86ff13f61b043fe89ef0126279c002807500aa1a8c3448e03073209123fec09313ce273c15089bf0c921ff2626c90117761d244fd8527083e14cc291809313ce001402a89ef0d4618540f3809313ce0414002860f0cc215da5c1c65717152df6060831705a524860f1834f05c922261de8e1e839b3f34470412783ee04144f184f90066207441f887d0446088417b8e8d09020a5c0e6841b08a2049a1c8c40d072121ae05982ec904b2d5c5c148199776149a3aecc210bed12de1f783f504e20a92093c96f010e249407680e9164102560e385f6812727ec25b89f700ee01d4039875d1dea024c4e589bf10d626ec1988127139e0e646e08ffa8127272c4fd821500ee01d4039875d1dea12dc4fb886b13760cc440c88ff1656049c4e785f1012a024c1cc8889138e24845be84150f0e27cc41280b30182275c6e08819120230846758dd90a61209640c88ff165601dc03a80730eba3bd425b89f710d626ec198901b020a278c48488c51832241c69a8901184e049c4b78087124a0b5416981d91b822f4441286f70dfe37d471487d302be059c3de8c4c904b25bc0438ddf10492f4627886c91f612df609389cf07fa1dba490c3991112271c04a80930122015420783b705e607b40f582349113025404983430792103a435c127139e025404989fb13960e6443589bf06b62224641486b80ee01d4039875d1dea12dc4fb89cb024e273c4fd8399190a21ac4eb88191202309c043892503ae3fec16882d50d0209540618158911312dc4fb807700ea01cc3ae8ef50632049c4e7881911fe2cac4808c27012a024c04889210396075c4df823503da0bcc17b83b701ce103c6ed813e90d712dc4fb807700ea01cc3ae8ef510d60c644e38311020a278c2aa89db0b42206447f8c4f0ad6274c5da8127139e27ec444877d13be1b0463c89ef17a227aa444c09501260edc655840e90d715544ed886b1112271c40c8901184e01dc03a80730eba3bd409389cf0be202540498c8d16fa26fc0eb89cb05a20f246894c8d80aa07aa5bec4b713ee02540488caf047a08d44f581ed1b0d2226435881911fe2cac4808c2700ee01d4039875d1dea12dc4fb8127139e025404980911242072c0eb89bf046a07b417982f7076e039c207813f07122222490c0950126024446682d5071202cc2078d1b027d21ae08289e30aaa276c2d084b713ee206447f8c4f0ad6274c7a38523023e24244628b2b1202309c03b807500e61d7477a8127139e25bc043892506b6))) (q (q (ReplayFast.packedGroup 6 0x17a458d504587920e0281ec9610ee140a6088802aa0330a043934f8182de070a7b5c76b1ed63e0280ac1110a3e1532805c6df0dba3092800c7290e42098c15b480b90161f1a7fec2bd067a36627fdc467001200ba7f8c009121d3fbe15e833d1f79189e76480750c4e1ccc2a64feb8416318c2a64fe58f9e1ee401c42bb847608e412f82ba964f2c9c06f805f03d1306e3a98c1b02550ae612f82b88bcb195431d44d789ae11a201fc03f027e17942bb41478b66051a7f0c58f0b1206542e04b4b969603c468183750b2a164c5a681d90a293f3e122868a97232e443a54fcd81aa0b9a7dfc39f18960b9c06a89689f7b08243a1830a874b0e9c1d280649f433e842c54fa38a322f647d0c589029a127c0324f9b8a4222aa614c3ed18520b426fdc3a11bf53e567ca8a05063e28027cac337064a295a7c6ca13066e2a526ffc02d1bfd3d6e1508f5a9ee71dbc3b58f6b8d66334a72cc6391cb218f27b4cbe50ee53d8e18583dc9ebb0e5c1ca80649eb31dcc7a6c3a3074201927a4c76f0ed60e8c5f24f438f0a3aea799c3c9060d221612a88848fd309443f441ef863607bc65d4f198daa1b5c0044005800a3f3a782c0051ed13bee0028fa09d77001475d4475800a11d2003c005000d338e0028ce299a700146694be5800a2f9277cc0051ed533160028cc492a300144a84ca7800a329a1ebc00507ad0f6600283d898c700146314c1f800a307a60bc005182d2f360028bcc96df00145b74b43800a2d0a004c00500111ac600286b09b2700146c94b3d800a2cf2598c005166135ce0028d7292d300144b44965800a25924b0c00512c11ad600286b4929300144a4403d800a00f25b8c00516e101960028064905300144144717800a1c5a774c2d105aa17e40b184b30f8d3b6e0ec85f704aa0b42769c64d0db2118c31d4ec9800a274c004802f0c753afe34e868a9d6f09940f54e678692399a752c3291f153a2613382ea9ceb25bc3e24e738e66130c2984e3f800a078c7d5861309863da2714c3bd152d38960028f729c3709a413382ec936f03541a889b6911f173c7a2888e9c03001441486888e0700141d183a106e2019424f858c84671c0c11949e7800a1d0c185863d13ce18e208ac09f0229379e0cd8e00908f0c540fb81d70bf2232c46a8b7b1656208c41c861f0c420bcc17b84a9043e0b4416a84d1030609341f181630f9e211a6edc44700c607aa6ecc5310ac6110a6c6c3bd0ef9361e56f8d818a4223e26b7c5a11a55359600280090e3d358e3468687051209126b0c29f1eb135760028009110d353e3458287048934c60028eb70ed534b6002878316dd348646f87d51a3f168463c44a389ba128a0a3c005093e01940a3858a971319545c44d1b82220c3a626c191189934662d38b1e99eb066c67a4d138c8618e2684c42f08f133d60c9858a99e705341c249db8cce276a678c325147133b627886f499d713d4216847899d31f0c80987ce99c3066c2f3410f821e01e265cc4d51df532de00285dd037a2cc43934caf834a3cd2656c55d04f532160aa807a990710bc5ccc4531731315653d81d7143d31360538156985f10bc6984c25800a00240154bb389aa12e42884b5d840a0c1a5a6c0c1065233824fdc173076927de1a5820e93e7114c21784f91e9a31e24f7cb4d16a927ae002800911f1279e0cb8b7093c700ec11e49db807608ea4ebc28d13a7001462a47d1865a3afa371c31d0fa1181616286048c7f00140b580648c7718fc31d46e18dc2020c37149cf864e3e8a382c0130e09272e18d8fbe938f009c7de49bf804a39ca4ddc32f1ff50dd618b8374835f022c0d749af92b639d24b7c3271add24963578d208ffb139c70d46058e8a26ba235c285048909ee26e846a824f18147404105814e3e5204bc5ed11c9024e00280091155024600280091219021e612807480ef029c13d4075800a00244c74073800a30ba02acc9515a1014e0f38614800b04144e7809313ce014c4e980050cba19641f089ef190900164e7807700ea01cc4df8ef5000a0cac19489f7176626ea002c00513ee021c39f8126800b025c4fd809313ce001404889f30ffa183c3a78901184e0152048c07700ea01cc4df8ef501222f5c37589fb139e0e24082874907c2165a093c08713960b0c0934097820a273c03b807500e626fc77a8749012227ec1f0809313ce001430880970ffa0b441c485978f361dba04bc07700ea01cc4df8ef50126279c02989d3000a184c21e89d7083e20dc6138bc912021d3c4fb8bb311ae26ea048c09313ce0014641408793f6273c03b807500e626fc77a809313ce00144e3831316ba27dc3a78901184e021c4f5805580ee01d403989bf1dea024c4f381cb0c1a0152043c07700ea01cc4df8ef5138e273c1898b5d13ee04144f1874f11fe2cac02989d3195e275c656855f13b63bdc4808c271d26242c3da8c4f0126279c002896f012e024404389250c26183c24a81cb0ffa11241688c4d13e614dc1c585931cfa167c2e48597163e0ee41f94caf939e01dc03a8073137e3bd44e3831316ba27dc3a78901184e014c4e9809313ce001421e8613039633ac7a182d4995b273c4df8b5d137601dc03a80731dea271c18989f70e9e2404613809313ce00140608d030396184c20f8f8c96bb271c04989e7000a2d74641c1cb13d52d7608289e3139e) (ReplayFast.packedGroup 6 0x45be7078588a2db12842d88588a2d71a2403d86e6a2d32b2c66b8a12a2cf1cdc3979054a2cb1bf412786f49cc728245128e63151120265498809145d2e5e5cb8932a2c72ae45588c791539249e0b98926a2c3017c0a5807b0489457e0608016a2bb39244f050c5a18a28ea405c80b03b5111e00b81651a5d055e0ab8519088e018c63887331ac629fa78cc1ff01ee271a0abcf1902ae123c335515b8ed642d43cd5159813e00aa0abca7f1e32055c8abc48f0ce9455634382890d19454e18c83311401454634580830489453e5608a5311ae28628a5c07f0dcd44ce162807882af195458e85ed1eaa110c89986870b1e018436f819502ad44de0ef82e49e331ff453f8a85229a452c890866700c2018c25d84452266163c8a08f130ee61ad470980a71aae0b3c1c48d8b1e3244dc2ec8fcf010617042aa8a8314f229bc277ca0314aa1d2c7ca81ad077a13ba8a6c7330a320b3c6388cdea29729fc2478cf6a18343048a4ca6f228f0ef452a514582a22f64849c199212505460a88078a2873264758505d861e0c1c82e802aa283162489c858e99ef3d5433886d319ed44fe235830ea27b2b4457e8c79155d44ee39b872f061e0c1c19f8e40a273065485d5137a26e19c419e911104520c1289bc7430e7218a41875135961a2c5c51c51339eaa1622898c1d714a5055e0048156a25f2bfc3618af689d316c4274512d87aa0f4c4f5512b858644a639f87389f1f0f4c1618f8ea24f298c18c8a48a24b0b0c7f9512384821a32890c65b0cce110a88fcacb0b422b9288ec5ed1605446e57b8a311dfe299a837cc2520de12843455089857e422288cd0c304821a2434684a10dcd445e1bd8590a22b0c8c77f51138f062592888c33d21d5443e53a80f1140544361d2907aa1670af4859510b867e0b925d1cba30a4d442619f90eaa183430453a8a5514062a0c47f83250911440e0cb819300f20b140585093816201e280cc28f20313cf65608d2f16111ff684987fd1e7a180488191079c060e841d1836f00ca12ec3465103a1263cf430090c30ffa440c0cd9108a2071ff4865c2fb11f1422671282ea9e7b1ff4881851921121dcc1d083a306e23cf40325089a206432c3fe9089220e442687d88f8a20f1ff4849828f21fe2372844d10321961ff417d8bd900f601f41b89088a20b0c7c3a651038ffa424c638901111f2431c346910186de1dca4cdc6630ca21b9a46ec6870d161ccc1bd858e8ffb266c88090cb2126180486188dd0ffa357246ed0c311ba221a880d093133618042478d4e91bb148446e8008a1f3064c03c85210b15353e87990f90881266e849899b219644046a787730ed60fec1ed4d4fa202424c4cd90cb220623e400484e7091e3d546a78442a207146487f8588a203424c71590ff891e3d5285eca63064a283a4cdcc71217a38ac4cd90d70b12139c2238d4f80c6353a4cdcc711336163c223873321f3018c6b14e2b851e38ac6a75093a12629fc581877306e20e841d1907700ca10ec87c50fd85f637142c450fb8012137c80850f9a1e643de47290118a42404287ac54d0ac2041203ac6e500e943ce25d8440a1e329f43618a80a1df033c05850ed9dce24aa849d0e1212629fa6e2c07d1b8943ae15e82e8a1d3315451d50e786aa0b9a872cc4f21c72aa457b8c79159543862478444a1bf002400550dd80563eda86dc00911c9436674988e8962f2c5c535831315312c5e5868b168eab1d5439c50d5857a31721fbc78721aa0fdc3b850d78a4201f24cdc0091336111a86ac7870e4d434e0b68c4ca177028485d50d18a4201ea849d09320ed433e3448b02a19b150c23450cb8336064c5ec50c99f2a1d32863c7330ee60dc42c750c5950629cc0c78a02a1870a3c1438688a18342b454150bf8f221c9a85ec19b0326163285dc16b02ad42e62fa8a7a802f005c3a550b7957a293c46b8a14a16b25843b950b3874a42c619d82e4a15f075c51850ad9c621d32855c3511f8542a67198752a14f242c3da899f152a29344c98a12a14b0d5c17250a395ea26d44fc8afd146e29b44238a52a1432b442d08aeaa12b4254563509f95c61684564509d959a1684573509b95f2114c5555099959e168457450978ee61dac1cc879aa12b1684570509386e21dcc581509185ca0bac1aa80dea11f0e8c032493192621b0c04b88aaa11b05340b98384815f02bc179508b829a14742a2858aa1131dcc4f5508784861cb428e8061093e421c34388290b1e054c4f55087848214742db8fa09687019424f8b42a10b0afc344869f166233ce7128cf2a1070a2c1ee411d8322029c08e508183ae0c9c110507f8cb230ea83ec2c7070d41ee0f1834f05d941e615a864f0475084615f8210a0ef14647418dc50b1d41d6298907381662f4e5e982d2a0e314643b7876b0d462f940b681731d06163c6e28530a0df1b5436b8c24a0db1c9c390827d04ae196c15b4fcd80ca0e947e6506b8e6a0ba2831c3350542418a834c1df05d9419e0d581ad1e9d41963dd8034995f32bc1f950639f5e32ca830c5e90c9218e2734c3351cd1179623285e4a0bf31c424a505d82060daa82dc2c505b941660ca82c3070e379c12d8246a0af0b14004820b1a354156016830ea0a70e341fa504ba0960e1a828c3450609412e142830ea09320ac25b4d93840a0c12313c4671b260f4c1ea86269637)) (q (ReplayFast.packedGroup 6 0x1b3c30e51b18e5a46be015854ca35b34541c28287048d30b613d8c2d005d211e4d889f515f628d44238af2a3571cf42a651a5956a13e454e4d579c4a0afc6ab519d8c46114c55444e98a0613a28b5cad1155e2fe457e51218b422b2a87fc5a1167543f67ae83829a6f34dc461506d85120a144684847908e29aa6e2cdc514a5342e39f8d0a9e1b139c3724e13857e1ce26e2caaf158228dc57a8aeb0fa2286267bc2bf07260d4c1bf827d0821324652d8c9114112c563a18f0c933728f41de8a388ffb29040eb8a248eb72c0489a874d21ca23fa33ec8ff189e44f2300ca6b077a2a62071cb15063e0c8c510403f81c6384c01f41579a422fe201fcb0301c6384c33e87fd02ae465487f815701c600fc3008645169e45ac3ad8bf68cfb1ff4071803f02ae195c3318f55088a163c1bb868b0e0e001c33e47fd81c600fc0ab87fd19ee1dcc6e282fb0b123e8403d807d0482308c373899b0c8a3d526e2c7fd234a055a1bec68d06fa1ce267bc7730cfb038c32b81570cc64672071ccf701c600fc0ab87fd21fa19f46e291ad1abe40442c7807b00fa0ddc373868a9b8b1ff40ab8cf721fa37146af91ae9b8b33dc01f8b4f01c619f43fe815721fa1dcc845467d82ae33dc01f91ab0cfa448425d90110b1e0ddc34587070ed623e233ed1ab0ffa055c67b90fd20da00fc6e283890cfa1cb439a8d5f202223ac45c802d0056222c449830f03ae451646688fc9abf1cd42c38d5e8cfb107c8d484bb18e23d348d4858723320e1c120824300ca0e5c0b9867d228a43ea8d5c1572356448425d91afa0221dcc47c51ab81c641b42478670a0db43f467b80e3007e055c3fe8601169e41b432d91ab235b46a425d8f4d234746a42c38b4f22d60e1c120824300ca05cc47c91a321f545ae163837322d546ae701908ba1164542836d0fd19ee055c3fe906d1c0646968ca908b8b0e46641c0506d8c0243f467b803f02ae1ff48d291a909763d348d4858723320e1c8368241033201e40328173016141b68d4858717ee0e1c12082430d06019487d8397211641b45a451a98b1e469e1bb868ca34b038c2478672a3470664058467d91d622e4449888b2152075c33e50fd99ee055c8d190caa1c3438455d509394ce0ef454a4cf7807e055c87e8e8721ed2096015802d06220c6418288fc81c7038c8498cf71049455e0a9838699ef19343278cf6904b038c84985ed007e055c6e287fd22ae46948a688250caa111416e8738a34b17b4398862b0ee637ec34383a309760192412c41f229a23ac45c888b1126075c1978824a34700fc0ab8ed71f41455e849815722ae19548ce5157a126455a8d0c8f9229b0b1c39c5093807e038c0ab86432126380c3b59097074217647d05093807e038c0ab8461163a1ff48a691950976161c8cf873107020e1c12d806502e6424c4f5519f97ee466616388f8a29b432c0ab4825904a17e2071c15701c641dc0aa88e4a263138c273864081c7038c0ab8c7121ed43860c78a1281c7055c0719077087e05340328b031daf0e843b940e38c8e055c01f864321e61624581876b0bb2425a01fc03f0a32438201fc519007e038c29087330cae19748799193007e146428e80e30cba195c20f8b030ed61e045548af715962b94730912f1955038e3228651088900fe290803f1b02038c8a688e481c7038c28c803f18e2148439991930a422392714d131146d038e28c803f088a148439b872f02ae37143fe86551b021dcc1c48399111623ac45c802d112641740eb88cd1dad01d603d807d00f201d201fc521007e038a1b2ce2914d1038e0ab8519091e43cc28e85770a4223e42908733233100fe47c85191b8a1484323844100c2038c324851d0e6e1cbc0ab87fd083e1dac3b9839911d6368445c802d0056417400b8365018200fc45751999e86464c4724dc582ae312c6e2848f0a5e46648cecf55232942ae15f83932155466e3a580f119b54666305843f2111465e0a985b30b1937160ab87fd1b8a312c8cad01111f1464e03e91518d0e45543734dc5857e12ec6388e250c160dfc68a908902aa18fc1208dc482af055c5428e138ebe1daa6dfc0831b7d02b62c4858f1e26383c70985c122a202b28c8cafd160e28dc54d8a6d231f1b0c64c518da2b23eda68bd155169e345a82dc2bd068225ea6abc2eb05ca0d6406f4d4f8e6e163c7898d56979b2bf45688b0715d634cc557415794fe2a0c5e681570c92190c542876b0ee6123c3008d4f0f3642d41d584bb1ac5353e3b983890ed61e246a78519087e334c82d8e3315021d3448587b5231a287a82dc74320b61ce28c6ca6f14aa0ef47344bcd82ae2a142478601179a196c6a7843f15061dac3b989610f36153c669914794e229f45408a3b14de29d4361918b18092f363b58773091e0e2430586010ffa19cc35a87070f0a337c34484bb21e6096c6698519179a11ac0b6858b150642a447f890b189e1ed45388a7914fa28ec537918d0aaa151c1b58a03060a451c4c9518d8b3a31e453a518b975e2fe28c4c9d3184a0c128c3c52122cd4616053802aa3071cbc789517d833245f28c0ca610b4229728bfc3bd14dd45f60c8858ca0db17642eb906d0d1145ee0ba8064a2f316cc2c681890bcd2d3e2508b4ea2ef00ac016805ca073128481c517594f2168453a4ea19d422a5a8b9c2bd067a0b928b8c5c70df9) (ReplayFast.packedGroup 6 0x1a7c8ea51e3811a022c1db83f513920e241c0815510a547864838b3923be24046108c3d17d6309c37591dd14a62b04714832f1dd226ec25485f90d9a12cc2ab88e30b562b428efc027004a18828eec9c1065e3db28edc59d0452375c57a91d7212a476628e8a7b1f4209041d090171125475e3c282cea3ab127c26241f190e607c26ebcdd716063dcc3888c4b14fd474e20f8d07007d3a563e283911d2a2c7a8e8c25903d1473e442896c8f7b0cd42d385a50ef60efc7ab91cd0fa625b40ea824f04aa1ef41128973006d47362d38ece83e3000c0f8845b0c41472673e81ab0ba93dae3c28f6a9baf08a43758b0313da26a44af8aef15ee293451889bb03ae0cbc348874d007e240461391c915763dec54a87871bae29fa86cc32f0d2e239c3e580c305a93ba60eb832f0e9a240461085f90852241c59c8c2713763d5c76d8ee89ef7075c197874d120230842fc89bb0966241c59c8beb0952242c3da8c271ef61b3447183c1110a4362471c32f0f9e238c76d8696a3970e341f74f7b83ae0cbc3a68901184217e421489071672309c4dd8f5712de3ba67748f7b05a9472673c8773016641328e3c0c3071a0b628a3c189228b05a40e04b879cf215ac785436d866a0cdc4fe430d81a639e2117d1c91c0508a61148a830c0e2e1c8e386a30bd618540e5836d0452472c33081e303c208c41178d63093e380c3b590b500ca0e243cd817302e20c3473c8887218a040c09f430d893e01940b68389061a4514290858b0b5e451a8e5c607170e471c35185eb0c2a08a4351877304ca079c8e4c2650d4617ac669849f1ac5471e1148a7e97cf2bfc5728e610de908a65c382290d462f940a683a317ce471615f8faca38302042d98d7a97cf2e1c1148be5074605341b686a30d721a448e0866117ce0b0c7c7cf8f07012f9e5808af7225e2bfc5548a4d14ce0c643a68fb1120e13e459c899f17f22f9c56551c1970e08a45f2814d06da1a8c3488b01225e47044948e330e9a241c69a8a9515fe335451851c1a25e42b44838b391462299c6808af686db2e1c30386ad04520db48e085eb0c2a07946b18e03093e334a8e1c5a1151547065c386ad045229fa1b6cb870d5a08a43038a7f0d5a17ac30a836d0ed546f607589c6994f078c2f58ca70c29464e081802a9e0b0af430a82e90e5a4632304c6090d4a3c128b5ca3f06322962854ca410632296a80fc51901b614c25c3cb8715093d8e197833913fd3c0650f832314a9181e303803e865b0cb40954b8784521a442ff8f6316061a94662814d2326407c8da8b870cc22c2485489071a6a2bf451b8a9b1e022c1a5c3c14d236a2e1c584919322d546d67ae8986a2d72bf45298a9b160e1b0c8b58c04a32705348c4c2bf1c4a447e1c2867f223d407e1148b03198a1a9c3528f63203e19845848afd146e29b458386c31aa1407e584814d203e3d7488d911f0cfe128487e8ff9079627aa88fcd870b1d446e7d0858d0e6e411633f8384a03f1a4489a874d11fe2ed44838b390f2a0534822867f0942143c872859d203d43965838afd14da2a6c3618d8ca03f05347d08737070a05c42f3901ea18f1b0c58350458b1e14745838afd155e316c568501f95fa2abc5838aeb0d8613e47d84f6384521a6c5814987858641123add0fb05f508a601f8987045217ac30a8c4b0ed60db41b88e030746019424f901123250dc61328e0286db17ac32d870712e21a22114cb01223e261c84b836d0cc208a439989870ed6312c3b9878907460e840328f6306e2431c67a858b093616742d790db07a61d6a7b1c6610e6a1cb447282fb0b3a16bc3ad918916c90db6114911f130e00fc33990970e6a1cb4897876b18961dcc3c483a3074242a403288ff0a0a2ed4262836d0b3a161c88d877d076e407a1b6c73305f6162c1b891b484532c044c3803f0c2a312c0e5911f225e43943308229045e1dac84b87730f120e248de83b706e20db47b1859d0b5e1df448b88a721c53d8e17d90f90b1601ec015872f1ec546f68a282c70a420bec39c859d0b5e1d1c182918981ce371c565514580fa01e403d88b92312451288fcb01130e312c88f87350e5a261c7a186b50cb2196c01f91c1237a1dac3b9871d07460e8403284c50b0e239488d901f07aa405280fc387203e417288dce332126446a8dec5b72379470617d88e4a37f0bec03e51bda152468e84588fea23f196c872c987007e185462581e704ca1dca80bc2c7202d422e88f90e4930f2c0c2f58987219640e484590c3033627aa845d03922a2160c24f91a3211546ee14686e6a36b23ac39a872d005622ac016888b061e354447e4b2f8a322cbc2984c2d8922179a4c3cc2d160617ac32d803f130e0afc30a81e5236a379c1ce8e251686127c38484c49f9b0d447e649878bd61c5481f89870d1a161c4f5819b23320e1a616cc2d161146e600488ea985b2c0c2f5803f185a18540f291b51f4246de2908078a36b17ac38a903f13d530b658186590cb600fc61685eb0e9618544b886890d8245ae4838b3922d53d461618f508e2b1b5c38a4ddda1863772616cafd0e9623fc59586590cb600fc28e85eb207e30b430a8e31039625c43448a3714a629b436b81f7119a27ac179838902a60edc1c14019984a006281fc4a1207d41461e49050a3630ce450c501587a60022616cb87185a1d1480a91b0a367)))) (q (q (ReplayFast.packedGroup 6 0x330a59fc20f06091c2e3a2830683e30f2c1e691b8816f405c475409f813e08a43388dd7016e3e0c7bd822915ea027e11486711bae02dc7c1851903e21ad434e82cf007e1dcc69c85511cf21e142b58f0b02e60dac6b8858b1d06019404f85c11b7e0e8467a820f060a43020f8cafd1bae02dc84781f1045219c47c186eb0e160f84542896b13f228dc59f8a531c520cbc4dd874d1202308461385f91db60b5416884b302c6145259fc56b23623ba2424c74520651c2e7cf896b13f228dc54d8849120e2ce48f8870b14a638a459f470b946e2a6c424890b0f6a2424462833513f226d44b582cb23de15ac50c8ce5035a3c441f781670e1542ce15f8e252399423e11485630ce13e0e34f849f0a0e10e426241f1845219c405b856303e22a12497c08b011a0fca2e1c551214107c62ce85c30aa243fc48740b79bae08a433886eb016e27a44ad8a2f15da2ae457e869d007e32dc8eb8ae30e9624045dd8c271c6a3e0c52581d7065e26ec5eb825521b102de05b82291bae19c40f8869d007e32dc4978f7b94f62d8e7a68b62925f1a7401f8cb723ae3dec5128a2b0e9624045dd8e351f06286c49786b5144141be004888a925f1d2c48488c51202309c61089bd12f224bc34e86eb1c2a0cac76d87cb11ce1a5c2fa85f70e0a02ec66582d29ef7475c34e803f196e1bac7bd89d5128e3e0c52087fd20de2cfe4dd8335109224046108c2705a225bc59f85f89f071a7469c4f7b9f3e1a74375874b120224246108bbb184e231471a915d1ef63e0a7ecc4c90c393e0e3758d391fb230f47198a3d1db6075c86c89ba9ef71d2c4838b3923e2477c4808bbb1c6a308461e8909118a0cd47bd8e150e160edc1de8f82996f1a7465b4fd98f0e40f27c1cd39147628e477fc2c31d2b47346fd908e9a73334c3b941f184522bd451b80b703e234e4682915c9a732b0474a81f10452375c3388a851f3e1d2c54d890118422eec8e98e351a720c44191832f14da294c7ec806303d222ea69cc901184e30843758eff1a723ba277fc96b14a638a46868edb21b13ba67748fd9076e3bfc5364e9583e202dc1148dd70ce221244808909184223148e9915d158221244838b3923e2477c4808c21187a24244628bbb066a1bac7cf8f7b14a6385471a870b23de34e634f8cb7893e141c262470b91fe2ed448587b50efa473c3668e9483e308a46eb86710a16238c0f88335065e1c2c2d985b1196d1c2e3a589071672142c4718a9b0e16294a0f8cdd7045219c428588e303e216cc2d889f91a7232da774c3a5057e42cc5924cb7950a2a6c4f587911eba1b5c15683cb196e105269cc6eb15821d344838b3923be24046108c3d150a3dec4f58a530486389415f91ef06fe3bfc1e98a6c83e308a43a6890b0f6a241c5f58dd70ce202dc69c81f115821d344838b3923be24046108c3d0a16238c54d870b1f06294c3608ee8a39b0e04859c37f029a479a69cc50b11c642cc8ee41f195821d344838b3923be24046108c3d0a16238c3758d3903e2473a69cc74d11fe2ed44838b3923e2477c4808c21187a242c3da8c4f1776142c47186eb1ef6294c8f7877d0d9a155c5688f3d0a7240241c887c507de05e458f41f1a3de3dec52940b78452375c338859d23b602dc8eb81f1213e147453e857b9f4209041d09017115507c62ce91d703e228ac2d08a270a3a287c7d082410742405c44541f1a3ae15ec0f8874c8af70cd419c86b50af507c68eb81f11a7241be35a8a889a732ad42d08ab10a3a241c59c859d1a72147434e859d0eea3bfc539861d14b60b0c7d0824108921d141d08dfb070a15341e9819320dd34e61db83bd14e6296c161896d9bf63e823dec909118a240461081ad1a72175425585f483e3242c3da869d03e2022c04686b5139a332c1fa41f1920e2ce48f891df120230848eb869d08e61bac0f881d50bf210a43de896d0b4216942d387d310e6116c8f6496d8d6a2a3a3dec901184225b44838b3923be30f448587b517d62eec7bd88850f7a473452341f1a3ae11cc0f88f9ea39b312c53c40b7816e2bf2471c69f007e479205bca370e9647848ed82290ce202dc19c90a10abe28622bdca8f140a16842af8a8a816f241c59c91f123be24046108c3d121230645f58c27177611cc37591e313f242845608a9b15d616942d381f10f9e012c027896d03aa093c3dc85f9044a087c214803703da07dc471857b14da294c05b8745057a0cec294830b0b92039c09441f1920e2ce48f891df1202308461e8bbb0b4216942d391cd03e21f4a8f1c907167247c48ef8901184230f448587b517d62eec23989f915822bac2d287bd0eea473c7ab91cca3c31d2c11486710a16476c2ce8dd71202241c4858c2117d62ce43da91d323c247948f191f10e162a6c8f7833523d51c2e3c883a51f061b0438586d50dae34044f58a6d036e32a28f8c1f50d9e187a8f7c3b7150a0afc712837f070209040f4863f05d547ae4838b3923be24046108c3d12161ed45dd91cf0aae2b442d491eaa3db1dd430e51eb95822b4479e85ab20122cd28e7c90b0f6a240461091ce9e7b2b042188f3d23d312d42fa51e3a1660ce42b889b8a16702340448eb30446072c0fb89c5057a478c85989cca3c7023404591e307e53e0e285879123d21a847c151e980ca06f46164fd9874a0af41e48fd906fe479e1208064a3cb) (q (ReplayFast.packedGroup 6 0x2e63618e8b0b4a169c3e780b9053245c2388cafd0e2216745838a9b0e962bac361890711fe2ce45da8c4f18662a14872877d03da0afc19e83b70e160c140738054817314a4697842908b621c443b886f0f560a640fd86f70f421a5405c87c28e170edc1de8a6d067a1c2a38ec099045219ac2b1809904522c2433687110b3a16bc2d885b315fa1c7457a8ac115a21d2c480890711fe30846138d3516722ed461e91df1bae2c1c3618f6f15363cf452989eb0ff20cac1368edb1d262cd238ecb0915a21d2c48388ff16722ed462790e50a720cf40738b07150a30cc4f581ed07a60c12389c32b13fd1c468658a848e0f1e1c3b88419037225a22bdc4490c410fde3b787110ee50dce389908f12d109ae0a6858f09be07c41c041cf850e0e0206ec58919a21632053c76f059e1dac4b48d7302da41dc73c409f9eba0f2c20a4099814e2c0411480a70132027c06e8aef14fe199c0e785190d6a3aec388803f18961dcc1c48a95149a0cac83a41cf8e961bac2ce88ff155224244628c4f1202308461e89ed1576438c6668c7f0b5e094c0e740dd814e08a457780a701ba29fa0e7cae51ce21a5c3df88e70b2a1f2a06ec0990452027c33380a705f6073c28c8bd90b120f5c7a1814d1eaa1c4473c8c4b01ba1d2c2aa91a2839f199c3758aa91e861d2c4808c21187a27b45728abb199a31fc12981cf0b2a164c47441cf92022eec5548b53157505463dd91b0814f02640538a830d3a00fc5b191d50e3a1daa053c0a70132027c1148151039e29ec5b1823f893e404444941cf8cce09ac5538a7d12b627a434e803f0dd6312c11f8a4b15c61d2c480890918422eec46281cf15721ad43b98a931cf20e241959072839f39c40e7426b8d3a00fc13585190d6a1dcc3b58e7907121c740b991d51a7201941d08a3b20ea0cac537426b8cce0854375826b127627245388a730e9610bc6668901088e34bc610879718fd09ae11f874b1202241c47f8909121630845dd8c2716722ed462788c50f6a477c8ae826b22c616e41b9849f202236821b9cda121f6090c7a6901684d708fc7cf8c3d0dd638d40e783730efa0edc1358707059d09ae34e826b07ee3a521b9c6c10d9a1b3c1b983f7893e404446343738d3a09ac62586eb1d2a2374250850d07ee0dca0e7cb5318fe2de42ca81ce86e7066c51f91e3118e2a1c76d8e9321f61f141e98827163e29641528c8e84d71cd434483730ee508fe34e878511c63d343b84151814e026404f8667045205445768aa50e9623fc6278c7923b22b1a0a8c15114fa3e6c2bd41518cce3e2437591d70e96240447f89091842313c4628c3d22ba3e7c0a88a7114e610bc63f8ccd1ce240620a8c6671f1209ac17d851d121e31e446340a781323c5c05391d72131029e78b80990b3a1a7404f86670a3a162c2c4849f094209ec167870702a246e4475814b014e01942a6823f1e753c5e1148099013e3c5c817909511c63dea817c59d23b13c5e2ce8f171f131a7401f851917b216243b98e79093e18fc0a883a121753c5e333869d007e3c5c7c491d7213d3e263a58907167221fc4808bbb1842199c3758c3d23ae3e248f387751f3e2fe4558842f199a31fc71a9019888e073a7c4ca9f0b422a8a78bc59d0d3a147478b8bd90b1239e424f85551a723c2a78bc59d0e9624045dd8c210a3a1bac61e826b14e229cc4e4842f199a2d4c63f84470f2f12d40e7426b8d3a3e841d082b1048209ac80b8da081332c0c584822915ea0264542467d8e8a40ba04cc847013e199c3a588ff189e44f404c837b9f0623e204cd1e50cfa211c3a588ff189e027c333837b1202308489e8b2b184e294c47c82fb1e2e43ec1e983cb226a2a6c3cb8edb076e27e44da896b0132055417d8f1720222fa487d849f0a1a0f4c80c8a6d0d222cc470f85f5012a056c2168f8886f743fc04f837b232b127c8ca467da1fe211c04f86670a9e19f43a551e7811e02244ec845309010dee05b837aa3cb027c3338aaea3c728fc195916b150e478616183c923133d748e6437ba166223c032837b203e462401f50ffa1fe2c228eec20513a5133626884cd1a11238e28488e2a1ff08a404f86670dd625ac4fc8af5155e2b0487f842f199a1d2c129890117762d4c22384b511d102de35080b6a3b70e6c0ef82bf05c9473e5a38200a1ff2fd487f4847908e2a12435c1cb10d546c601a8482a22f0d6c0df8418a1ff2abc63f8ac0a1b3053488d908f82e2179a679c88f093e1a3265bc14d0b21223e15f8cf300c9211e2ce90ca84d709ac80b81cb199a231a05bc39b056209040ef826a813f027c05b90d90d3a2c0205bc09f1602436401f809f045219c465b80b70ee639e40b9806507422a0a05bd0d90d6a027c54182290ce2027c86c80b7007e32dc23986eb1a7229444478f4315d2211c1618e9503360f4c8dc84a10daa2372447c09f21b208a4338803f196e34e452880b708e61bac8eb8ae9108e0b0c74a908f07a60f54399903f2371211e51a8f5f15e6075c54c8abf15f627d44b38a6b0c02211c0fb8c991c3e10c4366883d1086309c46282d512de149444740b78b3a475c84c851d15063e841d08241016d436604f8b08a18302fc094508f87aa0f4c8dc84a10daa445c3454f8382aa0b1c17d8be9070e3ba62dc82430011330e02887c5112a330a6ebc6cd08b21872661cb1f09fa) (ReplayFast.packedGroup 6 0x423c795874d180a0cc423a8a049e571b0c4808907184234d459c8c3d0bee17d47b786f5187207642558f2aa11f17144f88963135a2854198874d120230845dd85f70bea158c0ec8abd0e1710c438280510e163b7a817ca4f1daa2704499902f148e1d2c6608901120e308469a8b390dee3a2c619824b012a202a817c933138211cc2e2902f0ac62902817c74b198224044838c211a6a2ce42fa86f70dea30e4218824b1e5713247b24ecf81720bb402e8229013219ac0568ecf212e29fa767c563149a1dcc1c490e0965f29345098e05157502b601f805d045202643358ecf165e0184031849f11d6475427f91510e5a1ccc84b80ac965f08a404c866b00ba0bb405c803f216a3cac4758b2e9e572cbc2b1877307123d348624ecf807e017411480990cd63b3c85a849123a93b3e11480990cd601742ab8b2f8f361daa3fdc0c30a51165e51d83311405123e12090168173123c05c8b0082870a1410940b9891e2bec04c8b050d860bb452889f51362259c114866b00ba165c2b88ae9017242645678b2f0d221aa4414815b037215ac55f8d4508ae1164541814d1e5a46d40598a6b0f3e027445288d90a722cdc619409d886230842fb81d90e0a1ea407b809d0ff632540a188a702fe36de48b877c9b4f06642e04b2f84520264335805d0ae2425c541448f84520264336866b00ba165c1768b2f14962bdc2b8835b092215ac247855f0e962ae484f8ac9120223fc627853901ce36dc34886a91052056c0dc8dd1016605ac00b8c21134a27a42fb8a7d0e0a46d407b8a64965f08a404c866d0b2e0d6c335803b165e3b3c348874b120e34d459c8f2b1b4d3b3e02e85971d9e1dcc1cc8a7e9d9f2cbc11480990cda19ac02e859706b600ec248848f0e96241c69a8b39186607b46d386911b6f1dcc8ea89609b4f1b0c6d38cc0965f08a404c866b00ba165c1768aff165e2584002849f007e12442624b2f92c627c42b88b2f0abe1d2c84e8acd120e23fc6e38b2908ae116459c80e71502187c0f68b3720a229a2597c57115ce293c4d6896313e21b34367856b0abe1d2c55e8acd120223fc6108bbb189e38d464a87730d2220a466085f502b6076438287c501ea2c7a2cbc5971602165c57b8099205e1e6c8478389045219ac176859715fe44bc02e91350d2209a46cb83b300ca2da42619011149a3304597801303a2076454a8c050656240448388ff12162fcc7d88bbb16722ed43da855f004a24e40478c39159613245728abb0ff23b3a2cbc05d045202643358db70b2e43fc3cd8a830e2e1daa87fd0ff0e2e2a0a87fc03f11d642467a68a828b2f02646db805d0b2e017484888290d562a0c0dd814d223605d42d885b3019201ec8dc50918ee601726dbc05d211e424481791350d221aac38b8a7d04520264335866d05da07ac3a586c30076241c69a8b390dee30cc87f8db6a26b0264817879b0ed6017287fc6c306220d243a688ff176a157c5378a7914aa29d4871c5a11b1941de3a688ff165629bc51d907714a9424684782ed00ba08a404c866b152e293c195874d120230848e990910f36438c3b550fb893e3d32848d09121c71c5c540509191d63d34540508f80ba02648178596a0ef0ef4186502f845202642b8866aa03320a43b94fad95260cac5254797a13e1df2153c6ab12220a9c700868d09c21b9a176c05d05da1e5c5808fad0a4224d27d6c3a90ee61aac41486a91e2e2a0a448c51d0b851e5e1768b0105da026402e82290cd634c43cd8cd11aca2a0a176c05d04520264336879707520d3c1768773112222ec53f4f3d858224d2176c05d0f2e0ea411480990cda0d3c3b986911982072c1d48f3d05d93e261d4877311231a444484f3d87521dcc41480cf12693c5e0a68da3111d1e5e02e80990f2e08a404c866b0ac6017411480990cda3c5c79e8f7b873e29fa79ec7730d22365c66081cb14fe0afc84881551f593c5e11480990cd6017466880611a721a4444880611a723c5c79dc2c10e3d3c5e0308d3907620bac6ffc0cf0e3d35960308d390762017c15f814d1d2a223c88d82870b6216cc6b24d73857e29fa668c829007e31a63b98d3119a61da4475c50523a91efe3df877290c70afc423c39f18961efe87380d510511e5e3cd8d3118b229fa38ec5ef10c51c461638155202e0e0414383cd0eb502e611480990abe19aa02ecafd017202641148b090cda211c3a58b070d86241c47f8b39176a313c619877d16062a141db837b15a214e41db81ed01ce0bc402e8a6c8e1722d42cc45c38a4237fa186c31905e902e604c8229161219ac336871d01722bd457e8473042a2c1c4b589b513f22a6c57586c3061a294c1958c0517e6240448388ff121207b46108c271a6a2ce45da8c19118a3a2c76d85c321ca1df41db83c1077e15445688dc71bae039c3e783050f721f0c1a480391e8a06ac0978a18861b1d2c58386c31536240448388ff18422ce45da91d318662a142b581ed057e2c0c388859d21ca1df419e83b70e160c141868c688e233e8c8ed833d0b86439205cc22915ea08a404c866d0cd62c2438e871115fa2b043a58901120e23fc6108bbb184e34d459c8bb5150a2c1c61c8aeb0d863a2c54d8a5306562fcc4fc89b512d63a4c76d87c301724284568877d1bae1fe41df87ce817307b436184730a6602e4872877d05861d141db8d1b11f1))) (q (q (ReplayFast.packedGroup 6 0x34b451d893b139229d44c28a1f21d229e453786c30b42351422c8d6907121dcc34890911f4a34326b4c2a1064e35a42ca8593204935a615083270b4235a47258431204b35e461486952049476602391d90cca2a028ecc04723b2198c54051d9808e2a1433791a38efe0b3c53f5135a26a29f28a5c7810ede1dac66984bd098245e4668513594fe452c89a91a314f62a140238d310f0219a453a8a7314e229e42d089f2a3a7475469c51b58d862a1c5458157151d468e0238a85231b14743af83d69c371e0c62240a384ce386c05182e4a26b44d453f516395963254572514b808e2a147b98a80a26b011c5428f731a5a2a0482d8a1f14aa463c5375111945629848c78a8e9ee71dfc7b945ff8cbe0d042ff8d528147028c06f50f58e7a14742c5858904f643d287fc96b13f22c1c57a8aaf15a2431c5cc509f8516084a782c6c315e1180e040914a8bff180c2ff8f049d8f33ec5fc8ab0979b17ac32f873f06820af46a986090a42016c5bfc02b16fd2e662178bf91732236434a8693213d2ef60308063093e3b1c06e444b95d62b4458389f9136a25ac557842f08a613e44f98bcd177a167c2d1887b10f230845bd8b790bea2fe4129844aa1fb002444950e1839642ee05990eaa0b71cfc82d4c41885e0b9c17280b30396310282dc341057a463482d509f9776149c295816519f1426618a8a508173030c05c50919502287c66a8a6ea11f2b2c5aa8a12a05f2b940d68a129ff3078c8884fd195ce2af454b8a4f169a28527d1ca95063e299a7c5ce030b1609940b680649e5734e4787c49f0d0d3b3e25891e884b7096c1224ec7828e16224bbc4a112ed2ba66628ae8931712844c54d6588ae2cda692c2af081d334603080dc982f17ac81f4b2f97b242ec73c4ae98bd6430c34489410c29261e598903e91d727a48f389d0905b2a945768c79158d1e5e53e8a7518f229c2388cab915622fe454e4685837a179a2efc73302aa1a1480b42ed8d121cd41c3426b8e620b9a114cb391a6a1b1c30f826f0ded07c616a81778be614aa05cc0bb0e0902764518c1680bb14643b7876b073e334c26184bd228239e2023c229008e01745774099849a092c466405d808e08a404c866b00ba2bcc04e8aed15e21b0c05c817711b620a435586a903e21df41db8a7b1d2a053439b8da321f907c62ce90950a3a3e8453d417784520264335805d008e2bcc04e909714f502e63cd8a7b0e16425a04ecaef013a29242b88a0f06621d3448388ff1a6a2ed405c8a910f1205dc3858a7a82ef1e2401f88eb207902e6507833115da2bc43618a7b01721a4441486ab0e2e1c2c37b814d223616742ef877d02ea0f8c83940b9807e23ac7ac409d99a2359453d4047808e027458040ad9776320204ec04715f6026458280b9142e0bb4528805d02ee2ba405688290d561e5c002809d157e2a0c28c8fa30e220b74135409d8d862a0c060815b0d2227d44d88967029a446c4c3859d14d607c4567879f19ae027445241f18a3a2fa42c781f11fa11e5e3cd8a830e171c5c3b7466d8bee1c142fa4177808e2bec04c8b0505da294405c805d045219ac0bb86ab0cda158c567882902b61a442e28a1713ea26c44b38abf0e1611d454c470b81821e7c21886c30e16229446c88f30afa30cc37b826f053e1f0c6eb87ce8e170ca40608bbb184e320400d8cf88cdb14742d78fa1150505de02e8047013208a4335803f11d642443b94047808e2bdc1768047149602e450883310e9a23fc5958bb51202309c5dd809915f208a4335805d1d9e1a44414815b0cda2b8c5e8870b157220b45258a1106621d344838d350dee23fc5da81770aa209c43cb482d80ba011c04c8ecf045219ac17680b914962844198874d12022eec61388ff176a2cac57c866d0d222b8c5e8870b157220a40ad86cb02ef292c508833115c62f443a68909118a2404610895b134a32fc8e985f503b2154473c909f1e162f6474185c102ee3cd478789ae8e172b8c355882906622be44ad89a513d203040428a7d0e2e05343b7911b0f3616744c38a651fee406c0c78d0304a23b1a336c82902b6292c508895b134a27a434885c50cda158c55c466d86620eee3a689011776308465f85f503b21c2a023c229013219b4335847305da02e47678691042a3e2c8978a4d15fe0eec291874b1202241c4848ff9008e308459c8c19009a284c2fa8c39066206a405e841b025e10cc01c87c18f8221b21ddc74b225e08547fc8047165e165455d40479202241c47f8f2b184234d459c8b2b00960104023804d0bee17d437b86f523be30e461981d104de132427d841b111a22543ee886f0f9e20b4100845b05460c7c1dd8d249f1708a404c866d0cd611cc02e82ed1d9e1a4410a882902b640bc7c5874b1ff31b0c48089071e56308469a8b39187a17dc2fa8f6f0dee1bd47a591df187230cc0e881d904de13c402887cb0f8e106c79a886d10ee205c3d285a70866116c10080bb01393e2e8478099045219ac336821500ba0bb405c8ecf0d2220a40ad902f142a31ec4808c2123a617d47c585191cf21544785817317b23a0c2c785c10cfe3fe45404f8b8d22285466081d918f624046138331135a258c4f8882902b62af454084310e0a1c5c3e58f8b0ede21343cd83e1071d423e04c82290cd619b410a805d05da02e476786911052056c81784730b8a) (ReplayFast.packedGroup 6 0x39c50482bb065206b4018812ca42f0ef418980ae9fcb36343be8a5b076e1cfc161834b1d2a0c2424f9011005502b60d680c1015a17443f88b4d025e06147f2521591361fcc41985daa4270a6437b4fc1804e008c0128fc09c53294c86587491a162bac3cc8ad115fa2b0454d896b136a27e48638af5160e4284725844b1a8a358422c84571066229c67d80551866039c59b81ed14da1cfc161857518e20c2c50c8e290622340a6b0cd4508b2230447a89171c3a170c3fc87cf1ac21f0a865c7491a16432c908c77f1d75432e865808301021d24685920f8eb601f2865c7491a16432c2e081950332066c6c38b49241b0b1c6f38fb313f602c24fbc73f05860c244fb830ea1971d248658d0a9e330c4c41f88a71dee387c17a8f190a6d32de05c82d0930f128465b8986a41728ec54291e38f0234c453f4f278e5e163a685cd0b150536260f18213847a08e413f82129acb17ac7934d0ba3c6342c51d8e1b1509342e53e837323c629d451d8a791aca48045408dbf1b121b0c6858bed03da039c64a8bf11151359653a8a7914de272449d83730b3a29549008a810d860ef43be8917114e33ec64a853708b23592900cf73150901de03b858e9bab0d5c6ea51ef8d221c8a8f1c9531505364e1a48d9298b71e0472d495394fa478c4a9859d14ea2a143c0876b0ade29c463c88a91672409462d8a80a04b1a7453f45e386ba178a6f4c2ab240124163c6835d056a24142e0819b1bd1254e53e89531f772a146968a7e98e31cfc7dd4c2d801236824a9d1e323462a146388953185a15d470cc7f514fd254e540857512a531c65408a850596383c8f78e19204a30b46388a7e9c331cfc6df834b1122482c6ae83db09be163c03b83091c3229fa905c19b033244cc18452098012231a903c3611b493eee3348fbaa18717ac34d90c2a40b3b7c336520389821442900c6650e4547fe15781e113c5478e1b98a828ff738d48d687c51cfa1fea8d6c695231f07642fb45ff8e7e17fa883c6a3220d419e0459066a0b3066c82c49b7874e26da68dc2c51a3502be17a80f901ee02ba674ce9119d1176e19485da998739246614b4b862e2d2a205c0150815178e3c885e29e2f3c5c0324e9786523a5a2ffcd550bfd436602f90d898c30b146305161857e46b2833c00f20cd189e3a286269fd71d147f5505980fe41627dfc2bf1f7d26de02f89b69c9716547254cf7879633da87cc19b21f1415e3a19056983f082c60f514b829a4582733c7451ccd435628c858e9a371d1468d4b898e822e2277cc7891df1318e1058c62a1a70f848f14b1785962c5a866c33b21a9390627190cc96371d0c58d49258bd224924a8c78912a115262a48e4083f71f143e18b1f03f61e724f1c35b13c541367a584349d7b1bf46b4c5cb07e5346606185950a5132b6045808d07e9305e3518ebc83f71b1c0fd861e971b1b1c49c861e8b870efc367877c8a1f1a6c60b437386e62a148d18a7f0a1e170c28e855d0fea29ec5408a7d14e629e453886c3200e1a442c4858b0ee6434c6564aa39cfa3462287cd2d0f02452c3b7876b1b1620a40b681710b1a179c2b784a10a1d170e8d18a8514fe170c1b98aa30feb17ac351860f231e18422e1c575150a29fc3fa8d2d23462a042e18a7d14f229d45378a0314aa1b0c2d08b8d1b19170e5428a7f06820af42e1858b0b12037c24f8cd305cd1fd65428a7f06e61fd42ba8c718bd61a8c30786110396107c6968a7314de280c51d80c10652235c4508839209a380a3fac575150a29fc69691a306e647bc53e8a8114f61b0c6b4834b0b8624ec4e48a73130a29e453a8a6f140628ec2d081ad01820ca47ee8d450b2a112422c8589176631c424a8031025e1fc43fa87ef1776309c59c8bb5003630cc3fc877d04ee3aba8fec5eb0d4608bc30851fb8e6e14848d5c02d00560c2a656ccad2355381e3b48e0719a537ce52389ff1be628e272bcacd142a427472b51f9897a1aea8fbca11140235966b2861ea3eb2bc45278a1515561f4451951a3a3462a128f9c77f23d547be53c8a7514de280c6b78a54a3db10bc53851eb8d5a1daa8f4c1e3047a08e41548212a3cf078c8b94d538bd6354a763c6c31d8d27be060831713dd12363c682b5091a1caa8a2c5e7228a16328f2c5eb0d36183c30890f31e45478e8bc831d13fd476634886f4a31f43cc4a0d15512821a328c6c73f06821d9a2f1c2b5047a3adc0f5841904ce37ba20bc2b50476084c146828b0e52178c20b517986260c5c502513595fa15842ba844a81bf02840b580dea12303046a64dcb8b423f72635cdcb027d1356850913c86e7011c54283730ebe0f621b9c047150a0dcc84887810ede31ac3b586a317ca05b40b88d7b0b1a13542f35091950a011c1b9918d185931860888fb6985b444c32b865f0cba2a0453e86c314ea287c5388a7914de114c27c82a10cdf2ca447886fc86e7011c54291350cde1e043b7876b06e609a46308d8b07661aec0b681710b1a179c2508c2d0a1d31863b78c6112c22da4260917901b932ae50f8a5514de29f48c78a80954729f4540895392a629ea337c047150a463453d80470cde19a48ec8a7d12a71b0c388895314e210bc27c8cab14e9254e4a989e115462e645624711953a2ac455a8d210e2119be8ec86eb226a011c542866f0aba15bc812ca7b14fa35a63758a7314fe)) (q (ReplayFast.packedGroup 6 0x239c34c415f88b21fe42e189c7163e3b7c4b78e7c815b02b448b8d8d0efa2bbc53183b70e7e0b0c1a58e9506120c1c24f889322fa3e9a056cac71c9627944d0895715da20fc453882d192a14dc073845908ae485c531873f05860d2c1848575076e283c3be8329035a3f742be891d0b26134c3da83f280ef12a486580ad15262a2c547893f1312273454b8ea10b4201dc51081d7022e230447a89171c3a1df4138869502fe030c2ca8d190ba222840af82cc82ff075c2d08d4508ae11643e287cb0f8621341c7817f163e47c40fa827511b223840e48c271dc21e720bfc18302fe325445488ad16721f3481842719a1a1bd437b88cb11a609c414e8c4f1792325468c81831e69045e2d08d4508ae1164467889b114e33ec8d68f610ff6346464a91f11eae1f1c58f80f50f4901de0568a8b1526432c54b84a9151e3a842d08d4508ae11648da89cd127e38a43a48d0b042a045c46088f5122e38743be8a95076e15d450280c110120b5c37b86950f9621341c7837514ae1cfc161834b1d2a2244184849f00ed0b5e13882d70f4520262ca81a90ba10b5e0ec91ad049a2354166c83905ad045e4e6893f114e33ec64a8c3301ce2cdc0f6871114ad02b625490cb1c52045c4a589d9132a2b245628acd0d8602b427c90070d221a4c34a83e7119e321c16643e7918223d437e829906ce169c2d28b1f2392134a1b3c91711ea23041f385d2859b10bc27c88cf113620cc43e8b79185e120c0e8844d0a4e165473e87730f861eec1c4879d1d4a00d2056d0cb022e2b3456486c3158a12a471487491a160b3442c88f5122e02b45658a27064e0a8464c86fd14ba0b0c40483b71ad21df2056cac5153e0b3448b892b0b4a085447a88c110b22b3456486c3132a276450881ab0b2a0e342ea857514160ca41b380ac94232b142d285a7159a2b243618e8b132a27644a584d30dfa1bdc2e586951e6a15d41df8a0b06520fca495cacd15921b0c3a48d0b1b1a1df45658a5d076e0b0c404ce9507d7127c808890e859b2b344ec894b119e207441991ad059a289c19381d705423d8411291c70f8a1eec6818036859b2a7c10a8575158a27644a592151415045e254811707d6256c4d28ae30b42392c4958a2f05420b3440488c111ea284470e8cb30d961b245e24809885e075c81a42cd945e0a840eb83270b42392c4f489a512b60b3442c88c11c3a284436586c9178a17dc46588d311aa313c5e48c19104620e41128809006e030423b801b1d5d2026517832713d226944ad87b90f761f3c3e281a5071620225e2c6950dda26bc50ec1a50ba5284648b88f5054216843fc877d0dfa33541df86951e690b3615081d7064e233c40e88331ec20b3411280c1006e39d43dd492b95c6168472589a512b6085449584f91422230447a89171c3a174c0d283e70d961b244d7829f0d2a32ca1f3c77d07ce1bf2508c42f119e226c43e88a711ae14ac2418f47017600d43dc879d03a22de2495cae30b421d246858aa70aea284466780f101ce29947988f4e87d71d24685899f022e12a43a48d0b1f8224ac50e85a10d86392c4f983eb118245746b04a1d97f62f1461e43eb919e207461e83eb137a0c9c7b643eb99f630cc0f688a7192a039c41f85a10d86351422b8459242e0fac90a8a1d13fa1cfc161834d06150fae19382a103ae233c44d881d10660b343fd822501820faa495c4a9022e3f043a48d0b1256330c46085a10d86392c4f9915d12863582661c8cf10fa229c67d8c3d11d62e3c6618c95187230cc073845703da2cdc3888a589987114c617492b8952045c7e08749198623042ba85a10d86392c8ae8d610f5a333c4954f7998422eec3fd40ad86521bd437b85c7053202b27a7c2c306961c44184828b005a35e61ea875a999f2d347bc8538998711cc3a48d0b119e229c61e85750b42325436180e7114e33ec5c782150c3a187c0f68711198639246f58f6e998733ec90a91f68e231cfc1618cce822f12a471490cb0e92342c57c909d022e28cc0eb871118f240145bc4711864e2b9c84e8e4b13e2258c57c871110b2230448b8aff13261df4661888511d212bc25a8cc69987075c1938d0d1af2232c46988d50716313c5e48823107214dc71a8d030c361f141f5908093270edc1b282c31d2a127c808800a8e23075c19389f112c6233c44d881d106620fc4538cfb0bf238d41668c951bae10a406080e7242e39d450a8a690f760d3439f82c3006e0c2c0f69080822f432c2548ae7213a392c57c89f112c6085438888591182245c57f811721362aac29b842f1ce222944548c21177621fc2fa8b7911ae11fc1298f4e822f432c84e8af90b8626b44b18ae71c521d246858473022e1df43668575142a06b44c98f110716330a08bc3b706ca1cfc161834b1d2a0c241838575093e45f408b8fa7840a1d6a388c21513e2258c4538c79155648542ba8a148953432c71487491a162ac455c894713aa264455a8a89156e2af42d086c30e2211cc90c8a250ffa0c9c1508fa70d2a12a442c88f5122e1bf43fc85c31e6a06ac82944a98d863e9c34a869305420c9c467881d19f617e42548c391bae106c219886510da1f3c02883c1071a30a27d3cfa71a19486655e86c30b422a244ea89470cd22aec7f289170fe620fc67d8c391bae30cc22b81ed242e296c39f82c306960c1c185857507a6) (ReplayFast.packedGroup 6 0x342c2d0877d149a0ef42f5857503ea28e2138d1f3213a1df44c98afe844b0efc1f9403982ae00e20afc4f902bd00e60568077042a02f448b88f511821d246858039023e09c444b8b7b189e3d9c11242718e92342c03b80ad017a230447a891700720d8487185a10efa0edc13888a91672187c0f6892b059b1cfc161830684eb15d455742718b42170c3fc811f0be23d9c13888df11021e9c64a853708b2115c3e487d30fda21a407d80bb1dbe14ac2c9843484e33d9c08f8215044b438c2d08c950ff214dc72485c308b201c43e4861f102e1fb4100800101f5057e26986fc824342846c64039842a057c0608329035a048444b88a116f6313c3eb8839047e3d9c7738b4d025e03ac01c87b90f3a187c0e38d028243057c0d68329018208542f88121115222b459c87d7047e12a20afc5a10efa284c1de85eb03ea2802090cbfb042a17c409080c1065206b464088d70b26107c1128d9102be237c60c812f011200e43e087bb19de39f42e391652139057e0d68329018208542f8823f0f8210d4097886d0fe2203c613815f04e21cfc161834b0c3e07b4388830700560f4c6bc42719ece27142d0857d0b861eaa112d1f303bb031c581415f8652370c63a8d0307160772090c5a11b1a089205ec0ad00ee1d24685889b114e33ec05e8a8f131224fc51e85f1047e168464a8c79150e04845108f5702be320446b80eb05990486543812102bf15d4502412181ce03c41388a56817b02b403b87491a1602f40af88a7148e168463c8a3f126625f44e085f10fca286c090857513fd048667d8f570542229c2d0853708ae116463c8c95103a226c0d6833301d615f413a89bf1c8e088c090852a8fcb229c52385a118f228fc64a80e719f615d41388df28953320446b812f0b261f02112ca01192a1cfc161834b01ce0c241e983d50eb622ba0afc15f03931d244cf8d0a82bf02b405e88a700ee072468f85f1101a057c4538f6711362fec68c8cfb047e21f440e882d05ae12a43d3832705423d5c2c987e5006e2ccc29540378f721f0c01b81d304491f9667d88330be208fc21a886d12de01423d3c57511d512a667d82d71eae0a8419388a71ece226c5fd881d0be2149c76f823f09521f943ce87a7008a06943dc87ed006e03ec1118edd137d20b644d8bfb19f620fc1898dc3084226f4416480d914e3d9c44d8bfb19f61fcc0608329035a32045a688d7025e164c075823f1a3e1f047ab8e4682bf226c4538f6717f626e44fe85a102bd07264538d1f0e92342c03b80ad101a0d8467d88a711f61cfc161857523f62fdc64a919d01ce072247dc077015a1d24685880d11f624ae2ba8a5891f7226c5fd8cfb10fa370c2ba88eb105b16841de8f18901b085467d88a70fe6226c2f8880d01820ca40d68c8111ae04bc2c9823f1a3e1f0601c87c10869203644d8bfb19f6229c41f89b90b42325429b80e708b2115c90b827114011f963ce88651c8e413427b8d1d11f512a62f88e471eae0b5e2ba8a22847f115c30e41c983da1c4205ec077047e1d24685899f114e01dc0e480bc818f195c6b240bd815a229c7b3889b17f6031c67d87f300ee17c405e91f3142a42dc7e8909d146632040758c7919de3d5c166c5931c8d02f644d8b07229e195c05e423f949e47cc52940c780ee031c45381c9839247cc84e8c790aea2aaa0e4c8a70aea1352063c0770e92342c0e491f3018d072667d88a70fe6395c7e880e704e1031e32f889b160e453c05ec41f1aca2c0a056c0770e92342c55c80ad017a216447a89170d862a2405680c7144a0a8437e91a50aea2ad45448a2505421bf427b8cd5148217c4731838b0391031e55a80c7158102f603b8ab9015a1b0c05e40c78b423f9455d40bd80ee1d246858ab9015a20cc7638a9d1582197455a85a119f62a2452085f1017a289419382a11eae031c2ba8ab50b422a244ea8947141206b411f838b04ea07261c681c884eb13dc69b8f10847f3a941fa8855176a2ca43fc85c3138d031e66a88f115762ed42f586a31b1a1df43078a5b076e10ec77f40bd80ee1d246858ab9015a3b1c54e8ac1148215d45448ab5141206b419485a119f61fcc2f880bd018e08fc0e48c9701ce03c452d827199161c420e4c9d5128e072211fc2cd1e21031e69e8abb04e2215205eca89156a28240d683291d8e2a7432e88330fe6031c1c68c97017a08fc07882d9025e0a4c52d81cb006232c2063cab50b422a244ea8947141206b413a80c70716014445a859b0ba20b3655d88bd04e32ed47f240c7956a2a242d08a09035a09d419482150be208fc14f80c70e7e09c213ac4f71e2237ac37a4271842a2ad42d08a890be2031c161834b11222fdc55d423f8dee35041fa41f5a2560d2c44840c793aa251c3d487e50f962034453883f1066296c189805705a6077477681fd018e047c64840ad957a47cc56040778e92342c8658077138225f44998a4b148629045238a3d1492293c76a85a11a8a02b44608e151ac102b622b8459126627044538cfb192a30cc07381ed166e28e439f82c30e220c2c50d898323e23d5c2be91bc80ef432c71487491a1612a403b8aed12ae26844f28ac715222b8484a8f0515e202b4516815f122e36343be8aef14c60edc161823f1d29057e1508e4b113620cc4538cfb0a6e3d5c0af8919123634d446286f71c3a25bc0e4c7cb02ff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d2468582bf07260b9c57a90a114da431c225857501be28645928cd7076e229c6db439786a60afc1c982e7079245645f642d793f229b41cb8a1884eb09d401c87492076342a13ac03715822bac01c87491a162bf45298af512d642844fc8b0713e62abc16b8a6d04ea0e5e66b88a5115a309c3eb8b4a85af1cfc1e4834717fe0b3407381ed00aa350c619403780721d246859113006e374c1c981e5072e195c5c18eeb0f1a1cb467b848d22c20b5c0aa86af097e1c8403e86e8891b079428788f90f7227aa1cbc03922261d2468580371ba607941a982bf07260b9c5818393057e02dc8e6863f079a0f2c4f581f98942435c2c74037807200dc88987491a162c0c32b91130bd6143c063869b0c2207e48f289710e223d7480b88f883f31e3432b82b5091a39ac39540378072444c581803922262b0401c9113006e2bf205bc5eb0d4a127c2e690d722a100de01c911315d61d2468580b714da431c58389b513f242844b58a53006e28dc8cc81f8853b3ed46624037862a07dc604861f1a8e351407880f911b2237c4708b3908b22eec46288231232346470e8ff70f9e00dc14e87c283f300e488987491a16197c0fc8cc5072e053488f41f98bd618440f08d870b9a3d7403291cd1bba05341e689eb094240e42c840b78bd61cfc1a38f1f00562ffa01cc0b7159602dc01c87491a162b444878521091d02de05b8b03016e07e42f787491a1600e41cf80b7057e1eb42908155202e1ce48b091c504b21db43ac82e48f5b02dc47247a595c644445734499a25e1df205bc03909323dcc3a48d0b016e23e416f8dbf09321d2468580391ee602dc47c875b05be066c6af901085bf055439985df0fe2164205bc039093207e43a48d0b057e1e943d680b7101a14840aa875b101e20c443682df21f23452436cefb10d3127c808486395fa2a6c51b8c9914d902de3a48d0b007212643d682bf0f4a0d5c05b880d0a421d6c3dc90a51df61a7c24f91a88f73055429082bf1062218c1708de70f71218e0aa85210162046c17d483181960404058480d807212647b988f88f5b1b5c121908482432a6c0908a6c893307e43a48d0b00721eb43968733091e1e6424c880c905b379c1ee42df82aa0afc71282df093e02c408d8590901f47440f48265202d12665608dd5101e15e2247c2bf073e20b42478dfb005a01ec03c802b093120b662586a91e2d1eb60fc87ac901f44d457a480da0b646423d6c7491a1600e415f87a50f5a203440782e505d60d6406f83851a2a090c3d3480f9c4a0e6c24f88f90a4205543f2859120724542406c7491a160afc40681e923a2099c132911906fd20363a48d0b057e077c47c852102aa1f943dc90390b8245446f387f1893e38923f2cb6d0d7d1ee62908fa08f5b0afc3d2839f1a621ee410882e506b21d6406f87ad0e711ee615f87a50f7207a413391191bf51ee61cf82bf06ae077c17388631896037c3548f170f5b300486887a7a1f20f723d2c73f1e3e00b45bf47118d5e367237dc14d22350b5e7128065029a45820fcc1f90e92342c01c81f5160507e63a48d0b007207d415f85eb03f20b5c34d8715232a42cc71283dd1bce1a6617d807885af00e43a48d0b057e07d40fc82d714d917362f586a5093e345a1f5c65f06ae38fa1f4c2bf1c4a3bec17381e501aa019216bcafd1536431c8508121122e229c66b84d504eb15d450c42718d4a223a0fcc5eb06821cfc6a98f1f112207e432b869b1f5643720fcc73f0f322f3462141f5993a07261cf80ad98962f940a691c480ef185401f8610807300e4568803900ee1d246858acb1c060fac7a6403980ee02b401c8a4b15261d2468581c915fa1b048f9912f0bd61a8c343849f1eb107265718afd23e62be40e485a11c9627a44d2895b21c60ef418989171232246c48e889b106620fc4538d35118a1ed477b8e1f05ea14dc70e8ecb01ee1f1c13881f905321e940fa841b0a4d09c64f4895b0f8e14dc4d289af1e6a11546c885cf0f4a07d41f48b468393299479882c303922bda0fac3ed07e60e242e686fb0ee507267cd8bf680731d2468580770072072454d87491a1601dc01c81c90d82431c8508657160637942f580c70d36143c38a89eb088201e4290912b14da15d46958a1883931b048f9912f0bd61a8c0e486870d1243cc1208834807301dc3a48d0b00722a6c54785a1152a07246a38a8683931a8c2f5865d0c1e10ec7ac40398072072205ecfb3048d00e605e891700ee00e48718a4d147217ac39f8f1f117100e60ab80ad007202f448b80770e92342c13890e3122e09d40fa85a10efa2c0c5838a6d14320edc2f5869b0e2a333c07389f683eb245c47a88c103ea23d47b78917118221642d087f90b8638741b38e4b12d628dc4da8a1909e2134c79a838b12e509c601c80bd122e02b403b87491a1609c4871891711ea230442c874903ea0b5c2d088f51ede230442c8e4b0d320ca40d68ccf0ba63c4401187ad01de13c426986f720460fd234cc91711ea27f45008cd50efa0d9c161869114260edc2758e950876475216bc943131a288c503832719aa0a842d087f90b8606b437e8e4b1a7a3cd20facf6f0be2047c16b832719aa0a842d087f90b86387437e8e4b09e23f0403887cf11ce1a64024896f106200da01cc03903ea055c51f44a987720a641f941f5807202f448b80770e92) (q (ReplayFast.packedGroup 6 0x2de00c8749016e05be4a9920a816f006438e878f0b8a228c26080190e3a1e3c4518b0300321c743c780b71eba09d415f8dd306a636e467b81e505720b9c032816f083109d638e863f0f3e02dc7ae85eb0e5e1cc413a90f30b0e0e1412086048f3f006438e878f114617ac31f85730f3e160c8d0479f816e3d742f585b1202209d48a880e10b0a33140de81748e3b1c74581871d00321e043b7876b1e9a12f487b471d8e3a00642e284c10eb31e04153471d8e3a1cfc00c87590c7e16748728917114e44f21dac4a51f660ed238ec0190eb21c7458147598f023d2238ec01918b636048cf4663858600ac82a463f803200de17d803711f1181633f88348bdf184c133860e89832b0487f8afc876b01841da40378f021dbc3b588a307463d342608b690bce465c2b981c0803300dc53f80191a5a00dc54245df858e055400480b1038605cc6ac45cd92be26a44f68b3489ab255c4d089e5166900de26a80371605073e01791ae806f00dc2ae81ce8a1f15841bdcda11116231c4498b3b115e1f4445c41cf89aa006401b81cf0b6e16e41bd44d5a076006222fca5314da2864225c3171a050e5e1ae878d0cca1d9a1bdc9eb07960dea0e7c03721ea00641e482c3068e00dc302873d23550396155820504750066072801914fd039600c80e508be2a1200cc44b0031070e0e7838480330394908801916050446395872105060ada00cc0370222070c1cb873d01ca484400c85b70b72218c47c89eb0d82090c80b8e250d3e127c34543978e7a0afc1a082df98c246aa0e1c0e524222c0c08880e5006e070c16f8dc501ca0b7c01b81c302220e5c1becac115ea2abc21790a285bf1dfc1534111806e15740728665242200dc39e811106ae1584581803d0a3a0afc1be873880330afc28e873905be01f403d807900310df647c8f8302aa0b7c5f485b900e627ac155823a822304441be80e524222b0401b856124222bac375896b1432294c57a8a9b14da2abc4fc84d501820ef421785930b2a3a5c1c588e90f3d13564b58a1914a62bd454d8a6d155e27e4060842f035a0ef46a68c0f1d2e2274279838b071a2d5c47485f48223039426a803702222c0a26ac77f1f890df601b855d06f91236060812e86fb00dc07291f31606070e39e851d0bd6031c34d90f306fa163a072c48d03860394655448d806e157424644bfa2fe0bd2247d0f122921df2246c48d01ca29fc0728a7901ca12fc1b98215038616745398a8114fa123c53744bf8cbe1fd2247c6c314e229ec52a842f09f236341b39007123621f43498695118a120c83385d28387070c246c0e515090dc64e982ba8387039453f80370aba03941b9859d006e070c1b8856114f62a0453c8a6f14e2287c6ad8a0286e300dc07283730b7216dc39e834b0a8e47741858305058a01ec1ed41c38e7a14746a985eb0d461fd4303861506e220d2072c1c301ca2c0a109c34b1b4903960e180e5006e15742b082130b3a0e5448d88c5152a2b948178e610ba5084e109803681cb00dc16180e503861c7214ec2c307a62d720fac31305e9039614e873503ea070c01b856111ca055428e82fb202216dc2a384a501620184072439b818220ea1cad09309310a7601b851d0e7a1ce40e182c711c9084e2ae90f4838700dc39e851d03860afc5fb8739091e23e47c1815505be2fa42dc912d00123e4c12190171c4a0e6c24f87e50d15070e01b851d03862ae45448abd15821b0c2b08213144a0a7464c880514b50b5e141823a84d309a41da42cd84d21f920e1c1c3006e0b5c1ca8aeb15ea2a6c57e8a5312d627e44da8b07232228dc8638327072e286406082cd155e112e2ae8036872f0b0c39e810b069a3eda1cac29d0aba0e5214ec2a70e6a0e5c0aa829d17d20e1477485de872f1cd439e800b005a222c48688ab00fa00ac03d807912621d8c1859142872b158439e851d0e7220143d291f5058e3d44445890d115624c464c42d7838600dc2b0821315d62bd454d8afd14a625ac4fc89b5160e286486380c106520b342ae8aae859b13e480386930d2a0f9c44d883303e1084e10982a78e161daa109c0370aba084a14ec8691e99084e01b81c3042600f422287630e6a044414e815517d2144c15390170bbe0e0449189110b72420c11a42a79e9a1da48ea429d805a01ec3af82ba842704443af87630aba00f4109892303d6017c3559123054e380425091bb0475044639e82c3069646ac302815502220f545f480730615070e0e180370a3a1cf48cf42758bd60a7468b41c3816e040e3518f5880731cbc3b34037806e00e45688d2d159500de01c82750d6a2b04081803906a61d2468582bf07260b9c13a878d19ee374c01b86b503860b5c1c280df0aea0b3216bcda923a1070e1a982bf07261ad40e182cd95ea310455741c386a60afc1c982e71ba615d433180df17160e14396872f03864742081c03904ea1ad40818afc83871e3415a866506ba24144c38fa10b16018c02f86a1072a054c38a872b0832274c28689db0385040e13a80390d6a2b043a48d0b133e09d4081803700721ad43c68a5315ea25ac85082d70aea2abc26a842f114a428c6a38c21056a199436091ef0be9040e3a48d0b00720b0c1e4873f068e0c24166878d1f8a2e6c107866300f6040c2bc427584ea00e43a48d0b1c362bf41cb803904ea386c01b8ac106a6) (ReplayFast.packedGroup 6 0xe4c8e8838484eb00640e082ab076a34b420484dd0c8a09d44f58d2d0c8a09d4329873b2262137c2738b1d12ee083434789ab0fca0f24161834706ee0df226ec73b059a083c245c5430b81102600c83751a5a1cec2d883790ca6191432882750ae613021bcc5b106f2083c2d8848b08d90ed61b982ab80321cec0e082ab0c960b34908841706ea0ed43698e7f04c22d0c0a684dd0811136e54d83bd14d9126e29b8a5c88130de42458ec8876b0aac9088b02859b138c273863685570aac00c873b08120ed4166875f054d0b3600c873b081201d2155cd8700320dd415581c109361914581827513d6054c26d807884eb118436f82430d1e161c16682748937126c15581c100321cec58184e90b82083c1bc8f83005d13a600c837503821cec0a984dd873a136e0cc819b241902f605e83868937006415581c10e7616cc107837908da2c0c245c243007200ba236c5b300120e7213fc28304fe18e2130c2410d421a220e0c01904c207021ffc6350e4907061ff91bf03810ace52680c114250aae00c873b081201f20e0c2b30556070220bc52107390de6107807316e218e2155c2b305560de400c4411851e1b921bcc73b08120ed41bc873721a200ac03a802d00f234b415383dd0ec20c2a1bcc73b0e720de42c544098a424532155c2ab05f6006404b83ff85f6006432583b58e760e76016802f0c790df63aa841086eb0afc5b94373a0762c0a176d0a115a229b450c837514a50aae8df801905f6025c15542b98c7a18dc14686e485570aac0e0c2b905f60702164c73b0ca6081c31e41c18382006215cc2fb00321cec34c898f0dbe27aa155c2ab0567098400c42ab80321cec17d828100e908ce2d08232850f122c11d428185021cdc74a86a9093e1dcc8d3858c85031ce47d08b670d561dca130c2fb012d08ce62890e2841f18f44eb863683831cec03a418d89c2137431b416f8c72139431e41199c06183c01bc43b1e99006600c800d0b5e00dc1b9400d803215bc00641159f260ae41ee40e1a1a2163a063cd290dc502de03d8039858e3122006c0190e9205bc00c80b70f16063400682bf1ba60e4c1a982e700720f240638573007a037c1c291d10cca0702063c3931ba62e0c2b981e50e5e037c8b0858f21e6031a01cc393164a104c0df80de801b063405b80191e8600341e683c9079600e408a837c807300643c586570ae600f40e080e10a0616c408c84e10072136c35881bd046503860708c2c8233140c2d8872907fe179a070ce3b1fe248240498ef51d6241bc07880c1062e00cc0fb883a801b02dc00c8f43031a03842b98119022a003208cc2ad00321e2c32b8c37013e06f43588dee81c302dc00c8f43031a038408c8115041e0df208cc0190f163bac32b8573007a07048f286e90a0616c42708039186e136c7ae8de10d6100e63c585e70b12102401c40e1816e00647a1818d01c20464581811511c646242b987350e6e095c4c386990981083e39f82c3068e083c18341198032038408a8f430f1615cc5cd825705f6098408c8daf0982140c394872105661af424d846c84c3095c34c84c10a06198c39042578b6216cc26041158cca178c2b9803c81c300643c58eeb0cae15cc01e81c123ca038428482570e46045415981e684af14247ae86b10e3606f40a6892702e904562208d7c81c31c8435786b11eba06f40a681750bce104c8e080e1022a36142d885de83831e2c1ae8416831b02dc00c8f43031a18fc00c80b70f1609840c68f4303820a0414382571606238c7128275a02e01ea12bcded0e463894447901700be095a0e0cb030486070464282ec83832cc40a6907d00f506361558275016e00647a1878b076a0704130905b031a1c2434c8548831b006405b82750556098482d8f43076a07040c685090a061a641ee8009216623920c6c78b031a152212bc2671aad06363c5818d02a60afc12b8d15070e1c9c1ce8949232d06360c682c888db11b42744663a1b22cc21dac5b10b6627aa0e0c0b700321e2c130918d0f4e006405b878b04c215cc8c682ab0d3207041da4261816e00647a1827505560984006cac115ea2abc5298a37001a2862260ce3b20de43f49048c2d001a3bd2130c5730031095e15b825704c20dfa155c0b700323d0c3c586650ae600f426085b10b6627ac155866306ae08ec2eb828d0e51198e05b80191e8615cc26085b10b6627ac01e8275055616cc2d886650f16175c394872b13ae08dc302c26703d5130626086048c7f1b5c5814605803202dc3c585731f8a3d0c34c83dd13d6070628181c085730a043944275816e00647a182750b6616c44f58b030d3617ac38a427584ea02dc00c878b0d320ae404185030a930f742b981c18bce451c0e0858b02e237c215cc019016e1a6413a8f43057215cc1da84c185f601ea1dac0911fe248240498eb11c76272c83742b980320ae432b878b0ae600f44f582ab186e0ed40a68d7a876b0aac32b86b100ca37a40f089d7046d0ae63c580c721e611042848573228909d605b865700323d0c3c5873f0ae6084c8c6876723ca09d42d885b321b60f4c1da8663057235242ef43b58a92461a15cc2c30e7e198c0aa83b5202109d600c80b70f161cfc10985730cae1a6413a80830a064004270914484eb006405b86990cae1e2c39f8213231a479413a83d321b509d639f82fb0cc5))) (q (ReplayFast.packedGroup 6 0x457453f839915762b945338aef1596458c7fb8cd701f245a41bb8a4d06a20afc6f38c5d0b8202cc26380170a5210bc2ca86ae86ef38744af83191a320ddc34a87c50b9a1ffc771437797a217340ec8cbe85732bfc533859d00ba0ddc15c874d120e23fc4848d3510fe2ed459588c514fe3fdc84b8ae50d222f442444549990a3002244d0970d2227b44d485330a4618641f085551426406c58f87d300e2201c439882b0aa22b945548e61076a174c37f8e7703520a8c027859a8573299c1f082b906ef0c9418c8a7f142642ac52642b98e9a23fc4848bb5189e231453f909715ca2b2c3488bd10e3a3fdc8b48ae51352047c2b58aa91cc215220f9cf4914fd0176580805d0b3a236c1ca405d95fe2c0c02e8a7e839316dc3a084650571017602e83771e921e6c2e285af03922c0402e859d161e1d3448088ff12162eec5da8b2b189e1ed455d89a913da299c54a9093121e2b2c5268489132e387c3608ef703da14dc804844903e618ec3248a3086ef4074838405d95fe2c0c5778b0100ba21b42d985b10b5e171430c859d157626a44f68a67152a3e8c849890f15961d2c86d86c10d921b2c48088ff12162eec5958c4f09121ed480485390a6e03e422482f30fa607cc40a8a3104060ddc0e388e3999a2aa2436c86d14fd1bc60d286f1191d21b63cd859d0ede0e7c3cd876f0712241455d89a913da2c045338fa315de293443688cc80bb29fc4718b030a32176402e846d0ede39e47a6856716d23c52482ca67120a243e5808a95121b44145db8d8c920b299c5778a95077a2c047d191051202242c61087b5208e17d247dc38920e9238e581879b0a320174236876f1cf23d345b4858f20223c2c2aa8b48918f0c7450b48b98d42269c39148af83ca1842384cc2513a61c22455d0271f6212cc25a8ba2914b19247d5489194062df451d488f94420ce450243bb9d260eea0f9c2a103e63cfc1f9488b8c3a2ebc882486d81722f4a434c6531991218e2f486430c6d20ee00481ce906b2eec6138cb70a4d1f8636387e09063172c37e480f94ba0c64521480d94d20c6452747f19d8a32ba3f3c259048d1e9e22c87a68fcb3dbc5fd86f70dea409c26947e183fe187a3dccf350df9151e15e85468f5b08248304547820e151a29dc027004614ec4ca47a78b3e14da3d2c02700462e444ca479fa0ce120a3c6c42f002d1d6e556842f15e51d562f48d128e5728fc6178a488e3b168c74e471b863e2c4a0edc7e703b51c665d9905e8e2b19142f4820e8e133bd45e5906e8dd3008c6b546bd8bda194c14346078d46305c30386148d5f1d2c47f8c4f0a7203dc07c8cd71ece14dc58f87d30fc221cc062845d19de005a274c4f9089e32cc27485d286ef19541bb4699955619be63f8af08ccb469455e448b8ede122c3b546638e3209f434440e5869200ec072465793823db44de463f962e2c3c5284629a2a633c44ff45ef9b66103a2f1c6470bd217ba2ebc56b0bad068e0d18f348bbf34e46698e88895712c425585ce8bbb146421c84bd170e163a2ebc5190b163c2c73c45858d563b5a2a4cf1b1e5d151e19f83088a872bb45528bf9158d143e5f280650ee6099430844e9834a134a158c2b1047a099c39244dd86aa38fa260cba50905122e6cb8f7688db338c3b744418bd21ce4163839c881306d46a543b596022b946888aa886ef081c31d437383560fba1b8c20905750bb60d68a0285af0dc44eb82d6855b114c27c866e800f146402e876f000e35c429841cd88a607dc19080f1039a328a144c2c116e50a1e36f8eb484eb2ddc73681e700c6110212bc2090696279c6cc41c1964e25ea08aca7514aa335c50140b7805e00b403d839d0c7617b4372409f86ae0a1a01cc019038209d42f6803902a6066c1bc4039855a00e405b92110032070404f85b711f200241e99056813f36fc3ad8b488073006405b864b04ea1ccc0e0873b0072027c3c6839717161d9c1af811504ae16dc2a385de84af17046df8579041a3b4a08ac5e916921574287409f807202dc00c864b04ea17b439a81c1012e055417680830db636fc2a1863b00e60a2201cc019016e192c13a85e903821cec3c5856f0ae600e41cb8b8b013e095a01cc019038202dc32585d70f1616c408a8373001200e413e8c6686e7006404b8274816f02dc00c82750bda0dca05bc01904ea070405b8629012e0ddc1da85b7202a346a1dac01904ea0ab404b81c11b7e1d6a1bbc019016e09d404b81550bda1cd417681c3003209d404b85ed16063d34808875f16d10bb61ee80bc855b07042d8801904ea1cd404b81550012070c00c82750bda2c0c3c08f4d05572da480840b783820aac05b84e3091502de00c82750bda070405b8083241d0aae00c82750bda07042d785b10ade11a405bc0b700e6104431d40b7816e3b2431d807b05130a1401c40b79e1a0a2405b42758382006439d82ab04ea192c908878d17160ab42d985b906ee1cdc5cd87671bce0d7c1c482ec86ef07041bb82ac85db0bb4560437980fe01e416380bc855b0aac00c82750c961e3439d81c1059a083c24582cd08da027e36d82ad18ce37b42ee809e84eb09d48db837886fb301c67f4379838209d41bbc2ab03360ed403c82c72312127c7894275855607041da82750a4214745a485850e6e006439d85b10f1e0de45f186450ca243442b984c11ba6) (q (ReplayFast.packedGroup 6 0x2456568891b14310dd648a83b506ea2b7a48dca9b1ade29b21bac1dd076a2a144bf8519012e0dd248ac64b076a0af488e825690c7064c1ed44d795be00e454244178e66105a0f7c03915bd03a601981ad0fe620fc43e812d03de12047468e7701d2106c71b4469a40200e49088ade85131cec325878b19922e2c2ac856f10c611a426b80830511218e325873b1cfe218a488c9b31585218e7b58b0287d7297c1de8a8c85131b64800427f8d361ab458141dd8bd2192c39d839d05820fac1448911231a218c13f85690ade121472981dc84ff135c234827f041a05ba0eec73b0c9617a41ce82c107d624448c6886318860a242bc848503b909fe13f8c6690c717a474d886292231dfc32585e90e760e741608d870e710a2632585e90e760e7428f8288828b0b040a290ee920b3ecc4fd8380831305c40c481c48bbb3d342ee838090e70d9454b8a4f03ea29a2436d13700c91c363498ce68d63079403246af84122e222eec2c705b913fe0e582d888a311342288b20890f106c22d44638bee1bdc04a824b042e202a204cd310ee60ea43cd43ff8e76194c3b343f98bda194c12b42b1a1c214aa09cc23b04720abc0f5410180ca2f946ce402d80760d6c4828131056a41e44f189d3036a00b4133825904ca078420c87870ad6376c0808635090e0ac2080c4950e1a040473f8b0282031cb4867402d807604c415a835b20f2278c09c8065005a0d6c064810082730184031850703d610ec35883ff092904c61ad803b026224ac09c8655120a102403283f9056a41e423189d3036a04fc065892288c7141c27f86d909861c921fcc56b07f224ac2048065026204e401d835b0caa24142b885dd0582032c080800910da374423184ff0e32130c439823b12220e4c235891b007604e432a835b120a1774065810100120fe4357491186b6177406582c105cd21ce20282e68bbb0fe447c44098272195448a413982720fe6211835b1e7a317209cc35b027202cc47c82c110e504e62af85710aea04e42248b0915a21d2c47f8c4f214214da09cc92b081204e41fc80cb00f90fe649584090272020c2b5857502620d6c01d8dd11222249c2ee881117ba0af41fc82e6925704c41ad80d503723742204c13100760d6c0da813f00fe15ac2ba8911124e278c40882e107a21022493c91105260ad45608b090e962bf448380171a6a107c24a8b0709d6431c37e481186b600ec5c041398abe15ac2b8857506b600ec09c80cb0012204437082a91222170411d89d7124e141c39284c30929249e56f871905f6334209cc57502722b7c02389eb026200ec1ad813f055201cc17089e2827300ec1ad813910222b7c2b8855f0b8215ac2ba803b008e248c4f5871921a21622491c35b056a00b44ed491b8d162c0a48ac1df055e278a488c04715bd243e66c874a920b081c154823a89ff118c27f8494826304c41ad802b05823174439c59f05cd21b6886843b177d20467fc866123d11ee66278c9480e7020c03f82a9047601cc20746e1874a41a403246af8dba2c0a2eec35b0e6209ac62e859f87262a12080c101036a374205ac331016a0b522a4c5e90c8e183a297c1cb0bf112963b182e689130ea43c1876c88ab1e043b543b58e7624521bbc2bf05ce3bec06d826700c90a460e3826f0496080c40882a284db1c1429541c98406204c40b87a100e2167c22a8536826f14bc0b58f0b1052474a056c5e91c1102667e582d280bb2c0457f813700ba026477c8b0281332c0c136813700ba299c2ce80ad01320ea43a588ff1656313c53f8db9155228c419181c9225e354457b40998b3a02b43a58901120e23fc5dd8d35176a2cac6278a7f1fee0e6455d895f13522b945268aa9063207248978499078a346484b86910dea1bdc04c8f34839316742f48647039236fc5658f0d0a6e112431b863b0e6207b46f382f30b820edc1c0815500f902b61f08291075202b453f429188e61d2c48488c511fe2cac5da89071a6a29fc7fb8abb13522b945268e61076a39c418c85d30b2a0ae414890970d921a440d785cd0dfe09340c742b982f605e417a426d960609b409b429189f21d2c4838d350dea29fc348909684db146453f909717ca1adc0a68e83094a163a09bcb011606017415c826d15fe2bbc148804707c216748978abb12be26a44f68ae514ce29fc57b874b073235441bb8901120e23fc5188acb18422eec69a8b39176a16e42db87e10c3e126486d81ed076e0f141548489149a0d3c15f8c01081e08ec62e81371b65122674591ad1a321e8c3dc4291a25e1b842ce895f13da299c57b8d5114620ddc56585b90b6e436c154829107521d2c3b989070d2234d42a88be68523293418c874d17e6241c0f68a7f1a6a0f2c84b82910d2209745f385dd0d750dde3a58bb11b8e241c22c8457166e2fc215cc05d0f12228c53f409d8f120272136c05d05722bfc577861906ee16dc2dc826d14fe436c1e5854884db18641bb85b70b720f842ce8abb14ce29fc86d8a4d0e960e6448089071212308469a88c509121dcc572874b1212231447f8b2b1202309c5dd8a4d063209b44f689a912be1a445e886af0fff157c50946af9a06030480d81d910123aba2fec9bb146112261368ae513da257c5548e61076a10bc73885951b8217f437f8e8504961e8a1bbc3e10b3a1d2c48088ff12122eec5da8c4f118a) (ReplayFast.packedGroup 6 0x27aa014c9bf21b5007e0048139001602dc47e81c111fe2ed4014802f184a274c00f90db127a024c36180a70b3a221c43a8f51017237ec8b38fa081730f6c004802f13a624f404986c3014e1674381877310521aac37d401f801204e405b88fd038223fc5da8901184e02e404b91b90052024410a802f10a6247c00f8c2513a61b0437286e7014e17b43a18b1b110e167438488931ea221d4195830f0e0644943b985190d220eec6d0413981720f7c7ce40b7838223fc5958bb5120e2ce405c8f9d005202dc049813921be0f7e00482ce827302441de809723720c7c0048853003e1b0c05382f5030a222c30f84cf0a6a07fc3ec40b78052070447f8bb5027202dc86d800905de17b4157c98f0e620a0643a89e30d523c3a11bc009014e221c2ce89f31f4102de17783dd016e002436086250c561b9405388870b3a0a0443a40b7801200bc4e9863b016e1b04372872f0e62029c443859d1bf6272a09cc009005e274c11b90da8173025c8dc874b02721b042e28029001227ac6ae887521b60f7c17783dd01721cb4397873113e62cf44f18fa1210e170205cc8ff165604e43bb80290122025c8dc83df063e0bcc17790db001221d41578c4f176a00bc4e9893121be08dc0238093130e186c05c853713563fc21efd0db001221d409c8777012e00a404882af1aba27ac48587b51212231436085c5005e274c47e8f51127a024c02386c321be1a741bd91ab06220d2471d81ad07e60b8c2e9437b8e5a1cbc3a289f30b823e82157c775027327ac014805d014e245c60a81c0814f024461289d3001235743be83b7077a21d486d88fd1ea23a548b3830f00c21aa424f872d2352406202ec0090b3a16847f888750a3a20ec398874507ba23e4443896d21b500a600488e5012e46e40048ef500520c6409c88fc805300244438029073227aa014c0090052221c43a80a721b6025c8dc874f11fe2ed409c8eb11656002402e8b550efa3fc447c859d0a3a0dea02ec139012e00241db88f9039e3a5402e814d2031073e3548772814f04e47588777012e46e43a788ff165600245aa8ff111f21ad44d3800a80533bd404b91b90e9e04e475880091202309c0148c2513a638ec053835b07120b4416981cb016608d4202813e827300248279176814f002447c80a71c760d6c77a88750e16025c01489d3039e30d4443837f0702452c157824700ca380c4148139008e195401f851323a9073e004870b1f3a025c8dc874f11fe2ed41db81cf0b4e1df436090db0d6a275c00541cf85de0f7c1db800910ea1c2c7ce809723721d3c47f8bb521b623b43be859d0b423fc428e81cf1f421cb43a089f30d6a1b9a476c70b21b6025c8dc874f11fe2cac1798e3b06b6002443a8c4f1202309c4298029003e274c36087751bea268c038899311da14dc30d86d113af275c49849a3801200a44e986cd0d92024c83c90de932737d417982f5042a3aa43e980010136205416a8203039618640238238855f0abc12c8234814f38ec1ad800910ea025c8dc874f1202309c05389a31326053400488f92032436a053c0972372002401489d311f2436c16e8b6f1b4210040538235008e195432481cb2412333444949939c760d6c0048875012e45dc4d189eb00bb0e0c39b86b5132601746d1877293271cdc2c5470b801223e486d88870f120e643858770892f0ad43338d9e846f193c24b41c1812e1d2c8dc40a7801200a44e9823b046e0c441a7835b03963bd46818e3a812f025c7ce800911f2436c3ac8886812f07042e285c10012029c04b920913261cec32880b69327002447c887521b6221c00c87158a320dee2c28fa0812f07047f88009014e002c04b897f0125025e004837b1b421cec04b88f905ba400c43a437b8012148c4c941c1801200bc39e85530aba15842ac89fd13ee27ec38a865306f63f240e049f78aa627da4fec5530eca27de4fb80090e7a029c05b49fb8aa627da053c9fb0012029a4fdc0091327264c43a48e5926a27aa053c8e511f2029c4ef48e58efe27aa167c785059e23924fbc01913bd278e004888707ba23e474a887493af1cb400488f9110e21d44f989e313ad27ce02f82411c01278e39785451f41275e39780090b82272e7d08874938f1e1c68749bf8e621cb41db8b3d048226fc032849f0d0e1aa44f549bf8e620edc0308e9513d526ae28e81ce817317142e080090172154c4c9c039110d02e600488930b8a17040488eb1077a16748dc831f132636843a788ff176a35743be80b9134f24c43618741012502e62ce831f0e9e23fc5da90db165632ec4808bbb1c6a0ef43be8df51212231470a890b0f6a309c610800911f2214c48f801f21be1a746258ef51d961f0c3e288e90fba209c2fa8cc1012a26ec10182a501721b346478eae932700248dc8eb101220c7c2e285c1077a214c48f859d0a4615548648e3b1212242c0d68ce5118a1ed41f983ef1e22059c2cd824d1ddd261e0488eb1077a00246ae877d21b61b0447c8de50205260e27683bd07de0fcc12684a909f2174c55185d492ff114c6908c38922b159448a8aea92ef146456f4973966e18824a9c2bd1c7d24ae05f8528924f40a47f74923841219243a085e91a360e7248dc7310e5a0d3c71f44a3869e476a1dad02f15290dd6251868685130ed426b83b505122bac1ba85530ada192c39d83b51716)))) (q (q (ReplayFast.packedGroup 6 0x139c2e046d58f062f82358c6b105c91afe3c78bde8d77191408187f48d3f1a140e144e192ba13843444685858e01e2312c6d50dae00220a3c1471e2502b616680ac816b31ec4808c2701821a5400b80c1066202142f980b505b2059c7ea461b8d8a3f6437a44278f42109c3e2460b857e0e122ffc6dd1b35177e7858380832f0f4c80640ff8102020c1ed409f851215d433482bd1fde3ff410480ff032e077c1ed9037051e027c31d454196463ef2231d1ad0d2a118a29ac2c7173d146e717851a84271cfc109452198422eec902451f9b2e1db228dca45151a2b4c7ee8a0c8a1713e400540d181a201e2284c39906fd137617d8078894b15843b285530c8a1cf415e8c9f1f6e182c2a085fe88471e4434242d7857601fc16b44218a3601e20c5c18b02e90b3628f8078841f0b34107405f8196017a20ac73105c90e9e36e82678dbe002202fc34f00ea017c37084bd069e099c173426b879a0022133c2bf1a9e2b7a02fc06100be0e9c06a907b0d7d01d603a82670d521aac03e8fcc84cf0d3c03a826707521084173826b0e6e1052210c0750197032c03c44159ae61ce2160c15d14fd099e39a81458846317203acc45084210543c480750caa160208dc52100f101d63c4878708420ea420a834f0d2201d439787310e861d04135891b05ca037c0e582670582163c2c584bd23f236fc26f811b00ca00240a2871e85832b745fa8e2f058223fc62785f7158e283c66b8a62858317dc16040a38a9a11942c0407587520d3c03a80a31e760b9a160d0bd0e9d028e03a8dff105101d603a8787075210541a780a31ae617a471f40a39b2e028c35d4075882a1aa43c383a9069e01d462e80df238a29fa03ac735058201d2210c73b0ca6104e3c18bde836f1e240db8ce10825105603e83f70986034e03c80d30a3614c2202c2e700f7034c03cc07900f50fde1a78e27074a21b203ec2c11f9101ee03e807b00110f7e15f8a7687bb14c428b857e873b1b4c2f6869f0e4a12e4343437b8d3e1424390436b9eba0f3420a43598e86082432782ae85bb075c18a8d031772321a167c6db0db20022157c5ed1f0d0a0619f8ef084b7362c221425586aa00ec33084dd1b121cc4160839c846f1d043d6892304122c6c5b8819722660c2a0e0c023004a056617b8980827b0d6c60141118cc230ea067cbeb10fe3374705847e81231bbc1fa405d8ade11d43c0876f07120a9c048883717920174538409198ea2df452b405d885e235a014c01914ed007e1cf82bf18b20174088802900ba007c09e80df019e02440ac4029873e00a47018158805301740a4802882b30afc1cf838522c20974625413d857e0e7c496813980c6177a088c0d30949029e6b78a5e812f1df43618ada8127099c0f440919052312a02ec07d00f601e404b402997ca312a00fc2bf073e0d6417380d51d8200e4625882915b1002e0d685d4801327ac004800b012224d477a801f20de00a444981d7012e46e472f8901184e30841978853123e00be5eb85f70d020b540b1825502b1002e00590fd005300a404990db0bda007c004888710ea327430381e70742380a005d0db0012274c61280290126044404b91b9003e41bc19a813912161ed447f8bb5120e34d44808bbb07c2214c48f813d241207046d0802f014e017443a8f9d0aae3fc480485a9046e1b4c0058cd51f5222ac4428f64846f00a404985ed001208dc397898e805f0024014809321b617b44e983e1005e1b0449e82ae8383436c01480930bda00244e983e1005e0b740e086c1127a0a0209ec5f121b600a404985ed0012274c04b801f07c200bc239813d1b420b740e086c1127a18ec33a869d0d0e21d424f89e28383436c04b91b9003e41bc19a813911fe2ed41f08009014e221c2ce871510e904f623980972372007c83790db066a04e447f8bb5120e34d44808bbb07c200a4049800910a6247c217813d0d821b4c053800b16a6017466a86930d2a111c67c413d812e007c2f890db0052024c2f6800913a60f84017893d0c76263c1ee86750e621a74344868710ea127c1fb8e9504b504e604b874f2371044644383b7077a23f47a88743061d00a60048c2513a6186409c81c111fa04441db88871ea20c3c43a813d00ba3e7447c82cf0dce00a209ec13d012e46e400f906f0272024419a875311fe2ed405389ea827b1ddc088c009038223f404b91b9003e41bc09c8091066a1d4c47f8bb50c3230944e990db11f221d44438f5102223fc43a2851d061e3edc41d859d0efa1b0436190df0d3a2374625849f0b0e0dac7a68385027a04ec120917a8223025c8dc801f20de04e404883350ea623fc62789071672044463c877517f104460048533003e41bc04b91b90272024419a87530382221c7a8887511f223fc5da90db11fa30944e9920902223e742e085a10efa1b04361837b21be0c3c34e87030ee5073e25585268223186404b800910ea011c44388f9003e04e486d81cf0d3a1e142858771074204420e7c00911f2025c8dc801f20de04e404883350ea6242c3da89071a6a002c3618e69204633520e0c0972372007c837813901220cd43a988ff1656108209cc01f20de025c8dc800911f224d477a832f0ea2241c47f8b39165604e47588d010eee2d4209cc00910ea436c47c88870732073c8f040b98d4617ac79240b78c9217a431e401f803e) (q (ReplayFast.packedGroup 6 0x231462984830a72067c01880e7027e1c7434880e121711c763b9876b08061e6a378c51901ae4504414849f22b5123e53c8a8514fe475c1de877d07c21c7451d8a79150a29dc53f86bd05de2a042478ff70bda226453d86f10e9a240461091ad12161ed436483bd127627244c288531026205c3d0904701e605e48e584269133181c70181cb07122332429c6c3077a1d3448088ff1216308459587b51976411c04a89bb04051c7653c8a8514ee29fc35e82ef127627244c28f6b08ea2a045379149091e36342f686c10d923cac34880e1105229ec0ad874d197e240448388ff1216308469a8b2b0f6a17d425f8cbb0fd2107c04a901f14e63f5421880f319d11af618f844588ea29ba1ebcc4f0e3903761048743058a0c3a01aca77150a29fc5388a7b085e148c06e8a3b088a2a0c00c873b10a63a1450f86530d7a105c1eb803514f10f5e3c0916d07ae16cc6ae403594f628ec53888531d46076449d89c90b2600d2429ca7b1276272434886930d2a115453c80359cfa1eec01a444594e229ec2178447088a17d227ac4f50905111653d86930d2a214a06eca7714fe2a145388a7b085e148c375893b139234c444c86910d261a5422280dd0b8a1e0467c8447150522665388c7f14f500d65388a7b085e341c0a48a7114fe29ec21787730bf20e2451d852300321cec2f68a6f14e213e453d842f127627244c290e903ae194c35e84170e720a1c4ac91490d123a5c36080351d320f9a429ca71139224ec67c84f914ee17143e287bb14fe2a1453d842f0a461bac3a5890710fe120c5bc85f50d22111406e8a3b03ae457c01a40dd9a72474c030849f01b91fc603e82ea884f17dc2fa81d1084d1ece1508c8f1d8a1fc43e7870d1acd1bc658790768dcb06c42858a2a83f7477c0fd4463809e118a04fc569013d1a9e162905c8d4b0c4c42946638506198a1bcc14f06f11a6e15e86e4832f0b0c0cb4281857a0a020a4cd2d000d01e60a48078829f053c03c40c9819201e2066c0cd00f105560aa8078814b029403c40a1814201e2162c2c500f102ae05580788cff02cc00b45cf95b62b5c5698aa10d8632d228ac6c31a010a1e3a18f1f00f1021e143808682df05bc16b41578d862bac5688157155d117e4a38bfb0f661d2a0a5c14b00f109c644c874e81c303843518a8481c3038401c85650a29038626e845f0b6616c4662814d0012038434282430d4a1a7c7ae908d032e160c2d782710d4616745298b09162e02c456880e71efd145626e8cc5029a145222fc2710d461a6c26e8cc5029a2c1c5758b0908be2b0428ac5190b1e3a0c33f8685070e2fdc0cd85450b81117e4fc89b514a625ac2ce815b0d4e23f453683190e9e240447f89091216309c5da8b2b118a1ed47fb85cf0b26117c1de838b1b1a30fc73e86f1163d117e4fc896b02b62a6c22f82510a29117e5298a6d0632117c45782d48b9f17442e782b909e23cd41c58251089606ba47ec14d11f91a9e2ce814d0d4e29b447ec1f911f91a9e4fc89b512d6056c18c86a7031e1d3c54d8a191202309c16988af816622ba47ec14d0586065c00483d5070e19fc47cd01100f11a9e195874f12161ed447f8b2b176a240461383bd00ae3fdc70f8c3f07de3b2c0e381a51d5909c6662814d0d4e09c433f88f90236164247cc6a7198a05343528e25057e070c6f388f9001109c62f5827119e523e62f590d720721a9478b44ff8ee6185c1c484fe810f002436e808687870f0c6fa877c91db1cb439a8fb691cb035486648dd81b24332457c1b91e5922ae06c9108914b1fd400343638c8a390c39d92070c8a15b4621836289971cec26548938592001a448c1ab0ba5222e63684011ff9221e167863a85f7194c1a582fa8c6b18d45008a390652295a1d9c6530696157401e82fb8f2631b412f81ea85c3280c53c8a55058f35bc53a40dd8a26385c04080dc855705cc13282e10765001e56c8a7f00722c0c00387810aa601e428c8155058e0bec7418dbf0b8233d405e400780721dbc2b68f4d0556001a43ac36107fd214e1de8c28906f1b2c8b2475f8efe2b7a35dc78115bd197e164875f1cb50b2605485530bd61a8c3078c170fea43cc00f8f2281530b240544635a1a645e451e40a98152154c01442c981520b242f5855300322b62164c73d059114d660b8ad881531cf42f480a9059314d403c40a98bd21cf436a865f0aa61dfc31a8e5505920b342ae87f51e1a153403c80a91b6a29da31ac55914f21dfc2a9873d0cbe158423285e916ee072c0f1863508ce34ec01e82d706220d2c53987f50d76280c6818a3a8d772a542328837183243b46138857118a1dfc5398a81139226145388a55140606b44c1463588ca154c2f4865f00f218d435d873d0a6a29fa41dcb6f14fd209600f8a76816302c403c477f904a1dfc75d9024821b29544488a728057043401548258efe1daa3d0c9c9130a01c23b2c741057a32340858d83183d1c4632c87108e3f286c7198e310e3e28a450f8a371252055441247378e9630ac629471f8792287a38ac5ed1fe5068e2e881a30b9d1c2e1d4851f8f121dc21d8c3b10a3d1aee6f286ba8e13168452142638bd20d5c0f188a5047a098c0f18fe8831b25040c6895c8e07197c66446fb859a2012373c6eb0cca3ec2372c0d5067e0b9a370c6b9115d0d8e2f4873b0ece0d8c2ba82748db7) (ReplayFast.packedGroup 6 0x10bc3298a1f006a13e467f8e8d140616840b7c56114e9051e014873b0362051c0f88bde828f034c5398147140605bc53a910f006a00a430c89c9130a28ec06083171902225c4508b2b189e1f5c41c82f71f223b7409584770896071c3e982191f3107c614381b082df15740f88a7b0362051c50180d314e600a439d8a71045e28ec16e8a1f06ba05ba117c0290e76104c54241f1836200a439d855d150a104c36a80290bd2034c13a41b1950a29bc0a38a030362102453a41b18aba051c2ac8a79036229bc8d18a81140600d4538850b11921ed4460889b05de034c53991491eb629fc50f865f06ae29ec8488a3a8363051c5018a6f063a0bbc8d18a81006a00a439d87670f0229e48a481ad05c21574538803d0a162304464883f0f6a3d6c1f98a1f05262f0c11d416fa0862a120a3c5610ae629e48d18a8101a629cc01a8a750aea29c40a384f914f610bc074c527177603a20a3c0d3114a2a12074c8bf198d034e8d180d30aca29e2069ca810ada03a450f802901a619147dd8a6f140600d439d856914e2142c06788c281d300a406985e90c8a3eec537856d14061cec542877f0152159453a8a791ade29542b482090f5a0d2c01e816e81a72a140748fbb14de15b4501855314ea159453c8d6f14aa15a41a5803d01d200a47dd8a6f01a60ffc3c0814705f62952074c0d3143e43a4542877f01d22a044648fbb14de15b450180350aca15a41178a7881d3208c2b68a031f7629bc3bf8a81036207c2069c56d150a478c074835314de034c52a8a03053629e2074ca0301a600a41448569150229c42b284bf07fe287c074883b150912fe2b280d314aa051c53782878f062a12074ca55064229e427c80290c3224ec4c28a6f229235bc7ad828701d22162069c07b00520d042b4856d007a280c0698289057a00d439d82e721d609942b284bf0ca621a47fe8c6d111640da25fca71150229e427c81cb04ca107c50f81e91d1a10fc441887f074a208c46186e514dd123e03d8530806b017401a429b9ade0a6a01ac03514e600a439d8a8514ee146400385ed0e72052453782c5028e2952164c2c91cb1051e53c856d028d0a1e53c85a509f215b42a98a0314ea06b47fa88b0806b00a449d89c9130a148c16385930b2a2a1453b877f000e05245408a6f050e29c427c842514f600d446588d31842233c46288f308aa29d4222815f09da06b42b08a02888b169c50e415f89f2134c0af86ff0d96111222acc4f09f216847fa853706ce174c27486cb034a11163e7870c884b19143fa42878aea00a4003855d0b8a052453782e10bda0a1a206c2c507f1033e19980330bd22fac0678e5d036104de3618136881335bc163c05d14f10a7e03d8ff8845f142c5384029a34600a45408a8514ee08bc14dc55314e908be53e802907b21e0453c897f03e315a453841478aa60b1c5014137864e324a02eca8514fe11d402e8a7708aa2a0c09b8785007e1dcc0a38a3b03e229ec2f5822f0c0d07c653b805d08ea115454181370f0a00fc3b98147147634e424f8a7303e234bc20f842f098a141453841478596362c0a341378ed6017623a86a314f629bc53b805d15061e042b983d90ede34c45018a73071228ec194856f23da227a02eca6f00ba29dc3518a7b0d3a1aa44148691007e29cc0f881371476334c15e869b14060cdc65f8b7518ed04de195813680bb20a40ad86a314f61a7434885c514aa017454186bd150229bc3a68901184217d448587b511fe2cac5da89071a6a32fc52a89c9130a452401f848f097e1fa45398185026610c4674405d94de1a8c53d869d15021a443c0876f1a620e2451d914914ee273c2b28a1f14e6006402e8875140507c60f88bf51d9d07c649d89c90b8a1d2c4808c2103e2111c2fc85f504a633e20f8c74b120e34d420f842f053628ec0f8832b08890a6e538893b139217147b58475150229bc53b829b02b620a4634429b99f2166434a829f11661bfc37b8861053507c6542874f12022eec6138099184224ec4e485c514ee29fc0f88a7b077604dc67c81d91ffe1a0209bc74f120229fc61381f114f62eec04c89c9130a14a47558d2f106a1c141c48cc10d221dc408d85d9177a04da1ddcecf1a7d07c62f586071b76380a04cc0c30131051e5398137950a29dc22a8a831a7228ec53f878914de0cac09b8a7b0f0a2a043a68901184e3a4c61091ad1776171449d89c9130a0eec34981f119f2332c41a41378bd6181c70181cb084900fe53f8a77150a146401f8a79028e1dac09b84090bd6181c21f85d91f1510263b983890ed611d453785190b2e4504206849f065610222cbc5191bb217645de440d816645045e9849f081334e451d41378a3239e42ec85670bc204dc2c5414788ea29bc28c869101c21aac4148a7b028e159c50183370e9a240461085f5083e39e459781730bb21dba01fca77150a146449d89c914fe1d242e286f1007e39e40599141093e2ecc09b8bd90b3a456c34880e110521e8453d815b02e6407c660876f1476165c3a58bd30f36076448483e1118a0e3c255840c807f29fc3a4841f0f4210243b9876b007e1c7451d859707121e6c5eb8961080e072c21c843f007a08f487447a18d22038463e8a7a8de3171453b8a850a322a0453f87490de214c42b5841f14e215543a584f914ea240448388ff12121684610887f189e))) (q (q (ReplayFast.packedGroup 6 0x7944f885f1042a0234047865717d6207442d88f5195a408c37f4091848a2734048833906460cbc4dc89c5138223941d49018812307944f885f1042a0234047874d120e242c69a8beb0f6a1bfc7b786570d220242122c74903ca27c42f880ab0bda0854046808907c20cd43a683a5120e0e2469a8beb1ede195c75982230d82072c0f686390e621d0c20a82eb01960da20f2c0ab042a1dfc4fa81e50f0e273419a80ab011a0224045874d120e242c5f587b504460fcc0f683bd055e1d0c4e241e58bda1b4c34e86890d0e1c8c39088b904fa12e415b8961138d02ae0f280ab13e907964fc8245066a0ce4191832f139a26e44e289c101964332055c9f9048a079405585ed05d2270424489c5057a1ce408d89dc89130854190831b137227344db882909110ba64fc8245064e05244e64245848a27d432589f101560854046808b05d2195c4108beb103a231442d88f513f234b44e689c90eb21822174c24513ea192c4f8808d01120ba40f6822310422fac40e88c510b623d44fc808d011634b469889cd0f0218261f98f6f0ef64572174c24513ea19444e8864b13e217b4044808f05d2208440e888111ea12042248ed90d823dba174c24513ea010c022806700d201ac02080ab09aa3acc30486510396192c4f8863105d21d8469889f88c6327442f6808d0112022c04780b30c623e14240842f0be611244ea8ed90ada1b044dc86f9175204ba318c0b30112022c43d888317761f5c09789b901b240ac4ea42458e9a241c5f580ab042a195c75981cb048a1824175847d871211f2304c2bf139111f61d289cd075227e21d2c74d182632b2122c0b31d66022405582150cae010c022806700d201ac02084d501161d44480890918422eec60c812f137203644ea8177011a023c63f89d10c9a1c744f841e581560854046808f0e5e1cec3a1874113ea27144ec832303ca274432689f10e9a241c4858d3517d61ed47b786ff0cae1a444fc80918ee6022c1c483a9012227320f2c32300860114033806900d6010426a82150112023c3a8890712122fac43f8c190cae120c20f842f13aa14c404580b301b201644dc40ab8c8a190c32389f513a202ac3a189c506460912055c0ab0c8627c432289f50bda023404481e513820cbc3a889071a6a2fac11181ed128a3dba0f2c6450c8e274432182450c8a27d419c81e5137109164f889f50bda0234044808f0ea2241c69a8beb10fe3acc24181cb083e311c30a41e5815619144fa8311066a0c8c4e689c5057a18246c1847d0c5e082c065800905d20b9c0f28393074a091424e868a88fb17b4320900b061502ae32389d10c8a27d432185ed0c6218cc4e4847d1382112470988a5066a0ce419180ab139a26e482889c488fb11244fa85ed065e27c44fa808d0112023c3a689071a6a2fac43f86ff1d6611f43488ea6914b0224047874f174a120244fc5ed18611bce37985d091330f348ab488b869e22ea382c5eb01c21c1461d4887829a11da43ac7810ecd0f6615383d888d31cec234879910d121862298c4f1b2901de2f5807690a7196c7e9465f8bd6197a41dc5a113b11eb6483887f1f091e863a5890117763b7c6978d191fa91e4e0aa83848f0b054c5ad40a38e82028a32ec5eb0cba01da0cecde703391c763a58bab0dfd1c1632380468de3108406c85308dcb036c5f2443388ba399421946d58a4a0b4a35ec49f0d5246a2355c11b02e602c232fc2c5225119760f0806502962f620f7c11b02aa163c87d8476807300e454281ef007319743038039000e13862f58c170d4625c430784e10d19181e00f8028879f1a1439c403390423ce40194375883e207a1b8c1ad066604b2183c341057a0f3a077c6c1000e0dd431b40eb81de03ac5904283860e31b414183708bc3032c05843539aee283465e8a8c80670ccc01981ad09f23064440812f1d1a02cc65243078e761e4c1a98209069631b439a830704be40da2cbc73500f625ea158cc2117760ac42fc44bf8a3244ac26e8155032e163c741800921f2357a256c6451ca108be39e85ed00fa36d210cc219045d11de23b81c30b16163c26f800888ef054c5af444b989e3fb2213c65518d909ce6fc838284971bd437f824b04e61e8a212c65517f9104e2298a8688131a542fb405380c61adc0294039807200a21ffc07d0e710f3e5b980a512f50ece50680c115650d4e3298bfc85c30cfc7e142dd8c9e082431d42c787aa221a14dc5b90b6e0022144c349050f042c1628fbc84eb001c58041f1879e0f4400441b18e5a393a0b7c9e7060d054602784b5095a109c7428150828f1b345d3413d837e1e4409e40d380522a0c18f8a6f05de00a45418319064a3c0451d8131140500d629485271dbe3f5a014ca850052051c52a816f0aea280c0698a73006a15bc53c8a77000e0524537811b0e2a157415e8a751b9628ea0b7c05d0052051c52a81f10ac206c40b7822f924e0eca0b7ca71036229ec53c816f143d08661a58236836306c454241f194e2468c54080d314e600d40148a7500ba29e42d08cff1182226c293842f14fe29ec2128a84836300a432280d31c3105be8d18a8101a629cc01a842f09f2149c44e8bbb10fe22fc7468cc702de280a0a3c0d314e600a40a3865114e2191453d842f006a149c1638029028e19148d18a810ca2034c539889d177622fc43f8a7114f6) (ReplayFast.packedGroup 6 0x88c10382611eba01940de89e1098227647fd868500f20f340d9810f033906f63c881bd0e520dac28141e58da602444de864f0e82276417484c1139a27244f082b50f220dec7ae911703c90b7602f874d11fe2cac16e877700be049c4e289130445121606d90888447088c4f084890909140e2818008892f37dc3be447d8e663962111c4c104450abe298843f19a61fc2111c2af13a2017c044808f0e9e241c43f8f03092e16744ec822313ba14742c591850a990abe15789f108fa1b0416e447d812226f423e89e90caa088c035806900ce011402080430c6218e2157c04300d60114034804100ce02444de847d13d2195411182af0b9911f623e848485d3049c4e2805f05d112164e68127138a0ef433e447d80be023404784850cad108e15a86bc8447088c4e441e583ca26e2111c47d076e19f44e683cb079a0024093874904461d1c31988f513ba18f4046808f0dfe1a4458e89ec844719f44e6872d00be02444de806b00d2019c022804100861d044d782230ea627c448482b5118a27b431282610cbe16d428190bf08462cc232fc72f0cbd1af61ad89da8cbf45742ce8fa113b918ce60a863288fb11f402f86bd0cbe273235ec9f90e620e641c0815513b9088e02f82228cfb017c32fc7af125d195e4f886c3175a1d3223ec47d121218ca325c07900c9079609389c500be022404581e488fb231409389c50116023c1de89cd08fa27842e9877b00be02340478751120e34d437e863d93e2121635a89f888fb049c4e283bd139a27e420bc7891145049e32b89c913f23d0c4f0847d139a105c4e0805f012226f4046808901161d3c24b8909121616742d08c190f6a276465683f30e8a0e241db89f913920b0c1c08e671e1626e4096812f01ce03044ea85170a621dcc39c854d090a049a260c5a1092d11f64fc86b50cad105e04889bd00d601a403380450082010c23e8417139a04c44e8863d09aa13044ea90ab139118f60448091137a0cf423e8417139a04c44e88633120e21fc0478483083e0af46dc8ca714fd105e23e841713c2017c319808d0116023c484890b118a1ed42e983f3076e0a0441d463380be1d3a318c5ed0b99130602f8089011e10bc260875088fb26e415e8091137a0cf402f808901161d444848c19025e02cc173805f08f904f63fb812c80bf04f44f0808b011e017c31889d880bf02444de805f139a0c7c4e2833713720cac4e08c8d059a0814140813d13c2022c047874b121223142e989dd0b3a1374431858a8c1316842e981f78c7a230a02fc091137a07dc4f889f90c96271418c8325138226e41d482dd0d8627a402f877287a3078c25c41f7827a27840fb89c1066226e418c89c513f21e1c1e884978116023c30443d180d601a403380450082023c021859d0b420f444ec89dd13aa1d14085851d12ca15342af84d5089227443d88d0887a3168479b41f7812226f4188813d03ee26e419289c513f20ad486683a90f0e30d420c83d11f0107de4e48091137a04c44e8806b00d2019c0228041008636e485584d503ee275209ec13d138a0c7c4e68489891227b216ec08d011e18ca09ec311011a023c09e89b906620cdc4e089cd05ba125c4f8863397de1bf224bc091137a197c4fc42dd812226f431989f10d82125c4e882bd011201ac0348067008a010404780430e96241c43f8f850902107c22482dd11d627b465384d5085e153c4ea465f8f220ad41d48ca9037a25a438546338f6218ca09ec13d0caf27c4325c74b120e18f669a887f1ede18ce3608091137a022404786c313da27a410487430bda19045fe84490caa12044e8413d882e270419589cd012226f409e83c91391105e2b380cb012226f4035806900ce011402080431ff213542b889d513a207de3a5842f0f5902460fb89d9082e27d4045808f01222784318c5a10c1334142e9409180ce01a4021806b008201142e6841713ea024419a89cd091311d44fc41f7882e27d4048833913720cd44e68323138a0c4433e89c8812302440fb89f885930b0c799409180ce01a4021806b0082011404889af082e27d44f882238d863ebc7b741f7882e27d45c2841713ea12244e082c900ce01a4021806b0082011404889af011a022420b89f5044607dc4e282bd1d66072c04582e505d60cfc05989b9183a1d4a25cc2bd075242c2244c21505961224483890b17d61ed432b86ad09721e1c4e68ccb195912e67a489c88913105c3a689f4882f024420b80198032277220bc9f913ba001c28c841713ca272470185eb0d7a3d3220bc06700d2010c0358041008a02444d789f90efe27c43618f6f11ea207446782150be209144e086571a1a0c9c4e486911bc6273220ac75900510e960608c5e812301ac0348067008a010402180910b990da66a083f285d30ef449742c987120ea41d289cc812302444fc41e581e204b2055c5ed0da61a22048c09113ca17b405586a303ca312c15bcc170d46183c4a084bb1a71079610a80ab012227942f686a30c1e305c27089710d1a12ec4e48685220e3a520c6c1e50e7617b4351860f182e007c8fe818c83cb1a8c60b85ed09c225c434486df03ca083408d865e83cb1cec2f686a30c1e18f424282c8812302ac2f6809113ea1cec0a489cd03ca0c9c18d89c1138a0af439c841713b9079604889f503ca091600f89c883cb02444fa8149139a)) (q (ReplayFast.packedGroup 6 0x2cac0ee898d033a37244c0419d88ca19541a190290a81043e0678979011e26940ce88ff1656313c087853b068608da0cec08f134a17a404589b1028625d4067897918f61d3c4be8311064a06f20a1c19d019e25e404589b1011e2694012802311fe2cac627853b03ca0a240a1898883cb2644483887f011e2694067897911fe313c29d855f131a07744d08b2b06b608dc08741dd8042009c766410f9302043c0e0419d811606720dec9531301043e0678979011626c418c89851b7225f2067c08b13621e9404589b1011e2694067832306720cbc19a898112ea25f44c487651331033e04589b10e9a264404789a5004a0084483890917d6306411081cb019e2604087897d1ee205244ba81bd131233744d68f1d136906f604789a50e8240cc4c241498042008c7be410f930a033c4c08021004a241c5f582210396242460c8023021e0a044ba812b016608444da410f811e26943a083d307aa00242339029059a15342db8998819f009447f8b2b03c9027e04581491361022e067899d0116313c0878091811a2652045c091131a15bc0878995133a16840458989011e2694048898d0ca21cec0138537115a21144da9043173a0c440e0408b8fde02444c6809f1302033c4ce808b0042008c0d6831d0259027e048898d0ade06f41f087ef011e2694048898d0042008c4ce81dd12fa15d41a0897506e225e4234801f013d07760de89910fde02444c68023169a022a0dec0910ad22632067c0910ade2632048c0cf021e265404885a1037902460678091037b15944ce4091804e043c4ca80230a7a22a443f809108e63c22067c10f132a0084013899103ba033c4ba81f713120d7c0de41f78122033c4ba81f70ae626720fbc6eb011e26940678975021e0f841b189950042009c2e284f903ee11ec20f84ad0f32081e35189a883ef008c3dc8878837b023c4d286450e76410c4da40cf88e6043c04789a5023e00f40678311037a191426585790f161e3c4c48333065225e4131897c837b081c4d040cf821e26544c884730042009c0678989037a07760fb89a0837b047c4c8810f132a023c4d2873b0c8a06f44be86bf0af1033e239811f007a043c4ca8991011e269439d83e1040e268432281bd12fa077413189ad12f2033c4548f66837b008401180c1025606f43f74207821e26544c88021004e07de217847f10f206f66278f66821f00840118027021e26842ae898d0ac225d40fb8989037a25e42a98991085e11fc44187d706e215644ce41bd83ee15844ba808f134a06f439d80250042008c434821912fa154c4c08635073626420fbc08f134a06f45f1856112ea023c4d2855d131a043c4d089790ab2154c4ce89910fa225f44d4822f1331079601182f6837b15844da877f135a023c4d2855d0f0626240de899d0042008c4ba81ad1e12220c3eb8371025a25e418e8219130106f63c089b4821f023c4d286450aba224c4da408fa3be023c4d088df11023f044ca810f0042009c2ae898d0aa63b344c8408f91c221144118fc1132a043c39e808f0c3200940108023037a25f4381897903ca08840e581590ac21cf41a08553193d07960478fc1132a043c2b089750e7a1c0c4bc831106421d9c2528980837b238442288df18323f044ca810f0e7a023c0de899103ca26040e08311062a36944bc41e5821e023c7e089950042008c2b0821312ea25e4060832c837b043c7e08553132904f60108023035a04f20a4c473029106ce5d082f6833b1d2c4d841498f623c22047c08f021f043c4d841439302049e1de85bc811f3f044ca8025004e049c4d0808f135a30cc4da88df0f0222044ce855313221574617898c824f26d40a1897d024e25e40128021004e1dfc3c189ad13121b0c193862316d633720a1c9b5003e2612093cfc1132a02a44da410f804a009c6d64091935a023e3bf89b4811b168401180270a7d022e2ba897481131d4466c8f6680d7046c0a580b080d30af419e8fef22b20b9a033c7870d3a1db43bf83991505017e3338fd2808b2b6c3bf8adc8087460424d404185860fe2007c019001e008459a401993f2017c4fa8043003215b44dc40198032276402f89f513ba010c00383d90f0227842d08149139a1dfc4f88d6f22ba07dc4e240198082017c4fa85530031010e020805f003227d2020c9f900be27d402082451381010602f89f50efe023404889bd0ca61cec43a9043008627544e689e113e2022c047804106520c4c4dc89c50ac218244ec4043939a278404889bd00be27d4329856d0aa615a44dc89d9007a35bc14189c4808302444de805f13ea0234329873b2086273443a89e10116023c02089d90b42174c46088c9114e1ed464a8537125e039c22483bd0a822712020c091137a017c4fa808900d601a403380450116010402180a90aba158426a89d1137210bc0608f851cf604ba046c091137a017c4fa808d0112022c188835706c20d741a589c1137227344e283bd07e621643f9883f0dc627642a9848d13a9017e021804500ce01a403580410b9a272402f89cd05ba27c44fc8399138d017e021804500ce01a4035804100be088c0f6810f135e2fcc360812702860b744f8874d12161ed4656867d13920e241db8c230d3a27e2087c2dd13e2017c3a6890b0f6a242460c81e5021e0ba44e6410f939202444de864f056a0e7473f86d30bda) (ReplayFast.packedGroup 6 0x253c0f28ad486e3043c0434021801a2b7a00cc02100321e821b5c0191c710546010801902a103ae010801901d5092e00c824a806b0064010803482bf008400c815e86c70064010845486bf006401087b286af008400c88508673006423140b58042006405a432d80321c32193c021003214820d1c02103450c96010801908a100be00c802e8643008400c898285d300644b942dd804200647ea41c9804200640e4426d8032008413642838032202a133c0191ef1098e00c80211069098600c802109d1096601087e4815f0064057424580321ba211bc0190ff507ee00c81fa845f0084723422380321e8a110c01900420f9a10cc01911d1084e01080191ac1083600c9216840f006490a41178042006408b41f78042006426941e580322e620eec01919f1075600c80210cd9070600c85da837b006401087d8836700640108ce8835f00641c8419d803200842054159803239f20a4c02100323ab20a2c01900423aba0a1c021035d04f60108f34826300843ce41278042006458f4121804200643e9410f803200843e740e1804200643d540d5804200643e440718042006403840cf80321ea2050c0190f95014600c8050813f00643e3409d80321f12043c0190f8501a600c8b36801b01a439e873b0aca0032034c73d0e7600342b4806880ef470c5474069800e021c39e873b001a1cc4397872d01c202745a78fe1093e019403480db00d6052c6d38bd880d31cf439d800d010e1cbc070872d013a2d3c7f0849f00ee01a40f3409d810e038403b873104b209943c98028810f1cb404f8007010e1a8404e91230051027604f800701421894360809d0e7a1cfc39d87310d0600a444c8afd15a22abc0908cfd17f1021e04f80070142189439e873b001a1cc48c1849f0d06021c032908d00510286003809f00521cf439d800d0e621cbc3968261168605342c7847702e6021a04fc09d1606027439d8aeb0e7a2b4400680910ada28646b78a9b150a1cf439d800d0e5e1cb404f849f21aa345c26180a11cf1027e39e873b0e621cbc396918907960f34004898b094245ba04ec73d0e760034003875707b10246014873f14da024452f83a30e621cbc44340918e7e29b40488a5f0efe1cec397872d000e20a468b40918e7e29b452f8007093e02362c28064810f39e42b48f5480d31cc4397865d03c2369c2c3806501a202c202ac5bb00aa41b410640558d1e137c2df807f0419009e32a85ed010d00963a085ff04cd008e2af856b00d215c4012802302620d4408f808d0b3e2b04010801908e60f843a78909118a23fc6278b2b176a24045dd8c21059602445688bfb1f3e2a148508a3700aa164c2ca83d7078603dc04e80c50a5633bc01387cf035e219444687c30ba610d40ea840909f9009e15f8785098e3644004819f004d027601080190fbe1f8c3e788011dc502465428c77057e2c2a046c131011a023e1d490191c0626da046c02307520d4453f82bf1f2e31740e580d51ed22bbc3b9808b8d2232fa044cd3115b101a61a88adf075229dc15f8c5d01aa406456c4027879636f413e840e804b29b401382bf14a9008e0118323004a29b4013c3510289009609882bf1e01008e0988023057e287a011c13106a2032c62e8a36804326d40138989019e023c4d28021004a008c4d68787124a40f2011c023133a023c4d28021019e0094779809f131900961038020804700840138ef9131100860678027131200844ce809d133100860138989019e022c4d88021004625e419c832f064625d44be88dd1301008e04589b1011e26940118975004a25f418c898105122654487808c804b033c013898921562612011c0271312022c4d8808f134a0c94198898112fa0ea403440219342008c4be8021021e0702010c08b13620094010808912f2075c5ed4089811626c40138989011e269435a89ad0e9a027c47f898d189e06740484023811626c40108023011225d408781270166306a093c0271312009401190cd02b1043e0458ba1136102260138989019e022c4d880250046036486681b31301009e04589b1004e260418f81c1108a242c8824027819e02244ca80270a9e2672013c08b1362043c4bc8335004e04f44ba4027811626c40448995021e25e419a808f134a00940108027024e157c2f4898d0ea205240a14089821e02244bc4149920e072c5f5887f19ba11fc4d6841f0c86184a044c08b13620cd404580891361050e04589b1004a00845ed4127819e022c4d8802500421d344838beb1ee208844be81cb1155043e04789a5024e3fbc4be810f12ea0d247de82c31309043e04589b1021e2634195874d12123064483887f019e0084011802708fe04ac20f80b31cf22662093c08b1362049c4ba83372052022c4d880891329049e067808b1362042c4ca874b11fe313c04685671339043e093810f232625d2087c08b1362033c19b810e824f023c4d282c5011626c40678fbd06220d244ba810f827a158c4ce40cf811626c401080231322033c4bc814312ea043c4c48337027a1d3c4ce890711fe242443f8c4f183214ec0958149016625f409389811ff226840ee85571319049e04589b1021e26240a18975066e1d3c47f8b2b004a008c093410f819e25e404789a5037a2684324810e837b264404589b1028625d40678979011e269401280230e961e9448388ff10fe))))) (q (q (q (ReplayFast.packedGroup 6 0x104514803915aa253c54681310d86392c08b821280b32b0c2e28e2f0a4600e456a8041145200343a486510aea28340538311068e0d045468a4500b20ecc0eb8adf0052039c02282c301520edc18781ed05b60c0c40d40a9808228a40068f5b10aa2b642f680c6814f15d45068651008228a401c8ad5001a1d2402c80e715be01145ce8a8d066600a400f82c3148a0c2c18481d703da0edc16d8c111eb501662e28e2f15be28345618041007200345ce8a8d15b2333c2f6830714890106053812f00822a842ba8a0d01522b4c2568a8d14be35bc2ae8ac2808311cc05380390082158401e8059124e0bea02cc4ad151a02a45698adf0082158450681ad0e92011402c8ab3016e164c2ca803915aa253c52f83eb063a03bc2d285a703ee0da40af40ef895a0fac54680a915a6029c3298adf0082158450681ad00b22acc3a4804509f200e456a800d0ba62b6446088bd0bda21f45da8c2f1b9a1df2020c059156602a4569874915be011401c8ad5085e12b405b8593014e194c10a800d158638bc56c85ed008203bc0984041814e010453b40ef89f22a344a78a5f07d60c4c06388bd10aa20bc43c83211d961e7a063cbb5189e1df46e685368153029c32984ad151a2b7c02c8ab300722b54006878110ea15cc2b7855919920d2c5068aa11586291452f842f018e235a053c74915be011402c8ab300722b5c05485c50ade15640538aa081532b5c56980a915be2a842ba8a0d095a2a3456980591566085401c8ad5129e03bc46988d51792306441c81c1026103be3a48adf008a2b4c02c8ab3154215d450684ad151a02dc01c8ad50efe08544a780ef0263181c52240ef8d86164c2ca8207235a245c110808709e2171c04b85c30782043a054c4ad151a1d2456f804500b22acc05b85930b2a00e456a8ad7042a253c27c897f0d862b0c80385610d221a541968a0d0ee608841c488cf106621f467d8b79185e30cc0e3844d07223a9409840a795861b0c0f24059826e003405380a915ae01646bf80ee80b302a456b80a700b23f14077c55315b6063456140598072291456a8569154202a456b8135016e08544a78a5f0ebe2b6c27c85531586218407788cb11e220bc3f788791d9e34cc20f8059016610842984059862e016416a81a90be6092a077c1ad09f2297c18b811f1366218446588bd10aa1fbc8d68ecf10ba174c2548c97025a168c00740a9801a029c09a811f007221a45f184690aa603bc54640a7873600e408f82cb04662b5c2348553158604d405380a88467154c561875f15b6063609a897f1ae904d656986bb091902de05b8ab3026a15945694135816e2acc2b48aa1026a194c56b875f15b6154c4bf8ac2826b02dc559800d026a15b450685530ece2b0c2b2835d06962b4c0538a8c826b1d7c05b8ab315b62b7c3c085530f062b4c5618a8d026a04de2b68a0c826b02dc5598d6f14be35d44bf8ad7025f103456c40b795be04bc56980b7141a00e456a8749008a15d4550842f0ac2149c717837c825f02dc2b98a0c816f02dc1cd40ef814e2b0a05bc0c100722b543a480b7154235345dd88bf095a2a3456f80450a162b6420a8ad2816f00343348adf016e0d7482140b795be0b2c08f8a8d1902225c4508b2b0fae20e42ae8ac3016e297c63887810a3502de19480c100b238341f28b7c8073123401c80a9951a1e0c56f403995be20942468749008a00345228039015228a405b8ad7026e297c3b182de816f17a401c800d059a1ce434280288073003401c8ad70bd2191405b86c1000e379435180ee816f00e456b86450bd212343c08e2f15862914569877f07c20034097818d06c215d42b680b717fa2c6c104825709ca04d416b40b787c2297c1f583131b1a08cc48b8449107e244c05b42578c8a17a43bf825717fa2c6c10482c309ca0c143fa8410831b19142f4848d0f022b4c5068d6f14be0b1412b412f80722b5c322818d000d00e62468781158629145698749008a1b0c0978a2905420ab45508569007104be3a480450d862b0c24687811c5e2b4c3bf83e10be2003410a839d14be0d2c2608a0d025e230448b8353012e29dc55983b705863934667412f941a0ca40d6889b0fe6229c2658d7715660ecc7ee88d7025e164c67787c0899733ec5fc44c18e9201143618ac3091a1e047178ad30aea2a8427c8c79114e0d9a1cec749008a1b0c30c848d0f0238bc5618ad31ade363450689170aea229c1ce448d8e92123456f44ad8e922b74014849b15bd129653b849ba0762b72246cadd000e0a9c53b4489857e1c3a090c121102a080223fc9611c050b7e16282de87b7180c1ed417f814205fa23dc2bd05c111a617d856900790c0616283010161118e32c8ee488ab035c0ba445181060d0c0f88b92886b10845b0440b858600241ea80bc88132c04526831914cd0fe60a983811f66127c355806487cf1b1c90943d9a2a62f5a048ce31146a426453540218a3211da006c00d15be1dfc39e800d004238bc048873f0e76001c7cf8a77003e2b5c5618a4515b634b4361894f151a0fac1898d8d0466245c22b8459107e02ba1cecad718f22a821bdc38d06e500861bd802108ea001a1bdc573001a15941bd8a8d156600345068091077a00341ce89ef15be0e24816439d801a0e6e5228029003e2b7a1c8c42f16f217d4129828286f71cf40068ac283cb) (q (ReplayFast.packedGroup 6 0x308456a85c5129e359c17dc5f718fe1fa409a422f803e2b74561874b003623fc5958053148a0cf41aa8a5f16aa28320f2cadf00a60d7c522410380a60da452240598712380a029cadf0036007c56e825515860c545468347129e0cac3a7890111fe242c5dd8bb5189e1ed4804810303ca2b5402986b70ee60e244cb880307da07dc2d5805883cb040c18a8a8d003e2b74195825500360d1c3a789011776242c3da90091842148c2e2894f235a07745d18529085e0ecc0c3c5711541040e18a8a8d003e2b7419582550e9e240461084a700a60eec56a405394ee2b7c0818ad88037006c1a386eb003e0c5402987948307060c0c3853880a707945228315003629dc54683c1077e0fac12a801f15ba0d1c1a5874f1202309c5dd8c210b8a253c1c883890ed20e847a683a3094e014c56a82fb235a030c0ee835c80a7129c12a801f15ba2b0c3a788ff0b8a08bc2f49125072e192432380531542107c7fa8d2f088e049c4038598845f17c42538a45003e2b741a3874f120e2ce448086eb15ae1b0c11f839b042a3d5c11784730ce6138456c422f984e2eec12a8315151a253c5508571141a235c752822e8737291412a801f15ba0d1c3a78901184e148c514839b154210ec33084ff0ae20eca1cdc6c323150e5e2f487430c2204040f3820908f90e463b9869105f60df67018ad885f70794522831514ee2a341e083bf07d60d2c1db82fb15a9079618a8a77151a0f041df83eb06960edc1cf8c010ee6079456b8ffd15b21a8c80c809302d608420f2c69104aa007c56e8315151a0d1c561874f120e34d44808bbb0b8a1b0c0998fb1021e0964813888d02b613ec5f281e48697007c56e831506962a3200dc01f15ba0c54546801b06970c7c1958a5f148a0af41a58a7680370df41c88adf04aa007c56e8315151a1d3c4808c27177630841db85c5129e0fac1df83c114ee3d241cf8f4d15aa291425382fb01860db400d835d84c614a2061c447018617cc16a42fb803e2b7412a8315151a0d1c561874f1202309c4838b391776148c4a781330eba043c0eb82fb06b90e461c4837d8ede2b7a1bbcc271d262eec61083bb06da006c294819d04c633041c582188037149400d81dc86db34bc2fc81d903b90d76294801b0a5612c4749808686a7044c2a6425594ee0db452f8ab304aa2b5c56c82c306a5095656f8a77003e2b7418a8a8d06ba2a8412a8a4506561d344838b3915663d0c56d86c317f2153c561425594ee2acc56f8f4315b60db452f82c306ba2a8400f8add062a2a3412a839f18961d341708907141a2fac1bb8a290542388456c81cb20321aa42424377873e0cf41bb86a915b10db618a8a8d1566153c561801f15ba0c7c3a688ff1656159c3718a0c86d32b7c1b0cad90d460d7e6258a76868f0d1c56d435d8ac62aca1a9c4210e290ba66278f4708a62ca429e86c505d10d3619f8c0101be08421a5c315151a007c56e833506560cdc56f8a29148a28341cf87bf15b10d1e56f8f4314ed0d06147819b09ce0022190cc23003e1c8439382b50ce217b4343831d0d0a0e0218ec2430482053c004849d0c9509ae1e5826a862b2b7c23a8ad884ab007c56e83370ace28320a6c66103c605344a98254860f0254179430385ae1bf430e84c9024d0bee16182ef14520ecc1a48e6716822b0c56b86c30c3e375c0e3812085af1bf437b8253095e0272156c31f04ae06ca099c8ff189e241c69a82ff0266363c7d8425f803e1d2c56e425781f20bd40c38f7e8497191c2f48c3b04961a8c2b4870515bd092e21e86470bd2178c21a80d102022c0a119c59d0bae38ba0f7c68503dd0886210807b055d086e15e8714840f17b470941cd887e1bc20c6c36d111d055e0ff83b905e50536065906a82632214097c7e91981045e08b868a8137026c17a40ef94621a4466a400d89ae15a45578553026229b40978afd0ada2864568800d039a28da006c13101de15b400683971229045e250800881df007c28c811701dd04de762813589f6014444a40ef81de15a455740ef81de159457540ef88e62bf42e2855301dd04c65428b03097e2b7a097c977022f00345818a850bda0f3a077c157160d031e2e583f4816f2a5c18f8a68815311d469686b5212e0afc5b786a310521aa471380db07ee0ff410891d11f71008669680a90732008456e86b508ea02a41cc874b120e34d40108d2d212e1a442e74021a03205343428020815334b435a803f150501d61d5840708062f1a02cc1790a71011613b818306ad01061d480750ee500e62f586a30c1e10fc23f401d865e0072019c23904be08ea00fc135008228a401c8ad50e920164559800715be29dc6968045003e2a3452281d70ada28340198d76814f1b240934033854217146ad80330435016602c8adf0e92011401c804114be28a456a894f14ee007c0538a45151a0fac0eb831505421a941c4838b0ee61a442fb88cb11aa30845da8b2b0f6a23cc61f901306bd029e3a4849a80b32b7c3038059148a029c2ae8aa0814f0104514803915aa1f442b08a0c80b300e456a85c5008228a43a48ac31c5e0164550842f15be01144bf84f915ae2b642f68607148a29dc0eb87d12076283454680a90d22029c36085f9119e0d9a054cd671f4a3a12053c34d05860034344919322020c2202cc5c51c5e2b0c02c8adf0e92129456b8749008a) (ReplayFast.packedGroup 6 0x2b5c00f8add00a6291456c821d14be0c6453b8399012e08be040814083d317b400d8ad30b7e009c27384df15421a1c3488cb483cf009400d85330b7500960348ad7003e2b740298a4503d20094197822f1451009600f8add00a629140348ad70e9e24046138c2103d21d0c0128ac3040e0f844a78ad90bda29dc1cc83c905860574494837f1bf628a40f3831d04aa1a1c66d80e7061e18bc60b8ad503ae00ba12ac01f15ba01a456b81e900a6291453b815d14522b6434886a313762b520f4ca5f03d2014c522801f15ba0c643a788ff176a081c59583c3121223140128ac300362b4c1eb8c4f1202308453b839907c2253c56d8ad91c062b543b990190d22056c8c7813d0ba63ec43648cd70285079609e836b0ba50096012806915ae29dc0f28ad8845f057453b402594be29dc0128ad8840f2b641038a76843b1d042f682090bfe07c4162841c840f01a456b801b15a638b42ce802514be079616182cd0e2900961cc806915ae007c56e8053148a006c18c8097004a119c0a04025859a0c643a085ed0a9a039c3a788ff16560bdc0f68641004a1b4c0c883830cf6425a0a0c68507020dfc0a7824313bd025e3a085ed076e09ac2ff81ed1df901a600f8add00a6291400d8ad3129e2b7c53b839903ca2acc03483b7079209ac52f84c706321d3c48088ff18422eec6138bb516560bcc56c81fd03fe025c2d38d1902923b6c1174097876e0e644e3809680d32b7c034801f15ba006c56981e5156629dc1cc861900a629144a782070e5a1cc43a2890307020dfc52f8adb02821b0c3a5890711fe242c69a8b39176a370c12a877d1fee2b641e28dfb1762187c680831d05e228a43e683251542087426384f123b2454210ec01b15a6007c56e874b12022eec610894f024e08dc56a80790439095600f8add0d86006c569874b120e2ce44808bbb1842253c2d385a515b2187c0ff8127046e08ba10ec6610201081e56c81e51566006c569801f15ba081c56d874b11fe2ed44838b391a6a24045dd8c2115be01a453b839900a629141f0894f059a1b0c10e80970c3e346413b8e0315aa46b474580a1109a0e3c0c78a0d2066297c1e28d01119a088c181421d95b60874117ce0315a908762ce86c31566006c569801f15ba1d2c4848c19120e2ce469a8901184e2eec4a780b518722a84224854d0abe039c50683b3066204a42e485cb1fce1bd2103cadf03d307a453b406995be29dc03481e98732271c56c40698036007c56e8adb0e9623fc5da80691c5e025a034cac300362b4c00f8add0e96241c59c83e111fe313c0c186c3047e1e9c4a78c950c3e09dc034835683cb007c56e87b715be1ad456d86c3003e2b741f0801b129e187c30e81e5158638bc22b8dd70e96371c47f8069176a011404b41e595b22b7c30c81478aa2008205ac42f0e9613e46668c7d1202241c0eb81d910fe206424180b502b24192029c05315bd023e1c982bf05d60b9c1a781e880a72b6400f8add028e2b6c04781e500a607b4166821b15ae1d2c5d78c3283cb023c19d8ad9028e2b6c00d8ac31c5e097c47f8c4f03b62b5c3a1853901ce2ffc53b41db91fe2ed44838b390d86025c66d83b701ce36c2047c1db00822b640ed85ed14be007c56e8a2906461d4c47f8c4f011e079400d8ad31586244464a41e58e820f7c166873883b7297c56c814715b6007c56e8ad70d86076c6a88a2883b7076c56a8db914ed076e1a7801f15ba29dc45d81cb08e233020a3c3a9138d014e3a2833b059229da00dc01b0aae014c5228255062a2a3400f8add028e061e195874d1202309c749414784aa007c56e8aa1062a2a341a38053148a17144a78017028e2b5200bc32b0e9a241c43f8901184246b400b414794ee051c52f82c300362b640a8c745059a2fda0a3c01f15ba0c54546834704aa014c522832b0e9a242c3da88ff16562ed44838b391202309c00d85330dd617141de8ecb1d260bd40a88ad702ae025c2ab81851542051c0de4151803e2b7418a8a8d04aa014c522832b0e9a241c43f8901184229dc00d85c5129e155c550801702062b5200bc42f22be005c69780bb02a20772081c6850159014e00f8add062a2a340298a29066a1d3447f8b2b0206297c53b818715ae0fac5a8418795b2006c076c74101d9040e56f801f15ba0c54546805314520cd41a3874d120e34d453b810315ae1b0c2388cd48207006c53b8ad90e8a03b6166820680a72b7c1b08ad514ee014c56b8adf042a0b2c00f8add062a2a341a382550a460afc1cf825f1202241c47f89091216308469a8b39165630643da8103042245cc17280b314be2c441aa87e1141a037c0768c01076e04c423885f70c360c1c0ed81268207072c23885f681db0684076812880a72b7c00d85571542014c56a835f04aa007c56e874b1202308410e405383c6192429a401b80a6291456f810315aa006c2538cd306f9040e00d801f15ba09541a38693086231f200dc01f15ba095418a8a8d02061d2c480801b066e28340f2869118422b5463f818680370794348801f15ba09545618315151a0d1c081874b12161ed447f8b2b120e34d44808bbb18422b540298a45003617144a7900902660d2c514822f0bee072c3f481dd055a14a485d8a5e8697007c56e825515860c54546834702061d2c0f286910266242c3da801b12022eec80489071a6a))) (q (q (ReplayFast.packedGroup 6 0x1d2c4838b390c323a8430f406b80d60e42019c391065638cc1b98331140a0c4415d80e500660024035c07f005500ce18883731c660e441958331140a464c15d803b0066157c03b8a8b0a0215ac0f5874b1512240447f8bbb189e14dc2248495083e10ec29582c500ca02cc035800a83d70e441958331140a0c44719803b047200cc0f542bb807600cc11d855f00ee2a2c15d90370e96364c22588fe8337066c27189d2873738cc1b9820502160b343a2854d05370a6c00541b193861d2a0a9c591001501fe1b9832b06622814083807f0622002c53783d5152a06c40a94391872229341cbca3b03df07bc005415385861a7481f800907aa054c1fc8f2706110e4e10482c5084e00cc81b8d988723294c08b832b15350e1e3a2810b06920c2a1bec7350e8a082c1bc42e3835a0cdc2e982e307e90de6814830e800f001c2044373800e18fa048c00701210dbe00383dc8147001c0514369800e1d6a023c007008d0d86003860086bf001c862435d800e1a9a1acc007212d0d5e0038f5e8697001c2bb4347800e28d21a0c00712cd0c960038a988647001c3cd4321800e29aa18ec00716090c560038aac8627001c2bf4303800e2b3a180c0070b010be60038abe85ef001c52842f1800e285a16cc0070ce50b260038afa855f001c33542ad800e2bca152c0070ce90a46003867084d314c42a88e8083f3001c7ca8a6b118e2a62015c02b160507d607088ee82ab0c7c596910480572b7c54281550055045e0038b0880572a14342802b023611da015c007150a1a1458481f91536045c19b832b063e28645298a6d0056046c2f0411783f22a1408b81f51c4907e65428f5d03eb127c47c411785222a1434281f5032e046c01580b102e62414134836f07aa045a015ca85032e00ac0fc800883eb2a6c52984db14da0a940038b09150a1a1408d80b101ce2e840fa42a5800e294c584838920e50a46542868505221a0c1c383410236162a148c8f91509085e1618a6e8053085c148400d92de04f2003c029001a001a12fcfb5001509560aa800a801b002c0f7800c818b06941e083ee8023004400982d88113107c262402583ee0c4c1fa84a907160dc200fc0291505006e03d821c80172b6456f801f003629dc0058ad50d46009484b40698396207a012cad9004a2a3400f8add0112291453b800b15aa2b7c35185eb018a2404613832b04aa0e247a682d10e2201a40e58c17103e43cc66f8f4884ab2b640058ad51c062b7a005c01b004a007c56f8ad914ee002c3cd82a68017007c56e8025151a02245228adf018a2404613805115b229dc34e800b094e3d62028c32b1fb5002e375800b1542006c5698025151a007c56e8089148a0cac0628901184e2424462890b0f6a08bc60c88ff189e2eec4a78219010e028402889bb1056225445a8a2904aa0ab4506825f054a0f041f2810f0abe364456142ad835a07042cd86f2854b006c5698025151a007c56e8089148a0cac0628901184e2424462890b0f6a08bc4a780870dd62a8412f82a5040e111408742a58112291406288ff189e2ed400d8ad30b4a1df417f855f1585097e56c8089148a031447f8bb500360094546825f14be0d642af8ad71c5e170a12fc089148a031447f8b2b176a007c56e8025151a0cac00d83c30abe38ba12aca290cce1bac0448a45018a242c3da88ff16562404613801f15ba0094546832b00362b4c16884b7039606b4506803b04aa0fb414982a5047a377c1a48a5e84ab0094546801b15a606b450681a515b2022452280c5120e2ce41f583bf06b2157c0878ad71bae2b0a117c38d06f60b4c3bc8f4480172b6456f8089148a0314483887f12022eec6108025151a007c56e801b15a629dc195894f045a2acc21082a70f361a74005841f00a5002e012801b003e2b6456f894f15ba2b4c5468089148a03144808c211776241c43f822d156629dc153879b0dd6242c3da8909118a0cac2fc85f503b208bc76784f30016331c5068555158508be10c869706f606ac47383c1077e13b4038422d9a3238d463f842f199a2d4c129915f03ae056410c87bb09f246c200ec1d71376007416881630659022600f801b15be009453b8ad90112302c3cd422b873e334c3548a7e843b14c4157843f0c1a34e2103c09d0e0107a63628cec810b0cac04281d1012a3b6c7a28681096608620f3c74305861c541bc90291fd60c3a09dc10b05861d042a686271de20c3c09d8301029e318a062c01f15ba00946028a8c8137079c3ef809b018a058c1b941e78fb6043c7a0827905f1050615e8cd30d3621b204bc33f057a334c34d86b0810706940c183ee80d3108402ac43f00a723ec3b940279c2a0752012cadf0036009401380831c21009e0138a7707320df2013cad9004e2b6c3c3806915ae00940f38ac3003617b4369869d113e3f7c65c84df13be29dc1e683990641009e0348ad7004a079c56187410036009c53b8ad90bda014c2df846709ce44c437d805480a72b6453b839901020f340a0402780d22b5c01281e71586081c00f8add00a629140f486c115b2087452f83190e9a24244628a770732025c117806915ae17b4375874100362b4c00f85bf1ff6009c1079131154208b41158dcf18a507a600f8add00d22b5c01281e715861d040298a4515b2087452f83190e9a241c12a8d3503d109560f38ac300d2) (ReplayFast.packedGroup 6 0x161b981b7005609d400f8829000a06e406441b78056001c016831906e620a400281b91476032603c80c902e902463a58bab196900b6536802d012229a41b983e11e0e47aa048c02d0dd602440038a6d0d460d6452a41b59c0601ac19c89608123024401541b180f20f6a048c373005a2544003408182360e741d9806a805b0c843148373005a06fc0da880d01020244188802b0f12445c14982a90ee21a4438e84eb036e179c0ccc3b3001100b6016802a82f70edc0bd402d864200b40ed81b5101a28e4530874b120e21fc4808bbb184202040e28629126e001c0cc91810aaa08b40d8419986421d2c48488c5120e21fc4808bbb184224dc629819f045a295452d8199203105ee3a58909118a241c69a84f907c21de46888c53033e05840bd840f05261c7437e86950d261b2c0f241b5864218a4188808106e6024415a87070055066603c845482f30ce4035411d8d823f3a080c3ad020100b6016808186e629b41cc8a54808b0b34035402d864218a41b9802d0372001c80c8a6c805b0c84016880d023a0dcc1f0808114ca1b0c0bc822b23021d2c6e3890711fe2ce45da8c331bae01143be41798642157c3144081864218a408e855f0e9623fc62780810892010a040c3210c5215ac1908629023a02442af802d14c21d2c47f8c4f0456195401d83110362020464a849501ce107c33f8dd080bf0e74343402d864218a4048805f06e609fc01688530f0e29b202fc37301220c8431483110cce00ec15a823d1d6e181402f402d8846199c15a828d10221b64016405f94da108c15a86eb07c23c1c61a841900be427c0da82ce823b0c842b88628814b38742d0874b09f23c6c39b890711fe0a1c69a8c4f1fea14e40bc836b106e050a040c6290b8a00cc0f481b501220204289803b06222ecc08e8199027e02940ca800a823b18a4299823b023a011a11dc311052d07a62e28533069608ec26c84eb0b8a2ecc0f480910c5200ec68283110b42174c0cf829798d6011a11dc5c5012218a401983110a22144c004806300760aa411d8491178d08ee2e280330122002415486290a2600ec9018bb30622198411d828d050a1a2c00341e98a66047408d800a81d703ac348856314fe0d6401540eb81a209d412580eb1df200aa075c3090e9e241c69a8b3915fe2b2c57b8a1315ca28c489785a1047e07a47ab86f71b8e0a5c075430985960cbc0b440d184ea0c2421a80d1087a198430981cb163202cc5e78a4c861315ac01584350cc210f40688b191e16158c13a8629006624a453f40d1805610d421085630ad61cb439a801b01a245645f2876b0ee6100c18482f705e20ca418b832506420fec64d4309862218a401983fb0611100e015843501a22f943b983890cc210f430b81cb0842006c059827510be29320c8c191061d05960b281dc87f30c5c17843f78ee60aac29843f584aa0f6a1f5c0df06790f960e6809681d312bc25a84b301d10b7e6aa82de867b182c0e187e685d70e7c7dc8c0101be0b9c175833d23a105de060832902ee340a1efc0a301ce2d32089c11301450f762ca892a86e301ac89c800a86c706941f740bd817a36fc1ed42e1900a079c1be839b04aa102a0d5c2c3073e0b820d2c1ab034a0dc2198cec5065a32ca18dc60f0c2a19844b8428b8e360c8418d8346848b1bdc25786fc80ef32341458280800328f40198331140a0d8c0198a3d066228140008571150d00060198a3d06622814586835700ee2a4c1ee874b120e23fc59c8c4f18f2348c74f81850c4246cc090800104890f762ad857108262a2a1b1c55b1515084e47a83628097168410940498096012210ec4210439002e2c7800a87b7162c005414b8296002a1e7c58300150f362dc800a877316cc00543b38b62002a1d0c5af00150e76250800a873716dc0054339893e002a08dc11b0015084e36182128093012419c43938dd62f9a131c2631d710b5e00982d687231b9c17c428f851e0f6a16fc74505bd0e1e20d843281d717ec07542dd8d8636aa016c6550059005600a82dc8507004c1414141867e050215bc5eb056d0d562f48596857719848ff414d86aa053214ecb95068102de05b831c850f117c1a0422b901e0c0a10bcfad059107ae7d1827483b745ac18a41c5a24e0ab20d8d0a905f1066e7c6827482e308ac01541698e3e0d1a083cd31005501de1b98e33147a0c441988a0514de0b0c8c98fbc806738cc1b9831107220cac1988a0500662a4c3a588ff189e0a1c03b82871516082454a816901ce041c805853d089224f20b4c2171f7901fe01d8655072500ce1c8832b06e605a40198a8b042e0e441958331140a38cc1b9839b070d00ce03f8391065600cc0d88a8682d30e4419580330c320cc45028e3306e60c440b484e308de1d1453782c3053a399c0cd838682d30e441958a6f01cb1374005407f806618642ce8391065601dc1b98331140a042c3a282cd0a9a09ec035c5890015011e2c6800a806718641c8832b0662281471983730622157c54580770066011c3338a9703b61d2a019c37307220cac1988a05232600cc0f68391065601fc03583911c660dcc280832b066228142af8a8b00760c44040856b151201dc3a5890111fe2eec627853714de11241618495083e14ac059800b027e046c0e2816902e211da035c0331c660dcc10289d303da0e44195806b00ff)) (q (ReplayFast.packedGroup 6 0x2c42108143034e1dca0d0c32b0001050e6cb80f10162069c09cc2c30272018c26185311e163e3a09cc2c300ca09741c28f0b1bb103c62b3856301e204968eb814281e306841b0854f01620bdc19082f1062a0c0c70680f1107a2104421883f184e21fc3ea8859037e09d40928e03034e007a092c0b105ee0c7418a83250682001c156823907120fbc1698139024a10b427a4239a0321dbc110801e834302c40d081a7007d089e0358f0b062d06860d0876f203200fc110c42100f209aa10ec42102e605b40ef8530839b108413541a788423d3415a8b6919c63d4c00541a18162153c56590c911fe2cac06dca4d1426299c0789093061902c606d8cd3016215540e683af073e087469883230d52108419c806b001636fc0ca86251f9d02c606d8cd3016210e41cf84210a620dc419c8a7e8163036c1cf8cd3075e02c415e81a7034229fc3a285170d660ce40359029079a0a6c09f8e2b227d069e0e680b1057a036c66983230342145c3a282e90ed639cc39c41a1839a0c4a09cc3ed07de06840d340b1839a036c1cf9149071204e4058874f12161ed453c8a6f05da0fba0e6c21d01b6334c1cf842106720dc40e6421d9ef6036a0e6c4210a62092471e40db81b61dcc34e8d31039a158c19140db839a036c2b18421040a14c40a5c14b03bf002c74383da81b7036c0ef8205840a0c8c3b7420592d21dca0efc563039b10843b981cd1d02123a0e6c6e50439062628b8268827306242b182751a62062409c81cd01b640641cf8cd308420ce41b841cd884214c42ec8f5500d506260c4827503570c8c698418b820a062c637418984ea1a74625801e827309d4701821d073e0aac110401b8842006a058c139016104fe3128ebe8273077c102806101ff0e7c06ccc4b0ede25a419140b1827202c4501833714dd02c60ef820505720af418888ab01b206ac23d8555039a108429884bb232602c40c4813f044e0c1488180ff0b8201aa0e6c1df01b204e415c88ab039a06ac2108531083e08e41458a91120230842974239866a287a102c56705c20e7c09c818d084208140e582ab03c60a7c2988337083e1a04548420583be018c18882b9027206342b1803d05c23dac15e9041044200f4157830b047208144a6429f8272063421082e1073e072c15581e30a62283c20f868083bf04e415c82bd0622334c23d82e705ca036c03281df031904e615c8325053e04e2185c03d055e08f214fc3e505e20ccc14f834685d31dbc5b4839f06e104e618882b902720af4210807b05ce14c421c8cd282730c9415c82bd062204e418187450a2e1ce4174834706aa23b4199810b05e10ba628b82b90e8a0af4188807b0a623d54814806b0616081414d42e185720af41888404827301ec210853305720af418882e7027214c41cf8cd31eaa130c005806b0ed606542ec86db1b7e3f3c13a42b9862207e415c801f03f20c4415c8a6f063e295215cc39f1d810a2e3a5832481c70a2c0718324837f16a40df41a7834e07da15ac42104920aa6785826b8bb20f6a124c4210a62176425d806a82c31a440b086b5049108ae115843f21690926348835914fd05c630a81cb10bd05863c4876a82873d0c53f4123952a257c37588850431019e0318061203220a42f68399036d00160b88005073200fa002c1710a461dcc34882a9049200fc00284730052126457f8619049630fc6cb8aef00ce09ac1cd82b480cf00a43b984210246019c342850880cf0974032856b087215442988dbf0e963c2c3f388ff11760cec595831100cd048e0058949070500a63b9842120321aa403c825f09be09ac2ee4005855200fc124877302e2108429180050052406435480790bb900a63be869107c212645548aff12be398430c8c3f0e961cdc688871d1202241c47f8909033e05841498c2110fe2cac462840f062200a453382c305c20dfc6df8df880531b2c15c82f505e6029c0a181230052219c24185f7095610da154c773084216742d0806b07b60aa40b58acb06320ba45f2431988420f6c03581711b2e3d544a485310aaa045c7858fb9007d05ae21090191c0605ac18bcf550a610aa621083db05524064174c079007d0aa62a88aca849310840358773097a1a441ed85230efa00fc03c8be520320194577912f15fe092430c8c3f055211cc2a882b595961d2c48088ff1212308462788c50bea14dc255838685532bfc4af8aa90e961cdc688890102c2308476782978b36033e06788b2800b0edc0b8811707c210842ce803f06b20e641e4826b21561a44002839b09be097c3a78be52032241c47f8aef15522bfc4af8e6114ce2b2c59c8b2b05d2330438e802905e505c621083230ede1dac1c48171007e00cc23682a720ea293208bc03f0796045c189423b89be002a08bc42105360fd2033d08f14cd00b619c868c800f0dcc08b802d000e019c01541b78672358a08bc117005a06dc1b9823b0f120d6400f428d8b2a164c1c780cf109509fe2c98f4b0a5908ee016811706e608ec1cc801e847706dc3b68116845717a46934117805a045a0f4d1550012046c1dc806a814f1b2c053405f8bda1b7402f41c5838a1a1a0edc4490e55071619c8064805b00b418c81c514a6076c51d81b706b1076e016831914a606dc1b98a3b0732147a0e2c1b706e600ac3c3876a837f113c29e41b7800a00b431483f905ed) (ReplayFast.packedGroup 6 0x8762ce80e4829f1b7c36e8009029e011c19c86791eb107a600b81e9011a01720fac32d09f607dc37f41e980a6005c0df81f50d861b040f4821d15da17b41108a7a843b005c0df805303ea07a436186c100ba1d2c4808bbb1842087411085ed154d07a602985c503d2092c11c8a7a8497295418f824981f229d211cc74b12022eec61080a7047229c20f4c74b11fe2cac36186c104922bb45638a630bda27cc0e283a30dc607a450742498e9624045dd8c210492087454f8a59063e03e210ec5c5085e0a1c29383bb199a087463f40f98b5603e47bf42498e96242c3da89011776308436586c90b8a029c08782391286296418f9009077604ba11cc807085e2d4c1dd84470b3107d60fa8a730d821b0c119cab90bda088452d412f865a04bc04e41c590520712110c2c301ca0ee41d98009048608161e98b3c83eb441447f81f5011a29ca0facb2b0d862ae43608ab114e617b407283b907661b8c0048a0904861184700871703d306ec06441bf9502014c00b81bf076e0f041b283bf058607d46fd874f11fe313c0e682c315562af42e28af1085e08140f4421d888e094c0ee4205957a2bc4217855b05862af450a82eb22be293a0f4cabd159a3a7c5d1844701aa22cc2cc84a71e9a096c03241bf80a6005c0f481cd037e07d61618335066e0cac5198a15108e293a0f4c053016e06fc0e6c5eb0d4602043b981e906723d320dfcaab157a1d3c48587b512022eec6108af1085e2d4c22381be811b0e84022c2cd008a0f6c19c8079011906fe5788aab12c6333434c8ecf0fd208620c3c2571bea05b60fa86d0802f005c53f40458742011202ac28105d5005e00b83a101c9005e13a8017159644bc3a5890716722aa45fc8af6802f005c2f480530e96240461380550b8a293454a81a112be2aa457f8abb1596061c0b6877307123d345eb84a703961854308841f0c922e8c518896f03b905b60298abb030e1d2c47f8ff50342242c3da8b2b120e34d44808c2717763d243488be50ed204fc03c909314ce036c7658257202606ec2e6817508563dd209fc11b047103c62be82f0816308846254055873e005c62586b917ca01e48b040178b8a014c13a805504ea1d2c4808c27149a068454a8b9715de2aa457f8abb1d26005a055c0df23890156029874b15de0e7c3b98691120230842fb81cb042202cc5548fe31575014e029801f01e2015421081be80ab09d4029c05300aa29ba029c053027e1ab402a80ab087a41fc231873307ed02ae05880f100661d3c05880f101560154029813f0d5a1dcc0e682051b161dac01988ff165629f40b683cd05360e6c53f8625218614342f586890cc60a14392865b0a8a0d7450f8a5522922d420b6c38908420f6c035816d04f631342a687450aaa13ba102c0330e9e23fc62791750f2d073602a80f114f101560e68053027e1ab405880f1006610843b980551e9907360588a3b01e202c421081bf149902ae029813f0156014c35689251eb102ae32186ad1e3a24942f4824b08421dcc2878265043a05b405586d307b63904235863a827f03c402983231cb607ca066c74f1212231447f8b2b120e34d44808c21026617d425581b2817b0e341964053817a007c0298551016203c4019874f12161ed448488c51202309c05e80530a4645d451d893b1f3e29bc53d822f00a207340d6856b140502f621080f1037e09d4029855101e2014c2b581bf016200cc29180cd0e9e2404484890b184e306446287b5046604fc8768249058602f41db90a7152a08bc1da838b039902f60df80b1040a3d3421c856b0a623c2c05e4205840a096e03c8380849302c407880330e9e23fc6278b2b176a2a545658a67212614dc77b83c30efa001424b84d100e23a3a119c0f1037e02c452641bf854e06fc191413f81e23e7a066c0b10b3a0f6c03c82051e9a10e41194053884204fc00f813f14e202c40788033019a04fc3a7890b0f6a2424462812500a629fc2ce8a79079a29bc2aa8a030e8a06b439b8a810c4a1a743b982c520520e2438a83ef05c60edc5b2829080a704fc00f80b1027e001c53f803f14761a743b9825b00a5089e7688a3c83cf1d140f383d307aa40a47fd854c827f03c406680b1024a0f3414d813f044e09d209fc2a704860c8c09f869d06723d62113c0b101e200cc06681250b3a148c54a8a4d133e257c577874b120224244858c27118a1ed4028822f039a15541da41cd8ba23c4414b4143a3f20d62092c3db00d615547858f5506dd03360e68143024a03c4058869d0ee6362c22180cd0a61073653f8143824a050c0dfc69d0ee63d340d3c33904aa002a0a1c1430a6209540ef414381e20336066831281af01e40ef853101ae0c4a092c12501e20c8c0a1876f0ed6089c41441438162122a092c0f106460a9c13a80f1064611b429880b30ede0e2415380b102d503c609280f08273000419b871280ff0d2403f40f18ac61084058814301e2007c09c8567039904e62b381a7037e1dcc6cb8138828700fc2b381430162073211cc5e9224907367a481a70ee60734110c07917c9050e2b3814282d72a54526832b17a5050e2108221028602c40b582271b1620a43b58443055214c2113c17302da14c47aa800a82d71dbc113816b04d5089e2ec806a8443050c05881bf854e069c11090188287050c21080b10916176411381cc8287)))) (q (q (ReplayFast.packedGroup 6 0x38a01bc037003e00040e68274806f017401b81cd000100de54a8a7f00a600dc8978af70e9a241c47f8b39176a2cac5658395050e08fc2d48779015e299a01bc0010bd2004c3238f490b8a014c040803717ca1da40ad8079149a257c55d8acb21261d3c48088ff12162eec6138b2b0f6a3b2c06d81bb02ea02cc294852b0962077201bc773006e1522040c39f0dc202c48b0401788ca23da000c05d0002023400b404d87e619dc1f7400180020172022c5ed0e86195410482c502dd000e41481c500c634e2000c01300020ab41818003037e013448b8919123a34d43da804501320bdc040832481330d041818cfb05920c9417b8dd7063a233c8d688a71066014c17c84730b8a026474980950ae203c41814045808a005a04cc3bf05323b1437b86950131013617b805305f20ab418e8325002e004c0268081865215c4178404d808a0b2402685a908b23512026c341008a0b2423985c5013e20f442b88d911e630cc11f820d06420b0c02683bf053224e4762838b013101363fc84730b8a043c040877d076e37ec02688d510723a4c1968cd50dee0594090404d821e223423985c5235a0254026815b09f620a403286fd0a0a0ce426282a1083e04840e385f88103043c3bc80bd0102092c027889d16ae025205ece931782402204fc7f918422eec61391ad1d26025414c809911ea33ec11f809f08621a4c2fa409f83ba3b7c0fd4099848a033a04ac127021e02741968ca0806b0efc14c8b8d1d8a09140d7400380020c7400b86c3008a0b22000c0170b8a014c001893f15122a5c548874b120230845dd8c270332000451e91ad005e02641dd81d103ba00d2001c01703d2084404a81bf0006255c5638a4903421d3c480890711fe2eec6138d3516722ed43fc804515da02646eb825900da05fc1c5806f84a62f5a036c4b301f9000e0df8095042207a400b801308e617143a58901120e23fc4858c21184e34d459c8bb516561ed404f894b148606847498045159218745f9800300de186c26784c9065a24343be8fa90dfa1f741f191ce80072fcc59c861d0f6a02f403683c10efa06040c2817d061a1f341f981d505420cb43ee886f0402000c22d40bd97e602f42e182290b5a22dc19640bd803a06f4486409f989e2ed46138bbb1842004c3fc83bb013e15c409c409f808a014c143801308e6171404f8a4b1bae04d40ad9009088e20a41db899b083e0b0c6fd80650a0a0ce4262409fa35a3a4c04f813503ba1fac2d48edd1c0a3b7c48680fa812b08440f48017002611cc2e28053128e2adc55881bf148206843a68901120e23fc4858c211a6a2ce45da8b2b0f6a46b43fc804515722fcc6eb823f041a00741df82990dfa091409b401d8e9a24046138c21021e00740908095017a2d1a108c1e9002e004c36181bf0422085c0228aec842f1b2436184730b8a1d2c480890b18422eec3da87750eee0114564895b1daa085c80491ad04e20eec1b6809f08523f1a108c053008a2ae20faca250ffa0b6a0f4c5c500a6258c55e8af1037e293c0d0874f06ee24020dfc01703330e7c15f901900f203940e18de70331005e53f80130aae005a0cec27515de17f452640c380a60edc8498055857e015200bc01700a617140a78275149a068455d8aff15de09d43a7890117762fec61386910b8a1a5434980c303ba332c131416587c62d1a0a7c27515fe2bbc1438abb149a1d2c0d0890118422eec61391ad0776026466085f503ba067200bcc4b002e09d2065cfb91ffa0bac8e8910a802f2a54029839f057e005c06583b71f724744172834d2125032e34885c500a62bfc00b8acb050e2aec3a58901120e23fc4858c21177634d45da87b5132e2bbc51883351ace402481382fa810322340fa4017873e0afc02980170156084412a833c802f0afc06590e68027005c0f480810026005c046801e8103014c00982f9062a0c0c1568369063a0d042e2808105921b0c5fc8c8311b21a543498bbb0a4e05942954081802e0174022c5ed01ca053c1dc83b313e6071400483a300f21a7a009c017008a2a1c0f4805315122a5c2e280131521011602e8017039a01140df80170b8a014c0408a7314f629c4009c74b120230845dd8012810302341de83bf07820edc3a58901120e23fc5dd8d3516721ddc10e808114f629d449d825b14e1020647f8c4f120e2ce469a8901184e2eec61080530b8a02041108943154a2a7c52c814f154e2e3c11c8a3f03423a4c1dd813484730b0c1cf82eb04671a6c80c422191fe24046108bbb120e34d40408b3904d2150c0a7c6df0dba08e40a7408184422964072808104aa0ee40cb8008844309741348ac71fea043c11082dd046509a62e2801284cb043c0fb832d0ded09765318a5d126e096e2178ff5088e095e087824b865a096210ec053153a2ac45398bf9043a2ae407286df0dba08e61dc8008846717b45ea8aed154e10bc63f8447065908761198a72808b005c02281e9839a0172022c1e9008a1d2c47f8bb50efa087453d4045802e06fc0f4823904961d2c47f8bb50efa011402e424b8b8a1d2c480890711fe242c6108bbb1a6a2ed43da83bb00ba004c4a18a9f132e1fe409a815b201220a41958c4b147d04d612c81f70d2a033e09a86fc80270eec2178b5318fe333422385990d2a004c06740458b3a011211cc0530e9623fc5da8a730efa) (q (ReplayFast.packedGroup 6 0x2fec48488c50d961b2402580370d2a1a4c3768445014e010e0d281590ba900de48488c511fe313c4808c21182a0004364804b0c3200441918e9100be297402191811c3a38541098d31147246b401b85f510de391202fc90118423a4448587b51212231447f8b2b0d961b241de831f060e1dd470a8cbf0bea0bd43f48015006e03cc087404f80b6012c00885ed00020c8c0298ab7009e29cc04c8a5b015e03b4019874d120e0b3469a809f0d22118402f829b001204ec089409f99aa027c1c840af928e2ac43a585a10ff224044838909121630543be8c21184e34d446287b506ce041c1df8e8b09e200cc5208127235a08bc04e4099928e0ef418f890d220a30fc2d389071216041c69a87b514823a2c043c37b004a07dc418404f80a62adc02d804b00220004191804f010e296c04c874a813f1abc51240998d961b243608947120e24244858d3517d623143da809f153a199404c84450d2a1a4c377815f034a22442ea877b02ce0fc204fc5ed0d5e005c51281ed059a0cd410d81f481332424462890710fe1b0427c9063088a289405382090512201c49e8a09089206b42858ceb0e6e166c3bd816712a9021e029800106460044025804f0d961b2436089470c320ef418f91051202241c47f89091216308469a8beb165623143da8087153a1994222810f06621bbc183806c810f1d0400885ed00a6119400b8c8903da29cc07681f480db0c7c36586c909f2418c2228071102e080c65d404f8d961b2436089470bda2ac43a585a11202242461088c514e6013c52d806d153a1094512810714821ff48d68087012f1a4c376808d834a174a043c335197d01b636089f30b421cdc0cf81ad038a28241d180c8809f1b042d08a7313e61d2c48587b511fe1b2c3648947077a0c7c1eb81c5014e043c0ad812f065a013c066405b91b6012c0298abd15e2258c008800100b62a04036874b01da240448388ff149e30845dd887f16560234043822d1555021e3a08465010e1b7c36e829b00120b341a9408d949e1d044b1836510e61df4073822d059a16747618aaa80db2a0455e896306464274566877d020e0edc1b28033149e1d0c161874f1efe392c48080e71776309c1878e3500a2082410c89bb1465016e008805b00da0b341628714810f1d0400b846504160b3414d807fa0521532036c05300962af43a5890b0f6a242446288ff1656241c43f89010e821b045788963002217b430c8365016e01fc0f682790c82005c2248aab1a12133403684f302da22142d38e15043101fe5348011150222240768a4e80db3084337405b8d82012c0298abd12c6004430c8001064642745668a8100da1d2c03f890711fe242434880e917d6313c462805b0a6e38540198449043224f4129824f03da082410f8a3280ff1d0c3608abd15e2258c2f686190e96240448388ff121230845dd8beb189e231471a853705fe3854224893d0c6e07b41048a33054a0cd42398295013a21c45ac845c80db29a405b910504e223fc2688b2b030d012e0008f9e8023004413a40379c2a021c2c98f2080230044000832303e5004e0008ae480231d2c54a8a7f00020044009912f120e2ce457b861f03da00dc01981eb191a066a01bc001002244bc4808c2117aa2bfc009853315ca23fc5da808115de241c69a8af71672187c0248bb11d16242c3da8c271776305401b8a4d1d2602d411b887100960f041df8779027a0d9a025c499187e169c0fb848707e61724293403780020c8c1cf83b101b1004e000801115fe24046108bd51212231460a808115ca2b2c5778af70b423854025401194fe00041918f4900a600040098323006e016c0368abb00662b94526877107122bbc54a874f1202309c008890710fe2eec6108177142608b42af8aa8806f004c00080530d22365c01b806d833a2aec019874f15de293454a89091832241c43f8901184e2eec61082151d222b9411681c10ffe2aa202dc39f0ed9004e00083231e920204000832300a601b4625877107122bbc019874f11fe2ed454a8a4d1202309c008890b0f6a313c5958bbb0c32016c5728acb018a325468c801300fe2bfc196816b0fb602ec07d407f8b42004402b8889078603dc0eb81d1039101b6040800100a61a446cb8037152a2bbc02dc033149a1d3c48488c51832241c43f8d351202309c5dd8c2100da067410a805b08e6053c03f90ed0382284a02dcacb1d22016a036ca4d000e2a543a78901120e23fc6108bbb1a6a2cac5778acb029e2bfc71a8d19235a04cc53383d70365016e5728aa915fe38d468c8c2f0b42098201bc00101fd004e0608ea504da217a000c05d1e8600042ab80128003023400f8013000200dc046806d14fe027c03785eb0d460c4404c818d012e018421d805b23260c141478ae8813f068451d40998cc23fe40f191e702e6381c5f2876a811b01b4000801301321a8c0468c4b02d238cc1ab82f6813309d40368037000202640d08a4c81330b0c188839f05ca02c419e406d80da007c00081cd00da09d2046c5eb0d46198408c406d80da0172037c2c502361c52036c001039a017454a8001006e020457f85f1027e44bc3a68901120e23fc5dd8c271a6a2ce45da895f15962bdc3fc8dd7011a293474982590d2201b43b9817f071201ba046c39f1896479c077408180a62aea01bc001002600dc00381f9029a) (ReplayFast.packedGroup 6 0x4a409883ef017e06ba02fc00d0dd6424c577874b120223fc4858bbb16561ed44af81eb14ce2bdc0988c9902ae38d4027c071006f0694415804c806b0b2c2d385a50b3a257c577877b006a2bdc367874b024e241c4858b390f6a010c0cd803702620562021c745191a042c0f6857b0a9900de3a5890b0f6a04c448488c512022eec070889514260ed43de83ef0de617340b18d4c806b1dec2d385a50b4207ac5338af70e9e1b3c47f890b024e2cac3da813102b200d408f809b18ed00d63a7890b0f6a04c42d285a701c2225403888e71212231450983b50f7a1bcc34b8c72803b2bbc00882cd002616740008053003a00cc040874f1202241c47f8c21177621fc5958035004a29348498a6705ea08b40738aa90abe028a01ac1e714fd0076006800f14fd00468908012801f312c1cf896900f24712006c00d003e00440008323054d003600083230022396c006801100020c8c029800f127e2a245478a9715223a84549874b1202241c47f8d3118422eec6138d3516722ed40198a3d186646b400b877d005e09dc68c826703a2075c40988270546080437e83c50279005e3a58901184246b44838b39186634d46138bbb0b4a169c0178d1903a2025400c826f22e1003e006801100020c8c029805f00661d34480890711fe30546108bbb1a6a2ed45ea8f9f009e005c007801d15da292468c80350efa0d9c2e183c1006e13c4093813d03ee0b5c1c58bd6806b1d344808bbb184e346448587b5120e34d42d285a70ef23b2c01a829907ce09140bf4035824e00d40ac8f4b0a4d00de2c984f7204100d626a81f722ca0e2c063401d80a60004008800d00be00cc7cf8323009e005c007874d120230845ea8909118a23fc5da89071a6a3054745806d0a66029c3a689071a6a3a2c4808c2117aa242c3da8909118a309c2d285a7012e169c2d2874d120e34d4745890118422f5448587b51212231459c8a4b17e630e40248035012a049c070804310ee13e42438446801f00cc3a6890118422f5448587b51212306447f8bb5120e2ce469a8c15156e2ae452080af01323a2c8d68bf318720b3452d8449001e170c3be83c1006e0072007c7450b3a16942d3854d01ce042c50481ad192e04b40fb8225001d005e7cf874d120230845ea890b0f6a242446288ff176a241c43f8c27157a2bc457c8a4f17e6005c299805b1c2a170c3be808507760ef476d80a10432205c043c9bb0401016e5d88c27177630842d283bb045a08bc76d809d043221c424385f4802f2af43a688ff176a241c59c909d159a170c6eb8016809f0004008800d0646013c36182a714f9013e000801106460a9c54040178e9a242446288ff189e24046138bbb184242745668c791c2a38d476d82070119003600880010646396c00640158d461a24343897121e6207a006c00d0002004419182a714dd003646d805b009600440008053009e0054006808714f603b4019874f121230645248a7b0bda0b3400b82c3013e0a6c12186df0409027e09d83df141d005e3a789071a6a255c53183bd1b1a005c2c98f4b1a5d021e00680150096013c02d801100020c8c029874b1202241c4848c151a62308469a88c51d16027c61e8087014f1df41b38e1507820efc2788264810f1d2c4838d351d1600cc48587b5121230644808bbb059a1de42d385a5010e169c2d2859d147604ec4ff822701460fcc07390c103ed027e3a58909118a24046108c15004a027c6c6877d06ce385451c83c1077e46b409e409f8e96241c69a8e8b00661de400bc5a70b4a16743a5890b0f6a23fc595890710fe34d44808bbb059a005c043cd19010d005e3a08a3905ea039c051854d0abe076a006c001002a012c027805b00220c8c00b874300da255c563909514f61fe43be82c31a620edc1df803314921d3c7bf8e4b120230540738c27061e0824516800d06cd01b6008800106461d2c60a8d31006601b43a589071a6a3a2c4808bbb17f62424462809f0efa38541e083bf04c9027e3a589071a6a3a2c4808bbb17f6242c3da8909118a309c2d38709012f08bc3bc808783ee3af200bc0010e9624044838909121630545dd8d35118a1ed400b8a63212a363200bc01100020c8c6988033002e01b62d2803789e20d9a00bce8b17f6005c3be8e1507820efc12b40178b4e460438483bd010d0056025804f00b600440008323002a041c01985ed0d82005c53d89f30586046c0e283a300f2097c8228770802f1d2c4808bbb17f6242446286cb0d921dd400b8695012d005e3a5890117762fec3ba87770e96242c3da8909118a240461086cb0d920eec65f87e900d9005602d80010d961b24360804b009e00442f683230e96240448388ff1212242c01b8c2710fe2cac46287b5002a298c1de831f1a6229244448ecb06f607b400b88d1154a112427c847909021114215800e802b308400086cb0d92012c0088323002a24dc02f8033147246b43ba8777077601b60d28c5680bf004400081aa802b1b2c36483bd063e34c400a86950d261bbc1f981a5004b0a744994015863e0ef461086cb0d921b0430c8e91060e01b43ba8e150776055465f85f505ea07b43f48015002e06940798025147d00de02d80010d961b24025804f00220c8c48088ff1212242c5dd8c27118a1ed401b8a63158e0ef418f83d71c3a402469884d51d96292201bc9011776))) (q (q (ReplayFast.packedGroup 6 0x4524007800d0dd6014c52a893b14de29cc53c8a3b220a240447f890912162eec6138bb51656313c46287b51d963a4c65d82f500ae07b453a802714fa44540ab81fd143e00dc32d877d0fea1b3423980350292081c2224037a20a242c3da804a804f1b4c01340138bd61a7469882b7006e337a001c003003e00460078043001e2d8c0064003801e00440048a6f001a003c008800905de1bac0008053009a29e453d83bf127629cc001803314761d3c0378901120e24244858a7d18422eec613887f118a1ed468c80130eee0eec0288bf3013a0864042805e802716843bd805a80070024539869d00e229f43a58901120e23fc59c8c4f00060c4419a8337143e280c0a08013067245d43cb82b10a0e0222001c00900e229f41db869d0eee2fcc0f68d39008e0ce400186d70c4a0a6c0ca913b0015000e69c833900c6018415e80031f9e1cb41bc8dbe808f0af434e8d3900ca0ce40bc8625008e1cbc0c8404d801a003c00880090d3a1bac000804d00da01dc019874b12161ed44808c27184229ec51d893b02620dec1dd804e80ef0204026806d001a003c008800100fe0cd419b80090d3a287c501874b0282241c47f8063067201dc59c8bb50b3a004c3be8dbf023901fe004874f12161ed448488c511fe2ed44838b39120230841658a7b127604c41dd807f0b861df470a86cd035e0d8a03fc59d0eea45d430e82cd0e8a112403f4081801e0044004806f14f901de19c869d00ca05e402386250e5e064c2a340718d3a1b4c2f6821b0d0e0f3c032406d801e0044004800114f1019669c806102f21ccc001404d801e0044004805314e5002612a80090087046c0d34009832e0b0c7a68381070a046c1ea8241001201941ce825e80230034375800100a60044021804d229229cc53780330e9e242c3da88ff189e2cac5da8901177630840128f9f14aa29ec51d8a7d00ae0bcc17a8b51026238d468c815703fa012c10c80190efa17d40ea85250d9a03cc0a2405f9026021a027c2190bea0c9c66586d4809b003c12a8685023603940d38f4d0702070c416404b8b4a169c06a80710fda20ac02681ad0b923d0463b404380a6000400880330e9e23fc6278b2b176a241c43f890117763084006800f008629cc8a480250dd63e7c52a8a7b1476015c1168a75113e29c2021c00f001a1a7436985ed0d0e0ce412a84610d0a3d341c08c0d01c90046007800d181629bc006800f1816452402980010dd6010c53982cb1f3e295453d893b14fa0c7c8829115120223fc484890b02aa30845da88c50f6a07fc1dd813100961df470a86cd034a0042025c5a50b4e013a021c00d001e1a7436985ed1fbe00de19c8d38801f003c13a40358b26073a007ca7f001e010c00780010095003e53f8001001a1bac572909314ce07ac54a910511fe2ed45958c4f00ae2b2c4808c27001e040c57b8035149a00dc88a8a3080af168407c877d04e20bfc6fa849702d9015666580828097039408d905904aa08ec2e040438e8a0b0c814825501ca0a6c1e9904a806f0b34356865b04aa1dcc1c4805703be39ba01ac00d001e1ab462540278e821d52007c00f04e9007614d81090a99004e166804300ee0a6a008c1af01424122007ca950e962bbc029800100222aec5728909118a385460c890710fe24046138bbb18420034375895f003a0eec0078a4d045a014455482191a1a07043ff400f8002240461080530022003c55d800d0dd6004c53f8ae515ee0eec00e82cd12be24244628e1512161ed44838b390596030c02a83d30536010c0cd83b5026206bc1f7401d800223fc5da8011001e014c00686eb15762b9457b85c312be24244628e15189e24046138bbb18422b2c8b187a71c6a007452680510432173407a8026803b014c000800d0dd600440078013120223fc5da8909118a2b9455d8a7f15ee170c627916315962eec71a80e71c2a0b0c48587b5120e2ce400e877d0c3e0edc0f682eb067e0c1200ec2cb15ee00343bb801d06223efc0cd401d8f4e257c09885cd035e020a009cabb0e96240447f890912162eec5da8b2b118a1ed453f899f1c2a257c57781eb2126299c57b8e350efa04c41e186cd222a028401b400f952a2bbc3a58011009602040078743001a004c1668a7f0586079c1e6829b059e082c1e9830f06fa152c58a40138022000448488c51c2a23fc627890710fe24046138bbb184200343758bfb159629fc8b1853701ce38d42248013149a08b40288aa9043219344dd8a3104120b1c06e401392022eec0088e3511fe313c000805322c6039c53f82c31212231470a890b0f6a30840068fef00260e7c51883b707a60f5419a8123001231fc2fb8aa903963b4c17e82e4801f1d2c00e800d0dd6240448388ff121230845dd8c2710fe2ed459588c51c2a257c0f5909314ce29fc3be800f0d82293471a8051197608b410c81ed155226ec2f28a30803b186400686eb003a07ac3a7401d91fe2ed45958c4f159607ac8498a670a6e1df4268818680270b0c1cf80ca80232a545778053000200343758013003a00440198abb0e9e242c3da8909118a241c43f89010b421dd44af8a4d00b62bda008caef002616942d3801d00a600042ce8011059a2aec00686eb006a017c3bc87450596257c57b874b176224044838909121611246108b3918321ed42a6804301ce066c50983b50776) (ReplayFast.packedGroup 6 0x1d3c48488c511fe2cac5da8901184e00bc0004019801200648978007000600ce2a8874f120e34d4000816117cd00be53f804d0925006600c8007000a19240048a4d000600143a7802f039602b41668901184e1d042f482d105aa0e24059877317ca1adc0c580a3079a083c53f8f2904bd00be16685e90c2231940a58be480331d0400286490012145c2208a7e802f00a4004c00500120e5c00b81cb000e1d3c4808c27000a01641684017800a005c0018c170cc20c0200bc147000100263248c1703960e5c02c83d8800b0024002801115010026004801915dd0026004802f0032001400b8a7a805f00041d4823300090066002800900023e2425c401780020f24054801680130064577801900121d2c4808c21184e29341848034801300640008005058229fc00c8009000a000c00088490e96241c47f8b39189e2bdc8b18c3301ce07b4828402980062b9200cc01914f6004400240198052000c002800900320044000834507c224ec51d874b120230846138033061243a4017403394e61d2c48488c511fe313c5da8907167224045dd8c2112760bbc0198a7d0d8602d46198a71046e213c2af917514ea1df40c18277078d00ce539811f0512011453a80a514e100a60028023802200fa00cc0031f3d0026002800914f60046008800080131d2c4808c21184e002400c800f0069006600180090e96241c69a800500020b048978a7f00020d0c1cc83c9125236cc20782931b821bda008c2551251002600180090e9624045dd8c2100020f847cf8bd503de0d7c5018a3b14e632048d6828c801300445778011000a002453d4011807e0014001800107320f2449482c31b66142400480110622003c2288d25048d00460018005000224a40048db30e9a241c69a80110e9a24046138c210069004600083c907320d0c0ae840f225e0a4c6fe8358800b0014540800514f60004008801906a2008c1d48005007e29cc5388ccd10d61e3200cc00514fe001452a8005000e1d344808c21184e30f400083e1003243a40178a3a8033000c00280070e9a004408f890111fe2ed45958c21184e30f47cf803312122314483887f177600041f08a3b14e608b401783bb1a3229c40e881d90076006414686d50bea1a4401486550abe012c12483c303c900ce01f8005800a07bc57f400583de2bbc0f780110002001401980231f2e42ac0e58aa9199a2aea01acc3d00020f8452690af005d00ce000839914621dcc34889bb149900160f78011000200140118f972156072c4718492800b07bc008800700061d344808c2111fe2ed45728001184e30f4002849307c2293401781d103b2006414686d50bea1a441ac400580020d6c1cc811f000600140bd856b1551004601a8a7f006a2a0401a8a550022388c001874d11fe313c01a80370066388c3a689071672287c020851514f9010616685ed0e820ffa01bce2300020f84856890114f624ec51d8c551842309c0174035806a07bc0088037057e00041cc8c4b0156024c5a240378022388c001874d11fe2ed401a82bf03de00045728005076e12248e8807b168900d600881ef00020e645268aef0ee61a442fe401780020afc5928dfb01be023a008c0471502000c023803500221d2c4838b391a6a24045dd8c21002e00dc53c85a50b4e29cc5ea8a7b14aa280c53e86c30fc2187c02483dd012900d60238a810082011c01a80d314a900d6023800300221d2c53c8909118a241c59c8d3512022eec610801700020ea453982cb042a00d453d8a551406202401b8a7d0d86370c30f80490ee60a0c04540478002005c1a7801103de010a00bc04714fe011c0088003000e1d3c48488c511fe2cac5da8901184e00042498ae5009e168457f8acb00060044003874f1202309c47f8bb51656242446280470002124c572804f0b3a010460c8025149a1dd4028800107c22bbc00b8af680a30b34003865508ca028c073810502a61c640188a13056604aa027caff009b0094003800107c2299c5098a4d0786063c681880904a20a340d1404b80020f8453d8a81147629f43618016808f07bc0088003000e1d3c4808c2717763084012800107c229e453d8a3b14e6280c086802f19020944146404380020ea415f88bb07d63172020c00300220c0201bc041000100ce8ba8114805300045b780750ee5009e0f79175189e0452008c03f0022000c00080270152128c44584210286072c1ac85510d2201ac660859d14c6283c8cd8ac6804f004400180070e9e23fc5da8c4f004e15444cf800514ce1de48b4402780020e64210802903624062008c003000200440138013022e145c00080210bda04941e68e4105360e9c836900e804f000400880a9007d0046008801380060c4a008c011000e29fc3a788ff176a00041cc800306b22b9400283b703121a142ef401180221d2c0018a7f120e34d4000835900821a448978392802300041a783a900062b9c3a588ff176a00141db8a811116122460087e704fa17ba007cf6302d1003600083a91241000e02e84170003003c0088009003e014c006800f000600440048013000200cc16281510e9e242c3da8909118a23fc6278bb51202309c5dd869d14de29e451d917514ea01bc02a8a7d0b8629cc68c8a7d127629d43cb80350f4e19640938c17013a072c6b640118022007c006800f0006004400980010066)) (q (ReplayFast.packedGroup 5 0x240038003001629fc000835107d21adc1ac400b8002004c003c003000e001401080010d4607bc2f58e0312c20eac0db4007801a2bfc0068a7f00020e64007800b000600440068007001200141f0835917ca06e403c895f149a28c455d81750e9a02cc4808bd3184e0b540e9828d18ed00460068a7f001200040028011007619841ad800d000e000c1cc8f4906b22f943a781b900f224040398175184e02cc52682d5039608f420082728023003453f80010016124c1cc800700061d3c4808bbb004a003c10a800d001200141f083590d222f940ad81b900f229345548e6102ea024438e80b317a61b2c1268223051a10ac296400f805200360f78a81000a07bc003800b0012000c0068a7314f228ec3a689011212309c462800f1c0600041c4896105a210ec034400f83de17ac08f800107c2005453887f5014a0b6453a86df0c5a18ac1d382cd003900362f5800106b6003415d8661003100360f786a30ed617ac3fa874f120e21fc5388a7909f2006c018823106ea120a005c0090ad600140058003001229fc210835917ca155406b400b8002005c7018961087e0ce405c400980160024002800300222a02005c009000a000c000800d001e0f44866833b01be046c6aa82df00160f6c26f8da71b7e07c459f400f8006003c0048005004329fc008c001004224a2007c003001a002400286a30bd60044011800f14e61d3c51d8a7914060304480890712122eec69a8c19004e380c000838912c210ec0b84027943e28ec060893b0bd617c400a8a710d820e9427c8cb504fe06a48b2817e804700442f580010686008c3308c1703c20062011c6a30ed617ac01e801b9c0600044b083ab080e00b419c846b128208d2006c0230013002457f800903de2a02004c00500060034004801b14fe00041d48c5900860afc1fe8381004301e45f283588037000400480138752380c0024009803600340048e230e9e240461388ff176a2cac48488c5002600d40268aba803700a4009c009001a0014711874f1202309c70181ef07120432006c00500360014000800d0042004c0758a4c8027004c010c00d0012388c0018021225e00ca010c00d000a040c53f400d800a000c00086a30bd600340138021087a0c6c3448e0f084206d2013c005000200e40018647062500360008147000a0004701806712c10026002800900fa0032004c0030012009c01b8f9f224200ba01bc02700060024003800501a21d3c47f8a7f211600140688003000208ac21080d717c9009e0018009000e1d3c01388fe8033040470140178bd61a8c000811104560082004c009002e006401780358b3a039453f402f800e) (ReplayFast.packedGroup 0 0xac00186b50001000e0018275000607bc00f4003800a)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h52 h58 h59 h61 h63 h64 h81 h97 h108 h110 h122 h127
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u63 (R u61 (R u57 Z3106 57) 61) 63)
  have u53 := (R u63 (R u61 (R u57 Z3116 57) 61) 63)
  have u45 := (R u63 (R u61 (R u57 Z3117 57) 61) 63)
  have u29 := (R u63 (R u61 (R u57 Z3118 57) 61) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3471,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z919,Z4017,Z919,Z919⟩,Z1622,Z2570⟩,⟨⟨(R u71 Z312 71),Z3658,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1144 71),(R Z4086 u29 29),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1824 u44 44) u52 52),Z2738⟩,⟨⟨Z501,Z3859,Z501,Z501⟩,⟨Z1356,(R Z4159 u53 53),Z1356,Z1356⟩,Z2043,Z2886⟩,⟨⟨(R u7 Z701 7),Z3949,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1477 u125 125),(R u108 Z2275 108),Z3302⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3514,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z975 u52 52),Z4035,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1695,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨(R u65 Z399 65),Z3715,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1181,(R Z4104 u45 45),Z1181,Z1181⟩,Z1892,Z2783⟩,⟨⟨Z529,Z3897,Z529,Z529⟩,Z1383,(R u121 Z2109 121),Z2906⟩,⟨⟨Z745,Z3965,Z745,Z745⟩,Z1516,(R u63 Z2388 63),Z3319⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3577,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1039,Z4052,Z1039,Z1039⟩,(R Z1741 u97 97),Z2646⟩,⟨⟨Z437,Z3760,Z437,Z437⟩,⟨(R u121 Z1252 121),(R Z4121 u62 62),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1947 70),Z2806⟩,⟨⟨Z580,Z3914,Z580,Z580⟩,Z1405,(R u108 Z2200 108),(R u121 Z3039 121)⟩,⟨⟨Z786,Z3983,Z786,Z786⟩,(R u63 Z1544 63),(R Z2433 u127 127),Z3359⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3620,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1097 70),Z4069,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1777,Z2689⟩,⟨⟨Z471,Z3792,Z471,Z471⟩,⟨Z1312,Z4140,Z1312,Z1312⟩,(R u71 Z2000 71),(R Z2853 u127 127)⟩,⟨⟨(R u6 Z648 6),(R Z3930 u53 53),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1421,(R u108 Z2259 108),Z3096⟩,⟨⟨Z884,Z3999,Z884,Z884⟩,Z1587,(R u108 Z2478 108),Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z933,Z4021,Z933,Z933⟩,Z1630,Z2580⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3665,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1152 71),Z4091,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u108 Z1833 108),(R Z2748 u125 125)⟩,⟨⟨Z507,Z3863,Z507,Z507⟩,⟨Z1371,(R Z4165 u62 62),Z1371,Z1371⟩,Z2051,Z2891⟩,⟨⟨(R u71 Z714 71),Z3953,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1481,(R (R Z2323 u110 110) u125 125),Z3306⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3547,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z981,(R Z4039 u45 45),Z981,Z981⟩,Z1701,Z2624⟩,⟨⟨(R u65 Z408 65),Z3721,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1194,(R Z4108 u53 53),Z1194,Z1194⟩,(R u6 Z1915 6),Z2787⟩,⟨⟨(R Z550 u44 44),Z3902,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1387,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2910⟩,⟨⟨Z752,(R Z3969 u53 53),Z752,Z752⟩,Z1520,(R u63 Z2399 63),Z3327⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3599,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1057,Z4056,Z1057,Z1057⟩,Z1746,Z2677⟩,⟨⟨Z448,Z3764,Z448,Z448⟩,⟨(R Z1263 u81 81),Z4126,(R Z1263 u81 81),(R Z1263 u81 81)⟩,(R u7 Z1965 7),(R u63 Z2814 63)⟩,⟨⟨Z612,Z3918,Z612,Z612⟩,Z1409,Z2209,Z3052⟩,⟨⟨(R (R Z814 u25 25) u49 49),(R Z3987 u29 29),(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1561,Z2439,Z3376⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3635,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1103 70),Z4073,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1794 u97 97),Z2693⟩,⟨⟨Z477,Z3817,Z477,Z477⟩,⟨(R Z1319 u122 122),Z4144,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z2005,(R Z2858 u127 127)⟩,⟨⟨(R u70 Z661 70),Z3934,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1426,(R u108 Z2263 108),Z3199⟩,⟨⟨(R Z894 u81 81),Z4003,(R Z894 u81 81),(R Z894 u81 81)⟩,Z1601,(R u121 Z2516 121),Z3424⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3498,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z948 u81 81),Z4026,(R Z948 u81 81),(R Z948 u81 81)⟩,Z1635,(R Z2589 u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3691,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1158,Z4095,Z1158,Z1158⟩,(R u108 Z1842 108),Z2753⟩,⟨⟨Z516,Z3875,Z516,Z516⟩,Z1375,Z2061,Z2896⟩,⟨⟨(R u71 Z723 71),Z3957,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1506 u29 29) u62 62),(R Z2328 u125 125),Z3310⟩⟩,⟨⟨⟨Z141,Z3564,Z141,Z141⟩,⟨Z993,(R Z4043 u53 53),Z993,Z993⟩,Z1710,Z2628⟩,⟨⟨Z417,Z3745,Z417,Z417⟩,⟨Z1202,Z4113,Z1202,Z1202⟩,(R u6 Z1923 6),Z2792⟩,⟨⟨(R u108 Z557 108),Z3906,(R u108 Z557 108),(R u108 Z557 108)⟩,Z1391,(R (R Z2168 u110 110) u122 122),(R u121 Z2938 121)⟩,⟨⟨Z761,Z3973,Z761,Z761⟩,Z1526,Z2410,Z3335⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3610,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1074 6),Z4060,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1752,Z2681⟩,⟨⟨Z454,Z3780,Z454,Z454⟩,⟨(R (R Z1291 u25 25) u58 58),(R Z4130 u62 62),(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u7 Z1977 7),(R Z2829 u53 53)⟩,⟨⟨Z619,(R Z3922 u45 45),Z619,Z619⟩,Z1413,(R u108 Z2251 108),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z854,Z3991,Z854,Z854⟩,Z1566,(R (R Z2458 u44 44) u64 64),Z3384⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3644,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1118 7),(R Z4078 u29 29),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1798 u97 97),Z2697⟩,⟨⟨Z484,Z3826,Z484,Z484⟩,⟨Z1339,Z4149,Z1339,Z1339⟩,Z2019,Z2869⟩,⟨⟨(R u70 Z673 70),Z3941,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1457,(R u108 Z2267 108),(R (R Z3208 u110 110) u125 125)⟩,⟨⟨Z902,Z4007,Z902,Z902⟩,(R Z1611 u64 64),Z2541,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3508,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z954,(R Z4030 u62 62),Z954,Z954⟩,Z1639,Z2594⟩,⟨⟨Z368,Z3708,Z368,Z368⟩,⟨Z1172,Z4099,Z1172,Z1172⟩,(R (R (R Z1878 u5 5) u45 45) u53 53),(R (R Z2778 u53 53) u62 62)⟩,⟨⟨Z524,Z3884,Z524,Z524⟩,Z1379,(R u121 Z2096 121),Z2900⟩,⟨⟨(R u71 Z730 71),(R Z3961 u45 45),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1511,(R (R Z2353 u45 45) u62 62),(R Z3314 u127 127)⟩⟩,⟨⟨⟨Z164,Z3570,Z164,Z164⟩,⟨Z1001,Z4048,Z1001,Z1001⟩,Z1730,Z2642⟩,⟨⟨Z428,Z3756,Z428,Z428⟩,⟨Z1212,Z4117,Z1212,Z1212⟩,(R u70 Z1935 70),Z2797⟩,⟨⟨(R u108 Z566 108),Z3910,(R u108 Z566 108),(R u108 Z566 108)⟩,Z1395,(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z777,Z3979,Z777,Z777⟩,Z1539,Z2421,Z3351⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3616,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1089 70),Z4065,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1763,Z2685⟩,⟨⟨Z463,Z3786,Z463,Z463⟩,⟨(R Z1295 u58 58),(R (R Z4135 u45 45) u53 53),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1993 71),Z2838⟩,⟨⟨(R Z628 u69 69),Z3926,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1417,(R u108 Z2255 108),Z3085⟩,⟨⟨Z863,Z3995,Z863,Z863⟩,(R Z1583 u127 127),(R u108 Z2467 108),Z3390⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3652,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1129 7),(R Z4082 u29 29),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1820 u44 44) u52 52),Z2729⟩,⟨⟨Z493,Z3830,Z493,Z493⟩,⟨(R Z1347 u59 59),Z4154,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2028,(R Z2882 u52 52)⟩,⟨⟨(R u7 Z691 7),Z3945,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1466,(R u108 Z2271 108),(R u63 (R u61 Z3227 61) 63)⟩,⟨⟨Z909,(R Z4011 u62 62),Z909,Z909⟩,Z1616,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3472,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z921,(R Z4018 u29 29),Z921,Z921⟩,Z1626,Z2571⟩,⟨⟨(R u71 Z313 71),Z3660,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1146 71),(R Z4087 u29 29),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1825 u44 44) u52 52),Z2742⟩,⟨⟨Z503,Z3860,Z503,Z503⟩,⟨Z1365,(R (R Z4160 u53 53) u62 62),Z1365,Z1365⟩,Z2045,Z2887⟩,⟨⟨(R u7 Z703 7),Z3950,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1478 u125 125),Z2313,Z3303⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3515,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z976 u52 52),Z4036,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1696,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u65 Z402 65),Z3716,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1184,Z4105,Z1184,Z1184⟩,(R (R Z1900 u69 69) u97 97),Z2784⟩,⟨⟨Z532,Z3898,Z532,Z532⟩,Z1384,Z2117,Z2907⟩,⟨⟨Z746,Z3966,Z746,Z746⟩,Z1517,Z2389,Z3320⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3578,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1045,Z4053,Z1045,Z1045⟩,(R Z1742 u97 97),Z2674⟩,⟨⟨Z440,Z3761,Z440,Z440⟩,⟨(R u121 Z1255 121),(R Z4123 u45 45),(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u70 Z1950 70),(R u63 Z2811 63)⟩,⟨⟨(R (R (R Z604 u5 5) u29 29) u45 45),Z3915,(R (R (R Z604 u5 5) u29 29) u45 45),(R (R (R Z604 u5 5) u29 29) u45 45)⟩,Z1406,(R u108 Z2201 108),(R u121 Z3040 121)⟩,⟨⟨Z787,Z3984,Z787,Z787⟩,(R u63 Z1552 63),(R Z2434 u127 127),Z3372⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3629,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1099 70),Z4070,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1778,Z2690⟩,⟨⟨Z472,Z3810,Z472,Z472⟩,⟨Z1316,Z4141,Z1316,Z1316⟩,(R u71 Z2002 71),(R Z2854 u127 127)⟩,⟨⟨(R u6 Z650 6),Z3931,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1422,(R u108 Z2260 108),(R u108 Z3097 108)⟩,⟨⟨Z886,Z4000,Z886,Z886⟩,Z1589,(R u108 Z2479 108),Z3415⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3491,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z942,Z4022,Z942,Z942⟩,Z1631,Z2583⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3675,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1153 71),Z4092,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u108 Z1834 108),(R Z2750 u125 125)⟩,⟨⟨Z510,Z3864,Z510,Z510⟩,Z1372,Z2054,Z2892⟩,⟨⟨(R u71 Z717 71),Z3954,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1492,(R (R Z2325 u110 110) u125 125),Z3307⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3550,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z984,Z4040,Z984,Z984⟩,Z1704,Z2625⟩,⟨⟨(R u65 Z409 65),Z3722,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1196,Z4109,Z1196,Z1196⟩,(R u6 Z1918 6),Z2788⟩,⟨⟨(R Z551 u44 44),Z3903,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1388,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2911⟩,⟨⟨Z755,(R Z3970 u53 53),Z755,Z755⟩,Z1522,(R u63 Z2401 63),Z3328⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3602,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1069 6),Z4057,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1748,Z2678⟩,⟨⟨Z450,Z3775,Z450,Z450⟩,⟨Z1269,(R Z4127 u53 53),Z1269,Z1269⟩,(R u7 Z1967 7),(R u63 Z2815 63)⟩,⟨⟨Z613,Z3919,Z613,Z613⟩,Z1410,Z2214,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z845,(R Z3988 u29 29),Z845,Z845⟩,Z1562,Z2444,Z3378⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3639,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1105,Z4074,Z1105,Z1105⟩,(R Z1795 u97 97),Z2694⟩,⟨⟨Z478,Z3823,Z478,Z478⟩,⟨(R Z1320 u122 122),(R Z4145 u62 62),(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2011,Z2859⟩,⟨⟨(R u70 Z664 70),(R Z3935 u62 62),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1427,(R u108 Z2264 108),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨(R Z896 u81 81),Z4004,(R Z896 u81 81),(R Z896 u81 81)⟩,Z1604,(R u121 Z2519 121),Z3425⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3500,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z950 u81 81),(R Z4027 u53 53),(R Z950 u81 81),(R Z950 u81 81)⟩,Z1636,(R Z2591 u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3692,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1163,Z4096,Z1163,Z1163⟩,(R u108 Z1845 108),Z2765⟩,⟨⟨Z519,Z3880,Z519,Z519⟩,Z1376,Z2062,Z2897⟩,⟨⟨(R u71 Z726 71),Z3958,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1508,Z2340,(R Z3311 u127 127)⟩⟩,⟨⟨⟨Z161,Z3566,Z161,Z161⟩,⟨Z995,Z4044,Z995,Z995⟩,Z1715,Z2630⟩,⟨⟨Z421,Z3746,Z421,Z421⟩,⟨Z1204,(R Z4114 u45 45),Z1204,Z1204⟩,(R u6 Z1924 6),Z2793⟩,⟨⟨(R u108 Z560 108),Z3907,(R u108 Z560 108),(R u108 Z560 108)⟩,Z1392,Z2170,(R u121 Z2942 121)⟩,⟨⟨Z768,Z3974,Z768,Z768⟩,Z1528,Z2412,Z3337⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3613,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1076 6),(R Z4061 u62 62),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1754,Z2682⟩,⟨⟨Z457,Z3782,Z457,Z457⟩,⟨(R (R Z1292 u25 25) u58 58),(R Z4132 u45 45),(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u7 Z1978 7),Z2833⟩,⟨⟨Z622,Z3923,Z622,Z622⟩,Z1414,(R u108 Z2252 108),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z856,Z3992,Z856,Z856⟩,Z1571,(R (R Z2460 u44 44) u64 64),Z3385⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3645,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1120 7),(R Z4079 u29 29),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1799,Z2698⟩,⟨⟨Z486,Z3827,Z486,Z486⟩,⟨(R (R Z1344 u25 25) u59 59),Z4150,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z2022,Z2875⟩,⟨⟨(R u70 Z676 70),Z3942,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1459,(R u108 Z2268 108),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨Z903,Z4008,Z903,Z903⟩,(R Z1612 u64 64),Z2560,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3509,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z957,Z4032,Z957,Z957⟩,(R u1 Z1644 1),Z2613⟩,⟨⟨(R u1 Z370 1),Z3710,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1174,(R Z4100 u62 62),Z1174,Z1174⟩,Z1880,Z2780⟩,⟨⟨Z525,Z3885,Z525,Z525⟩,Z1380,(R u121 Z2100 121),Z2901⟩,⟨⟨(R u71 Z732 71),(R Z3962 u45 45),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1512,(R (R Z2354 u45 45) u62 62),(R Z3315 u127 127)⟩⟩,⟨⟨⟨Z187,Z3572,Z187,Z187⟩,⟨Z1002,(R Z4049 u29 29),Z1002,Z1002⟩,Z1731,Z2643⟩,⟨⟨Z431,Z3757,Z431,Z431⟩,⟨Z1213,(R Z4118 u53 53),Z1213,Z1213⟩,(R u70 Z1938 70),Z2802⟩,⟨⟨(R u108 Z569 108),(R Z3911 u29 29),(R u108 Z569 108),(R u108 Z569 108)⟩,Z1402,(R (R (R Z2194 u41 41) u44 44) u59 59),(R u121 Z3027 121)⟩,⟨⟨Z778,Z3980,Z778,Z778⟩,Z1540,(R Z2429 u127 127),Z3352⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3617,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1091 70),Z4066,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1768,Z2686⟩,⟨⟨Z466,Z3787,Z466,Z466⟩,⟨Z1296,(R Z4136 u45 45),Z1296,Z1296⟩,(R u71 Z1994 71),Z2839⟩,⟨⟨Z633,Z3927,Z633,Z633⟩,Z1418,(R u108 Z2256 108),(R u108 Z3086 108)⟩,⟨⟨Z866,Z3996,Z866,Z866⟩,(R Z1584 u127 127),Z2469,Z3403⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3653,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1130 7),(R Z4083 u29 29),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1821 u44 44),Z2730⟩,⟨⟨Z495,Z3831,Z495,Z495⟩,⟨Z1350,Z4155,Z1350,Z1350⟩,Z2033,(R Z2883 u64 64)⟩,⟨⟨(R u7 Z694 7),Z3946,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1468,(R u108 Z2272 108),(R u63 Z3231 63)⟩,⟨⟨Z911,(R Z4012 u62 62),Z911,Z911⟩,Z1617,(R (R Z2566 u49 49) u58 58),Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3473,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z929,Z4019,Z929,Z929⟩,Z1627,Z2573⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3661,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1148 71),(R (R Z4088 u29 29) u62 62),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u108 Z1827 108),Z2745⟩,⟨⟨Z504,Z3861,Z504,Z504⟩,⟨Z1369,Z4162,Z1369,Z1369⟩,Z2048,Z2888⟩,⟨⟨(R u7 Z704 7),(R Z3951 u29 29),(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1479 u125 125),Z2315,Z3304⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3545,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z977 u52 52),Z4037,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1698,Z2621⟩,⟨⟨(R u65 Z403 65),Z3718,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1186,Z4106,Z1186,Z1186⟩,(R (R Z1901 u69 69) u97 97),Z2785⟩,⟨⟨Z538,Z3900,Z538,Z538⟩,Z1385,Z2135,Z2908⟩,⟨⟨Z749,Z3967,Z749,Z749⟩,Z1518,(R u63 Z2390 63),Z3321⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3579,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R (R Z1051 u69 69) u81 81),(R Z4054 u45 45),(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,(R Z1743 u97 97),Z2675⟩,⟨⟨Z442,Z3762,Z442,Z442⟩,⟨(R u121 Z1258 121),Z4124,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R Z1952 u110 110),Z2812⟩,⟨⟨Z607,Z3916,Z607,Z607⟩,Z1407,(R u108 Z2202 108),(R u121 Z3041 121)⟩,⟨⟨Z789,Z3985,Z789,Z789⟩,(R u63 Z1553 63),Z2435,Z3373⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3632,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1100 70),Z4071,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1780,Z2691⟩,⟨⟨Z473,Z3811,Z473,Z473⟩,⟨(R Z1317 u122 122),(R Z4142 u53 53),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z2003 71),(R Z2856 u127 127)⟩,⟨⟨(R u6 Z651 6),Z3932,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1423,(R u108 Z2261 108),(R u108 Z3098 108)⟩,⟨⟨Z889,Z4001,Z889,Z889⟩,Z1590,(R u108 Z2480 108),Z3417⟩⟩⟩,⟨⟨⟨⟨Z35,Z3495,Z35,Z35⟩,⟨(R Z945 u81 81),(R Z4023 u45 45),(R Z945 u81 81),(R Z945 u81 81)⟩,Z1633,Z2586⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3689,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1155 71),(R Z4093 u45 45),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u108 Z1836 108),(R Z2751 u125 125)⟩,⟨⟨Z512,Z3866,Z512,Z512⟩,Z1373,Z2059,Z2893⟩,⟨⟨(R u71 Z720 71),Z3955,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1493,(R (R Z2326 u110 110) u125 125),Z3308⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3551,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z986,Z4041,Z986,Z986⟩,Z1705,Z2626⟩,⟨⟨(R u65 Z411 65),Z3724,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1198,Z4110,Z1198,Z1198⟩,(R u6 Z1920 6),Z2790⟩,⟨⟨(R Z552 u44 44),Z3904,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1389,(R (R Z2143 u44 44) u58 58),(R u121 Z2936 121)⟩,⟨⟨Z758,Z3971,Z758,Z758⟩,Z1523,(R Z2404 u45 45),Z3331⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3603,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1071 6),(R Z4058 u53 53),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1749,Z2679⟩,⟨⟨Z451,Z3776,Z451,Z451⟩,⟨Z1283,Z4128,Z1283,Z1283⟩,(R u7 Z1968 7),(R u63 Z2823 63)⟩,⟨⟨Z616,Z3920,Z616,Z616⟩,Z1411,Z2222,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z847,Z3989,Z847,Z847⟩,Z1563,Z2450,Z3380⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3641,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1110,(R Z4075 u62 62),Z1110,Z1110⟩,(R Z1796 u97 97),Z2695⟩,⟨⟨Z480,Z3824,Z480,Z480⟩,⟨(R Z1321 u122 122),Z4147,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2016,Z2862⟩,⟨⟨(R u70 Z667 70),(R Z3936 u62 62),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1455,(R u108 Z2265 108),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z898,(R Z4005 u53 53),Z898,Z898⟩,(R Z1609 u64 64),(R u121 Z2525 121),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3501,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z951,Z4028,Z951,Z951⟩,Z1637,(R Z2592 u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3696,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1168,(R Z4097 u53 53),Z1168,Z1168⟩,Z1848,Z2766⟩,⟨⟨Z521,Z3881,Z521,Z521⟩,Z1377,Z2063,Z2898⟩,⟨⟨(R u71 Z727 71),Z3959,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1509,Z2342,(R Z3312 u127 127)⟩⟩,⟨⟨⟨Z162,Z3568,Z162,Z162⟩,⟨Z998,Z4045,Z998,Z998⟩,Z1716,Z2639⟩,⟨⟨Z424,Z3749,Z424,Z424⟩,⟨Z1207,Z4115,Z1207,Z1207⟩,(R u6 Z1925 6),Z2794⟩,⟨⟨(R u108 Z562 108),Z3908,(R u108 Z562 108),(R u108 Z562 108)⟩,Z1393,Z2188,(R u121 Z2943 121)⟩,⟨⟨Z771,(R Z3975 u62 62),Z771,Z771⟩,Z1533,Z2413,Z3339⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3614,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1077 6),(R Z4063 u29 29),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1757,Z2683⟩,⟨⟨Z459,Z3783,Z459,Z459⟩,⟨(R (R Z1293 u25 25) u58 58),(R Z4133 u45 45),(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u71 Z1988 71),Z2835⟩,⟨⟨Z625,Z3924,Z625,Z625⟩,Z1415,(R u108 Z2253 108),Z3083⟩,⟨⟨Z858,Z3993,Z858,Z858⟩,Z1572,(R (R Z2461 u44 44) u64 64),Z3386⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3647,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1124 7),(R Z4080 u29 29),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1803,Z2699⟩,⟨⟨Z487,Z3828,Z487,Z487⟩,⟨(R (R Z1345 u25 25) u59 59),(R Z4151 u62 62),(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z2023,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z682 u110 110),Z3943,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1460,(R u108 Z2269 108),(R u63 (R u61 Z3225 61) 63)⟩,⟨⟨Z905,Z4009,Z905,Z905⟩,(R Z1613 u64 64),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3436⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3510,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z963,Z4033,Z963,Z963⟩,(R (R Z1661 u41 41) u49 49),(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3712,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1176,Z4102,Z1176,Z1176⟩,Z1881,Z2781⟩,⟨⟨Z526,Z3886,Z526,Z526⟩,Z1381,(R u121 Z2102 121),Z2902⟩,⟨⟨Z735,Z3963,Z735,Z735⟩,Z1513,Z2382,Z3317⟩⟩,⟨⟨⟨Z189,Z3574,Z189,Z189⟩,⟨Z1003,Z4050,Z1003,Z1003⟩,Z1733,Z2644⟩,⟨⟨Z433,Z3758,Z433,Z433⟩,⟨(R u121 Z1246 121),Z4119,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u70 Z1941 70),Z2804⟩,⟨⟨(R u108 Z572 108),(R Z3912 u29 29),(R u108 Z572 108),(R u108 Z572 108)⟩,Z1403,(R (R Z2195 u44 44) u59 59),(R u121 Z3028 121)⟩,⟨⟨Z781,Z3981,Z781,Z781⟩,(R u63 Z1541 63),(R Z2431 u127 127),Z3353⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3618,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1093 70),Z4067,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1769,Z2687⟩,⟨⟨Z468,Z3789,Z468,Z468⟩,⟨Z1301,(R Z4137 u45 45),Z1301,Z1301⟩,(R u71 Z1997 71),Z2844⟩,⟨⟨(R u6 Z644 6),Z3928,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1419,(R u108 Z2257 108),(R u108 Z3088 108)⟩,⟨⟨Z868,(R Z3997 u45 45),Z868,Z868⟩,(R Z1585 u127 127),Z2470,Z3410⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3654,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1139 71),(R Z4084 u29 29),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1822 u52 52),Z2732⟩,⟨⟨Z496,Z3854,Z496,Z496⟩,⟨Z1353,(R Z4156 u62 62),Z1353,Z1353⟩,Z2034,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u7 Z695 7),Z3947,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1471,(R u108 Z2273 108),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z913,Z4015,Z913,Z913⟩,Z1620,(R (R Z2567 u52 52) u58 58),Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3486,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z931,Z4020,Z931,Z931⟩,Z1628,Z2579⟩,⟨⟨Z315,Z3663,Z315,Z315⟩,⟨(R u71 Z1150 71),Z4090,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u108 Z1830 108),(R Z2747 u125 125)⟩,⟨⟨Z506,Z3862,Z506,Z506⟩,⟨Z1370,(R Z4163 u62 62),Z1370,Z1370⟩,Z2049,Z2890⟩,⟨⟨(R u7 Z706 7),(R Z3952 u29 29),(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1480 u125 125),Z2317,Z3305⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3546,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z980,Z4038,Z980,Z980⟩,Z1699,Z2623⟩,⟨⟨(R u65 Z405 65),Z3719,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1190,Z4107,Z1190,Z1190⟩,Z1905,Z2786⟩,⟨⟨(R Z549 u44 44),Z3901,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1386,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2909⟩,⟨⟨Z751,Z3968,Z751,Z751⟩,Z1519,(R u63 Z2392 63),Z3323⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3598,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R (R Z1053 u69 69) u81 81),Z4055,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,(R Z1744 u97 97),Z2676⟩,⟨⟨Z443,Z3763,Z443,Z443⟩,⟨(R u121 Z1261 121),Z4125,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1958,Z2813⟩,⟨⟨Z610,Z3917,Z610,Z610⟩,Z1408,(R u108 Z2203 108),(R Z3050 u127 127)⟩,⟨⟨(R u1 Z795 1),Z3986,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1555 u29 29),Z2437,Z3375⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3633,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1102 70),(R Z4072 u53 53),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1789,Z2692⟩,⟨⟨Z474,Z3816,Z474,Z474⟩,⟨(R Z1318 u122 122),Z4143,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z2004 71),(R Z2857 u127 127)⟩,⟨⟨(R u6 Z653 6),Z3933,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1424,(R u108 Z2262 108),(R Z3100 u122 122)⟩,⟨⟨(R Z892 u81 81),Z4002,(R Z892 u81 81),(R Z892 u81 81)⟩,Z1595,(R Z2485 u110 110),Z3422⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3496,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z947 u81 81),Z4025,(R Z947 u81 81),(R Z947 u81 81)⟩,Z1634,(R Z2588 u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3690,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1156 71),Z4094,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u108 Z1839 108),(R Z2752 u125 125)⟩,⟨⟨Z513,Z3868,Z513,Z513⟩,Z1374,Z2060,Z2894⟩,⟨⟨(R u71 Z721 71),Z3956,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1505 u29 29) u62 62),(R (R Z2327 u110 110) u125 125),Z3309⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3563,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z992,Z4042,Z992,Z992⟩,Z1707,Z2627⟩,⟨⟨(R u65 Z412 65),Z3743,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1200,(R Z4111 u62 62),Z1200,Z1200⟩,(R u6 Z1921 6),Z2791⟩,⟨⟨(R Z553 u44 44),Z3905,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1390,(R u108 Z2158 108),(R u121 Z2937 121)⟩,⟨⟨Z760,Z3972,Z760,Z760⟩,Z1525,Z2409,Z3333⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3608,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1073 6),Z4059,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1751,Z2680⟩,⟨⟨Z453,Z3778,Z453,Z453⟩,⟨Z1286,Z4129,Z1286,Z1286⟩,(R u7 Z1976 7),(R u63 Z2824 63)⟩,⟨⟨Z618,(R Z3921 u45 45),Z618,Z618⟩,Z1412,(R u108 Z2250 108),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z849,Z3990,Z849,Z849⟩,Z1565,(R (R Z2456 u44 44) u64 64),Z3382⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3642,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u7 Z1116 7),(R Z4077 u29 29),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1797,Z2696⟩,⟨⟨Z481,Z3825,Z481,Z481⟩,⟨Z1322,(R Z4148 u53 53),Z1322,Z1322⟩,Z2017,Z2863⟩,⟨⟨(R u70 Z670 70),Z3940,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1456,(R u108 Z2266 108),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨Z900,(R Z4006 u53 53),Z900,Z900⟩,(R Z1610 u64 64),(R (R Z2537 u81 81) u97 97),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3505,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z952,Z4029,Z952,Z952⟩,Z1638,(R Z2593 u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3707,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1170,Z4098,Z1170,Z1170⟩,(R (R (R Z1876 u5 5) u45 45) u53 53),(R (R Z2777 u53 53) u62 62)⟩,⟨⟨Z522,Z3883,Z522,Z522⟩,Z1378,(R u121 Z2093 121),Z2899⟩,⟨⟨(R u71 Z729 71),Z3960,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1510,(R (R Z2352 u45 45) u62 62),(R Z3313 u127 127)⟩⟩,⟨⟨⟨Z163,Z3569,Z163,Z163⟩,⟨Z1000,(R Z4046 u62 62),Z1000,Z1000⟩,Z1718,Z2641⟩,⟨⟨Z425,Z3750,Z425,Z425⟩,⟨Z1210,Z4116,Z1210,Z1210⟩,Z1926,Z2796⟩,⟨⟨Z564,Z3909,Z564,Z564⟩,Z1394,(R (R (R Z2191 u41 41) u44 44) u59 59),(R u121 Z2944 121)⟩,⟨⟨Z775,(R Z3976 u62 62),Z775,Z775⟩,Z1534,Z2419,Z3341⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3615,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1086 70),Z4064,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1760,Z2684⟩,⟨⟨Z460,Z3784,Z460,Z460⟩,⟨(R (R Z1294 u25 25) u58 58),(R Z4134 u45 45),(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u71 Z1991 71),Z2836⟩,⟨⟨(R Z627 u69 69),Z3925,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1416,(R u108 Z2254 108),(R u108 Z3084 108)⟩,⟨⟨Z860,Z3994,Z860,Z860⟩,(R Z1582 u127 127),(R u108 Z2466 108),Z3388⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3651,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1127 7),(R (R Z4081 u29 29) u45 45),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1812,Z2727⟩,⟨⟨Z490,Z3829,Z490,Z490⟩,⟨(R (R Z1346 u25 25) u59 59),(R Z4153 u53 53),(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,Z2025,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z686,Z3944,Z686,Z686⟩,Z1462,(R u108 Z2270 108),(R u63 (R u61 Z3226 61) 63)⟩,⟨⟨Z907,Z4010,Z907,Z907⟩,Z1615,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3437⟩⟩⟩,⟨⟨⟨⟨Z88,Z3512,Z88,Z88⟩,⟨(R Z973 u52 52),(R Z4034 u29 29),(R Z973 u52 52),(R Z973 u52 52)⟩,Z1693,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨(R u65 Z396 65),Z3713,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1178,Z4103,Z1178,Z1178⟩,Z1886,Z2782⟩,⟨⟨Z527,Z3896,Z527,Z527⟩,Z1382,(R u121 Z2106 121),Z2905⟩,⟨⟨Z739,Z3964,Z739,Z739⟩,Z1514,Z2387,Z3318⟩⟩,⟨⟨⟨Z190,Z3575,Z190,Z190⟩,⟨Z1034,Z4051,Z1034,Z1034⟩,Z1736,Z2645⟩,⟨⟨Z434,Z3759,Z434,Z434⟩,⟨(R u121 Z1249 121),Z4120,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1944 70),Z2805⟩,⟨⟨Z574,Z3913,Z574,Z574⟩,Z1404,(R (R Z2196 u41 41) u59 59),(R u121 Z3029 121)⟩,⟨⟨Z784,Z3982,Z784,Z784⟩,(R u63 Z1543 63),(R Z2432 u127 127),Z3355⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3619,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1095 70),(R Z4068 u45 45),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1772,Z2688⟩,⟨⟨Z469,Z3791,Z469,Z469⟩,⟨Z1307,(R (R Z4138 u45 45) u62 62),Z1307,Z1307⟩,(R u71 Z1999 71),Z2845⟩,⟨⟨(R u6 Z647 6),(R Z3929 u53 53),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1420,(R u108 Z2258 108),(R u108 Z3095 108)⟩,⟨⟨Z882,(R Z3998 u45 45),Z882,Z882⟩,(R Z1586 u127 127),Z2471,Z3412⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3656,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1142 71),(R (R Z4085 u29 29) u53 53),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1823 u44 44) u52 52),Z2736⟩,⟨⟨Z500,Z3858,Z500,Z500⟩,⟨Z1355,(R Z4158 u53 53),Z1355,Z1355⟩,Z2038,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u7 Z700 7),Z3948,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1476 u125 125),(R u108 Z2274 108),Z3301⟩,⟨⟨Z916,Z4016,Z916,Z916⟩,Z1621,Z2568,Z3470⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
