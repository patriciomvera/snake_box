import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2438909 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3211591) (lf 286739) (lf 286739)) (lf 10994736874783114616866) (lf 954875284611965122) (lf 1603340847750348836)) (node (node (lf 810733705035423890) (lf 3408249) (lf 810733705035423890) (lf 810733705035423890)) (lf 132503030833321) (lf 120410416439491) (lf 68727060930667)) (node (node (lf 6241361947) (lf 117659958689846) (lf 6241361947) (lf 6241361947)) (lf 16711622839) (lf 6107586627) (lf 8855513644349823500462)) (node (node (lf 125905424130211) (lf 138553766936676) (lf 125905424130211) (lf 125905424130211)) (lf 11732412989545260630046) (lf 122060556427466) (lf 3244301))) (node (node (node (lf 368669) (lf 3473749) (lf 368669) (lf 368669)) (lf 4094009387) (lf 118210990497987) (lf 196819494158374)) (node (node (lf 118207768879251) (lf 3441023) (lf 118207768879251) (lf 118207768879251)) (lf 29140480991253) (lf 15906480331) (lf 110016824881924623630434348)) (node (node (lf 1302559) (lf 131953878499386) (lf 1302559) (lf 1302559)) (lf 34638710399003) (lf 120960776315028) (lf 25233924152)) (node (node (lf 56628003282983) (lf 139654889193596) (lf 56628003282983) (lf 56628003282983)) (lf 140200551833775) (lf 121510733455565) (lf 3408153))) (node (node (node (lf 1812111379) (lf 3391845) (lf 1812111379) (lf 1812111379)) (lf 15906349229) (lf 12101424440460528091144) (lf 136904835915945)) (node (node (lf 10330428900450345582600) (lf 98967321215016) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 30239992635415) (lf 7449862223) (lf 9298226494919463764140)) (node (node (lf 14966841503) (lf 1736788) (lf 14966841503) (lf 14966841503)) (lf 33539064504349) (lf 999917878962077846) (lf 69826438225983)) (node (lf 1035923583082487970) (lf 855787295642878112) (lf 69825364451407) (lf 3162411))) (node (node (node (lf 46731190542357) (lf 3309933) (lf 46731190542357) (lf 46731190542357)) (lf 16040452267) (lf 128107668971721) (lf 9150666052579047833768)) (node (node (lf 1269787) (lf 102266661453876) (lf 1269787) (lf 1269787)) (lf 31339772813337) (lf 1513254010252525640) (lf 69826438291503)) (node (node (lf 11476983971) (lf 139652339056726) (lf 11476983971) (lf 11476983971)) (lf 139100906021021) (lf 1117012018962530456) (lf 3187075)) (node (lf 97318121808009) (lf 46734143692867) (lf 1144036915261587614) (lf 3473719)))) (node (node (node (node (lf 1597587) (lf 3457353) (lf 1597587) (lf 1597587)) (lf 102815948431523) (lf 1026937276964864197) (lf 15638241445)) (node (node (lf 1237015) (lf 3506553) (lf 1237015) (lf 1237015)) (lf 3691421747) (lf 1679437) (lf 59930565189709)) (node (node (lf 6241361941) (lf 128655075131446) (lf 6241361941) (lf 6241361941)) (lf 12416622761) (lf 51132995625029) (lf 1657386792662171696)) (node (node (lf 125905692598437) (lf 136354877866086) (lf 125905692598437) (lf 125905692598437)) (lf 12819325087) (lf 122060489179290) (lf 3162383))) (node (node (node (lf 1417373) (lf 3424599) (lf 1417373) (lf 1417373)) (lf 7315267629) (lf 127008023060679) (lf 15638257831)) (node (node (lf 118208171532435) (lf 98966247473176) (lf 118208171532435) (lf 118208171532435)) (lf 11363446580124630417428) (lf 14832738501) (lf 130307900350669)) (node (node (lf 6375596059) (lf 116561655005256) (lf 6375596059) (lf 6375596059)) (lf 11584834534455804051482) (lf 52232641470535) (lf 16712016089)) (node (lf 56628540203047) (lf 1564861) (lf 139103053766813) (lf 3277083))) (node (node (node (lf 5570224147) (lf 3539301) (lf 5570224147) (lf 5570224147)) (lf 4228259887) (lf 119310502125765) (lf 132506789388457)) (node (node (lf 119307280507029) (lf 116559507521576) (lf 119307280507029) (lf 119307280507029)) (lf 11437260579666835849238) (lf 16040730831) (lf 69826572574827)) (node (node (lf 10805829785) (lf 131955623329876) (lf 10805829785) (lf 10805829785)) (lf 68723570810925) (lf 119311441764553) (lf 1720444884026638398)) (node (lf 26940786663461) (lf 5570601027) (lf 12913148743045081579550) (lf 3211569))) (node (node (node (lf 10182981046451145187346) (lf 3309935) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 8781505959783715651750) (lf 8560226109437932765320) (lf 1630363545496281162)) (node (node (lf 120407060603027) (lf 119858847760436) (lf 120407060603027) (lf 120407060603027)) (lf 66524279136281) (lf 132505178595529) (lf 132507192090831)) (node (node (lf 24741763391523) (lf 139652607492186) (lf 24741763391523) (lf 24741763391523)) (lf 16980091053) (lf 52233044189259) (lf 3293443)) (node (lf 128104447385737) (lf 55531042054213) (lf 1876131) (lf 3440955)))) (node (node (node (node (lf 40134926082057) (lf 3342667) (lf 40134926082057) (lf 40134926082057)) (lf 129205167055019) (lf 47834058006599) (lf 130307766132933)) (node (node (lf 47832447000599) (lf 3391869) (lf 47832447000599) (lf 47832447000599)) (lf 3959873587) (lf 6241787981) (lf 68727060930661)) (node (node (lf 10537361557) (lf 139650191573046) (lf 10537361557) (lf 10537361557)) (lf 136901614280873) (lf 1531274456545771540) (lf 16175177961)) (node (node (lf 1026915284316102818) (lf 136355146301546) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 17114325175) (lf 51133398294557) (lf 3293455))) (node (node (node (lf 385055) (lf 3195229) (lf 385055) (lf 385055)) (lf 11879686315) (lf 963883583378350274) (lf 132506789404901)) (node (node (lf 963857191877664914) (lf 117657945423896) (lf 963857191877664914) (lf 963857191877664914)) (lf 103366442524836) (lf 1695823) (lf 132507057823949)) (node (node (lf 10805829787) (lf 126457259802696) (lf 10805829787) (lf 10805829787)) (lf 105015911211163) (lf 1540282755446358086) (lf 208915598770268)) (node (lf 127004935774371) (lf 1564849) (lf 995415378645057692) (lf 3359011))) (node (node (node (lf 10403111059) (lf 3457383) (lf 10403111059) (lf 10403111059)) (lf 4228243495) (lf 114912455614601) (lf 136905372803273)) (node (node (lf 88520954912905) (lf 125355600674856) (lf 88520954912905) (lf 88520954912905)) (lf 105015642742935) (lf 14966972615) (lf 69826572574799)) (node (node (lf 2617548835) (lf 119861129461846) (lf 2617548835) (lf 2617548835)) (lf 12685107381) (lf 119311441666201) (lf 2089213)) (node (lf 10920724715757726105608) (lf 13356277955) (lf 140202699612367) (lf 3391797))) (node (node (node (lf 117108257235091) (lf 3457393) (lf 117108257235091) (lf 117108257235091)) (lf 1369121227842879528) (lf 1663051) (lf 15906726091)) (node (node (lf 120409073901723) (lf 128654940913716) (lf 120409073901723) (lf 120409073901723)) (lf 66524279021593) (lf 131955422757064) (lf 140203907735759)) (node (node (lf 29140078370853) (lf 1966192) (lf 29140078370853) (lf 29140078370853)) (lf 1564735) (lf 52232909905995) (lf 3482023)) (node (lf 8560118005452542083208) (lf 117111478853827) (lf 1925315) (lf 3277119)))) (node (node (node (node (lf 110512261243017) (lf 3227987) (lf 110512261243017) (lf 110512261243017)) (lf 1053944578930204834) (lf 56630687948871) (lf 1062977070777794724)) (node (node (lf 10256777031044749778962) (lf 3539325) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 3959840787) (lf 7315628109) (lf 68727060930605)) (node (node (lf 12684861589) (lf 1523770) (lf 12684861589) (lf 12684861589)) (lf 16711622809) (lf 121510599237781) (lf 679987)) (node (node (lf 1368103) (lf 138554572243056) (lf 1368103) (lf 1368103)) (lf 105015911309471) (lf 68725718556701) (lf 3277077))) (node (node (node (lf 1695919) (lf 3318163) (lf 1695919) (lf 1695919)) (lf 11879686309) (lf 1646665) (lf 136905372803303)) (node (node (lf 1253401) (lf 131951596797976) (lf 1253401) (lf 1253401)) (lf 846777897163456660) (lf 5302214727) (lf 9298240007368016167116)) (node (node (lf 12819095707) (lf 138551887888456) (lf 12819095707) (lf 12819095707)) (lf 103366643761306) (lf 122610110881943) (lf 16980484317)) (node (lf 100617059360931) (lf 1548449) (lf 1826911) (lf 3227943))) (node (node (node (lf 46730922074131) (lf 3441003) (lf 46730922074131) (lf 46730922074131)) (lf 12819243183) (lf 128107132035269) (lf 9150666052579048063176)) (node (node (lf 7969822190145161576596) (lf 136350717116456) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 855785096552431766) (lf 1712209) (lf 61030076833839)) (node (node (lf 10699336765825203077155) (lf 128657222615126) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 103916399665325) (lf 136903762026649) (lf 2072817)) (node (lf 101716168335525) (lf 1630403) (lf 1144036915530088654) (lf 3522869))) (node (node (node (lf 99516339658901) (lf 3424627) (lf 99516339658901) (lf 99516339658901)) (lf 11879702697) (lf 120410416455883) (lf 15772246187)) (node (node (lf 981886983952629915) (lf 139650057355316) (lf 981886983952629915) (lf 981886983952629915)) (lf 101717107974297) (lf 5704933395) (lf 140203773452495)) (node (node (lf 10773132750418941878306) (lf 126459138850916) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 69823216705583) (lf 122610379350219) (lf 3178761)) (node (lf 58827831877675) (lf 117111747322053) (lf 59930162274341) (lf 3359043))))) (node (node (node (node (node (lf 548899) (lf 3227975) (lf 548899) (lf 548899)) (lf 10994736881380318609451) (lf 1026932878649893058) (lf 1603340847750348836)) (node (node (lf 954848893111279762) (lf 3424633) (lf 954848893111279762) (lf 954848893111279762)) (lf 16174686381) (lf 129207314800843) (lf 62129722712141)) (node (node (lf 4093911069) (lf 1490998) (lf 4093911069) (lf 4093911069)) (lf 101717107875993) (lf 6107586579) (lf 9372026984762097385646)) (node (node (lf 99517413499043) (lf 139653278580836) (lf 99517413499043) (lf 99517413499043)) (lf 11732696719070832476190) (lf 122060556427418) (lf 3260685))) (node (node (node (lf 630813) (lf 3490133) (lf 630813) (lf 630813)) (lf 7315234859) (lf 127007083520195) (lf 1612349146650951718)) (node (node (lf 100615985504407) (lf 3473791) (lf 100615985504407) (lf 100615985504407)) (lf 33538930286629) (lf 14027432133) (lf 132507057873101)) (node (node (lf 4228128799) (lf 136351925076026) (lf 4228128799) (lf 4228128799)) (lf 33539064487979) (lf 118761551593620) (lf 25233924152)) (node (lf 56628540153895) (lf 140200551833759) (lf 139103053766869) (lf 3490073))) (node (node (node (lf 3422724115) (lf 3424613) (lf 3422724115) (lf 3422724115)) (lf 8707709976289488486564) (lf 1477220814650114056) (lf 128108608430249)) (node (node (lf 88520954929301) (lf 100066832859176) (lf 88520954929301) (lf 88520954929301)) (lf 11437260579666835947558) (lf 14027448523) (lf 9298240007367613317292)) (node (node (lf 8191210140627843104918) (lf 125358553464916) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860085) (lf 122060287959190) (lf 210015244632158)) (node (lf 1035927981128999074) (lf 1597507) (lf 69825364451359) (lf 3195179))) (node (node (node (lf 46732801155093) (lf 3342701) (lf 46732801155093) (lf 46732801155093)) (lf 12819226791) (lf 128107668906121) (lf 9150666052578913616040)) (node (node (lf 10404368998033204142098) (lf 109963242962996) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279136309) (lf 1513271052884099148) (lf 110620845065368920025317422)) (node (node (lf 1368227) (lf 1785946) (lf 1368227) (lf 1368227)) (lf 12685058221) (lf 1117012018962432152) (lf 3195139)) (node (lf 128104984289445) (lf 55530236715075) (lf 1892581) (lf 3211577)))) (node (node (node (node (lf 1597603) (lf 3490121) (lf 1597603) (lf 1597603)) (lf 129204227498147) (lf 1630279) (lf 15906676933)) (node (node (lf 30238247673875) (lf 3187075) (lf 30238247673875) (lf 30238247673875)) (lf 3959857203) (lf 5167996997) (lf 59930565189677)) (node (node (lf 6241624093) (lf 131953610063926) (lf 6241624093) (lf 6241624093)) (lf 12416622745) (lf 51132995624981) (lf 1657386792661942320)) (node (node (lf 125906229469349) (lf 138553901154406) (lf 125906229469349) (lf 125906229469349)) (lf 17114325179) (lf 1810525) (lf 3211535))) (node (node (node (lf 1679517) (lf 3473751) (lf 1679517) (lf 1679517)) (lf 4094009381) (lf 118211393151171) (lf 16040911047)) (node (node (lf 118209782145171) (lf 100065759117336) (lf 118209782145171) (lf 118209782145171)) (lf 11363464594523139899412) (lf 15906480325) (lf 130307900350637)) (node (node (lf 4228112407) (lf 117661166649416) (lf 4228112407) (lf 4228112407)) (lf 11584825526706189451290) (lf 52232641470487) (lf 136904768684216)) (node (lf 10846928735012546469922) (lf 12819308721) (lf 139103053717709) (lf 3391773))) (node (node (node (lf 5570256915) (lf 3359079) (lf 5570256915) (lf 5570256915)) (lf 7449485359) (lf 128106595147973) (lf 136904835899593)) (node (node (lf 88520954929289) (lf 117659019165736) (lf 88520954929289) (lf 88520954929289)) (lf 11437260579116744491030) (lf 13893198023) (lf 69826572574823)) (node (node (lf 10805813401) (lf 136353669906516) (lf 10805813401) (lf 10805813401)) (lf 68723570810909) (lf 136903762043093) (lf 17114718431)) (node (lf 31339370061861) (lf 5033746499) (lf 122610245099727) (lf 3309873))) (node (node (node (lf 10182981059645553156114) (lf 3375473) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1450033) (lf 8560262138234951729288) (lf 1630363545496281130)) (node (node (lf 120409073885339) (lf 1474612) (lf 120409073885339) (lf 120409073885339)) (lf 31339638497305) (lf 132505178579145) (lf 132507192090799)) (node (node (lf 29139809902627) (lf 1867876) (lf 29139809902627) (lf 29139809902627)) (lf 16980091037) (lf 52233044189211) (lf 3350935)) (node (lf 6789194545579406164104) (lf 55531042086981) (lf 1925351) (lf 3522875)))) (node (node (node (node (lf 145138219417609) (lf 3178833) (lf 145138219417609) (lf 145138219417609)) (lf 129205167022243) (lf 56630151028807) (lf 130307766132901)) (node (node (lf 47832446984211) (lf 3416479) (lf 47832446984211) (lf 47832446984211)) (lf 3691405347) (lf 7315529805) (lf 62129722662989)) (node (node (lf 12684861595) (lf 109963645616186) (lf 12684861595) (lf 12684861595)) (lf 136901614280857) (lf 1531270608053633044) (lf 16175145169)) (node (node (lf 1026919682362613922) (lf 138554169589866) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 17114325167) (lf 68725718605901) (lf 3326223))) (node (node (node (lf 148439304618014) (lf 3277149) (lf 148439304618014) (lf 148439304618014)) (lf 11611234469) (lf 1035941177416278210) (lf 136904835916005)) (node (node (lf 963870386017198226) (lf 1245208) (lf 963870386017198226) (lf 963870386017198226)) (lf 103366442524820) (lf 5436465223) (lf 132507057823917)) (node (node (lf 10805829783) (lf 128656283091016) (lf 10805829783) (lf 10805829783)) (lf 104466222637226) (lf 1540282755446358038) (lf 208915598770236)) (node (lf 100617059377319) (lf 1564833) (lf 1135028616763703452) (lf 3178789))) (node (node (node (lf 84672462880915) (lf 3506535) (lf 84672462880915) (lf 84672462880915)) (lf 7449468967) (lf 128107668906183) (lf 136905372803241)) (node (node (lf 119307817394325) (lf 126455112319016) (lf 119307817394325) (lf 119307817394325)) (lf 104465954168998) (lf 16040714439) (lf 69826572574767)) (node (node (lf 2885984291) (lf 1753174) (lf 2885984291) (lf 2885984291)) (lf 12685107373) (lf 136903762043033) (lf 2089209)) (node (lf 10920724719606218145800) (lf 13624713411) (lf 140202699612319) (lf 3424565))) (node (node (node (lf 99516339626131) (lf 3482023) (lf 99516339626131) (lf 99516339626131)) (lf 1369155862660497452) (lf 12175256455500821782594) (lf 15906726059)) (node (node (lf 120409073868947) (lf 131953475846196) (lf 120409073868947) (lf 120409073868947)) (lf 11511025036863824265240) (lf 5839167571) (lf 140203773485287)) (node (node (lf 55528357437477) (lf 2031736) (lf 55528357437477) (lf 55528357437477)) (lf 34638576148527) (lf 12765570287955625001034) (lf 3514795)) (node (lf 8560118009301034123400) (lf 125907571876035) (lf 1925283) (lf 3309887)))) (node (node (node (node (lf 11275534473) (lf 3375445) (lf 11275534473) (lf 11275534473)) (lf 1053944579064422562) (lf 12027664488512367419458) (lf 1892455)) (node (node (lf 10256777044239291965458) (lf 3359103) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 1482805) (lf 14027432139) (lf 68726792429645)) (node (node (lf 14832345237) (lf 125356808634426) (lf 14832345237) (lf 14832345237)) (lf 136901614182553) (lf 119311307415701) (lf 24830951474)) (node (node (lf 30239321546787) (lf 139654083887216) (lf 30239321546787) (lf 30239321546787)) (lf 140200551866551) (lf 12839492372788973043788) (lf 3211543))) (node (node (node (lf 13825851550) (lf 3342687) (lf 13825851550) (lf 13825851550)) (lf 15906250925) (lf 44535120453701) (lf 132506789404873)) (node (node (lf 10330428900450345598996) (lf 136349643374616) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1499191) (lf 7449731147) (lf 9298240007368016167084)) (node (node (lf 14966579355) (lf 139651399532616) (lf 14966579355) (lf 14966579355)) (lf 104466155389082) (lf 119311441649815) (lf 16980353213)) (node (lf 127005875298467) (lf 1515697) (lf 52232909938767) (lf 3408169))) (node (node (node (lf 29139004465171) (lf 3457387) (lf 29139004465171) (lf 29139004465171)) (lf 16040468655) (lf 128107668906181) (lf 9150666052579048063144)) (node (node (lf 7969822186296669536392) (lf 138549740404776) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 104465886920854) (lf 62127843434573) (lf 69826438324303)) (node (node (lf 11208532131) (lf 131955757547606) (lf 11208532131) (lf 11208532131)) (lf 103916399665309) (lf 136903761928345) (lf 2040049)) (node (lf 92919941079177) (lf 1663171) (lf 1004422578034032798) (lf 3359031))) (node (node (node (lf 117108525703317) (lf 3473779) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849705) (lf 120410282221763) (lf 1071986469458493610)) (node (node (lf 981886983818403986) (lf 102266795671606) (lf 981886983818403986) (lf 981886983818403986)) (lf 136901614297269) (lf 6107619411) (lf 140203773452463)) (node (node (lf 10773348923201055662114) (lf 128658162139236) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 69823216705567) (lf 122610379350171) (lf 3227913)) (node (lf 58827831894059) (lf 125907840344261) (lf 195720318328900) (lf 3178821))))) (node (node (node (node (node (lf 141841429446674) (lf 3342663) (lf 141841429446674) (lf 141841429446674)) (lf 102816082665643) (lf 1026937276696404162) (lf 15906709733)) (node (node (lf 954862087519248530) (lf 3449251) (lf 954862087519248530) (lf 954862087519248530)) (lf 16174686377) (lf 129207314768067) (lf 62129722712109)) (node (node (lf 6241394717) (lf 125356540198966) (lf 6241394717) (lf 6241394717)) (lf 136901614297257) (lf 102157552558725185994768402) (lf 1974385)) (node (node (lf 125906229436579) (lf 128658296356966) (lf 125906229436579) (lf 125906229436579)) (lf 12819325111) (lf 999920078253801626) (lf 3293453))) (node (node (node (lf 630829) (lf 3359063) (lf 630829) (lf 630829)) (lf 3288703013) (lf 118211393167559) (lf 1612349146650951718)) (node (node (lf 118208171548823) (lf 3539327) (lf 118208171548823) (lf 118208171548823)) (lf 11363464596172608782372) (lf 14832771277) (lf 132507057873069)) (node (node (lf 6375612447) (lf 138550948364346) (lf 6375612447) (lf 6375612447)) (lf 34638576115755) (lf 120960574849172) (lf 25233924152)) (node (lf 56628003266595) (lf 9371806279240076607646) (lf 121510733455517) (lf 3162395))) (node (node (node (lf 5570207763) (lf 3457381) (lf 5570207763) (lf 5570207763)) (lf 1433647) (lf 1477224663142154248) (lf 136905372803301)) (node (node (lf 84122774184073) (lf 102265856147496) (lf 84122774184073) (lf 84122774184073)) (lf 11437260579666835947542) (lf 14027448519) (lf 1957999)) (node (node (lf 158331889238044) (lf 126458065109076) (lf 158331889238044) (lf 158331889238044)) (lf 68723570860077) (lf 118761685827734) (lf 210015244632126)) (node (lf 1035927981531652258) (lf 4765294659) (lf 69825364418639) (lf 3244331))) (node (node (node (lf 46732801187861) (lf 3162479) (lf 46732801187861) (lf 46732801187861)) (lf 16040452263) (lf 8560262142083443769540) (lf 1925227)) (node (node (lf 120407194837147) (lf 116560312827956) (lf 120407194837147) (lf 120407194837147)) (lf 31339772715033) (lf 114912858317001) (lf 132507192090855)) (node (node (lf 1400995) (lf 136354072559706) (lf 1400995) (lf 1400995)) (lf 12685058205) (lf 1117012018828214424) (lf 3219847)) (node (lf 101716168319113) (lf 55531042021443) (lf 1925349) (lf 3359035)))) (node (node (node (node (lf 13020446866) (lf 3162443) (lf 13020446866) (lf 13020446866)) (lf 129205167038635) (lf 47833655337027) (lf 15906676901)) (node (node (lf 30238650343447) (lf 3219847) (lf 30238650343447) (lf 30238650343447)) (lf 3557187619) (lf 7315497035) (lf 68726792478797)) (node (node (lf 85837127663781805736280084) (lf 136351656640566) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 16711622837) (lf 46734814781461) (lf 1657386792527724592)) (node (node (lf 125906229502117) (lf 139653412798566) (lf 125906229502117) (lf 125906229502117)) (lf 12819292335) (lf 51133398294605) (lf 3244303))) (node (node (node (lf 1679533) (lf 3359067) (lf 1679533) (lf 1679533)) (lf 7315234853) (lf 127008023044291) (lf 16040911015)) (node (node (lf 118209782210711) (lf 102264782405656) (lf 118209782210711) (lf 118209782210711)) (lf 11363464596172608667668) (lf 15906611405) (lf 139104127639757)) (node (node (lf 6375596055) (lf 1638472) (lf 6375596055) (lf 6375596055)) (lf 105016045559963) (lf 47834326425623) (lf 2072701)) (node (lf 96218610196643) (lf 1564857) (lf 139103053717661) (lf 3211553))) (node (node (node (lf 10134659219) (lf 3408231) (lf 10134659219) (lf 10134659219)) (lf 3154468903) (lf 119311039013063) (lf 136904835899561)) (node (node (lf 119307817394327) (lf 119858042454056) (lf 119307817394327) (lf 119307817394327)) (lf 105015777091735) (lf 14966972619) (lf 62129856897103)) (node (node (lf 88521290514584) (lf 138552693194836) (lf 88521290514584) (lf 88521290514584)) (lf 11658617006051033448476) (lf 119311441764505) (lf 17114587327)) (node (lf 26940786647049) (lf 5570617411) (lf 140202699612375) (lf 3326257))) (node (node (node (lf 86321931657363) (lf 3408241) (lf 86321931657363) (lf 86321931657363)) (lf 62125695688745) (lf 8560262142083443769480) (lf 1630362445917274154)) (node (node (lf 102815008776339) (lf 125356405981236) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119913) (lf 131955422773452) (lf 132507192058063)) (node (node (lf 55528088969251) (lf 1884262) (lf 55528088969251) (lf 55528088969251)) (lf 139100905971885) (lf 51133398278219) (lf 3416479)) (node (lf 8560118009301034123428) (lf 11953868503918762827842) (lf 1892547) (lf 3178813)))) (node (node (node (node (lf 145140366901257) (lf 3293521) (lf 145140366901257) (lf 145140366901257)) (lf 837765199746654370) (lf 56630687899719) (lf 128108474179749)) (node (node (lf 47832447049751) (lf 3441021) (lf 47832447049751) (lf 47832447049751)) (lf 3691405331) (lf 6241755205) (lf 62129722662957)) (node (node (lf 14832345243) (lf 116560715481146) (lf 14832345243) (lf 14832345243)) (lf 12416524441) (lf 1531274456545656852) (lf 16175145137)) (node (node (lf 1026919682631049378) (lf 139653681234026) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 17114325151) (lf 68725718605853) (lf 3178773))) (node (node (node (lf 1433759) (lf 3342685) (lf 1433759) (lf 1433759)) (lf 12684992683) (lf 1035945575462789314) (lf 128108608659657)) (node (node (lf 963870386419859607) (lf 125354526933016) (lf 963870386419859607) (lf 963870386419859607)) (lf 101167217803412) (lf 6376005711) (lf 139104127590605)) (node (node (lf 14966595743) (lf 131954818023496) (lf 14966595743) (lf 14966595743)) (lf 104466222637210) (lf 1540278906820018198) (lf 208915598639164)) (node (lf 127005338443943) (lf 1548473) (lf 1135028616763637916) (lf 3227941))) (node (node (node (lf 1220629) (lf 3359083) (lf 1220629) (lf 1220629)) (lf 7449600047) (lf 128106595147913) (lf 132506789159081)) (node (node (lf 119309428007061) (lf 128654135607336) (lf 119309428007061) (lf 119309428007061)) (lf 104465954168982) (lf 16040845519) (lf 69826438324327)) (node (node (lf 3422855203) (lf 125358687682646) (lf 3422855203) (lf 3422855203)) (lf 12685107357) (lf 136903762026697) (lf 2089201)) (node (lf 10920724719606218129416) (lf 1614019) (lf 140202699579599) (lf 3473717))) (node (node (node (lf 117108525670547) (lf 3359091) (lf 117108525670547) (lf 117108525670547)) (lf 97318524526761) (lf 12175328513094859710530) (lf 130307900137643)) (node (node (lf 837756402579759250) (lf 136351522422836) (lf 837756402579759250) (lf 837756402579759250)) (lf 12416639157) (lf 6107603027) (lf 140203773485263)) (node (node (lf 55528894308389) (lf 2064508) (lf 55528894308389) (lf 55528894308389)) (lf 34638576148511) (lf 12765570287955625000986) (lf 3547567)) (node (lf 8560118009301034107016) (lf 117111747289283) (lf 1053968771944300706) (lf 3350935)))) (node (node (node (node (lf 13423018121) (lf 3391829) (lf 13423018121) (lf 13423018121)) (lf 1417261) (lf 12027736550504854511682) (lf 196819964190790)) (node (node (lf 87421443301523) (lf 3383707) (lf 87421443301523) (lf 87421443301523)) (lf 33538661834789) (lf 13758980293) (lf 68726792429613)) (node (node (lf 14832607389) (lf 126456320278586) (lf 14832607389) (lf 14832607389)) (lf 1531963) (lf 121510330671253) (lf 2039929)) (node (node (lf 56627600613411) (lf 138555109113976) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866543) (lf 12839352759550854397980) (lf 3227927))) (node (node (node (lf 1204243) (lf 3514795) (lf 1204243) (lf 1204243)) (lf 12684992677) (lf 44535120437257) (lf 132506789404841)) (node (node (lf 10330428896601853558792) (lf 138548666662936) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 34638441930791) (lf 6375989319) (lf 8855504637150434525356)) (node (node (lf 12819095703) (lf 117661971955796) (lf 12819095703) (lf 12819095703)) (lf 1548349) (lf 122609976533143) (lf 139104060407996)) (node (lf 127005875364007) (lf 1515681) (lf 69825364451415) (lf 3457321))) (node (node (node (lf 46732801122323) (lf 3178861) (lf 46732801122323) (lf 46732801122323)) (lf 11745452199) (lf 119310502109321) (lf 8855486620552901755048)) (node (node (lf 7969822190145161576584) (lf 139649252048936) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1515577) (lf 62127843434569) (lf 69826438324271)) (node (node (lf 11476967587) (lf 136353804124246) (lf 11476967587) (lf 11476967587)) (lf 139100906021045) (lf 1117012018962530504) (lf 139654890193136)) (node (lf 128104447402149) (lf 1613893) (lf 1144036915530088606) (lf 3408183))) (node (node (node (lf 117110136316053) (lf 3252619) (lf 117110136316053) (lf 117110136316053)) (lf 16174686383) (lf 129206375243971) (lf 1941613)) (node (node (lf 981886983952621714) (lf 109963377180726) (lf 981886983952621714) (lf 981886983952621714)) (lf 12416639145) (lf 5839151171) (lf 9372026984762366017742)) (node (node (lf 95119098552483) (lf 131956697071716) (lf 95119098552483) (lf 95119098552483)) (lf 69823216672815) (lf 121510733373595) (lf 3178765)) (node (lf 58827831861283) (lf 125908377215173) (lf 195720318328868) (lf 3195205))))) (node (node (node (node (node (lf 1335443) (lf 3424585) (lf 1335443) (lf 1335443)) (lf 129204361732267) (lf 1026937276964839618) (lf 15638241477)) (node (node (lf 954862087519273109) (lf 3473785) (lf 954862087519273109) (lf 954862087519273109)) (lf 1080961229026328744) (lf 1053955576194228418) (lf 68726792478821)) (node (node (lf 4093878293) (lf 126456051843126) (lf 4093878293) (lf 4093878293)) (lf 136901614297241) (lf 1744981) (lf 1657386792662171728)) (node (node (lf 99517413531813) (lf 131956831289446) (lf 99517413531813) (lf 99517413531813)) (lf 12819325103) (lf 120960977551514) (lf 3326221))) (node (node (node (lf 147339658756124) (lf 3408215) (lf 147339658756124) (lf 147339658756124)) (lf 4094042157) (lf 127007486189767) (lf 15638257863)) (node (node (lf 118209782161559) (lf 92369177608216) (lf 118209782161559) (lf 118209782161559)) (lf 11363464596172608782356) (lf 15906513101) (lf 139104127639781)) (node (node (lf 4228112411) (lf 139650460008506) (lf 4228112411) (lf 4228112411)) (lf 11584834534455804051498) (lf 1761367) (lf 25233924152)) (node (lf 56628540137507) (lf 12819341497) (lf 139103053766861) (lf 3244315))) (node (node (node (lf 3422740499) (lf 3506533) (lf 3422740499) (lf 3422740499)) (lf 3288719399) (lf 1477224663142137864) (lf 132506789388489)) (node (node (lf 101715094462613) (lf 109962437656616) (lf 101715094462613) (lf 101715094462613)) (lf 11437233557518980268054) (lf 14966989007) (lf 62129856929895)) (node (node (lf 158331889238040) (lf 128657088397396) (lf 158331889238040) (lf 158331889238040)) (lf 68723570860061) (lf 122060220711062) (lf 210015244501054)) (node (lf 1384489) (lf 5033730115) (lf 69825364418591) (lf 3309867))) (node (node (node (lf 10182836931263069331474) (lf 3285391) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 16040583343) (lf 7969930299079227113608) (lf 61030211084331)) (node (node (lf 102814874558611) (lf 117659824472116) (lf 102814874558611) (lf 102814874558611)) (lf 66524279136297) (lf 132505178595533) (lf 140203907735787)) (node (node (lf 1351717) (lf 138553095848026) (lf 1351717) (lf 1351717)) (lf 16980091061) (lf 1794139) (lf 3227907)) (node (lf 128105521160357) (lf 55530505183301) (lf 1876163) (lf 3391803)))) (node (node (node (node (lf 1122313) (lf 3195211) (lf 1122313) (lf 1122313)) (lf 102816082649251) (lf 56629748359235) (lf 15369543845)) (node (node (lf 47830836387863) (lf 3375485) (lf 47830836387863) (lf 47830836387863)) (lf 3557187603) (lf 5436448837) (lf 68726792478765)) (node (node (lf 10805813403) (lf 138550679928886) (lf 10805813403) (lf 10805813403)) (lf 101716973658265) (lf 1531274456545771588) (lf 16175194345)) (node (node (lf 810742502202319010) (lf 131957099724906) (lf 810742502202319010) (lf 810742502202319010)) (lf 12819292319) (lf 68725718605909) (lf 3260687))) (node (node (node (lf 13691617436) (lf 3391835) (lf 13691617436) (lf 13691617436)) (lf 7315365933) (lf 127008023109831) (lf 1071984270166769830)) (node (node (lf 819742003801809042) (lf 116558433779736) (lf 819742003801809042) (lf 819742003801809042)) (lf 103915996881045) (lf 8707854109071898132676) (lf 139104127639725)) (node (node (lf 6375858207) (lf 125357748158536) (lf 6375858207) (lf 6375858207)) (lf 103916399583387) (lf 52232641372183) (lf 68726792364093)) (node (lf 100616656707747) (lf 12819243169) (lf 1135028616763703500) (lf 3277089))) (node (node (node (lf 10403094675) (lf 3424615) (lf 10403094675) (lf 10403094675)) (lf 4228243499) (lf 128107132035271) (lf 128108474212521)) (node (node (lf 119307280507017) (lf 1376296) (lf 119307280507017) (lf 119307280507017)) (lf 101717107859607) (lf 16040714443) (lf 62129856897071)) (node (node (lf 1335331) (lf 139652204838996) (lf 1335331) (lf 1335331)) (lf 11658900734477227884572) (lf 136903762043081) (lf 140203706269886)) (node (lf 10920724719606218145828) (lf 11880072519325024026691) (lf 122610245099679) (lf 3375413))) (node (node (node (lf 99516071190675) (lf 3441009) (lf 99516071190675) (lf 99516071190675)) (lf 62125695672361) (lf 8560262142083443753096) (lf 1630363545428901930)) (node (node (lf 120407194820755) (lf 126455917625396) (lf 120407194820755) (lf 120407194820755)) (lf 66524279119897) (lf 131955422773448) (lf 132507192058031)) (node (node (lf 55528894275619) (lf 1917034) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971869) (lf 51133398278171) (lf 3449251)) (node (lf 8560081976655523119240) (lf 112713432342723) (lf 1892515) (lf 3277117)))) (node (node (node (node (lf 145140367032329) (lf 3342673) (lf 145140367032329) (lf 145140367032329)) (lf 1053937981860438178) (lf 56630687883331) (lf 130307497435301)) (node (node (lf 10256632915856673923090) (lf 3473789) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 3959840803) (lf 7315497029) (lf 68727060930637)) (node (node (lf 14832378013) (lf 117660227125306) (lf 14832378013) (lf 14832378013)) (lf 16711622825) (lf 121510599237829) (lf 8892402629997261095088)) (node (node (lf 1026919682631073957) (lf 136355548954736) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 105015911309487) (lf 68725718556749) (lf 3227925))) (node (node (node (lf 1695903) (lf 3277151) (lf 1695903) (lf 1695903)) (lf 15906218155) (lf 1035945575865442498) (lf 128108608659625)) (node (node (lf 963870386419851410) (lf 128653061865496) (lf 963870386419851410) (lf 963870386419851410)) (lf 103366241058964) (lf 7449747535) (lf 139104127590573)) (node (node (lf 10671579287) (lf 136352864600136) (lf 10671579287) (lf 10671579287)) (lf 855787295844155546) (lf 1540282755446259734) (lf 1711436585126035516)) (node (lf 127005875314855) (lf 1548465) (lf 1135028616360984732) (lf 3309861))) (node (node (node (lf 29138736029715) (lf 3391851) (lf 29138736029715) (lf 29138736029715)) (lf 11879702699) (lf 119311039013061) (lf 136904835670185)) (node (node (lf 6789122479188201341064) (lf 131952670539816) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101167352037526) (lf 8781650092566125297862) (lf 61030076833871)) (node (node (lf 2886000675) (lf 126458199326806) (lf 2886000675) (lf 2886000675)) (lf 16980091067) (lf 119311307448473) (lf 2072825)) (node (lf 97318121824421) (lf 13624729795) (lf 140202699579551) (lf 3506485))) (node (node (node (lf 117110136283283) (lf 3391859) (lf 117110136283283) (lf 117110136283283)) (lf 11879702701) (lf 113813212455107) (lf 16040943819)) (node (node (lf 981871590655615122) (lf 138550545711156) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107974313) (lf 5704933443) (lf 140203773485231)) (node (node (lf 55528894341157) (lf 2080894) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705591) (lf 12765570287955624935450) (lf 3383707)) (node (lf 1400875) (lf 125908377182403) (lf 1876069) (lf 3547567)))) (node (node (node (node (lf 13423149193) (lf 3424597) (lf 13423149193) (lf 13423149193)) (lf 3020251173) (lf 113812943986883) (lf 196819964190758)) (node (node (lf 100615582834835) (lf 3408255) (lf 100615582834835) (lf 100615582834835)) (lf 33538661834773) (lf 14832738507) (lf 110016382146554406048989228)) (node (node (lf 8117414157133615939732) (lf 128655343566906) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638710399019) (lf 120960776315076) (lf 3080313)) (node (node (lf 30239724216359) (lf 139654620758136) (lf 30239724216359) (lf 30239724216359)) (lf 140200551866527) (lf 12839492372788972978204) (lf 3277079))) (node (node (node (lf 1543675923) (lf 3375461) (lf 1543675923) (lf 1543675923)) (lf 15906218149) (lf 1477224663142154308) (lf 136904835915977)) (node (node (lf 10330428900450345598984) (lf 139648178307096) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 34638307680279) (lf 7449731143) (lf 9298240007368015970476)) (node (node (lf 14966579351) (lf 119860995244116) (lf 14966579351) (lf 14966579351)) (lf 33539064504365) (lf 122060287959238) (lf 2089087)) (node (lf 819750800968704162) (lf 1450145) (lf 52232909938719) (lf 3522857))) (node (node (node (lf 29139004497941) (lf 3244397) (lf 29139004497941) (lf 29139004497941)) (lf 12819226795) (lf 128106595131529) (lf 9150634525732254580904)) (node (node (lf 7969822190145161560200) (lf 100067638165556) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339772813353) (lf 62127843418185) (lf 69826438291535)) (node (node (lf 1351843) (lf 138552827412566) (lf 1351843) (lf 1351843)) (lf 139100906021037) (lf 977398781112287384) (lf 3162371)) (node (lf 128105521160359) (lf 42336097181763) (lf 1144036915530023070) (lf 3424567))) (node (node (node (lf 117110136348821) (lf 3375481) (lf 117110136348821) (lf 117110136348821)) (lf 11879686313) (lf 129207314784459) (lf 62129722712165)) (node (node (lf 1286173) (lf 116560447045686) (lf 1286173) (lf 1286173)) (lf 12416639129) (lf 5839151123) (lf 9372026984762366017710)) (node (node (lf 99517145063587) (lf 136354743648356) (lf 99517145063587) (lf 99517145063587)) (lf 69823216672799) (lf 122610245001371) (lf 3195149)) (node (lf 10994520702001000833058) (lf 125908377247941) (lf 195719848296484) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p2438909 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1db6383876d10d92e26442884296ff2dfc45146798cf216225c3c69114fe2d5c3984807910a201a5c2c54913712e0e36a8b36970301dc1594b7f93d61872586c00900a22c325bec71d0eb92dee33c833a96f30c541e04b7786e21d12415c9eb10552dd6517874296e71a444414b7196421c9a438c87310e12ab638f8aad0a1d2dbe33f85fc96db1b2c20a8aa30e851e363c680329107220c38f4b6b882a14d25b4cb6516cf294c38f4b658d021cc25b1c00901e62c325b0c9f90cd51db63b688910e612d7e27d8b1e950b2a141524b5d86861cd25adc33d0e692d66390869111052d5e504888e9137226c5aac89d10d52d4e03e80de96a32aa439a4b4f95521d0a5a6c8830e412d2e3658b4993921d0a5a3c6c70c392d1602a8b40968701dc15b4abb814e2aea5a0c3dd0a452cfe0ba85fc954b2a943ed484f87ba119a3b7c84f0ede22843a141c983921c2259ec67d0bf52cee2a7872a9673018c1544b378346187a524c1a30e36187c5248876966b0b0c599c8a10fbf22143ef4b3191422cbe442884e965b029c17f80dc9657018c3b9c7730e492ca600380090be92c9e413889310ed2c961ec83d508d12c8e178872496432a8443f4b1f812214ca58ec4f30a1d2c6e364874296332ae45034b1789e6144258acab90bf92c4e39389f30bf92c4636487430eef226c3bb8b0f907e17f2586c4870b112c2e50782ac90432b6c1f4882096131b5430e49ad935a210a583c2fb05612c1620a862096071b5430f4b0187ce17ea57fc4fd0ebd2bf62dc858095f719f439e4af98d0e1cca57bc1a30c412bd627b84f913a52bce39289cd05891a2634483eb0bf52bc6148871a95df0cf41584aed8cfe17ea3b1c88d0ec51e2e3c5803295d7102c29a4ae981220b1a573c66f0cd612342394ae580be0a9a52ec06314b92b8e2dc85828efb1df40134ae18e6a2b7e5298722910726bc4414add89e6018c2884adb87d217ea56ccab90bf52b5e17787228ec3018c41085fa8ebf1d843af4ad5882a14c23b9c8890ee61442569c063054d21a601986e30f2220e4434480d91162032568c3d3093a101a167c15b059e0ad2567c2fd159b06dc0f94a3d86d628f2565c2fd05a52b26056803a958f24b4562c54f12a52b0e254840695830bac00880c0957f25842a5894e957b16242c0854700a216a407a49db8b52276a3e8c36705651eee3dd87d0957715342a24ab993e61c7a55bc1ad03e12ad60d782d6903b144c40e876d1567220438f4ab193921d1a557ca710e3d20264398808955b28e44404aab83320b5a554ca2d111d2a9e2a9872a8f77224c3dd4aa5913a20fa551ca170a6120a64428828954322744124a9f941220fa54ec03307021fc63c788670fe12a6e20a861c94ef12d453b4a9984f20f0254bc351056120ee184828507811e4e41d876b80661dac3c94a9586860ca2549c0f30b112a4638c8512951f0f442194a8d8dbe1d0a545c0f306751efe358802e8eeb1dd43df4a89945a20fa543c2ad150b287c39a4a8386ce0ac2540c3911439287e4d687d290a7287c4294a7f8d96187253ec6cb0c3d29ee1c282d49393272444d47a194e61e8253cc263007527764ee889a94ef12dc3a14a758fda0d3a539c8930fa121064498840907b22243d1c83d0f45189636a862494e31dbc44147a591161e92537c74709821d12536c357066929ae34885fc94d30b541da833494cf14c425f874294cb1b443a14a6386ba0cd2530c88713d6187a52fc3ff005d297627985128f7b0bec16a47718ee21ef252dc5cb14b3120c2c44a5787ea147a52ac6b7005d294e4408a5191262242527c54b0e5529360ad83a90561292e1c589bc94931db44264a478b72150a50ec2f505a9074650e81d0948b173c2a34a43941e0a923ecc7750fb1290640e876d147f22043914a3d86d200ba51dca2f0e452116392888111261f44154482385ee0b5a3b9c77310452086289884510e6208251cc893103928de188872a946b0c240c581ec94671b2c3938a318e8a28be43f8a2d913a226a515c72714531874513ca0910fd2896441888510dd288e2e685468f7321f43dc47e58eee1f92510c4291421287650e87bc943f110c405c773101528763b88a1b910e1c9a50cc4190a62130430e4a1790522214450480390fa200a50ac4fb0b7610642984a1388161872508c5490a89283e39289f193e21f42506c2fb05ad282e14583430549282644e884a940f0fa42ff4a05856e280e1b28a0186c600ba4ffc54b0a8527f633f866a93f71a1c33449f9911e215644e885493ef099c01d49f58d8e25b24f9c84113e3224c4404093812a024c4da49ef9166018c47549ed8fc227ae439885093d3015428849e7866a05042c149e581e6160a4f1c389066927863b8884493bf024416249dd8eee206a4e8c00502ee27424edc5a7005d276637a803a8f171e2c3bfc0270ecb1d943bf49d78d8e187a3afc75f000927562f9800c93a700144e8c0270ebe222c3be49cf8e4a0b0c4e6c87f139722743ed49c98eee21fc38f49c7901a222c40949c58c4225b24e1c6af0d5a00ba4e0c483137f17442c049bd86a20cd24ddc3770e8926e6214853e936f0fa449649b5834e06a44d9c00500661d8c446878a93631e2c01949af8e6226b63b78894935711b423584a309d926a618180dc934f029c2a249a580fa148a4d1c111005d) (ReplayFast.packedGroup 6 0x1faa3d0c4df088908a6145834316ba1ccc24c82290f7604140848bd90f4203023ddc59d0ed220ca114c171188a08a43dd81d48a6f2b7c1a1828b16ba1ccc29b8cb3821232c650782a68a6f12642ce88351946009a04bc5370a62012404b4caf935a1cca656c3fd0c3132ae1fe851e99532e3c622816b13a5329e1fb851e994b0a2c62282a70ed201043d480e29947283c62c4ca192de327e2f5896c993b0a2c64dc71b112932662a98c4e992f13e402e851094cf17145334aa38b8a2a8c5464c9585da0a2c1a1888110fe29445398b5d054e142c3c74c938852151a648c2230655323e2f185e5191b25b4645c6d512dd32264b88c878d9225ba642c4f709f21d8a641c1610429291e3ee889f058a1d1c0448a46961f1e3c5874c818b9600ea63fc5510852151263ec42f007531ee364899098f303842c1424b8496094c0e74c7789f201743b94c7594e21fa261bc2c517b630dc04c4c7392fa1b244bd4c7183322c0a637c4f30a6531b6145834100ca0a9a0e9c01103a51236335848d0cdd31ae0cc81ce98d305d45078b8e98cf05d43014c65899a2baa631c72118c31fac4404c5f8d9226ea452c79111493176319864518b725b4365897098b30bb4622c28b18891436154850d0bfd315e36589ba95eb05ac0b88af498ab13dc27c875e98a7140c3b34c518a9a313e0538542989b14043f54c4b834206744d94b7596ea1c82624c2ed0e45311e05382d4988b0cfc0b882a4988720343be4a17942e1d0a620c377058930fe36a87eb187b227c3a14c3b86f60de43c54c3985161faa61bc79d0f1930d63f5889e986713ec2994c3198620b9c17688de9863230417188c2985f25dc4b185bd12a530b614882c29857081c33d4c298baa175c01d4c27898e13442364c25801a0f642a2445788ae116c38b4c2380fe0d941594c21812214da453c8a711860bc445548a785d20b9c4534c1f87a6161a60ec9090d0e241260dc2f10022075209ac1350299306609f80b489df131c2774c1789a210da606cc0d182b26543438982982730244858b1b121130463638668981f04ec07a4c0d8bf6260a605c6870bf52e5e5cb898f0d0e25f2604c3770e8d301e46e898d15ee2442602c4d50e06177601a85e08bb3177401b85d8980704fc0584c01827e02da4fac9f512dd2ffe0af82b0972f1a04348897a94db03d42c3488d911a246244ec5230236147a449c0ab05a92236399888b868623aa433c00710cd22165ae87310d2223b243ac3430d2221d443eca1f0e6521ee01580f490f31fac310852d8a5a0b1a43ac1751415219e03b8839856a0acc11e819090631554417c63f0e5520b62aa88198c961caa40ac1730bf91fd61c28a6c804f1fd401347cd8fea1f32019c8390065001641c8004901f20e440a478390ce1e0a3b4c8670ed1141643e85048ecf21f43b347b590fa1ed23cec87d0f391e5e43e87968ef721f43bd47f9911a20c23fbc88d101d1f0e44687c28f83222c3e0471b910a1c6a3f5c893172d0436449810c8fcf224c41747b191261f9a3c7c89d0f1d0f3e44e83ce82b322740ac47ab913a20b23c8c7f70fd51c6e43c871a8f1f21d438d478790f61c6a282c8190a090f3e3fc83ce82b31ec40ac410d8f560432019c79100651e0e3c78032804f1e1c01347818f02009a3b4c783004d00163b480048ecf1d9c00247db85d21f6a1c1c6cb07052ff6391897296570bbc5954bfb8d8e2a6a534c39b14d12e6617f8b9897f3192c59d4bcf84662f3a5dac30d152d2e4e1848bb495d712745c948258c9a1caa3edc0910e4621fc44e87db104a0b2416281990e322bac3174bf782fe061c10b4bf5803203725f9c4e508cd2fc6050856497df10ec3834b3385862ccc3a24bed89061602439c48309ad216e439885a97d70df43a24be98032037a5f3c18903e92f9633a85868fa722143e94be39102215e449885691231c8c44888808d4b1a8c352802e97c3083419947898f1200ca5efc237042d2f761a5873497b7095412982c297b3017c1a582a697af04241534785804e20e43c24bd5955e21ba5e9c6810e6521de1ee843e8ec71d8c002476584e2009c3b287c890a3221c43988511102224c43b861d0e360f361e6841a97a3092412382c28ffb22343fe4bcf82ba06525e6c01901ad2f2e0b08332979317942f482170665226e44d8708978f285c58f4bc595521cca448c89311221cca5e1c133016d2f0611983328de71bcc3a747f1834e187a1c1c6cd0d9e00cc3f88382977f1b543a14bbd84260cca5ddc4210a892ee632b872a976f084401d4bb583162a5a5d9c5cd0e9d04c6098810f02992ec6513871e96ab1c240b3826b03d5212e5aa884a975f195c59d493f89f624fa3dfc7090e66294443646bb8d661efa35cc6b9005a1aea5d6c1b705a52eae148837706512ea60dd82da974f00ac01486bc9643105438f8b210a6d2e961bf85c70e8d2e8e2d685ab005d07960f381e508dd2e862598530973f0ed41d482d2973b1c84513862097370ad4158811901052e661c780a305a92e5e43b871a972b0a2c14488fa964f152c2904af195e22c9c58f478991161e225c9c3d3090d2a7e30e8a9f0bf52e461c5874e90cb222c432479f8066025c3c788670f3d2e3e14582a4971b0a244ef49af8d0e1cc2421c5fb135e210a5c5c6911715207e442881e97170fa428789af103d)) (q (ReplayFast.packedGroup 6 0x287e1a38734941f0d144dcc6990e65072653e8691039217f2428c68f0e6520ce2a88c4e900f068c61647d7833a187a206c40d11d51f3e28f87a187a6127420147838b061dee3ea85248e17162c29044db8ef61e02206c05b12ed0cfe20687a085d70ff4114c5490a3d026e2a68520812f168c290405b80b61d6c02d875712ea25c404b809b0e8a1b2465041cb8d96327a04dc343141d025e02d875712e225d4467837712060c041148941012e16e404d88b30396225419f82eb12a50cfe2a98cca85d7250414584f30e35072e2dc837712060d0c5ae87330b2e166434c8c3b193217144a9409b86ee0dec1a1828b05d6214443a87d70fb225ac3d1889916ba1ccc2cb85990d321e043b48c3b0f3a1ebc2e2814512a62fe404d892c812f016c3ab8975012e223c51689b8812f0a2c1a188cf12820cfc42888b306ee240c1bc837b16ba1ccc2c785970b321a6434086910f0230ec4b5879d0da21d0c450889f114620a43d8887109b615ac00f892d09ba025c38589530396029c2a982ab00aa036a04bc411012d15ae2ad881889b71e143e3834305161e0a19fc3430f9e1f6451688990e862d7439986d10b2e166434c8c3a8453016c3ab837712060c044b889750686233c1458a1f0b721d041148b5d112a225c5c487d3100e2cbc438833f11661564665872b12a6136c4b581750d2220ca26dc82d0c6611064968a9b12d90cfe3a0834305160bac5ec8875054e31144b58055105a24b4008833f1876137c34b8706867f171425e84b512a611042a58b4084531d041a1828b0b1608a445985590a42015450587330f7e22543e982a703960aaa114c74105d621d44b5882d125a08a42e0856b0b2a164c65c833f0efd08a600882eb0e82141c1458229112a225c3e9887117b231143dd8cbf09b612643834a1f80b61d5c4b88975068626e4507c89f14a21ccc505c6810d2225bc2f2896a906720cc63349b9999e1d0a428c2eb15a520de50f82a68f07282c652878290672d14155482f8dbe104c5bf8a8c8ff30ff429147a189fa14c23c1c32b02d60802341c54b0b3718cc395453789f61faa20ec31906810f3e27985308683156c417419b8a9e26e20a3cc0f0b0d0436648858080b725cc02d88cf05da20cc0868941192a2ff2086c50705da159c29b405b80b6228453888cf189225ca02dc28b106e25d4467897305da33442dc819b1166016c6178c510a9a240c665854301122bca02dc8b30b72233c176897505160c7402d854d141e316202dc8cf12a622cc18e828b0b7225d41768c49110229cc62c8557125a221c4f5805b12da10543d087410c39016e2dc897511660bb4145831d19463124440888710fe29cc4388c590aae24b402d87450bd6334c4b7405b94e617142e385b912ea168c2c180e10b0211c42b382ed0a0e0a2c1bc874119721e0c3fc87af0eb2051c4b885eb12de0f7c2cd877f06820434152805500b605ac292876307ba13f420683ce87bf137c3418706833716e44b982ed15f6258c61785c10b86107448183771376066c647896c833725cc176828b170a24b40088ad719462204443887f14e620244e58ae517b60b1416189b10112022c0cd877f0a8e1d8c20583df088510762dc8afb12c616f42e185c112e610744b682ed0e4221443d0ca330f4121464408a7315ca22243d182bb05160de43a0878d0f061e7440187af028a214404dc011158202fc02b809a883b25cc176828b0c362e14496801115ae328c440888714e6202457285eb12de313420e874519a71b243d0c75912e110761bc8cb90f1a1dfc4018759083a1e844b84afb817225cc176828b0b4616042c187d50a4214941ee83d315ae2204443887f108220244e58afb12d60ff449685630022110c2058cd312060ddc16280890a8d334e2a380ab18d317a40064afb85da31a4633833d15f533463a1875912e2333e58d8ca18d963282666c4850019332620580110885324609d85868fcb06e416947d58222013c040433f85160cfc1378c450faa1f3c43887e519221c22661ca3d0e7932f61bb8c8f83461c844e68c2c98b3168c28f85210b06160402a8111009e03d41e9849d054e00dc19e848717af270c39e4af585162f5a41bc28b12ea233c4b9894105da20dc60487470e860dc43ac897116361c84368896f110232e45398c5918da1dfc2448a3d191e018c154817515ea25ac2c58cc0991f240c14588b305fe311c6618952906f233c1768941051620dc0318cbd19463124440888714e621c415382a9067a05d44b5875912e22bd42c58cc10e7a25bc33e86c90e8a1c1c25a8cbe95eb05d44b58c49110e21c44408a3905da1dcc28a8af5092e123c6478706906f250441b8cc912c5332e1bb8c4f1205332627a88cf051631846244cc78a161faa65fccb9197e12443bf4837919e0bb44a0828b189222043ac8971106e1d1451986c9194133162f5896e906f159c459837106ee240c17f88370b8a311c4a9483786f20dec3c188370b92330e27987ea99831a9c39e4bd786822f5a65fc74119721c1c24c877e95cb0a2c1a08ae4997b0bb439189f118d9328e1768ca299770d143998223064d32e61bd8379136132de34e881498830a446204cb58aae32aa419c973141e25cc56f834305160a9c4b98963063a22345ae84990b2a28fc4198c4d19512aa65548746994b049c6524833808a) (ReplayFast.packedGroup 6 0xa443f54e2786ee30b2712c007030a2e6a02bc0570551388e575858097ab2f543834e2187360b4a70fc0a705f20b5a70ec007010121f61a1887c9c37018c17082a69c330d0c3994e1786120ac270ac52d163d384e0ae81909c230d7439e4a139426119a707c5570a4138360d782d29c170c3c2ab807d17d1382642085fc8f9b1f341384e078016101a702c289058d05460a885fc9c070e445654e018dc21d14128861e9bff089c152484b868a212a6fecb670e6937ee42085fa9bf328b46044df782ce281a6fac191056137ce3438af90bfa0cf40b382b09be3056c0c84def8d2a1df26f6c1f503e6056c0ca4deb87ae10ca6f4c5b916e9379e14482a69bcb13ec2de8ad49bc71d1c09585329bc326e43c54ddf89e62ab26eec5990e692fae3698bea9bb70bf45d64a67954228b45334dd98dc21d1225ac4b509821c1a6ebc1670bf9375624285809ba719fc58a4dd1856a01345cd4a9185de27c40318a909b9f0f642194dcd80a2160a6e5c3d9086d372638f89f30bfd371e5d88bfa9b8b03cc19c4dc38d0e17f26e0c0ab0a8d36fe17e82d49b7b01c42b148438d22210a6ddcb2f0c3936e61ea84069b6f03cc2c34db587aa100a6d9c3d51b0536c63f587dd13bd36be06f80dd009a02da6d6c07d0a4136ae2368ced08dd36a61c28da7022226f26d3c2f5056536961b589c29b470d741994da18cfe19a2296c7190a59367e47d89271706247a6cec2d71a8e0b526cdc2b11b330d641ad802e95a709245694a378c8228da6cbc7310e6a1a5c1a3877c9b2b282430e4d938cfe2b6a6c8c5cf01de160a6c7c54b0a3d314e256811d005d14062808c529b1b13d46314b018d362c026c5c5e718d1362639089f315d9361e08c80809b0b1b1c478480792ae201c48b4ce585be33926c1c4ab080536063a885de9aff16f43a14d7d98c21c7a6bdc557010135e608980f49aef27244dd4d75846608526b9c1170299290e1718289148535c615982b7062206424e8c3eb07ca2742125c1a10496187a0e6c1cd017905ce0b9816d13a535be17e8385175935b60b7828d055135ae17e82d89ad304dc0584d678b7a2c6a6b2c5950e69358e2e187469ac30d2c02f82ac9abf1cfc2064d5d8b8a2a326adc0a70ac935661e087150eb9354627d8d509aaf0e3c0584d558daa1d126a9c75108192aae0448aaa9aa316f42994d4f94ee138a6a6c7790025352e2de8746997f190465f41258dea17443a74123828a048c09287469a930bfc0538a7a9a8f098c0e04d45851e1faa6a1c12f1539350614a84f90fd534fe25984e29a7b02446374d3b86ba0ada69cc58f0e6934de27a858f0a2134d61ce83329a67084419d4d318f6a05ea697c4bd0c3934b6108839d067510462e284110a6134ae36487449a5319043954d278e8e29bc2e44d258ec6333a691c6c913f91b6e36d87889a430dfc162812d0e8d347e24a873093730d244dc4d1d86fe346e04682c48fdf0d3c3b487ee9a33165c39843a7856a0e9c15b4d1789760f1e1e38472869b1da43f7834c9a2b068c1738d1394c21c82688c38b1a1f0d5c1994d0d86a20cca524c6c714910a1e12d82869a17042c0838b169a1315442a14d0784f209a2682c343112133de67b85829a0706cc1c682d89a030df45ed874499ff05d45894cfd98aa1ecc0bc487d90fa0a9a67dc753081933e61f583e513a533de26685868d5705dc2fe46a98d561aa40174cf5862633ce03e82b28d8300ac01486c099e3105c20c89b299df0db41b7802e99db0f4421b4ceb812222fa674c84d0c3d339e19a8235067533961448b3f034620fc50489cb0c3e0b1c161812b070528963838a250e41338e126815703fd2f7e19a833904be2f7a648cc910bf51e1e3c38b6e970f0e6c19949d182de2742437c34910971a7439943e7851a1faa0e4c6910d9607243a28743025e212c1f3861d153e2e1c4268b2f092a2104528886f0bfa1ccc383810b04561df453b878887cf1b2c0e4874510961d0c34883e710de21b45c48a510bfa17ec398873319c31254085822b19bd337617d82d287cf1b2c0e48743097a0f9c3a2884b025e1a443838789102633742fd89e1112e1cc4248c49109c1337625e848f09c1072636586911142227c4518b89165e294443885fd0bf629f40e487310e661c241158495048e2fbe085876487cf1b2c34883e70e8622844518b8910e22fbc2fd486b8a9614fa1f3ccdd0d961a44437886d10d62e245288a2d0bfa17ec39887330e8a08ac1f3810b1096337e3bf8cce99bb1b2c34887070e12137c21d85fb107e278451688970e8a1cc4399884b199e042c113877e90971b2c3488251049229f4425870899b702344da4cd986162a5a66bc5d50df21d3a66ac137015d334e2f68cd18bde0032667c4bd025e26c2665c2c504a20b1a65fc1b7060a07c2652c057051e0a9a52fc5210a46047452f4a0198462802651c6130c2a12ba650c3f9045132562a284d1151d32461ee851e991f013404049f180c62b5c4f882a698b3054c10f820098932d9c39947e989e62dc429946678fd2228419386670e892266450882918dd15ce44787ab0ae51e463c88898988b28ec604479388960f4420145c98f2617225bfcb2f15352dbe0ba8b6e968b1d0c58d86cb13092d065768afb95122c6a3c3c9e10f0d2bce1bc8ad38da61d1252ac6b514a92b062708027102d))) (q (q (ReplayFast.packedGroup 6 0x25fc4c4899d1aaa2a2460549f3933e268438f89f318193d163a28f4392f61b544bc4c019802268263dc99f1b92260a600c99f11ba260c60a8cff11f10eae15b8cd9010502162f48c7b010a17bc67b832d0e7a03ac198838b000e0f7460085b90b9617cc54f845b08be0fe429083ab005d2a7e54f89749e5f0c4475f4a9f972e2a7c4bb8b4511422e2459785fb12f625544bc8bfb125d339618882b0953f2e5c4cd8987131e25f44ad8761153d300663d808519ee0cb407583310016001c2c084790996100c017886b08b6117c29083ab82be0eaa0e7c9811316236c48788f70512073a1d7c8dd1306263447c8ce512210eae01b824307560ebc1c28bb51b5e0202042c5e901091d864c384151269021663d838b00160f742038ad1080a00ac251845b08be112c31f86571e5e172c2f98587065a057c2dc80070e7a021404182b71e8623dc4cc895f132626044a688bd0cfe13cc3b04085870a30045da8319010a036a7a1cb9706e20e144bb874711422e2459785fb12f625e44688b83120931ee2f48c7a9e5f17cc2d984d698f733dc198832d18f611e4075802f0bde3cba79cc8d712fa265c67f88f29e5f196c0be827f048531ee79c8cf7065a1cf4075833107160f742f985810b723d141fc802f1e5e0dc42dc8b971e8e2e5c2dc837118f6059c7a18c0d0c062ac44bf4c7b848609ac7a18c0d0e8e22844518a7110e21c7c63d87089e8f266c4be8747151217ea7a2c5ef0cb13d0e41f89e1145a221c38f89911a56267a79cc38b07ba2b4479c4f4186ae1cf279fc999133a3cf64c98dd313013cee301896a9e7317cc2c08587065a1cf42dc8f2f172e3cd679a8f378bf625aa79ac9e1110e3cce38f89729e630ac415b830f01053cbe4cc89a113262d044c04f2d8e8e3032795c95512b62bb44ac4f2995a21602793c289139d29261448a489e4b08bc3c54f238b9e00ea790c0f1007539d66cc8e749e3f04f409b833a9e3b0dcc1ba89b09e37062c18482b88db3068436c861e9e331a4458a4f17850a18f40f94f1599ee2bac2c34cb18a4a01546584f13963a143c27a89509da300bc5018ed09cbf05fc72f4f118952280a787c2990f1d3c3605485469e1715346d64f09830e0ae274fc07d1d3d3c1e56884689e0b17b40064791868638643c883289e07029c17f82d89e030d0c5e94e738a9239ca77fc1b305b53bf60b7875e9df70e8477cc3a300753bde291889d01013bd629280c90a3d3bce13c81ea9d471be47514ef1885a0032777c2fd1d9d3bb61c283349dd702ac66949f789aa05044fb4ee9871e3b9e1c6803a8ddf1bb4377803a9dcb1ed43c04ee385ee2eb2770c2f71d9d31f60de8c7d0a8d31e62c58c789a7f110c69f844697371bd43a7483d85ee3902393cb9b010600a40c840bd85e20044393883d01790746178801103a13b7e26284309dbb061415a4edb8df21bec01d4ca3856a0acc41c8ca314053b6621285409daf0e6c3a74ed58cf6059410a46db8dba1b6a769c2ff14f53b4603c82b29d9f06dc16b4ecd8e2a1c441214ecb964e363c08c84ab005d3b262c1858101d63b1e23f802e9d8b0d7c5f04ec38cae1554182872a9d8306dc701476f8daa1dbc5814ebf82fe0ac275ec8a1113e215c38d8323864619aa75dc1bb035e198275cc339027203da75bc35506a600ba1b0c36106be00ba75ac38505a53ace3a28a6f10d13ac644f87b117553abe07b802f02720d7c756c20906651bae37486eb00753aae0388e0e9d5308bc1a64ea789e6318a4e7c1a3139d3a9631d86ed1d47109c3174ea18b4a16840174e9f8a9a148a74ec17f0019045e03e81170a413a6e17c8e929d3308fc15b4e978ba2174c01d4e959206068c4b64e93940233ca748c241047e0ae2747c07906160aca746c53f0a8e15440574e8b805e276c23d85809d13133c53ac58914461604424c1151c951f6638f890c8eeb150c125c04d015d073e16f81a302ea17fc41f88491412272c3ba87d90c3e188416182c70496073c15282a9097e04ac11381070f1229d2743c009000e101c01681949d0b16842c34e838cf617cc12f82149d0308fc0174e7f81560b6a73ec009016139ee37d874e9c9704dc7254e77828239da73cc3e9087d39de09c85829ceb03ac19c4e73884a14fa738c6d511e138de32a8e369cdf0ba446f4e6d8346069c0bc4e6b872a0e4c01d4e69827a014a733c37705220b2a732cb4f0e61398e20688e09cc307244794acb83662b2a72fc1b103e1397605480ef00a5341e5a789ae832f056c68381969cb7105454fc6d5153d3966470829111bd395e24f84869cab326c3984e53923605d44624e518b12160408a80f49c9f00a42db4e4d92421a4448d4e4b80a203d26c2c8f31b0a23ba724c9410b1e258a723c4c30b12160408a8e45894a16da261c4c3093613b2721cad10b12160408a84a90b6d39060d982d29c7f099c3804e3d886e38ee235846d0946101a71cc01903e938de00c81f29c6b099401d4ce58d2233926afc29b1c652e360e38d5e93e30bbc4f8405b8536016a37fc2e117191bf634586aa8b671bf401c86fe8b5f16bc01585b29c67071c206405b8e7e016a67fc2ed19fd340e17e8d02990709746414deb899637aa6d9c60b1b6535d60ae8d7499ab014466a4e3188d613142374d6980a235a2717c07100a538b61fe85249c570bd41c882d29c53) (ReplayFast.packedGroup 6 0x16227eac97f133a210c4cb4f45810a36e62548db897db2b44561887b801221ec2c44a118e6222544478b89145a3e7c2fd8f4493ef210452887311ed921ee08a813901e902163038084865b366415b408590f639dc5088fd71fb23f0419680851faa1e844fb8bec9fb30e1c50843af875e266a7ebca11065a02147e9cdd51f9b2794006487b942202145688db710f53dbe328863f0e052fb633d83310b0d28463038a1094db2fb401d4a1194220cb45368e771fa23f4c004803b19ee13547d48f6f1f993f4e042832d14da39dc7e98fd587e200327e9c7a10b0e03d40158db49f9b1e847e684029fa316042c187a11f523dba508c085065a29b473b80391f960f543d0800d08b6112c2908fa9009a160c508874d0bc13e864bf899f133a3e844c44fcf8e42241417488b49bf31c7c6e4887f123624146fc898294db2b445368fcb0076160426a8db91f9b00b47414fcb84ce30ac7414fc987ee3f1e78a8fc581e600327e1c8a1165e3e927e0c03b099a36da7dac9e507a61602780c923132226744cb8f0111e93ec65018b4294030bd450082b08ccf355448e828b0686199c70c4faf9326243c4c58b8311b51e4614587909f5b151c29f855319a9367e48e8d9f11890cb6303832c900f240440388ca9f4b25c44b6896f12063dc44674f598ba200ea7a4c243005d3cee48f86811241388e7ae8917163e22b261acc351aa9328e475805b12312e5e2068926865b02141968f1501e621ee1ea800c8c730dc41ee8fae87a70f4c006432d9eb20cb473b8085194618e443d83a51c4639dc43d83a5007217843ae8fb1164d2a7e778854490f72e5c2dc8e7706e20f747a4887b08b6146c7d783011e76190454f4f3b9f1e25dc3a388a117123cec0b382b5081a394e72988e0972f0e3473b837107ba3eb47d28fbf06023ed422d8975172e25dc7c288a117122cbc2fd8f569f6b3ed429083d30f42003432b804d1b393efe7a389f31f7b27247c24fa59f4a116c2a586589f5b3ef431f8fac9f7b24642c083dd07a61e8400686431f76219c2064fbb85ba0bd42068f7c9f6b3ed42c24e719ce223ba7dcc97f1322267449b8e5b92ba26243438e5a9f6f244417188f89f6b3ea42904fb385ea20e243dce771f62148231ccca3065a0dc41ee863910f53d261c68c808c7316e431c875b1e9118e62dc86391f5d3ec67d48f149f5b1e842c04fa58a8614fc01d80ab08560032711c0391c453e7602880b09e97103448f891b124a248c4628f4b11c13e264c986d51315328e3a68ca29efb247c48d89231b1224827a8c30f0565328e196887b9e2a04e47d48581093a0f4c7b78402865b21ec568832d19453ca60c9824299473d4443d837119463df47ce8f29070a0f542dc83dd1f1210127cecf511efa19441ea84049efb328c1b883dd1f623ca27b8c1a313ad3d461c3887a9e9f3dc47cf8747114229c43908f4e90f72b4404283dd1f4a21ec65185810b721d643ab83711f59328e5688a6d1f6521ee5688a6d1f3a0dc41ee8fb5074a3d4443d8fa90b023ec418086510c7e195c4ba8ca31ef93ed65688fb3937e00ea7d8c5b91f5f27cc3a388a114e23cca7d6cfad0e8e22845c48a710e3e25fc4c88aed132d3eb64cf8ab913062654576899a9f4b2b442c38fa50b013e2631f86571f113eae0b381ea9f33267c7cc88f89f53013c7bd4fa78a8a01446694fa5806a21ec22f845b0072051c3a6838d075a0ecc2f0854500a233547bd80de9f472e5c3994fa18392265a7cfcc0d134121ee2028409001221ea7cec459094610227cdc1671b91051e22583d1080902160a380851cee3e420a3c0851cee00ec2f485f3028d3e664c18995133624441718d88828f00d40a380071f32116c2908f7b1e293e6601a800b000e100c01580f51e293e3e5cb8f8f13013e5e399891b068623b20a3c5e9028d3e561ce8f93873e00ea0a3c147010a2b442c081411f230e1c01d4f899f123e343a388a1171217ec5cb8f8f932619fc4cc432d8e7a0cb42c34f8d91a225e44bd89051f1735545988b829f1323744d0898d132a266c4888c0d034620fc50489d6828f002c0038607080e2b4401581470b013e1e2068f5312453e1662d87449f0723744cf88f905da23744c6899f139e24427a3cf47133d3dc641f89e1145a221c3a38721133d29b60a081390b0902160428a6d1ee2116c01b800719ee3dec2904f8180b62494462891b1e96247a7bfcf751efb1034493891b123a07244904f7b822203d27b8c5e91ee13de63268f77881a24627bac40d12493dce20689229ee300dc042800b000e100c01580f519ed2c164b0898d160a24ea7b7c45b0a413db64c0899915da264a7b5c8ef11ce23c45fd88e294db17a45364f6989e6254a7b3c94909e6256a7b2c99d1332264c46d890f13161b1c68a4f639d2a233a7b0ca031ebf0bd41584f5d922e13cc48a4f5b88b6112c29f4a6d810a00dc56880070016101c0158a6c9eb30ea439e4f5195a2161a7a4cf5113e502162f480850eb63d227abc97b12aa25e4497841516113d562ff8c0b11e205d446a4f5195623d1a7a4ccf7065a1cf47a485f307ba0e2c4f985b906e21d1c4508b8914e23d427a9cc310e413d4639e83dd0be61c7c7a7c99112fe302c4ce4f4d861633ca7a4c08519ee0cb407583310b0211e47a44f4b8d0e33fa7a4c02f0506057c1214f479322)) (q (ReplayFast.packedGroup 6 0x2141ee8f4f08b6117c225863b0caa39c450d8e9b07f227cc7a38f5b1f0e1c8416e8e929d370f742dc8a1b1586101c56889f30056161c7a38f5b181e392c390804f05ba036a738c5b91f720fe47fe8e7120063a6c7a54e719ce2248c17a840c9ce33e047385003a0063d2c433800d18060b640ad82b50a3a01fc6078f14a007172c2e78fff91261f9601d87e5001939c616e872110fe28b43a182f51ce13ff61ee89f29f732b0c2038ad10b0e00ac6078e4b0276001c2a285e10072070416c82f51e953d3e2dc83dd0f42100c20289f300563a146078e4b02763d3c31e8fb90b9600ec77f8ffc9e9f3ffc7a78f4b20030c2c4334fff8cbe18a416d4a1b94363d1c7ad88a70e413ff67a3871f1eb7220443f8841145a3fec7ad87469f733ee438f888110fe210451687431e863e247fbcc0b12dd3d3e4f98ff71246236448688bb06ee0b947a74ff78e3e229c4408f4f10823d6c7cfc92506ee243a7adcff506ee3fda403c7551fce18ec32a8fe708be116c1ee8e431ffa18c42c5851d1f3e3d6c7a5880706162f0e06f88671786036a403c8071e8d3e7e4c1899513423e7c4d689ae9ffb3f9c72183f91e96280c17a86310a3a0aca50dc99f12223e7c45f89e105d2286a403c8a70e3e2204443887f108227ac51689cb1b3e3ebc7fa829106ee302462087eb0a56201a7fdc9251316264c4878ff98daa26ea7fbcff712353fd67fa890497b70a441bb8bab1376348465d8a6f068e2f6c3c54ff79816247a7facc1d0bf53fce03b800c9fd716043188ad09fcf1e842018f6f895216027a3c923121a0ddc7a34c7582ea23da4fbc5a3158518c62c08fd1006e2baa26ac71f18ea0caa1d7cb2901e902161ea808484cf099c36586c91309099e4c386d5131d08c618682b2810b181c4fb8085095218c47ed8231063a162c1b883dd080e100c2d18ea10cae18fc106838b0be6099c241857d06720cf46cc83af07330e641cb803a875f073c1d78b511f09099e33d82671ede1354549ca93001927de30389f69903320443549f7810a12a43188fdb0462162c1ee84070806168c31f838b13ed216e44a88971712216c508c5fb12f625f4608897893ef3e3c1b889f7113e3e1450889a09fb7191432884029f171c7c4408a510e6225d27acc39d1eb118c61ea86309eab241417188ec8c6302142548feb0b463f9c318875d1e4f192432a84028c6302147f585a31fce147411884a90b160dc431883851e4e18541fe832d0cc217ac7aa89731ea621fc4b88a2d190f321c3a24f55932a266c4cf8b6913413c9e0428feb0c62168c2c583dd0cb617ac7ed4631810a3fac7f38ea10a3a08c425483711eaa1854318832d070a0d4c1418243041a3e0c793899111b226247c5890c9e4f30c47a9887f145a1d147388f271aaa25b2793c98511aa3c9c4844f83922223e41448f829eab02147f585a31fce3a8428e823109520dc41ee84030c760e141a982831eaa0cb411981831f1b3f1419c4f55863a073c7aa8f29841a17cc7944f559e8e30047a98f8d110221047aa4ff199aa15027f7c5d10dea21ca7f6c5cd0a7d3fae042860715853fa644389eb1f493f9e1c582318c0e08c27f2c92316ba23d27f1c48300753f8617389ce9fbb21fc516874712ed3cee7a28f3b0e613ef61d8825f04853dae4a684f312bd3d165ae8ee791e62d944784bed856e0ac417c8082963b046c08e82b6948300dc7f049d985ee0ad23a6c917012222b231ccf6b11e510264c9893912be262c5fd8998859b290458e425985f20ad2118c3d50c72021412c85791f9605046dc8ea10be6168c28e857b081212a41ee840308be1d344ec85e1074a00342f584d50cf6014c6ba8231059a0b447d881eb1efd27660a08f588e9b05042f986510caa1d341d28fb310f7103448d89231ca6372212cc4090c720214254879307ba21ec22d845f08b22fb42d2851d0b460fc44ec8fe31dce09647a285f31fba0c641d98dae84b33d142d1858b06e20e9413182590be617ac7ee865b062a07ac0b38fd51f7a31ea773cf450eba195c31f8ee704ce3dbc2f984830602351c2c48e4b05ad3b9e4398ee69e8b17cc7a24fe38caa17cc1d6800d10ce3dda7eecfdd07493d1609e81391f752766042863910f611642548793072a0e4c4ec8f449fbb3f2c00680b50afa014a7ddc05300193d16439803a881318e40428409028215e42e58fcb0075102604284a90f26102422d853e881312a420487a10b4a145c7ef46398c7202147ee8f450b461474254858b06e20f746da86570c7e3eec1868f9b94060aca31ccf9b0b723f740428f450b4618e27cdcfdd010a3d1475085a30a3a12a42c5837107ba3e6c7f183f10cae18fc7dd830d1406219c7ebc2b91f7f060c0064fbb881a247c48d89250d0e28427cdcf9b010a12a47a28fdd0b4614741b883dd1fc63f947df89190c8610345018fd71f760aca7f2cf451fc63f7404285a31f36147432a8f4b1fca3f5e7eb83a49fcb12a45018da69fc7021443dc4a90f4221ec2014f9b810a00e4575887b010a3d142548fdd1d42168c2c583dd08063e6c32886570c7e096412f83a9075a090c7bf818310ce00327cdc25f071a27cc1b88fdb0c7619547a38f8d07523e6c7664fe180720e927efc5411c9616227eecf45010a168c1ee87530b161d547edcfd51fb32acc4fbcf8f13ed3f5e01b813915d6) (ReplayFast.packedGroup 6 0x2140a38db71c9a2e4c3304e239c462432726c61507f636641968333066a30164d183d3841200320a3c49d15a2366430a8333066a0cb407989a304120f4a04bc0970eae181c04b8147180a18fc7eb4c05812e1d6c60245dd80721772602c097028e181c8218e4d0f42100c015802d09523dfc2a582158b02161c0868c05181e1784003821516513f5e3d0904108053dfe73885209c9b181c82180970cae3dfc0a383f9012e195c303830d1406219c726851d1fae3a82726c14708b61484824814708b63932328c1bd05a5117e7c38d9c828f025c30384050c7e194422d84070056051c5688ac3208616042c3845f1652303a5abcb5716c92cd65ca891900b623cc47788c11152237c0d186cb05ca0ddc59a89baa09339c478a8aeb208f00dc7d4504586ee240a820c4a92081410e3a98096a08339c43948520a07f26b42fd503d85f60ad40af8838a07721b43845039856e0ac41898082812f181c04b50378e3e220452889751e8a401c5b4891ea05324b44a9896d119e40a44754fed9fda2ecc2698432a06b1c7c4408a5112ea40ce77287349ff7312c3104faf9f5e2cc47fd503181223102817c923132223644c4890d0daa2e0c816cb31137540ae36a8b489f03247c46a8f81121140a617684151455031e16980c705b5409e36a8a27944e2a6a812c87f145a32366468742a047134421950218d021c2280fca031c2d40762dc900f9392304e609900f123d406e7258582a033247c581891ca02f248402d88f2a02b01440065013931a237448881a3160b267c38f888713d62c127eac2671c461c7c443887f13d628b44dd891f122624747ea8920a02304fc09b85849907320c3a1500f96362482282c5050f19403603d8520a017081c804c27704853e0614882e71f01401617b82b09fd724645ed89029fab2fec48b4fd18b06161c2e88aea9f330c9c09380e2963f256458f88b694bb25044a988eb14ba22ca100c32b0652093c1004ee591d60d0c48c4e2391fa242c48389091b8e2402682c6811a0927de4b789d712d9201e074800c8cc73b940bc4459903a0424556409788b227dc04b8037021a2bac23f8cc2889725844a789111a7a22fa1d7ce2311f5025e04b845913ee201c1d7865908b6112c33183f91985198e4fb8ad10b021d4422f43af8bd6025e22c89f71fd6201c331865908b6025c2038ad100560ebc2c34eb19c961512331c45913ee3fac2dc8807010a0f747e88fd50e7a18c478a833d08b6038433183671bb63e6480289191d62304a802c90512122d044854fd59fa211644fb84050c861cf41b38f769fa31d4422c4f5b86120ad272cc2e305de22aa648c91b1376241222cc80708b21d72641cc830d96242c604892099072474604890688bf2b0c2038ad1005600b42c3810d1c96303c0038545180a178410ac67b0072085222cce591fa217ac403865908b6112c7f6900508b23fbc22f808507ba320c648892312fe26744cb8fd50d22162c2f985fb0a4200344f08077112e386447a4c91900e39647e885eb0cb2021422d845f200a112c22c8fef1fda320c2e98c911d4215e401d8e878dee30aa648c8071cb23f442f5865908b6112c22c8fef1fda40142e9808508be320c1fc8e870a4201547ad802f156602144208a7300761bdc13a820704d207740d98243172a0cf4805900d1922243c80488f6a01b241480488ec99231a44648500b921623cc804c2e3054d3d6e03a89d49d0f393428e900b1d41393654485209907174c1ee8ac3080e2b44015802d0b0e39c40708c0f00761bdc33d81f71906095c7ad89730e3e220451c900d1d0e2e540f583151c9a257c4a688f714ba22f2726c71f11021ec4420900912d617ec726872f0655403618482b502ce37244b55005900e1d744038e590bd6196422c844b010a4012804c71f11022944804500b830e2812804d007110a2dcc48d500792422d7447950059fde1d3c37b85f30cee162401d900381de00327fec6911c313f4672c88070bd6196a79acf8f1e693d6e7ad803a9f3b26b470c4f979f1e1c7c440884114a23db42fd8f969eb706cc16982db06063e7279bc74f10f61602793c71f1102210479b4e59900e229265ec187056131ee15981e7056d22967c783dd1e6918c63188f150276148243dc4cf15d508d611a82b6900f1d6440383dd0eaa22942548ac30a3a100c793863b10f617cc00688671f623ecc16e816718f625b44b98dc9123637244828cbd11a1229640388a5021a1e8422d847f1e4e2b443aa83dd0a4221ec544c07713a922963aa8807010a0f7472c8f270caa0a14015802d093a10147f385871ce216e40708c0f00a2148400386eb0cf636fc0fb8c83042a00e42f0854d003a2a240b381eb06122e547ad8923133a24344cf88f506ee30241a188a5064d3d6e5ca871f110221fc3d88a2d1eb61d1c7cf891918120cac1a188de9eb7249c4d088f91bf30d0c1954a8998f637e4491897f121a17fc5448c089cb3201c37588071cb2112c22d87551eb63f442908e71090617cc2f08fb98a8a3e1e026800c9f030ddc4e74f5b880e2b44015802d0b02161c33d8c0f00a217cc10a8545007217827a7c0ef13a93d2e0178f4780ea003274dc5451d2702ac4ea4e718b0204ec2c34e598bd6197a5cacb951cb1025e78a8097027704ec7d448078eb2201a50dc1bd05b5201e40385b90eaa)))) (q (q (q (ReplayFast.packedGroup 6 0x245c625828f0a8e1fac04480a7008a02f445648c19ea6221c43f89eb145a367c83588f111de237c5c188c0a0d741ac6af88d2a0d73e0436a89bb1abe230a834c8d311de357c48e50679d6e3bb2832c2670e8908de1a982370665414e3ae87110a093f06750858296ef3f044f245058bca25dc4b9906504ce14147a089db06be1c7c43f8a2d16ee414a7c8c3891f2141963ac8504a0c728b44b68d5512dd418619d82691e41417e7508524a0bb160c2c080eb08f600ba82dc1ad00751416282875c968f102c5a3504d93262d1c4cc504b8b1611c42c0502981e6279467383350b123a8408e849f0b6d3f6e2f3800c9fa33a846bdc5251af6147a7c1ca5117a535661858ed08a0b17942824b059bd6151a282c50512ed214638f888710fe27ac5168aa10e861d1c54686d51266256446a833f082a2c848268ad486930d2442845058a0a16e47e845058c8e19240428d592052267c4d0871f110229442829013160a06647c1851f0a4a158c06a8ef5070a0b627c1c58b0e6a0cf41c290528a0b263446e8995133e1c7c44389eb0db221fc4e588811276141c2b385271fb6244457b8413081e40244c688dd1222068c4cf82e711f23e0c1448e050fd604ac0248504a05335643238649209640a4804d0091b15416628f852500fa158a826c12b09fe3fea804c00701e6279403b90090b420634196504b92e6191c324896d20963f6e2f385e91fb6356e6e08d8a9ab3191c3248d5b20b2356482690129ab30d441c282f51b5226f41998a9705663564079818d030a020c061821704ba0b6282cc977205325b44b9896f0daa40a26adc6491ab641644bb904da09a25ca82cc2f50c122a5a826c96d2097412c38f4d5b9ab625da0b5c16b051a06740ac4d5b92e6191c324904d0b0237ac82c853f1ab6151a82cc71f110e27ac324903912d9415e240803aa09b1c7c4408a510b1641341c289750e6a0cf4829505581e6362a829cd8b01e60cd2727c02d1c9d41364b68f532097221c4f59039919e25bc5c18902a013162424f8d991fef0cd419c825f042d3f6e6f58a929f9b262458489909b73280c1214883807603c42c440c79f1e220a042c0850c0e36e406348c999de2fb21e9c8c9034623fa04bc187056902161ea80c71d4212a404280971d6e0cd419980f307a53dfe1418eb704853db638f887f145a34444bb4f359d6e0cda791c57b19ce3a82063c3d5018d3ab62e58f229cb72c6c4b74c0192ee3f0c688432f9d6e0cbc0174bc1850a0bf41e04b7b867a3e8a0efc2790782077c134493781223812452c33d0485216e1a9832f840a40220e7d0250e3d051e2798ad4818f0cbc04b831d028e02141ee893716f60cf445289e50b023ed48278471093a17bc1af8fdb0c0e3f9c5688f8f08b6195c2908d8702c6031c42d81ce914b0cbc3ab832f0ea6025c5bd8937067a412c2f785b907ba22943038f7f04ce1d0c450889f171229447d18f6c96f724dc04b808516f63ed4756904e96f7412c0b28332926f24dc04b85f32082025c24e8eb6926f025c0428bbd1f9a021404b8bbd126e4102452c75b065f021404b832f114a17cc82089f38afe2dea49bc57f0669229604b832f1d9208340428333065e025c1a98ec8865f3cd43ac832e875706b4134432f812e2f04632810d1e6a40e4452904d0c0e02141ee8c010caa0cbc199820f0076172c4f983ab1fee264449b8e5b12fd3fde38f8881110e21044f58ff71ead0cbe79a8c010c0e19544528097178231942c3810d2072413404283dd067a0cbc142905120a6172c01d81ad0e1e09a2829cf7f07561c7c440888714a227ac3998f570d0e25ba7bfc983132a3dfc4d04c01914a181c0a38bc10b7240e46008fd1a04a3cca5e0c097209a02145e04d1184ce1d0a452c755012e3f44078904d0c0e02145e085d10076083c68888a4a0a326444ce8f7f12fd216e42d8fa297832f04827c5810b061274075802ea09b3f1c04b504b98ca4102821c35f0e7940e62f59038a08336dc0065039812e181c79a863b0f4236dc668502796361b2444d4f358c0e025c1ee8f411e692d863408b6117a531d663a88da8f0f0a243c34fd79302236c67f88f69d3b25bc4a9897112da371c4964e11805e2f061a98eac8c2b084c19d4147812e02140a38615095214747508d9917820cb230ac6150e52051c2908077001a185404b815f1769185604b81471c22116c28d86150f4236dc6688e9c9eb70d447a64e9d8cbe3a747ad865e8c2b18541ff832c980b22d449788d1180a2552708c1470a42384403b8cd09c23025c0a380851b5a148403f80770c0e384424e8e8502620fe432f8fd706a220ea7ebcfd70cb20fe47084fd787fe38466cc802f07a60cca602c0910179051e04b8085028e12a45618d990c2a0ccc19a82b701e63012200c2b701aa0ac21d5c99d1342262c4af89931272409c38f4147812e02140a38db70802101c01583ab001a0d44199815d207110165288fa28757100420283ab0c76025c70885eb11490eae2008097080a02140a38fd70caa0eaa7bfcc0b135a2be21d5cdb7080e00b40158f7f07553f5e20084070056025c04281471b6e196c006817f1b6e0eaa7bfc19102ba3432726ce010f15100604b8615176a185404b8085028e36dc72686350801393630a8097010a051c6db8e4d0c8e1006200802b07570d441d54e4d812e) (ReplayFast.packedGroup 6 0x3dd47d98f9e80071c8443f8aa111022dd437086df145a1d1c4fd8a5100061cd419e88eb001a013c15b4ddd821e197c21c84b90e4221fc5508b750dc21b7c516874713f60c944ba8d4590fe28b43a38371110221045288ce1196e000c47588331887246460dcc3b143f166450f48339b3214be19a833301d6351225cc75912da233c38f89cf021e0c9432f84b905ce0bc44a08975110e27ac0d08881108232dc4408ce110fe28b45288a390b72159c621883314de14bc4a94833920620cc45944b9897225d2439c089017512e64a08881108232dc670888713d6068443f89cb145a294451c85b90872159c621874514de12e4362852f1836240c4a98003024223ac6e6853f08c221ca6e6c2f5084a10847748ffe90e70bd44398dc11dd217c43f24d5f8a7e150c2108e9283430684370861e9a9f12642fd4d45841a00ba68fc5f31a0f17c40064ce194a2210434d8d1f0bf5000e440884107d632dc44389eb14a205d457b85ff0efe1df43c083e51002000c62a8d450ecd310e440884107d621fc516888713d638045288a390e8204bc30e84bd183714bc2e44b4988fe12ba59ec4970e612bde1a58ddc95c70f7459e8084957b08cc70949fb98de3a9c279812b008e14c415f803319e21fcc14b8380864b0c944b7452f8b8e26c40ce877e8973068c25c419d8b32342c39a40038006067420d862087d70fac34d85fa89731884164852f025a1722192c96d021e197c36a89cf064a2af45a443c78e86227c42b8a5111422e246838dc318162be44fd84950456042c25c8c43078d2af63ac88db0e3e28be440888710fe210452889eb145a370c60589af15f22c247008ce11aa90c968158ab308721c7c443887f13d628b458183251611289e55983cd908229446f943259aaa1b5409784bd10ae068c0d080330f1a1fcc401838107960c943f543cb897a14a41e6432585320c9462583cb0cdd273e087896a91fb04bc2e448d382ea370a465c8d1166e2412463c85714a226bc82589fa8fb3227c75e8f828d6f108400646139c3218e2282cee905a9074e48e86d5123d043e087897682b301dc292410f8bca25cc087815903a60bd41b382b10c2611160c689db0e79074e08788c70a0a05640e989c904ce419468883710b72111433e87390b0211c434fc71f0ccf220442b866912dd111632786670e7a0dac1b48e8b0d3e3aec222800c8d3f406c6b546678b4e276c39d818904fe090c2f48dbf1b16086c01c8b0c83a714147bb410f92e6056408781d303160c2454141d3821e231c282815903a619f452a86130b520dbc34f82670cce1c8451786b68d3f0b7434f88a68d6f099c60989bb0b7224243ec888110ae234c2c041d383a60eee1b3873c83a7169c4ed8cef031a179c2f48a050562003416e83bb009e090c10d8039090e16242dc8a3b1825043e463850502b218440e9864f119619f452a86b50d6e16a451e89c904ce304c83285b906e223f4087852502223f02087c2671faa1c7c44385830b0221c40878deb0e1209ac1e083150aca3fc247ec9211376242a465c159118e14140e9864f11961cf41b5901d0b06392c3278fd5160a1602465c5a713b63db40c485b91faa179c2f48a3d04fe090c10d8039006a373c2438abc83a7099c7a9866710fe28b40e9450582b2141452a85a901d6231c35388cb12e5234e2388668919727245718d10918f1d640ac48ab8b32165c3be486394a2215c2468bd290a3155c4d246d7813e003234fc0790571199e48e88c51a2a23ea2cec54708a6150a22fc9a30a4905660ac875c888b37346df44439f823a843bd43d391ca0b8c47f41598bca05621bac07f20bd05a63b5881702d10dce1a1828b064d0b0e17682f11151074e4dd88c31abe237a0b4c443088a123c27141598cce414c32386490e0a0b0c49381590c92117a0acc98d132a24ec46e899f20262444293829105ce068c4e7872106ea0dcc440888710fe1fac3b889eb1396187c57b82c70dae103c0248f1d00661e343b187cb0f3a07f40ac8169013209cc0e942c38cce414c32482c308be3eba161c66720a6191c324861105860f4c4b9448d868a0d1c18f848d1875117e17a83e087a71c7c3238649110e21fc4f58a2d07a6234c46a88c70daa2c243a18a9b081616e46ad88ca87a7191c324870507a625b21f0c5e70bd2182422f82b487a70f4c43f8a2d110e27ac40488810f6229442fb8567115624cc4608959082a357442885c711fa1cd43998499144e1b843a0876b102e20d44318d4f0d3e10fc0108cbb0b3a0a641f08ffa944f289c49948fd9266221c3b8833d068a0d1c17a82b102ce063451386e1006626c43e5877f04e6122460d8ed1116d23062f385e9001a02ac17a8d9c9157159c36a8b091606355436c8743097a0dec4558529082e1fac14c8c4a91570dec2e443d390fe28b444389eb1226247448f86d516122a6c3a1840b122e16e46ad42c3a05e1c7c440888710fe27ac51689cb1b3e23041e9890705220b9c1bb82c310fe28b474a88c087a73e045c186d516122c0c6aa88fd1536104c207837b1202312c14c87eb09f2011402483d3017a3a7c45546118c220212460c8d311aa3fe44614667a0a619243238b971eea3dcc731871f1182103443f8a2d110e27ac4408a5114e2244c48e88c5123e406417686d50cce2c245ba8a9b081612f420785b9025e)) (q (ReplayFast.packedGroup 6 0x82c35040478cca011c41786e3122a239438f885d85160d0c440887f14a229cc3d88ce1145a2d744258747197230ec3e1810902020aac0b782008dc720bc1f48b190e3e220443f8841147229446708a2d15b61d1c34e885f18362382023c9131252238c38f888110fe29446708a2d10962bdc02344bf926225e44a2898b11de1c7c440888710fe21045288809145a21bc57b87430e8e0954580877d10ca1b8c25f84b71cf1116632a8459125e250c38f887f145a2a843a383710be6051c4aa82d91a0d11663328655038e1c1447f8939129a0f4c47b83e9163205dc0b784f909321a8442e886118aa116247fc6550e3e220443f892d128233845288a3910820fa458c8adb045a23ac42fcaf702de1df462a878f0fe70a8428942bd92ea043c4b5896d057a053c0f3882f0e3e220443f8a2d12821d1c6708a5110822b6c34e8c42857b043c4b5800303ce250458c8167043f0d4470b41e780061954496414f829e25ca0abc20d1b8a1fca0a7c10f000619540e38567029e079c4bc8f43125e25ec4c0871f1102221c43f885713d628b45818b091aaa094425e8ccf081e04bc3c687c30fee1ee4573815703560ddc15e8ce30d1e088444841e7829e000c32a81c70ace079c4c5899312723e2438f8881110e21fc420885713d628b45818b091aaa094425e8ccf081e04bc3c687c30fee1ee4573815703560ddc671868b043e17f20f3c14f03ce1c7a389c713095d1f5e016845f830e407a1e9cab913f5079e4b68a2f12dd05e682e800c829f1c444e783d3010a16e40bc814f12e905e67508fc10b0211fc22f414f8e3e1f5c1e985f10b722204528814f2066162c0bc89d4829f0f4c2dc800303ce053c0bcc5830b0203a4763414f8caa0a6c44085f1038e21044968941001a33841f4814f15b6281c34e817919fa1edc22cc4590f09079e00183d3110229442f885b90b16217c39a833d11fe11fc017811b03ce2c7247fc589009e31ea0f3c1e70565217e3eb888114a2162c39a80030caa0a6c398885f068e1a6c117892d128200341f4877d029e3154556485f8d36220451c8913122a0fa428a81071d510f4e087896b12ea16e43eb83d3010a217c2c188ff009e149247fc5831baa00a47a780f490bf1f5c1e980030b16217c38f888114a240ca42fc58b030e1c7c4408a5116b62d0c2c582810be2217a1e9c7d70b7225d400186550e3e21fc4e58a2d11021ec45288e4f1baa00a454985f3001a160c2c080e11c9603bc6f58a6d1a062e543c785471eba3da41e988ff19c22f6a549ce4f1baa000c140802d030e2a4c2c180ef14da081c6dc4a93801a0d8c0be485f96b61fce0be800c8417315442e417d82fa082c12144f99272253447b83e916321c7c556816f1102221c27c84f70ece315451c8dfb1012217c3bc85150d42018c3f947d78e221f5a4fdc93915b625323ebc0030fae16e4019820d005a27ec0be8f7e93f716e4019820d0be200341a98dc48faf000c2dc87d71d9216e42f88a93042608446af89fb0b6d357e08d80eb0b12120c0068bb7a05239a401d4a938b7217c45db85b708fe17cc5494bb781d6047419c49fb88fe2a4a419cfab1631200e73a802e8faf393c1408dd5041a00b475b87d68fe7004c24984468faf090c6e2817d0019197e0c38242878f26244c886d5078e1d0c5988fcc864b339c7e042d981e640a452d833b0b9e2eda0d0c6df08321872094c1c105b1000e001897280673a847644003939e1d644b688cf021e197c1928003025200cc0d0871f081a04a443f8a2d0e8e0dc448c83819d6e14ba0d0c71f12ea21fc5168747151a22044208ce1196e0dc44198919181230ec48180ff05ea280401788670306341a019c10f0cbe0c940018129006625b2094c6a308fe13ac1fc85a1095d00ce38888cf13921c7c042810f0cbe0c9400184390ace221c43f89eb034227ec09487410fae187459b84bd025e00cc3c687f310060e041e5878f0b920a6467841299eee221c4f581a1110221fc4e585b910a2384c2c58ea1043a25d453787b114a2338439a88b305e216e448c83470efe26c42e3812912a63fac2a48d5e93f73adc4fd86c50e8a0dc429749fb9d6e16e46e689fb1d920a0c79449fb9d6e27ea709c5831baa05642928f4f1ef537362dc8d9913f635164f28d1e93f73a8410689fb0cf5000e4b68759000527ee2be8338897333bc39e4003821e25ac46780031281011e5468c3b0e8d000e38f800305e20bb417382dd0972043c192865f110221fc4208a51145a2b8c3a38371008e00b4351847f09d612bc2f985f10b1606444fd890f11ee22f4577c00d013e28724fdc73515de23aa023c4b9021e000c17683250cbe25d443f8a2d0e8e0dc4546888713d606844408aa1087223ac6a2883309e631bc29889190fd604ac023829719e1000e25c810f064a197c3908b75110221fc36f86e1108228b45508ae30e8e27ec0018dcd09121a8c23f84eb095e162c2bd897510fe28b43a38371110221045288cb70e6a0cf419a8df3923237761a38c3a9b9b21fc516874706e222044208ae3087235144af85cb0b9e00ec6e68f751d6e08441994dcd8b9e0dc44198f9f05ea37346238a1d003614e438984668007043c32f843909721c8443f8a2d0e8e0dc4440884115c60c946ee802d0d4611fc27584af0be617c42c585890322000c0069029009e) (ReplayFast.packedGroup 6 0x8542c1444f9082294442b844e8cf336ec44a44f986b213e22cec755000512f643f89cb110e27ac44082e703460a4443c44b38afe12ba231c2891961113e4d78c0b15f21a1c6e18495067a042c11583330efa07dc406866b1a2e19b21e5c9b50c410b0631082c10f1d0dd62e6813d02721624126c59d1609091e4708a4311f508567d4852483d303cc33c8dc482af00a41ba410f81420032001c00312ed008e03d8e0e80431a4c3be8d6d055231542fc85128007043c4b5897312da043c001865b0cb210e441a880310ca055c0f4867d0796099c12689710e3e099c0e38887042a21c44f5802100461c243838a7f14fa091c25984e10f9a205a1e5c10f0006196421c88351006055c33e89c301fe23ac47f871f042b1b2c4408887108221c44f585fd0bf61c1c53f8177091e12cc56041e98b16168c4ed86af03d225b20abc835000602140ab821512e21c7c1338881110e215c438896f0cfe3684383847109b212bc661424d91e624a447842158006055c133810f10ca200c41a86590872196c2c585a303d2261c471898483d3099c4b888eb12821c7c440888710fe210451c8a7310ae27ac5168a7f14fa07a445b867f15da27f45df8d55192e05441f2824d1a4907a61778063165635b46428b4510020f2a0abc96d106a043c001815703d2113c015802d08fe3d0410a444f906a055c66141e982ae02144328835021e000c32c85f1198611fc5a48587089e11842a28e9b19a9055e4328803106a162c2d181570e3e22044a08a3911d6254c56e88b282af20d44ed85a70b46162c4328803021e000c32c865b0a4e17c451e827f03d2118c38f887f145a245436581570e861c7c44389eb14fa066443f8a2d11d612f40b381eb05fa1b2c4e8c9190ffb26ec48144bd8e3e221c4f58a7f097a1b2c53e888110fe28b451c8439162a372434983c50836200440287fd07da325c3b181a50e8a04bc3b5415784fe055a48ac71f110228e44798949192e27420f4c8350b4e28f408780030cb6276c13f817d0cb202142f885a3100621942d48087122a172c2bd85cf09da0034029803b0a7a402c0f48466922b20d42d38a3d021e000c32d89db04fe05f432c85f10b52168c2c588651006003401e89d1145e1c7c48a845503d215047ef900b01523f8a549c8e105de22b2517c20d1b89274647988b912920bbc56b80631656220438c8a3914e60f4c28a816713a2090c572820d12411dbe33f8d110ede409c450819904d62e246eb81ea942709740b081c490cb21944b949fb987230f24e7cb3114fd2196432896c91c7238c494c71f110221fc42b8a2d1b422c6c2388afc91c7169c4ed8a3d04fe1c7c6e9888102ce215c12181f713f9219643288ff021e000c32d8659062a006438f888710e227ac53e8199125219fc4b7486591fe043c001865b0cb220d418a801910062194230855708b6154438f888710e227ac53e8199125219f44718a3d0b4e2d22471c71f110e27ac53e81991102238c39e49298d962d5458a48e3862a276c357827f02fa07ac5e785f1128200344a988eb1b8a13cc61c891890cb043c0018659106a21941ab8a3d06d20dac6d285a708fe0214257844f042a3ac42c3486591fe043c001865b0cb20064432867d11c52196432873d1069219647f810f0006196c32c8835062a006440185a713b61abc13f871f1102221c42089eb14fa21940cc84c309da07ac2648bcf0cf524564408887108227ac53f88650816130c27684c70b123f147ef48ff800625c2472c5570a3d238e38f86cb1102221c420887113d61c1c26c88658d962b8c5094803906a043c001865b06ce0c24432873d11c60c24541830902fe200c3e848e3974e0ac433e8167030e17f4017883f094228b457e8d1090070d9c39e86ad13861abc4018073199a39c2401c0eb17ca200a432c30906ce32f44ed48618e7a3d4403c89c290bf0dc46d1485d9d223a82286ca510e661cc4115810b092a1eec52887330e6208ac2cc834d0a1a1df241ac0030eb920be0e489708e273a7c3718f111e9906b60d68ef28b3f009c41a859e8dc7155c6d646a398aa3c3c3af46a188161882001c00312ed14361f285090fd60a6414b875e89f308240c18ecc84bf097c19a44bf85161e3a22cc20506650f4e4208a730a1a1faa1e3c00701050e06184818703d50b66150881c80071d6400141e785fa073e70688930019053e48c828b11d5011e25e85c88007043c2b3814f0006011c4bf83c71339011e001814f039d000e4b9810f12d6272416c81e7008e19940a780030caa0f4c38f8881110e27ac1c0896d110e27ac44088410e8e0dc45719059097e11621c0c96d0e8e0dc4546838108b33e7c4af84151642188404481991ad50f4e16c814f008e000c38f888107a625b444088410e8e0dc43328ae308b225d425fca8d1232217447544599e16149403f8e7108fe384c501813510750f4e4b685f30e8e0dc454685f107023e7c00682fd11250e06750821d0b1629446708df30e690b664e48047029e000c38f888110822b8c2f8874706e217cc00680f305b2339c7508655050a0e0428f8563062a3adc1e080d30a490e06351847f0e250af620a8c2084170e141c0404792e619940a7810f000619540e38705057a12fc22c896b0cca12fc0238939129a0f4c49288f7163208b4145871f02de13e444084990fd6))) (q (q (ReplayFast.packedGroup 6 0x395e66a8e558b12395c2c14e4188d60f5471d4de1872e390261fc53f0a860f5c66a8588986b14fc6f58580956b029c55a473b8e760d8423f8db6976b29e416b489992a61d6c3a98e750e3a218c44c8bb5030a06341a885e51fee03cc7ed48998eb61d4c4b689410eae1794475897112ee25bc4ba8c351132240a61ac68109e60a2461a8c3f0e3639541bf837d0b8a22542cb85991bc122663ab896f0e3a218c1c2830114f6022444c85b91d7b40a46c5489991322efa2b5c3190ad53aee3ab89749d6327940bc4eaf852a1d9a74ec06f013a014a74dc5d310693a566cc802f01d63fda749cd991b360acc0c68079005d371e69681251b8e00ea748cce7042d05c620b861c802b1de43be801502e20752747c6811d1717944b74e89807639e61cf8dc69a5b347c0798d2c9b8f03c430a80350ba620d44fdc48511050cc6198867a90c725cc4fd896d11d624643ab87530eb6371c4ba89531cea218c4bb4e758eae36926e3c9530ea607e43ad85b9128213cc4bb89710d96371c3a14c218bca30826e8c18b1ba138e66d0868908e527ee4b9896d1c72254c48c89410ea61d6c2dc84f312e227ec4bb4e69894e13b2731c27f03122d8271cc1f912e527ee36589fa80cb019428846ab8d2a1aaa3ecc6810fb1365e5078d96979f001c5e74197832e065260dc007183537ee1b28e8e992f1c1464b4da998a637ea1adc35b1b51008634a80208c6318c428f4bb781e62eda3dfc2f50f7d2f3e75780fa832f2f3c0cb4aa388322a8a1f0c5e307c11f9617a87e4971b0a6c5c64e138a3a412253ac5cd14e921f6145887c80471694011438184fe0e0264bc61b192d37e61458df89c1f05047ac4dfb84823b2a666c2f50fa1314e1208c5299371dfc3be89b1034a1d7a5b0c3151c71069636781a50c3d1f2636689b08083010410041f98eae07e229dc4a10d7907e60fc82718ea60c5c1868f7683f337cc3a98c9b1b7609340fc85e90e56154c5fc801d04e21efc6ce853b1ab51efe0c59005076e07d2138c75b0e56154c5fc801d199a07f62f4818b03f707d40f88279038907e64ba875b0ea637cc4bb8267128223ac48c814f12e225bc1a1868117a62d845c687bf112a07f40fd81f904e21c6c64287c89be717946dd4c9b92ea254c6dd8c9b0eb6310c6f98863928213cc2f2826712e225bc48c896d0d021f644318f849be71d6c4a08df31885371e4508dc712052bfe27f8afe9be724646f9896c993725d44a988eb123236ec3ad89410bca25c42798343051625bc64d8bd29be713cc48189710d960ddc3a28dc71141375e20b86249b9b0c6c2b54dc785221c6a6ddc7531b731d6c6d2c97518f325ac63c896c906f2e54479890b1172401c1a182e100c620da11ec23d005d35ae0278111010527a638c89e90565357e0048b490b11306e0558d9c905f08fc158424d849a1d5c4b6824d0ea609344178c1b1ef13576042851e9a9f160c2c08deb1f5921d616f88749a4b405c4cd4d1784c6071267ec97d0d96260a671ca2d1921219643288bc999f12b43614cc396860032648cc911305325e13386c7132931c601a838f03823372500c5a11d42061c500409782b201dc04b8ea08e531ca41264c1b992e330c126882f0c9a306c6388ccd92ee24641338903205a3e92638c24d105e193417d83e090c735741b8886319ba21346384cc38bca20ba394c72917e1325e3a9824c98f73e1c41c4c7992e207244bb482f92ea20bc1268c438ea625da417cc1b105e25aa5e1c07d062615645e14c3d82b600323f2cee90fc92fc65f8854298430bec2f9903d1b3a17c47c34c1b8eb60932605c009015d2fc629f8deb10912f967a1898297b70b7c47a48498b0221242c44623965e188a5adcdd52006160a126c24d12e52d567b384bf11e52d262678486966300ac24349d98316276258ec5a304292c365d3873c960b0e843a740f5806e002424080f50b110936126875100052b9e24a8d4e952b061c802466185f202c2302c28b14a21ec479d8c791529143601b80350e01099648e89211226245c6e3891e84b7134c744424d95ce0934286859d04b6181471f870104ca1982452c2f505a5198638f888713d6362c30482db1f4918260288b0d0b12127c2c146058b3a2b9c126850d0e3e22044ba8a51099e00dc30485890b023ea42c58735067a0adc79d425b95ce0934286859d0006193c5828e3f04b61c7c44389eb0cc2179c6c58dcf1fda2fc42a3425b849a16745738b050e02096c13080350a1a184410a858b1d4225d40c4871f1102294439a860511492c16286864f15ce09342ce800309a6133c53a8e9c9607393c2c1424d92ea000c2ce8ac10a1a09343278ae715fb3fa438f43758c120ac2126c59d15ce09341ba8e9c849b2b9c2ce824d1d3919864b8892d12a625b45fd896e849b000c560803917660ec41d483ad0e3e2204528859d0cc214342f486091b16071415881eb003a028412685810b1640ca573c5e50a190dd6001837517652b061c8874e8a1b25d42ce871f110229444208567123225c44b5869114d6386428685fa95730c240bf82b8945f0c247cd49299ece38a4485491584fe0f0247fc39500750dd61c983750075238e492894d12be243c27982910f1d21e679e899890cb25344af8add11ed20d61cf9029001920361458cb09007127c2c447cd8b06149409c8fa8842b) (ReplayFast.packedGroup 6 0x16842d185e709de25d44b98e7b0bd2280c0c68cc289df174425985d31f9a00ea26ac9710c6227d431c44b38b9a1d4c19784ef0966384c29085631e2a03841ff83f708620f743a889730ba6174463480e900a200ec017860f0c160e4c502827704ca13543b082428c7318e438f89751102221c52889eb17a6256454d89328c7318e44c24761872625cc3a5826907720ed40cc80d705aa003c711888b130e256c49a876110a61882445c96f0c721c7c3638a608c7323bc4c582e31a09135613281f704ba0b6c5ca84d50c63222c4ba461391de0d0c4c544ef865e12cc63283f71b6e31a2259c32f0b9a1d4c292851f0ac601c46c5432f8ea618c419785d30b9a10c43a984b307ba3c545fd8b291af22c3460744b3865e1d4c21885cd20b21d447c789730e3e0994440888714a227ac3098408865f1d4c31887530862383c74b832f07ba0f542fa820f06660cf43a8897520a21c7c202c40511010cbe2188e970ea6383c27785cd20b2149428f80550ac63bd406a807b05aa1d4435c89731c461c7c440888714e627ac31c828905c60aa46588167067a0cbc259833497f73e3c4b9871f1102221c42089eb1e5617ec4bc897d125e2fec4bd4dbd986222447eb44318bd6178c3aa84310b461d4c6de44319f1610c42e685810f4208546c88cd29f1710c42e68f330df2200c6694f338b9a2e42218c5eb0bc610c2790cf8f1f1539ee5b38f3a83b309fc1e081d9048510c63aa87530c6210c26dec58b1b7921d61c98e7a8ccf26644c98da1130110c621885810f4211c43a98f210ea2199c36287cd8f9a1d3a333cf8f0cce3cca218c7550ea6178c21886318b16168c6de44318c621d4c2e885ef1e4217b42188e970df600343a8862f1f1e06d40de8f9b07ba384c290856320023ce47cb897f133a2364491890d10ea23d2318c7530c62162c2d185e31b7b3e3c7c5897297ab19fc5ea46318bde3c843a985ed0bc63714318800d1b7a1492790c5eb1e413f5603b8f7a9f9b0e747914f9f86a609dc1e04f819b7a147a790cf210bc63e042f68fe69f033c8463285ef0bda178c7c090409e433e7c5c886f90bba3f3479085829f9b0e2c7cf8b910df21774750803b1f5f03c46734b7982922de27d5c99112fe1a1c4ce4f9f9f1217bc7cdc7530a4a147c2b180711e093e261c58ea10b4215ec79a82051d2d3e0e42484871caa00ac7254f818b4236d27bfc1b50c5d3dee196835904660ce241ac00901e620d405a89e50a32014a7bac3a1143533b667689aa9edb148c0388d069ed33f9c28b8dd48fa715643e94f678ba2120c2c48f5d8be23f1252cc5f11a5a3a6c006803b01e629627a7c20704ea09a24d2c0710a4521762ac8dad00fa0c4c42e855906262694042872a966315ec28c85f11f7502062928e7101020f6c5984dc59b6602126c3cd87066d29662e88a588e4f1c9c41c41158b12160408a80f496ef1d4c24f434186260d022eec39d1cf5127e311849f0bde17ac2ee80f102823a422eec75b0c46178c2f5849f0b7217742e58cd301e600ec12f8757067a25dc4ba8ed1111e28b469287428bbb188c2f585ef0bda127c2ee800d01e62ddc73087570752393c6e24f2984ba2a2a748c0351cc12d465a887429cc33a4419d4dc5842e371272bc96111f2244437f88be98e731cc4c1480381e6200c4f2449f8c46395c01c85ed0bde17ac00680f313ca162424f87571c9e16dc10b811d1b892d8e10483389007200c5b14e579f221d5c8148e1b99a6188a6dcc317036a09e40f64d4f807200dc82b85809a4b32244bb4c1b860a37825e2cbc50e8d27ee11f819482f32794107820502f122661448e1a8fcb00d401b89fa8fa70c6c41246238ea607e22d9c885200d07e63ad8e7511321f4c3ad85b303f2172c2dc86228fa71d6c73a85b31e9e22640fc85cf0b9616e43ab89770fca30046098317104a193445085530fa6007476489411836059c0f8905b03f5306e5ca8f5911d6240c48c88b30686386a3f2c8990b6607e42e785cb0602349460d8f770bce1f92692c301104a14e45cbcd030075188e2a78bf90ad6192c180830d062e34948348b97081a006c3658c83118a23ec4d588a10346102c3114c3f91de23e447b8e6111d92eee01580290d8516ce44c85b30b9e172c6a787571e521d6c6d2854f17f217a42b58bbb01e600ec1da825e8b6722646a7854f1e9e3ca461f853f0a861d6c05284250842182401d85b3001a0e1c1078333076e058c8304d4f9e9e36e47948d4f0b721d6c6004d4f8eb61d5c44c8f291a9e393c7a78da50bd2179c00680f3205216241c3849f042e3adc6e246bf895a1afa6dcc7571cae2e4c6dc4e5791321d5c18b8e570b96173c3ad8da5104a17a42a985390bce0034079803b04be014c1aa80869eb323dc487828911ee243c45e8b3985c22ce27a7c75b0eae17946d24e578eae3ca46dc8899062e2ebc3ab88250c9a17a42a9801d1cae0e1c1d88f3d838a07ca72bc8990bd240a472b4883806e00d40788883042e127c79a4e579cae0032794c3850eae0c0444c88931b1636e25dac0a7060e2ed46234f1184f63c3e0d981f284bf097c19c4e5787b60f6472b4ef38d0e23c25ddc00d015e2eea768c7331d9b25bc343896a9caf3eb42c44c3f8a7e150c61f84251cad3b2e18d8aa69d93193418881fc9d8f25ac4b8892d1b2625ba5dcc3051771)) (q (ReplayFast.packedGroup 6 0x3a5c2578081009a10fc4788993123e22dc145834305de32c221fc39308c6340c16d843f03321c8c44389eb096e23cc4908519101912de4eb898b11de2474340887c88c7118c25b84d90a3326644798343124113665ca871f0d8e220443f885713963044337868112be23dc45e890f124a396418f89de896f184c48e408187fa020465544af832e00cc1fe85251956155c3ea8e970ea201541ce84af009a097c19e8a6908c712dc4788463121112de25b88f31216118e72c8462896f2acc5288a73096e2f4c72c8de7121d12be1fe84af041e3f6a257ca8b095d121e25c84870d79065e3a989730e96065a257c51f0a4a155c3ea8d8688b70e8441e8fb2832f065c218c5a30757162c79041978ba6174401d81970b9a00cc3a984310dc60eac0ac807707ba0fe478a852101d20144224845b005e121c5408f8f095e1c7c4408887108227ac2fd897b12fa25e451786c7119512be7c7862f033206d445387231efa2814440887f02ce21044e586011e56241445a829115d1121e25c8cef1d310eae01984310dc617346018a81032e1d443a98f8f0b9a00cc21885d307560f741f88e131e2a00346bc82b7056617bc0b3817f05ba2c543918f7d12f2255448284bd11a10eae3a985cd006610c437181970a4a39c42618cd3089e07341c983db04f200340b283aa889f0f5c60b443f85ba30c41c982d4818f031c4c54431832e10c421f83dd0ea23e5a21fc033007a002400385d10a4a39c4026848709121d442fa84390726286c2838b951f1e1c7c7cb888114a21fac1e483ed0ff6223443c89811dfa23da218c1970ba610c41ee8f15181e35e45d3873d1f2d10c62e88033032e147c040c5570101073632d801b08d1065e2e985d10076174c2e8839d032e07346cc84b30666081474a41cd8b9a00cc37187511f1e10c41ce85d30ace00ac1fc814d02b21494601805519a61c7c4408887111221c43d189bd15020d442bf8333095e07dc12b84d907820b74184843f131e25644bd88b71212264c46a8f190e1a02440e6443f90ae10fc227866b12fa1b1c4bc443f9332262c4c086c717a9065e0cb843f165200cc2e885d31d6e12cc00683f10ea23e3c1ce8d7b01d61c7c2c38f35110211c40fb88570cda25ba21fc197087e00ca25bc8f111e62f4c47b443f87f200b40158b291fa108d61da83b91b5d065e3a8839d0ba6174401985ed032e121c75b8234832f3e3c01681970bde00340798a8b04be097412b833d076a2e7c6de84358c8607b2218c7510d7108d66db84b300190456348879080671d4c0198972818f261c477891d1ffa25e204ac5f30072120c08a800d0cf601dc6ba823480671d5404a80c7086210fc2d98033086a2fc42f9854d10a61c7c44389eb096e146401b87610f9a162c75081c511161b142f2871f110e27ac00e8a5912160e0459b88d694b32dcc4b5488b872a2eca25bc0c7012a10c42f984b717e2153400e8519006e1d843e68ea1121e071473583811766236c3628b3690a7031c04a84310be612dc4c3898b0a3200dc3b0858b1d4216845b984d512f114660638095086217cc5f8803b1382120c08a8125001a168428c85e5075a28bc43344b78b462d6c25b47cd812a031c56085f30be2003433b852f81de1622019c5b3012a031c019802d06b20e2c29746398be63d9a2d9c6390ea210d438f888114a216cc4ba47619baa160c2198137144516ce0638431012a2fc42a689190bca3da43c1858b0b6510d621884350d8a13c2357ca9b12a513c638f888713d611062208952886b18e421a8095087e00ec1ca874e886b025406384311382120c08a85a1086a13c47f74639812a031c019863907160d4c5de8a588c73168c3579042896f168c58e8dd50bca3f9a21fc095018e0f2e37b833f87261d3a04ac75312e61d542e985d1007624b42dc85cd0ea60f2c063875112ea1bdc19f871f1102294404a90590b163a842bc8731040e19f433d409587ba254c590809501122a04481433f8ba6174401d892d0b7217341e580c701aa1d444ba871f110229441c98919087e0cfc2c585e50b6510fe1ee89530e3e221c4f584151642025404489030c42066416d433f818e17342f887530be60cfa1e5c43112d90cfe0068f810a49025638f887f1542221c4f58809082a2c8419f8ad5087e36540248095096e0f2a06acd2d1d2d031e3a9897301aa162c75085a10b46031c26a87551e41031e06a85a30b16031c4ba87551cf50cbe13f8be6818f03542d1858b065e0e2c3aa902912ea362c06344d5831a3ec46c542818502061c0fa426594a225bc5b2897081ab1d5406a8431065e16046f5858304ca30d42a3854d026e00ec66a84cf1581099606a832f0b06160421887530ea218e43b08e1310f6127456085210ac609945018f4c84cb099426a8e228ec310c419785810b06035431c8215842a14343e646398716279407580f120ae003401d84791c210356218832f0b0237ac2c18039006a2bac1c980d5186a151c2a68bb319aa38d4130821508132e7c5c340d5865e160401c8aeb006a085419780391006362c19787550b0200e4575875320b210c43a8871f110e27ac204888114a2160c4018393006a149428f87d501aa034c7cf905d001a2dec259432f8eaa0cba318c07d057113be14081f5047e1c5a259c03b041e3e54199432f8ea60cbc259858b1d42) (q (ReplayFast.packedGroup 6 0x174c0ec800700ee00ec37b845b016a3aac60c80530afe03a40178c2b01ab090411f8b42816b3a842bc82151855008e01181d9010200cc05a8e730a92150c05481de816b008c0ec808101aa02d456086f50cee14bc01d40b581aa1d4c03a802307ba00cc1fe87510102076404b8115016a1bd40ac803a816b03543a8803300ea0ff401181d9010203d40bc8a6d0b16147405a41798ea601d41ee803307fa008c04081d9012e04540acc0ef0b06162c81a40f58102025c019855700e21d3c1ca83ad076600ec06c84831091035601180d4812f34b40ac4023810217442e9803b1a5a00cc03a83fd07ba1d4c3a88115004603d44b58ad91b92081c63a81750d2223ca011c07507ba00cc1fe80810ba207642e9803b1a5a1d443a985cd0046045437b8007072625ac56c80970cfa3a842bc8e86812f0f7438f88811082159c56c8ae3012e3964479869111ed025e1ee83fd15b2372411681670e3e220404b8a730a0e23ac0ba820704f208ec0cc817909322bd43dd423b87f20fc47a781ef1e9609d2103c8db0d22235a04bc921124a025c48d40238ea600cc03a83fd0ea202042e881d90ba600ec37b8d2d07f20f740118eab005e15ec2bc82071d0e19f411d8e2f022a022404f8b95072609a40cc835915b23d521acc721110221fc42089cb0bf60b1c4824115932e25fc4ce8691022909d622e852083bf0f2c01d411591ea248c4bf899d1f3a17ea04bc69115b101d604080330ea601d404b8ea10b42168c2f5811510a2076400480770a4615240ef85e5042a086c13a86f5012909d627684370399086e03b8a2e842b314c74c41df9a5a18e45db41d99a3e020208ac753010201d404b85a301aa05642c5903512e502d604081590ea602d402980e10e9e0dc40ec899711ea248c4bf8115133907665ca871f110221fc52889cb03b2401c44288e1122e22b437f88fa83b3257c45e88f7121e0bbc4ef40c7818e1c7c4ce89890cf23f92063c881110e29444f5861d018d05e638f888110fe29444e58179200e22144708917115a23ec549893682f3257c45e88f7121e0bbc49b41598c723a2206ac3cb0101025e03a80811baa03541ac80758102179404b87530ba201d42d084ed0af23a842e985cd010200cc6b98e970dee081c7438c530bd6372c0e680f518320564232839303bd05662f98b30812f020401985570be63db203ac097010201d40ac85251ce212144ea808081eb06cc70140759d2e02042f280810dee173405980970a4a39c422784c308fe121402a80330a3e155c3a987510b7207344ea8075009a04d401782070ce205e407a899711ea248c4bf899d121a22ec170869110f903d638f8881110e21fc52889eb13962a8407a80c682f30e8477f40f584ea2e541c9826903320764310833d01ea055e72c8e6f115103d665888a911ce385446f40d582b22752059c5eb0101025e06a80818ea625cc019809707fa02040bc843101ea0fe405983dd02ae162c7ec41579f1e1604238871f1102210442b8a1081eb055c01983fd07f202cc43a86b9010a384c07a8517042a130c2be887b15d617bc259874f1d4611b41d381db037d08562c484d90066394401d80071d4628bc0df40f59e6e280c1d682b28167384c2d18486812f10c40bc808101ea025c560815701662ca428685a11ca20f6c5a44157958221d437c85ed0c5a39547c182db027200ea07ac5e3049a17a410a8ea1031a18642f38c531985025e04b80b30b161d440bc843102ae020407a86c50a1a2ca4728847108c503d63a783ad07520e4c1ca8bff007603d42fa40b382f2020410a40978ea21ae40bc8431006621440408875170a16cc2c58ea10b42025c36286f900760d8c1ca861308e215f42f7845f1abe086c44080b30e46050c45383bf0cbd184e26c8588812f1d3c1d683a90bda2ffc006809710cd16ce21884d582b2334a218c17900661d4c21883dd07fa13544c8899712fe19fc3a8903f1e0113660778cd289ab10c4019875107fa0f740bc8f96896f06240f644318ea610c44b944b389960f5c72a443182f210c42d1858b206d118e559845f9f1e294442b87310ccd10c60408359832e00ca196c31517e9065e472878282f302040bc9009086105e62188081006605e41f883f9032e3a8428e8f7b065a03cc7df419780660fe46cc8fb5032e413a0bcc43102f23a842d0835908be03cc7ea435986b2065e104819688bf10c40bc8ea106b2116423185a10ea6020425b803310a200ec00683d91722132422f81cc88b30e7422c4179810210c42c0858301e212cc016835902f2415c5a48b9082f305e469a44b38b0603c42c08525134611e47588351096512de2ee85ef0bda12dc5c88e9b0df200ea25bc5a302b20032218c081006610c41fe84b70b46135426c4519a0aa162226cc081086200cc1fe84d90a4614646c580f300e2162426184cb08ca119c327801a8a3302044018d8b08611366040843100660ff425b85a31b1600cc2a48557000e20d226ac39b1d7910c63a9843112e512de2c189e501d635ea231c39f1f5d10c62188462895f19a44fc8fa288c702042c180eb0b0227940198d7b10f62e420cbc38b066502063a98973032e020475085a109aa02042d1858b206e3e24040c197010200cc1fe843f82b2362a040c19700660ff429280551956155c2e685d10faa161c23887510bc6) (ReplayFast.packedGroup 6 0x51c3a88e7902e2093422783a3015a2a045118543018e0e741e7844905aa0b6c17e83bd0382050c0ad80e50d521862063c0ad1446102c1d18bb30dce1b1406385f30b1637546c8800c88b722f47ac88f702ce018c30c83dd0a29113e0a385e5024a051c011875101e6390c0ac803b1cf205c41ca8755073a0f3c2f88bb30d8a391c38f888114a22504227840b1e1a29d452281cd001a11fc09b85830b1616dc08e811b1572246422d888512e9116e41b8998889f1c7c514896c879f008c2b28bf0873b02940ec8a230be210ca0ecc0a51a1105c60798159073a051e09280f302b200ec0ec8bb3028e05c21cfca290e3d051e2f1814701e604940ac803b03b21d44011875517661b1419f842914ea291423881370b06162c231433f8e3e220442080d483b304f409c80951445051e3a8814682e31d54380414781e605647c98023007603c472a85830016393c441412592e6051c0b88125072207620b8c1470bca05c2191c919067e240a0f4ca0f1156365a0b8c75103d2051c011815901e6076419183910eaa1d3c36289530e3e220444389eb12da250443f8aa102e224642798a51108225d44b5803b12e204845078b7307d61fac50c85990532326a0ecc95303d21c7c44083cf03b10e7647f86f2866305840df43239df21bca0f4c38b03d2371c0a341e9828e056407983230dea3e5401d87e501e21854006873b03d10c8e0798159073a1d3c01d8483137e162439c8330828f25cc3a8839f12a6051c38f802301e61d544a084f307221d3c362888112ea25bc191897088331c7c44389eb0c3e25b21cfc39f004605e220bcb6102b607120bcc17912810e7e4a981478372008c3a8839f12820e2c3828567028d0e7e3aa8971073e03cc56086f9083207640ac80f3082e0e444a9803b09e6113c50e81370b06178c2c58a58889f053c6be4417882e00ea1cfc1d9073e05e60bc89528863178c4b5439f83b203cc0ac8b910df210c41a8839f007510c64a9890311d60916171824488331d444ba4417872203c41cf8e6103762e7a204c5ef10710e7e078839f066903d607a8ab287b708cc10b43cb83160c3c158439d873e1d3a137c68504de1c2219fc2911af909161448ea6840f25044db896a82b3008c0ac82070c4505660ac897284830024120415981e60f2c3aa80f300720e740ac875112a600d443a833f0d8a38fc71a82451cfe394423883db0bce3e3c34f43db80723e0c029800c848b25c4011839d0ea203cc43a8919067e1b14122894112da1c7c440888714a221c44f58975120625bc5078bd316ca40847b8834708310e763aa839d02b200d401c8953176638d4130840907b603cc3a880230bba34b4122894112ea25c4481896f13ea34544678417172623ac17187211102221c528887116ca2bdc4dc90210833165c3b2441792ea25ac4638ab287b703cc2ee896c84831084746415992e61d5407983cb004603cc3a882410a4e25041ed86c512ea105c49081590e3d105e279871f110225bc191c85714a21a043f58bd3064624621edcb0502f10f3e27983a792320d66714890284831d542b38751040e34b41ce81d9028f051c38f888110ae29444ba89711d1e25bc4fa82410cd609d619e81f7066509064ba823b92e2086e7478732828f051c4b8420781e621d20a3c71f10fe2a8444389eb1102215c420896b12de364c0a34159806a00e4011888110fe24a45aa8b05074238d40ac860905b50566169866105b504562618f0681e717442e9803b0b9a254c079820703b234b42e6802302b2218c2dc87550ea234b44b68975123225c438f888110fe29445398aa1079e31bc20b808900a62a046818115111a40cc47588cf0d2e1cbc2cc82ed1951081e2e6895303b203cc69685cd0046056443181799206246414881790e3d06e63aa897082f313cc63041598bd603ca08ac03d1a0d03ce3a989730b9a254c3aa80f3072616e40ec89710e3e221c43f89eb154231bc0ac83ce81eb24a449040f38b9a254c4b981d901e603d438f84f30ea21bec3aa85cd0b72008c440887f147229445508c6f079e02242058115040e18bc0de85e302f206e2103c4f30ea20e4c31a8f8f040e05e67d18d0b12e225bc48c817912d5081e7eb8a1d037103d63aa8023040e1c7a079c9730e3e076401187510df61d542e683930b7221fc55083cf081617bc10380f31e0a3ca431740f38b7221fc55083cf0816045431a8f8f01e603d479c40f3937a03cc6694207910221040efc5e301a90766011894083731c7c471887e82f31c7c44088411ba62bb434487eb07ca0a6414881731eea230a0acc08912da27dc20c84170332024c16d8902828f13cc57683e50d1225b44fa8a191c722f544e384e0822b190c7bf40f590fe2a84440884112a603bc2798643036a14c4205862e81df25bc4b588eb16de233a074c96d128224b40a3895281ab3b1c4a040b592822c5c4a940238eaa008a059cb95110221fc52889cb058a243c46f8b5d11f502a62748716812f06dc751409589661622040c63b0b3901d612e833280a70e840dc82da80670c0c00c8f1080470204019807507fa0fe401180b50166076403b8751012e093406a80e9012a00dc07785831d3a014c28b80a919da086c00d4095807629b437a80951d4103a604080b50795035606a86c2816b008c019807507f20ff404085cd0ba2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd9c22b800d019a12cc04e802f030e09fc5b088c90c86195c26180031b0112ce210841f089f176c01185e0819b03340288019062a036c037807d090e115c1ec800c819b006418a805101b601bc03e848708ae00341b38541013a00bc0c3838119b209fc7b08b610c86071412e824d0caa090c00c81c5007239a4427805516c2195c4a0845d103a25ca04ec3ef08d6119c32a84e51cd2129439e405180a2027438980a1014e029424384b308ae00342108e8d00a2033422786570006027438984870966028422b800d08421d4405280a70032177c261c039098e0714233838107de00ba243c31500f20eee0a58be8813b113c02883150032027404f83bb090e01e406184b306ce115c5f68f87030e078c01783c107de3ba420f8bf289670eec066844f0cae000c24dc6550c9e116a243c09d077603342278657000619543278ccd08b50eee02883ba813b014404e83bb80fa148c37184a9145d0276066844f0cae000c32a864f00a20c5400c809d1b5e030c3e8845a8007008c001409d889e03340288315003200dc04e814917d201e46e583ba88c71c7c4cf43bb827a032432b86550c9e118c7c383ef08ce1294253849b20220eec22d4463827a032432b864f0caa115c231846709861294808845a88c7115c0058ad115864044231833d0991118e0bf8f3088bb13d4279895088b725cc4b8897512d639245b9445782fe0d9c798444f819a014418a801908ae00dc05280a3029207f4705844f001638f2227c051062a115c0a48be900f202940668019006e113c6e5846a88af033402883150032115c5f4846308b600ec212841f08ba001c04f81c5077e07ca22dc05108c6033418a801904f22d840f9817f0366116c05086b688af03340288315003201f403780790186115c7c3844f08d6107c210803b016e09e47874457801605fc2f48ab7007611742128e3a889f3e1c1f78a03005e09fc24340cd80a20c5400c86431cbe06d4066803b084e118c235807d1f0e0fcc72040cd8c860c5400c8e5f00a2027409e8149001a2fa4211807908da11ac25180c9940624540174051819a136400c8315019a190c0da80c9007628bc06686430032014422741b5836a09e40f9444f884e0e56272846880a3032406685e3072a190c18a80191cbe155c2ad83ef095612a4006844f00a21f441598ad1067a12cc3ae86ef08ad12ce142858709910e56066864301920c541ca84b30571132626584c9077b1c7c4ce43958ab615440668643062a00642ab81670316143419e836714060e5413c81d709c10e56011864303e606d41de8395027e1d543798f3f099339244b5897116e625ca1dec02300763b6c21384e50bd611a41ee84ab0e2e25cc43c8e4909920ef444a881f1e2514360648f5089c33a8c01d84d9813a334a066c31501920acc066802300320c5406483650aae156c19e836709b2059c3aa84cb0e3e265c4a58965133a25fc53589ad1a71136618a80c90569132e4408a5112ea1326724873489670edc5b0436593b2193c0fe40cd862a032406682b50fa2062c6d240cd819a032418a8019050a195471b8b6102b6062c2438a0306ca13ac592800d0bea113c35286eb0e2d121e23881f307820b440e24471807200d413c81f314f20f02231c31500322fa4236846b0296128c22fca031e1200ba22dc1c5007200d422d40f59ba603d222ec00d016e05fc0d781f088b710dc00480b6889f02740a48bcc80af0bbc1478056889321046e1816f0dfa29444d78af915ce0a741a587eb0f0214043dd441982ce17fa08bc07f0626156408b80de879f13d44b443ab8566366c03f8e80873b062c70b425b92e625c401185b90e3e21fc5168e5b12ed0606011897682b326548078990828f374c588899e824b1bdc58240f384da1e22067c4b517421c1a063c6971a31008e3a9802312e502ce0788e548047051c0798125018e096c5d983910166179405980f3024a031c0a3825b0eaa2ecc1d483ad00461d4401b8159144614fc1d5824d019e154466a824b0b06162c72786bf073a0acc38f8881147229445398f3b08b5033e3a880f3024a031c0a3825b0eaa0eac48c824d02b229d4240853f144602cc5d983b1075a0dc41e780cf014203240068edd11d610640c081f488333d947a9860511010eae2f180b282b3051c3a880b301e60494063825b0eaa2ecc1d883b3075a0dc401b815908161094265842f0e5224641e78e510b1221240038fa9038a035c00f8a3511d61c7c44088870c0a27ac0b8d04d12d902ce0798125018e051c12d875517661d4401180b3090627047278ccf1d0502ce09281470eaa1d447c7817114ea11c4059871f1102215c4b6896f182225c2059c0c7024a051c079825b0eaa05c429f8a2301122ecc1d483ad06e21d4401b83ab0aa2335412585830b160acc38f88810166294472c8f3b11ed0ef64a6894916e6250a1d5c53f1446008c2b281cd8142334a0b8c751018e03cc26583ab0b01051e0118751018e0494079817107363b5c66b86f1099e134c26485810b12288c29f80eb014e16dc2b284a9028e3b5c36281cd08320664701417182e21d44079838b1d790e764a6894716d225220b8c0c7024a05c452d85f31eb905c63a880c7006e0494079802302e20e2c5d990290de23a3419f4171818e04942698f32828f3b5c2678518818f04940ac80f30076) (ReplayFast.packedGroup 6 0xc2400e8e5f036a085c2e6c3670fa20ac46b58167067239c42bd85b3962a25aa26ac1f9095612b426a459d9dd23b8a2bfc30905660ac403b817f1e0915f645f89110fb625820fcc3091846280c0fc457b933e22ec4b2890d124625742de84fb178e3022072c0e50b0d008608580208ab7252c2c789648a63068c5ce452f85f2311a28cc2910e0e1c2426e8bd11e3a346c4d841bf82b606fa1e2cea10dc50e8e5c189ed08ed0e863b18c85078a144a04bc3a10746025c01d450d8e8609543a344e1922235fc48044cb8956147a264c2fb0565130e1ae8eb91b45128e61389aa893724bc33f8932890f165c346873088fb0aa41528107045e1fba23bc2e70346389a238ca1d0819118e0d18a6088c32dc45b54093942a13ec20a809316d511766a885bd142d116e27d85bd16d9115e29184a9164d024e049862088a70284668444d861a337450e81bb0801104e3ab8412883f3bac770429f860a2092021ca51147213d469c87310a1e08bc08384970ed21e640218067053e1faa021c0430fd5105e593852307fe16d2209c559022e217474f8dad095216d2207c0290b69100641c804d0e4d0fbe76785830b0e14e4266809c87af2504103850e874b254c279894086cb0d9422e893c872b3074487438f982a26821c0c93907d226021b2c45d127d0a061b0833483f7248453f891c83f332f401741dd8a9632544ff41d7806e04fc547886a835b148c77b804d001227fc811854482f315644d241598d2637ba0a1c18d005d03ee283855919d62afa07ac40f082626ca069ce4912e903366398c90813b04fc227406f83e607c413f819480a3014418a809d00de2f341dc8315013a01bc159409d813a0c5400c86431cbe00342f6809c81930fbc234409d871e02742a885570ab6014418a8019019a0d9c3ac81790c9e118422980f508be00bc03780d3030e0e0422b80c9200a345a07ac3150fa2000c1b3831500de034c22b800d01f609e468183c104c60e1c1c981eb185e059c2f880f481f701bc22b800d01a6000c1b38315035a07140eb87510bb2056454b81eb01f60ec40a1415980061d4461780370e0600b40b381e307820e2407a89c308fa3b5207ac15903ba1c7c07a887f12f233f467141dd932e26244bf876f133d075e0378457001a034c0168367062a00ec07b84770802078c1e08371007601541b387510bb230bc1d284d712823fdc362845d10c2162c288881b147228b4440874908c506b65f681dd104505e6066838f013a155c00c81ad04fe00bc0eb806f08ae00340bc8b2483af0c543e841ad819a0c543e8838f16c2061c017817f062a00640f980cd06ce027403780d3187a11c40d680d682f30d9c25284a70e79035e1f7803b083e0e52066c09d0aae156c18a8019019a102c06b836505020a1471b819912e61c7c44389eb1389035e04e80cd089a114c2ab855b062a006403780d303f6035c0bc817f055e003420f803b035a07cc142845b00461d720d6c1d7082e07120bcc55b0aae0f5c5b040d78bd22c9400640cd890e01bc6c5809d090e01bc1c780d702f200e42ab855b00a20c5400c81f907ae07cc0d68b6102b62a04066875c890f0e3c06b8179007202742ab855b00a20c5400c8365179a07e41eb81ad076628721c7c051062a01e40a58bcc81af014418a801901ae193c0fe838f1b7d035e0288019062a052406b8035013a155c2ad81f907ae2d840d682af082f0e3c5bc43d7850a0a0622d8235804636920d6c3150032105c0f94179813a15442ab855b00a20c5400c81ad00de00ec1b2845f04f2340c0bc81f98caa130a0bcc44f03e629e471a817909d61c5c255846882f3116c011902902f23e820d6c09d0ab607e40d68003007607ee0288019062a035c13c8471055e2d820d6c09d0aae156c24d8019062a06b404e85570ab60144066845b172e07f2066c31500320a04066802e83f3006418a81ad013a155c2ad80d306ca117c0fc845b0caa03320fcc551089e155c2ad80190006033408a800d07de16042528468819b0064275846907de003204ec051062a006406d8487065a01f40378149013a033411a81ad099207ec26584a3004607e400183d6899708d4028832d0292006418a8643036a00ea251c4e107af36ac23589ab09460a0401741fb80a2006418a80db00de03341968149046a06b4264809d00fa121c006842307ae132c0fd84e18cae126a0fdc051065a006418a80db00de121c03e809d019a08d40a481ad0992003421183d7099600ec6818dab03f607f40c3802f09d6116c26cc7531b49132e01181f9000616047228daa89931adc2a04235819a014476c84c9019a006418a805101b601f42438235004607e400184cb04fe00bc27284791ede11ba265c4c900a2006418a80db00fa008c0fc800300de07cc5b0815b001a062c20f8e408993121c00c8643084e11b4272802f030e09fc5b04235807201441968149062a00642648657177208d41df8f2f1e79132604e805100320c5406d806f00fa126c2648d8b08b5132618a8019050a13a40f98b6108da056c20f800c819b02740288019062a036c03e80cd184e193c32a86430cae130e001845a819b006418a8051065a05240d680db00de033426141ad82fe06b401d44c380320c5402880db096701bc00640cd889e002c612409d80a20cb40a48019062a036c037807d090e)) (q (ReplayFast.packedGroup 6 0x283409e80b08b8b1714532465f95ba27742ce46578156077221ac3fd1cd213b430c802d086918de4ec86358bd2179c7f9462f83ba148a316c5590e55184e0b783d307cd18460308772859b1c8c4408a510b2e2cf4166460399c23932021ca39008634da2e6c28f00ba0aa21e9c71907a515a62f685ef1f0d12be6538070887730442b48730883f10ec28740f78cca12ba076c6030005039e0768e90801b039c00640ed81da0032055c0ab001901b6036800c80e301c4006404f809e003201ec03d0019002600480f681fb002407e4007800e03da057c007015d02c600380b0836b060420f85e30369142621285510a81049601c8035089e0492261c0191351114602a8d3684db2bcc136889a80e717a403982b2882713cc533411b86163a4a03bc11b1746168c03b823309850b5e39885090bf508f616b81631b3905e62f185e908a2367204fc09f1e09045e18c8aa6816f01f4189801f022e02dc2098bc307fe33cc11e82b4816f1734189855916a604cc0bc8e9f016d096603e825882b7056c0e1442f851205d458740a18aa60c643958cd30c4e02842a24181860e154c62789a7085e06040a08bb48303224c778853d1751013601189770c461cac3088523004620940c086131ef229ec0268d8a8c27188c308851f0b1619143ab897112da25d44b78b5720710606311872b0c22147c7508645104a06041b1818d160e2a5c12685b91f86304a301c1b10cb90c46750851f0a423c541fc89a2846b25b46458976836f1d6c0d8c75700de08d20c3c54b062e1caa037c0870eae190413d831b0aaa0074037875b06223e3c0d881f502ce061c7508195067a0abc29283dd12ea25ac657860283630edc0cacb8119a503ee56683b11dc501be043827b0636155400e8641062e01bc0db8641010e0c6c2aa827b003a0c5c03781b103321d6c0e387570046184c0fa8167032a08743168995117e23e44c189a1122203ec1708dc3154a3812316c7571f1e25d42aa892d12e225bc4b586c91b8620fc4f08841145a215444b886d0e8a348c7d1873120420f7c1278bee8c27021c3ab875b04d625d447580230eae3e3c2838d2512e225bc4b58449207501be2f7806e893f1bbc317419b8c820c140cd431b862e34a213dc559063634a2043c0870c4609ec3ab80870eb6188c011849f0c26334c04f8eee8c2725dc4ba89031282254c2798d25123225c44b783ef8fb226ea043c75b010d06d63208305175e17bc00e819b997e2b3411c8194810f386c3118641062e18d41f78637010e07d46dc801d0076173c0cd4087862e001c30986230c8206540148087175e00740da8e5d00750fbe31a83171c36001c30986230c82008c24f87570c5a06dc77781ed1a5235a40ca8e4f07dd18de31a83171c36001c30986230c821d5c2e5842f033637047d6801d03ea2c0c0ca4635862e184c3118023093e1d5c1d88bad0c5b18b477289748c27188c669802312ee188c30980070c6a35c40268ee10046127c48189190eae1d6c1888637175e25c432b897512de1b241d287d88caf0ddc64346399a4a26ea31bc637114232244dd46379712035231ac7570046188c3ad849f067a0ea4771862d92ee3e3c4ba8733111e28b469289d08c57162c05a4613805a061c5018ce48c130c1469446059206233c4b78a4912e117864b5896f0cfe25c21e7cbe511950d761e7894e82230d7469d8339009e044426145dd876e1c5a2edc8d50d0e23422ecc551134d13be251853e88a3027c6c544358bd2063a039c07300190ab66b582b284f71904765406b836e18f45d68ecf027a1bbc66985ef0c5e02ac04f806b1dbe0074277819503e101ae0db863d0c5e3a9401d827b1e2210d422889fb0e2d00fe05f80c1007e01aa010cad7110229cc51c806305de1a54156881d15221c6401042ad80c60bbc6b685f900ae0ab40858cf88ae715cc39845d385fa29ea2e8c3971a6517362ac831300fa036a2cec6cb1afd15f61448b388af718cc0e3875312ee3174186857b07c2240a2bdc96d165e2cda109c2130671129e37083790e890ebe4818c0912310866778842f00760d441c480ed0669078e1c4833281070c2404181e18bda17bc25987d083b722fc174891081071d5c26a83090106190c2b281db083e078400380090fa2189c7dc41e186ce0c240f082b102fe2a7a0f0c367061202bc09e81330782078c15841db83b63b847718ccd009a355a0edc7510eae13541b3830903c20acc6b581da83c3020c3ac875706122a0c31b823f0e7207842c085eb0a7507862f5825a83b725cc61781db0e3e21fc5168aa10e8e0dc45319045075d033617488b88107020c2f5836706122ffc3ac87510eae135433e87d10562178c6b581670bda2f7c7c38eef028e16e406688a1171229c44b985fd1f9d03360668c13133e22fc48882e91625051e2a3854308521592041c5eb01061d641b383090bc6051a0edc8bf122225844a782e901221fa20a3c82f0d79020e016814700721ab42f782170d6a128401584d50eae1ce43a883090cfa1f44041804d1dde17320a3c4d50eae1ad435684a7094212ac01685610ea21ce43ac8367061219f42ce85d108de11943e882b11ad605fc0ed81e1028e2f7c2c382190c5630bc2bd826906e22ac42be414782ce00ec5fb8339021a30bc2bd8aaf1142304c066899b028e26522e8c59d0eae) (ReplayFast.packedGroup 6 0x2e3c15582ef0081086e52883430e6a1ec4145821b0fd50dce62c83728e030d0c14583291bf2093c62c46f38c920a1417e81f4843715bc28081531bf106e60dc834314a21bcc10d896a8dff008c4b146f38eaa294437946fb8d2225c237cc9710d2225aa37bc31710491bd63ad823b94a208ec379cffd12e108ee5288343047625aa378c75b12e11bbe1e487ea8dd7165457046e7929e010c4d046e19d423c8c6738cd513fd1b3e2f88ff28cdb244417388dc8aeb393c6a7456b81e2278a299c63d0005122e2a8846708de10a40014475970a288409f80ae852f152474f82290a46227400d8ff3005e10843674103852e1e3a072c11d023203942428fba8183040c08380c0889b01c4291411584ca045431f8e74866f15d43488731111e28b43a187470a1a1b4409389b10fee210c24583e508e9045613287571b4a0c3459d85eb12ee32241328757061a369420e801b066e2ddc48c85330b7225d42b5889f1376240c058844d1f66100477483a91ad6283421382b11be2045472785848a6725dc6448533113e25d42b5c30d12d6153e1e6896e8a671d0c4bb433792ee09947c78c89185e034c732897484cb25dc3ab85e50ad609941868bf90bd214641b285e301a630bc68888a1113e20a4528866d18e20cdc6ce8e7d01123e1c299854f12bd19b661780d306ca19b468888a1113e20a4528897116ca2c7c484466d91b626644a68993117a259c4af898b121e16f469e882b1ee1099633685e30eae17942b5897704ca2534370896713162fe427a83010dcd09963ab80d30bca25dc1328bf906022504475896309ea1812132cc2f1a22099444f46e791b6266447b89931492243a370c9671332257c4c98d671142207c06988648dbf0fec23746cf894a119a333c07d0c2d18b62a5886b0a8a04fc333439987320cca302c60512d910d62b5882d061a0c5c00d8434812f025c7714307860e18b2363cff305651b0e2f785ed1fe6102235bc3190c5910be27d842e8d6b258c467896f12d6240c47584fb0f0d1ace3a98d248d53325c4c646078c6a181c29146a59316266436389928d2b04f481e420b8d2a168410546958be21a520fdc88710fe27ac5168c07137607ea34ac5f31fa63f142e8858719ee00ec73b89f28c73240c31c89768a9f246439a833d04623d1220fc971141625c44bb841f0d96327c692441f8a96077c2a7841f0d2a1a144b146958e62225440f894109ea17941eb441f92e2152c0ef87310a4e2b1c3b68895165e207c5c489771282153c4b780d50d2a258c27a841f16121a7e2f1896c8d2b152c28cc5e30c45077e2a5854f0aa61d6c4b8869512de1a044bb86c90a3239245bb89190d3e233c18086230ace149c206826d03be34ac58d837106f61ef432880ad007612c42e441df8a96188c2a788a11712077a28cc69f1c922ddc48c8977125a240c4a089bb0b32165c450889f114622cc46787df14a221c41728519141e1dfa34ac54b0d291a7e34a8e490c46178c03746959c921a162f5862289930cf426446798cf2097c2c18587099a00ea33cc0f113cd19be3648da08c2f0ad40c68a5f056501060348001008110d61fe864b0aaa11bc23584c5086912e636885c116e90db61b78ba306da19ba1b7c4b914aa01fc1b785250c2e0ada25cc635097119c605e8aab03a112e629283ff097119be5d1818d0c6a0ada336c40d16ee2462334c6190bd2179c35d86b306aa00347fb46678496302c20185228c5316543c0456d90ae15b460845db8d9e1f222dfc4fb1b61023e27d85bf011e14ca129c62104a618722aec2f919e50bee2a5830705f606b2229c07101b50ec62a8801900662cb40a48c4f184e00ea1cac59517b90e3e2c58ae08087163c02141cd85261faa054c1cd0a89027e2168452803f0b7433389750bb619a43388fab05ce0e541c7801f143a0b4c0dd809e803f25d42ed86711f560b9c1ca8669071e3ba47c7866717321bbc16e867d07520ecc1d88cf30c52007c31d80a8803f19b433784f3003e157406f8055040e2072314c9750cce19a42ed86711f560b9c1ca83b1071e3ba47c78b990dde19f470f80a718fa131c3148716871f19a44ba85db0ce23eac17383950cce0b741c7848d8a5e387c5268d46871f3e3c3aa89750cde19c47d5866905360e3c38f8881110e21fc51c885713d628b455086850cda13cc20986770d2a1cbc6858ddf0cf2125c4bd897917ca3aa42468d548d2b2944768468592ea19c47d5838f05ba199c33485db05ce0e5412c8cf302ce0cf4342468787f2148a342c07d0e3e22044438a5113d61cd42c586e30a4a3d5c1ee8dc88cf31a1c34e8603130919de2e38de28cdf256434389548cd325d42ed8f8f0cd219ba336c9470d0e250a334c2ed0cd1199e33686670bb60bc47d586718eb63e3a337cef311d919b67c788db117a0bc4334c75b1f55199e45b868711691456141802e89270a441738c62866f0d441ad82f5070a29ec1698137066e09740b083db152d04de2498137000d124e80a81370011111e54686df1a5d05de1f48dc915b605d40bb816f18aa1de43be8499092614542238063002513be38f8a5315ed0d0617182891a410a764208a510fd629ac14e87328637153c21484ef0636006a05bc27b068202da330c2fb106209ec2ac8cf5003e0ee45a940b185f606ec058413d8bde17b47f940b185a6))) (q (q (ReplayFast.packedGroup 6 0xc2c2a882b113b6060c25984210a7d07ee3ac83670616096c75680b51386095c4ed857904ee3f2c1e041e184d21c8436281fa81c30384028830b06ce1f44158823f00cd038602880310e260d9c185873d0fa20ac403c85b1005a019e0af84b30bce0642018c0310ea21064481803107f61d5403340c789660aca033c723004625c4033897512a61c8c4408a511472008c069829b12821cd439880c709b5019e148888106ca1faa018c50b00620f141b18f4c8063142c4818419061625dc0188723110221fc51c80e103c2254c0338ea71281019e4b78953154228b438c8a67128225d414a82930e322e9405c829b0b32088c1be82bf0f1226c429a879500ce0e82111c2950e3202e414d87450dba1b6c11a87950bc6019c111851283c31c8c4408a5112820784148837f067a0d4439a892481c31c8c4408a5109220cf4501835108fe03844a0873503c20a4449240e18e4622043d8858b12320a441bb8c45065216e4070858489232504248853300aa0aca299c9530e4621fc2098a2d174a220451c84f30a263a9c14889190a66179411145338a1a16e46a242238f1a088c1f2896a8923162c4a0837f8e46220451c89e903c31c8c43f89cb145a22045288a391a4234044a9897508260b3439a8731033a3c92018c4191206142c4bb83670e4621fc01880b513b60dfc5168759061624641bb81e11f090dfe66c820d030617c47c640b586ce37ec5eb403192de014420c87590e4621fc5508a2d110e21c41b3890312ee10e41d280b50b161cf433e853306fe25c43648941119e254c20980310e0e204c24845339a5625c205ac4190e46220451c830b016a01543e8450b8832142c1fd80b90eb21c8c44089751282010c4b143fb8aae01f41fd8f4c8a171064028850b185e0c2c391888110fe28e45168b7d06ce14cc66c87d100aa01e44bb862b0e7a29543a38abd10bd14ce3918c2f12ee21fc51683ae8a170c2c38e807d0fa21d7212bc3870666095c1e044db9a163aa2222ca5508890cde2c784f50d2215cc398888f145a1eac58d833688331064173c2e71205107636289ba8833014446743fb8d0e280a1b9c2fd1dd63b3a195c4290aa202a218dc63f083a0c6a193c303156906e618481b9061219240c5828503ea17a450186b10c32179c15a83fb09660072155ccad03122e8a11dc5e90bce1132111c2931d5d086e30288ea84330bdc77085690565005e26d801683df08642a341e98a920ff444e41c58cfe2892093c285024d06e60c582b0824f0c5471b40f389a23ba2071c18b019f0d9c7af40698b723142025c3f10a3d01167668b4c808314941ee841880631c2406780f2801f00041768a3e800b2acc000c1b912ee086c0e2804502ce010437a87b114e629441a1828b1c321cd433e822d093208ec000859502022bd45c683291bf20b74467837102a60a1403489630a66311c0fa8b6112a6003c49680050e3e25ac0bd88870c321edc40483dd101e34fa000ca511c320d0c39a8499008a08b43d8828b0ed21ea402d81c70fd607a4018800102a60c9c195837b01c500c60228a511c3208b41a1873509321e143e387810f6a1da43d487b1051605ec57c82010096038c018812706e5001611687b114a22be410087eb0f8e13fc27e8004838b011402086f514e629441a1828b038a265c45c8e190e6a07a417789f117b208b424c87ba838b07140f48962838b1bd410d805b050a29441a187350b16386433e804502ce28e429982230c320f7428589410bca32b41fb83ff0bc600742f481ef03ea1bcc78a83b5038a201c12e8f488447159c10d8a51068638640228a39055625ac2fc82230a172a444594223844622ba155c5070436159c459822394a238641a18735093201141168a7305160bbc5ec87ba84371bd44b941e9808a294470c822d06861cd424c821b0c5101a61718902808b0a2c3f581e914e60a2c1a182ab14a21cd40848e19171e1bd43d8850b008a156c347822319760cac093856f01c61e9c3cb806905de17944c8455b808a142c08484990ed21e642ad41e994e60a2c1a182ab14a21cd40848b8f0dea30e4285804503d2156e381806883d329441a187351c3212640dc87b105161e543cc87a50ed221bc1118cbb13060cac1bd856f01c5010637a87b114e629441a1828b1c321cd45e989b9093207a4283855b0b2a1c045c782ab0ed21e143cc87c700821c0e17789728e03156c3d88a5106862f4c4dc87351c3212642ca87850f8e1c042b78c388ab706e414d8e330ab61c0c5288e190d220d0c39a89b917a61ec4394455b863a0a6c3968a510dea1c1470c86911e0217944bf41e994a21bd40f481b912962bdc4cf855b06861cd4539828b171a1c9c66382aa83d3156c52881b91c321a444dc834317a61cd43d8870303d2253c5c687298e4e04046fc870102a634c43e2472794a2386434883430e6a12644dc8bd30f620a2c3b487850f521edc3e387eb02f61c04025872883d31c0c5288e190d220d0c39a849913722f4c3d88a7305162bdc0f487850f4a1f043db87010e4e0a9c176817b00021ca60a98f988e4f29441a187350516331a381ca5106861cd470c849913722f4c3d88a7305162e3c15582ef02121da43c287990f8e331c020455b94a20d0c37a87351c3212644dc8bd30f6229cc14585671a7216542ad87690f0a1e043cc87c70436) (ReplayFast.packedGroup 6 0x7c60f8823903e50a561fc84e508dd0a4e67b844e84db1b4c136428795fe1df20f2c5ef03c907f61868bf90c9a3b2c00e87bf0bc607f2141c039006a113a0d5c78d0f7206aa13ec4d10ee909de19d825d1cc1090e2a58243053e09a62f3825b815636720eec3fd08d611bc2628dca83af075c0ee42578ab20c4c333424384860fdc17d424385f617a432b41e18c9e0782120c64f05d607a452a82aa847f00b420742339b6a16ac29042119fe61482102c739201a270a0fdc73d04862e8a0f2c19b1d8600720f0c7390555076603e830f03160ad20e1c7d3062e20b400e85e30f7e3b220c1c3fd095a12940f28cac8287050c7b0415f8316193c656415b8d96221c43f8871145a2b4c384414b8bce17a425941418bc6099a08fc03905fa3ba454c411b82fe087a073c10b0f7502ce1e78978812b3ab404a886a801702cc00580f1006a0e240738e60821b0b8c48440e7871202cc0788485021a3a14750820d1e6903967668730816703c40598fc10712339a059c0b3028204fc79180e5021902ce07880370166050419d816501cd0396078833519ce11fc30a80e5005d03f62f485e501cd03e661888d917b62432070c18519b1037e43f8aa1110e27ac160853481bb156445940d1886a0992065c8e709f623a2064c3e9140e17ec1168662818f024417282c8818b1bd444f40c3833227da05ac7d50cf1020632a846480f327244e8403180621c4c20c80b5010201e419e80d315c225d203cc30b056201e401680510616057c0c885e7018d01e604080310aa203240658079018603140a485df047e309a062c079006215442a280c300f200c404080c9019602d438985af0aa2014418580a50bbe309c26380c508ca0ae4068802f01be047c2f483f32029034618582b9010200a411c8233026e0f0419c8a40818701e40ad803080f300c404080c9019602d42a8890308320144185871d081610a4210842500f203440a5802f0a86030c08781830571034638e8527061602e412d8543014a00ec1c383c104fa1d7203cc30b0bbe14f40a4814101b20f0403c85150eb9032e2a88713061603742ea8c290bae03840a5802f0eaa13b406584210a7a116407c80fd01a212cc23785e9080d03f615c81831f75032e2a885450196128a070cc29072617542a8871300a20c2c1e0875504ee13b4017807901b20ae429e846501be17a41f9829481bf381c0c840dd8aa21c4c028830b0a7e07641208543084a043c01d85e90eaa0e4c20384ed08de032c1e08277050e1d3a064c03100a20c2c38e80c9029600bc06e80df0eaa03f206fc14b005e0144185871d0baa1d5427680e10616154406f85450306032c08783d508cd037605a871d01ba1d7207ec1fb01c310a41ba865a81bb0a0c31d841900621c4c390887f145a221c4f58881010205242a8890300a20c2c05c871107661c3c06e81fb0b72177c26680df046619ec07083331b3d03861488c0906ba1faa06fc21105710376387863b0a4e102c212825b007613e410281c304d1032605a80310aa20c2c38e80c90842109422a829501ba037c0528079007600bc13b818307823ef41c987110eb9032604080b500621c4c2a8841900a21c84440887f145a14fc2d7830b01721c742dc80e11852175c1c983c1019209dc0178079023e3e9c32d811b0bd203f414a40e196fa03241b887470dce25a2064c7150781020638e80c901020382064c30b01920a4c50180310aa202d40f0832b057e0a54194803b04ae1c4c20c83650b72038413e83c106e2008c7ee872086cb0cac501830b056635647d48b0286531c4c2e585751ab10afe0188551016a008c064829314060784389852712061064028830b0172002c2f485ef080e119415f85f306510cae05285cf0a810ca6390887f139628b444389eb1102367c1118976857f15ac12b8ead007613a472341e1804600c429389030832014405c840b0852096c2b581e08527032405a871d00460a4c3ae42958966043c06c4293805a00c42a8830b0e3a0204275829306a215ac12b81e11d5a1194254904e852700c419584eb0e3a020401180310aa2149c481841900a20c2c05c829301b20a54232840b04b50a560158e4b093a12a42c3429389d61c7404080230aa2149c05c825b0816119424e84a91ce1096e3908881110e21fc4f58a2d1396301c111891d0a622312111c291137630241bb8c411a42130461b80490fd5032605a871d004600c4481841900a20c2c0a5814901c202040648223081610a42108425007609f412d80d109661c84443887f13d628b4603829309d6122c25585f30e2e10746cf4293940600bc0c182b084b70c2c1dc82b2844702040648551044613ac236823f81961512111c14b0aa21c4c1858a030b6e00bc11182b9030615140658e4b021e307c23542238aa20846061854483f715442a080c3056503260a481e101923ab40ad40c986a20c2c1c3825f06660814108820f1d2a0acc7e284eb01a203220f0c3510842109401d838704be0ccc1078fc482b7154429f40e180462df405ac0310aa2240c20c805106161c741b380e100461d6405a814b02921f4406880c318fe000c0fd85090a820ac401d840b088a056c1d983bf157a0ccc0f041fb8aa2128c2108bff096502d618587d10eb200c41b3830b0e3a01e40fd82b1088a088c39e80b50b0208fc29d422386ce)) (q (ReplayFast.packedGroup 6 0x166c39587530c4619144bb8963022e25c20d6c75b12e206b43ad81b511d607cc4b185070c46086c1d2868503fa233c4b7802312ee25c4459892d12d6081c06a88431682211c0ef85b91016332429f41fd83fa01ba10dc50703e6258c342875b12e2086c4b58691125a141c0f9896316ee246401181b511d6035441f89e1104228b444b80550c721324399421b8a0e07cc28c896283e71d6c4b881d1822e310a0dac75b0ea625c414d88b30a0e25dc08b81d112c62ddc48c814f0dea1f7444f81f3120606d402d41f385c240c41bb8d1d03af2bcc69341b5836a157c30441178b1e13d428381f3112a207c08b81d10bc60f5a08bc1d703e6225410d81170c9a15ec467421b8b1e13d410d892c83af163c27a892d03ae086e5c5896a83af08c439f84f50e0a045c326863312da075c20689191a92179410d4117822e075c34f42318b1e13d449681d1171610c20f9c58f0e621a440cd896a83af24b422d8952833f310c459896d0a0e188c4b1858f0e0a1cfc62d81d104ca0344325819f158a01dc32f8b5111d60cf41ce41d1925a141c0e8419f8a4e141c31189631d961d4c37b8977033e2b1a0d6c92d0a0e06b42f1897703a3188c0cf8962835b008c49681ad0ea625ca0d6c96309ea141c7248b8b12d62da4745419f89ea163c5c5896b12da1c1439f845b12a6067c40f851113de0c340fe88cf0af6107c395419f89ea163c5c5896b112a066e5b28e8a822b21543c785710cdd021e5bb8087022a328a043c6230bd6021a0a6c6d3033e2cca09fc641030d02be313853f0a8a04fc05740fb862e190407d819a80eb3ad41c2835302c601d40e040858362061c2f981ad0cae02140eb83f50f2636a45dd814d023e32020d6c54b1b1e28040d6415b989e269c2dc840b139e1d0a068c75b0dee034205fc9d91b39005e00b80be81ef097419840af815e302c63d407780ee03dc3a98519185d03de3ad80f7188501de3ad80770ea630bc4bb80f7061a18d411882b506c6183c82f413386a218d411840f7826603da03bc0770ea630ba03bc077062e04cc3ad81b10c9a20b43e9801d065e16e42218fc107ee0ffc01785e9100d01de01189770266056c46788eb0046103448c81d112060b7c144813312ee25bc2dc896d0daa068c599837103e625ac2f4807683e7231c67441d1804625dc2dc8301070a3ad40b181d10382097419d83331f8a0d4c750905c83a304cc0adc75b0bc603de07b896a82671d4c4bb85e512d617ac4b681c90de103de4b881c912da1a4439f8c2f0b7225bc03788cf01ee24645bb813311d62dbc41f89e110aa225c337904b0e6104ce18686c281ef25c40e4896d0e7e30bc037896f0d661a442dc840d02660c340ad88c704d621b444f84b50ffa34ac65c83710fee33743de81bb18f603dc1d2413392e207244b6873f185e01bc467896f0d661a442dc840d04da07443ec830d02b6231c4818d2b04d621b41b8812f096a33743de876b0376204441c8c7b00aa03dc08a8941104224b207bc3c312e212d4186873f185e159c42e88311cfa24b409983df078211cc19e80f683a325c44b786b307dd056e4b885b912de1acc38488c710d904463e189b081b71a0442c8895087501fe089813680ef179c7e283248007000c03b8739138601fc6d9852480f30c2c318407780060d9c39e85ab0ea2017c2f987570eb23d340fc86cf140a33340b3807718b6267c49d898d117e237448881a303a101de03b899f131a237468a891080ef01e44b9405f86ce036c02f8f41174608347628111075a01dc3e8405f8d4e270c3568c2300fe07e41d68d3b157a368a001c75712e6000c1ab82330eb21c7c43f8a2d00be2e8c1068c5b0e8a0dc4199405f8eb2000c1ab80db1e82330433e896300be25c206dc5a317ae03ac33c400391d61d644b88757057e25cc45982ef0bca1d443ab82330eb20afc001897312c62464206801d0cb2017c33e82c90e7a2e8c06d827f05fa07cc0cc8c5b1a2625b2001c233057e00743ab87590b46000c6608bd70e7a03fc33e8973123223ac38f8881108221fc516888710e225c40ad81fb85de22ca0adcaf3171a316c496896b144a1c2435584df0ec9000e51e83b506d60cf43a88757000611fc74285e50592392c2068f731ca608f4123405f8eb208cc3ab871f11d622045398659057e007445982ef05820b240ad80ff00be2b944e18bd7174609fc48c820d03f6059c154828906660e1448142c986d20edc1da8dec82b71c7c4408841110e21c417784b912da1b2c0ad8b4b0e0e170c4b5892d09be1e24355877c85831c7c440884112d62cfc46742bf8ea21d644b8897701b225b449686cb0eae1abc5d8897284671d444bb40db857e036c119875102ae03646178b4b12d90afe3a88757133e3edc119c75112ee1d6406d872110fe28b4102cc5b13a1036e3ab897281b31534119854d040a036c7a08357174617cc10685f100e2043c19983b3075a036206dc54d01b62462119c5e50be217cc03882330899036e6a98315003217cc2f88071021e036a14ac07b0529020e1b380830e790ae62d58ba30b460d845e78b6285570ff411d41f185da07c214fcd8912e10a5618a83ba8473109c274846c83e305d442241b380320c0c11c803b036607c401783f908de129428f40a38146130a11cc01906060a540178e3107e207c40d786d708a5) (q (ReplayFast.packedGroup 6 0x2d6467861b00de0d8c05a87530eb639d205ac64d0385021603b8eba80df1d5c1b080c5016e02140038919016a09ec3a981610eb61d5c4bb8903172a25d41bb8077048e1d1c2f58fa3113e1fac0378343019503163a98085000e246409f840c816f178c042c75b0266179406280d5000e008c4bb8623022a0934756811d0eae25d404a8439123230fc05b86f5113e320c04280a71a0503163ab897500ee0354011875712ea25dc003891918b623ac0628742826703543ab8975004625dc0038919023a344406288ea822b035401189770c46001c08a411d81aa008c4bb875712ea188c00385b900ee093408ac6b7149e061c1808b34822321045398e090dfa3294572816f13a503560db80d51282310c2a5800712321cfc3ab875b1b4a1bdc20640d592c6001c48c87570eb61d4c4ba88eb12da254c4b889770002227c2ce40958eae25d404a835c816f001c7bb40af8d2a02ba04ac92d000e02541388830812b15543ad8095062e0c3405ac00719f6246204ac8190ea639d2043c49b1269013633080b6801713ec57840078eb601343ab897500ee002c04a800701ba1d4c600400b86c6021c14d804d01ba03542ac8555003a0c5c3ad875312ee02d400581b103ca0cbc2f48ea11f923a8429281930885035675d80950e5a1bdc6dd40878eb61d5c4758753012a36944ba808702662502068c15d07b5028608881fe809b1d6c3ab809509b206dc4a085e70bd202842a580dd01a23e1c290804d005204747fb404d81a23e1c026854b0eae105a026c0d1021e3e1c2a58521012a0374003804d075a1b82068c0a10a9602544ff85451f7613447f98f47086620b4325875701aa008c06840d5995608fc2da818301da063a050c54b012a17a40279015029618ba04ac5e3012a03747668eba812b178c3ad875704ea025406e823d000e240c05080230229028611e809512ea01dc06e86b904ea001c481897701aa162c05081158416258a050c27506c6037400585ef01420454292878303271f5414941158bda3f1a050c5591aba1ada04ac11512c60c6c13a823d06c617bc0c980dd0eae1ae4005854b000e028403a87d5049602542a2885b085a3a847e3851e822b1d4c06e8275047a001c48189770eae25d44b7897111d6233c4b580ef05120452105c20b11e6256c4be842f11ad09d61b18351061a0652121cb5f12a508f62f1823c816b0374359896312a6001c05a8902847b0d8c3208317149e001c3a9897701ba1d6c3598d29120601bc4b180b512a501d62a580750a46100c1e8862c84171ad44a941b7810e3aea08ac369022a20fa05ac0b508b903b625684ca81bb1d5c2f58df2816b024406e40758a96115a003c363000e082c18081b7000e0d8c05a8555106201d418840b5836e001c1b180b50a96293c6e28d8f0a462274750823d04860f643138dcf09a2096c0768c9909f23872121c363000e002c640886b072e3c8a11ec5e90bc6090a05ac363000e06dc05a85e90bc6179c11e804d1f0e09d428b8fc684eb001c1b185e90bce3f1429285a120cd02d6003875712ea01dc1b1802312ee002c05a85ef0bda3f1413a8371072e00ec67b858b1552039213ac6511cc102d60db800706c6002c11e80b506e20b4c0b185f51cfa0c1c3ad80ec816b001c3ab8975004625ac03b8ecd06c625dc8318bc5107e223c19e85fd0bf603940b383dd0b162c1c2928ef5016906de1c281b683cb1934329864101d906de60d8305000e38347308fc50bce06da003c753000e3aea0b0c27b03c9001e13a85e5060229ec75a8385000e179c80a8276800f05845e5833b1e3e0d5400342758eb609d463c436b9b320eaa13ac5e312ee0aac6b783850eb617ac4b8896b12de03bc41f89e110aa225c69182751f450da657d88d286cb17c4339800d06710d8e3ab836192ea0d76043894080972e8c02542a582ea33fc0f882a5020e05620a5c5490ff102fe2f485e302961b5c17c80be86b714bc77d80a70baa142219bc42500750cc639e832b866608345d14329851e1d9a192c25115390c661be8dd883230d4415b82b306120642069c58b0a3e034a189c58b01c90ae62d682b885f7044c00342df89ba1b343834233882a1e246a681688097012c11941ad8c9e06b2108c04b04210b261cc807f80fe0cea160c6d9088e2e0c6aa8d43177d037e06f872485570e1415542bf9ad63bb2155ca1d06b604dc4de42a994ae084214ac131178106ce22386028147155c14a81b30292028a151c5fd05461cca135c1070699099603f833284a71c8c43f8a67059a1e2a123c895111e1f7c51687471cad065e2dc8c2f1d42065a119c51f0a420fe47a542318c42094c0d540d18aaa034210dcca70a4217a403841fd8aae0aaa0f9c8cd004623720e8c14b0569063e0c78cac836b0a2466541ad831232b20cfc8b5206224120c0c5ef0bda12cc204411782ea15f206ac6b3169e0392043c08701aa1d6c283875304ca37344b885e3033d021e3ad872d09b2021c4b1875b12e225ac08b80770ea60cdc4bb41178eb60c6c06a40878eb6008c4bb8507010e03563ad897101aa07444b140d581aa141c34240d58eb603543a989770a0e0e9403b896f12e21acc08b8b1b12c62ddc3ec891881ab1d6c6218507036a035441f8a2d12e206b4396873f022e36944b1818116ee077e31c8918836b06b42a983190a0e) (ReplayFast.packedGroup 6 0x1cf406980db016e02d417080fb075236fa06dc2dd02ae0ea416a40d3812207842f48e2d0bce3d1c52a873d067a193c1fe861902ce0dbc02a8077161623aa048c0d30122037a069c3fd02be18d429282150d7d024637f85e3009e013447580dd026a024434f80d309f625644ad82710e4222042b68b4c81a7024409a88eb0162240c011810d18c502c61448c628123178c02788eb009a037437f8113016203bc05a80d309f6047401180fb051202443f5871b104e036c619411d8bc6013c06984fb023904d62f1804f11d6013406e86ff026a13ec0b880b505c2240c011811d9232327408e417191d60bbc72c88b71172008c3408919193a386209ac0d305de22c2026c64f0bc60064026410d8516246206ec6ff01ba257c45e84fb05de318c144828b121e008c492404f84820ff4114858b029618d42f485e7009e15247dc840b084a3e1c2a185b902e208ec17d8301021a36140c185490bd2052c2f38f870a8630a47dc842507fa08ec73581351dfe39620c1c6a9133504d62a485e90296193c2f38f870a863ee4212824107fa08ec114858b00aa07a437f8e6b185209b409a8279095a060c30c83c102ce0cf454343018a9217a40a5864f0bce3e1c2a18fb9084a0ff411d86350452162c12081e9016e02d44bb86ff1cd630a41368eff026a09e4256818301f618641e0828905c20c02086c2410c9e052c31a854907fa08ec2f485e71f72102c17d82290b16013c2128f870a8616e40b881e9021a23cc45c899b05de1bfc7358c2904da3bfc09a8279095a060c485861907820a24180c167067a2a12086c2fb12da187442689eb14a2221c79d8ee716ca1c842e9810c85f703744c588f7117a1a941778a2a82e3099c3a188a1113e2cbc528817116a23cec19e82f99f220cd2172c25704b90b4e08186a2849f002402740a1849e02820f1c23903c50b266b580d0857b18dc00d82f50bce18d41f08da70c2e177406a846909a610da134c5e304d10aae27586de85270bd4611814307fe10fa13dc7d50a4a0fdc2f4825683c707fc01740d18672097c0684035806a03440f141e583ca075c01d413b826e04ec130427798ca2bac823825c84eb14043c0427192b62564340895e830317bc2f682f90dae3b3c0c041a5883620044028763034a1daa0c0c5e30301098e70f82630a5d060e3278182817f179c05f426d8ace16d2132c5670bbd00262b3800884c3161c4b1425d8b06258a12bcfc512c509364038962848f12044b1423f8b42258a11ec5a512c508e62d4896281d703ac4b140f181e2258a107c5a312c5082e23d896283ff169c4b141e58b9e258a0eec48312c5075e2e58962838711e44b141bd88fe258a0a6c37d029906de2f2866883630d146ee4183830632aa04acfcf0129064e32a83b0831f00b47bd4187871a2b2a0b2c63b0471025e321809682c70bd428241618c9e398a0aec30908bd00ce32a8032827f0c0c09f41478b56328209fc0a71d9d04de2c08962821f16244b1406d821e01b207cc2d305ea0bf42064007800e03e2099c007028d04860039058823b001c7804115800e1582089c007132103ee003890c81df001c4cb40df800e1d7206ec00713390356003856281a7001c4ae40cb800e1592062c00717f902de00388f4816b001c45d40b1800e262204ac00712fd0216681838d08e101d629085250a92360a029c3e9155900e620a80de804701fc1cd802300ea00d401c82db00a609740de8333067617d40898008807301d401c807f0736008c164825d04c2083c7108ed705ba0214055853907aa01dc06982ab008a01fc3aa8e031f1e3f5a042c075004600e41cd82c904c2025203ac023073602c4042816500e90216730808504c902c62e9800707360b5416e82db00fe058c73081c10bda013c3aa8f8f1f663ce403b872511022104077407f873601fc16d80b117962e1c12e80b50bc6070205ac07f0ba502c603f839b076a0b5204ac2831dad01fe1cd8023012a01fc19940958bd20e6c011808504c23b5c14185e7015502167308217005204da03acf1f00e901de003897280eb0ccc17d833a80df001c1de406d80da3eea030c50f0a22018467c404d8aae0772005c07b14aa1cf428e823a800f01dc2f1806f06c602144a98077009a22cc04a8439003a001c48180b101f602da003c0b512c601d4003800b123102de03783630d2a01da05ac06f00ee01d43ad830d00461d5c4bb897501ba1acc4b78743113e178c1e6896a815f0cf40b38f5e80ef01dc4b6408580ee25b403783630a960c34527804d0d0628dc057407598860d8c2dc808513fe0224003891900de01dc4b6804d016a1d6c2a58a370d2a240c46788b305ca31043ef88a10fc221c404a843900ea092c0908377052225c44b5875712ea1a44293826d148e29444258731096a075c2c985950f1502d60378363061a1a0c04240778eb601bc1b180950872186c05a81c7016e19743ab8975018a01dc2a58606818b1d6c4b8875b012a10e405a81c70c3602dc32e806f18861b2c3a1857b114102de03783630eae25d41868a4f00ee1d4c30d8977016a071c3ad8007016e22846888c21190502de04a80c500de0d8c3ab8975061a293c03b80b7016a071c30d875b10522dfc15e86b31842240a062c06f06c60c345278952816f22cc05a81c70c361d6c1b1806f012a10e435b82570cb9))))) (q (q (q (ReplayFast.packedGroup 6 0x692014c357001200a4018805f016a014e496894110c213d42c5805280531c8400488eb051200a44a980b50a6e2202014c8eb01b2250405a828909ea35f2004c02901620024453811783de1c82058c9710012229c390887f028e00a64b8896b0012229c390887f145a221c438888110ae2104014831d119e25bc2f085fd060e05b405040298012229c01480b112e2045c1b88a33193d045e1ab8bbd046d00860108cfe8163002408b802980520024453805f04523d4c2e185c1110221fc4b58971120623ac4678a73145a2fac1448789054900a610e80b104860d5c014823903fe00bc1068ec506720eb41564243843a002408bc71f110229cc4b58903128222cc4758117119d02c610e871f10fe28b42f9874706e202c411bc9bd1d8a35ac0c84229841e00a210ec05f00123d4c43f8a2d06ae17cc13c83651385072e0478a9c8237240c12188b2801300240e5811a83df21fc51681de839725c400481a98e3e21fc0a3ca2d028d05f6481891918ae25b2004c1a906120d9c0048a9702fa1f440bf8d6b137a097c1b88389049602d455885b90b7a25c448188b312a60ba40f78a3312d906a606e872310fe28b40d481df0352002406e8723063a2504440884112d625c44b785e111d61bf417141a9801203740d48b9501b602c60588940835300244a080b101690696077825d01e200ea058c4f501ba240c05888ea82fb0d9c54b82c90fa1051e48c81cb0ff904ce1038f268227149c62285b9026502d60148357047207fc4e1802f041a09fc0be811280530d5c39e8bd7016a077433a8f911a1d00260048029023727240ef40298052002408d80dd172a036e4b88903060a2462066cc191f7500a600482c30052036c066811b86ce03b6184814881b7051c0fc402980120374391887f145a020c01481de81070c34391402980120374391887f145a25c416184390a4e17ac64184b90b86240c47581a512d900261ab80290612017c3eb821f02361f445d1822902ce034401a8ff31846020c7a0800904ce19f409b8b150b72241445a82e916e900a616180dd0052036c1078f4112e21c8c43f8a2d046d036e06e872310fe28b406d8d250475036e06e872310fe28b444388711102215c18e8549028e06a410e896f12e20c44475402986ae00a410780ed01b62f5a014c0dd0e4621fc51682c3005207841b88357066217cc195836517ad00a62a48029174617ac762896d12e20dc451942c3858617ac00143178a421e8409d430d90fe28b411d81e10e820eba161c2c301ba1c8c43f8a2d12e2077c391887f145a221c438888110ae210418e830d174623ac10e896f062325ac2f08dd302de0282186c96f1a560dc44b583571e8219f42fd83dd0a4a1f5419a42c392e21c7c43f8a2d03be21fc516830906ce1f5c10f811b1746034401a81911fe6308c7a08009046f08dc4b742a78586233a02ec72d00ba1734153822b069d016e15d85bd0cee352c2868371153a376c02d43058e4621fc5168af3139634841bb8c451882349c2958d7c846f2c6c69585b906e204dc11b853a819b0334182871f10fe28b41868c130b7a2562186c6c9061909c62b48520819b242c0668270861b317c2704305924e247c47d89170e9a1b2422e42719336242c490837704e106d66c6894081331d8c3cd89b1013206d2181c30304ba08e40174301867a097a150c84106021bf451c86130541098e182826303c90a8662a87eb051e33e428982a11b910c1e3458814860b387c05381990d42151a180c689060104ce440887f145a272c6208223011202e4099430383fe034a171c87f145a221c438888110ae0b8c4b743018dfa1df2032c4f50b22019217dcd011d650b9624a859e848b13cc3a28677048a0c92171c61301410b864208a390fd61fcc50342a382ea31aa14fc4f50b8230ec2c88610851b2f8c390428b81b62952043c5fd1632021a050cb1b1a561b2425a812f01410a06146832884fb37944a941ed82de37220d2c723110e27ac4408289189a35f428181a503d909e63a38371066108a629d8f40842706f409a826080f703ac11485250a3e01ec06a41198a4a1e84130404b8f9e04da014c5210faa00a408c835f1c3a012a014cbd7042600a402540a1814227f213bc911124e258414884fb1af905560aa866284e3248445c890b12b60a442df4215842a1482120ca3b047735fc4a9422984c2319412e4215827609dc28f41ed936a2e720f5c3dd024107866a58952838725bc14f896a806f00dc13e41a98d7a00bc5d1852102321cf209cc71f00ed03ce6288c4701e62aea076c20f0e7a2f5c35680eb016a13347c8828080eb083c1b880750e8e16e409b825d02723ea4292849d147a36cc39e4075841e3d047c88387075a01d406a852101da0dac3ea825d099a098203ac20f03ca04dc12e81c3048e03ac1b582e514aa387403a41838bca17cc6fa417183d607b432a801c82bf3afc7f941498be617c436341358be217cc12b411d936a1e34733879d013102960a480a4822717c412b833881eb1fc430f861d035203d2054c5e70bd20b9204fc0a9013e150a086c84114a20a8a052c0a50aa20cb207dc371146103be0ee813681bb01dc48182e311d5036e075825c81a706f409b40b78b1604da05ac0eb04c1024617688ce809f02440f08e2d0bc6013c02685e90bce0dbc7a38f8714aa) (ReplayFast.packedGroup 6 0x25c4023800901ba021a023c00901ba002c012800312de011c0b081e3018a21fc51681df009f3d0458d85b90141011e4758903051200a44a080091a4a25bc0e380dd000624b43908881110e21fc539887113d628b44e583df03be34ac690805f1e82162c63b85e3008d00a601280030016083c65a85e500523ddc001800b0bca083c012804f005208542a681410bc613c2014c20f1e82086c52a854d00f5002e4b8802500521034004800b1a4a23ac48c80911a920902005c0dd0012002c014840d004a02e44818d2511d625044678289048213d4390814d09722dd4293888110fe170c51c8a73039a31344e5878901321fb4032805c805300940018009005205044b7871f110e21fc4f58a2d1a5608ec1b88053827e030c781402981ba002c48188eb051206d2005c003004a00a417f800b02f100a6005800901ba009469282411ea62dd444385b913d600a47d2400b804a000c2f2800b0282014c4508a710271014e3a180690475002e00185e501ba045c1ab80dd0006179402780251206349449682410a9a1c845ba800b0436148c44385b90b860ae41fb89eb005200f4023c0f512d900964b880530006009402380e3199a033c17a8d6b030a063403a81e30bc609a4130825d099a02741418ee9025101d60298025008e33346b587f50006015407185e512de22cc6928941119e246427a82f116461dcc5ba888710fe16344388a2d04de0a7c695404780a6000c023840d014a2464006c7f5001a03ac52a8f4103c608242f38256808f002401280530006050405285e300ea22cc475894112da053c48c82ef169628cc753837b06f2011c1cf407585fa0d5c1c287f50262047c48a8bc8804b000c1b680090006029403a82a7004a099c6f4820f04ba1f54292860b00f101d60018053014a02d44e48074816b083c13d87f480eb02940048003009e01d402985e305fa083c10a8b4501aa16e40e7825d07ee1dea052c00900a6000c4b788b31a4a23ac17782410e422dd444385b90bc627ac4b68b471ab5027e2f381ce80a7014c4b840878e46221c4f580030bc63e92029c0250012014c1338903119e34544b640538006014c2f18b930e3e21fc516817c80a71cb40298009010e027a050c7390515027e06e8723110229cc51c890311663494475895314ba25041208063113215f458b8d0b04560b92043c00900a60374001804f0e46221c4f5802504ce110203cc1370e7a127451e405f8cfa295438480ff04921d941128dfe80b70eb425b40538012149c06e89031a4a23ac144802512da1c845ba8a3318c6221c43f812f06fa27ac51687f1088e1e3428085c8804b178c00140098bca000e4b8896b0012000c067802502ce374c4b740258006014c012896a80a7002466685f30be212ca012c009000600942f588b312da316c46782f11466344c1b88199114900960048003199a033c2f58367152a059c17a896d18b600944a98b15169619f42dc85bd0e7a0c0c1078d6a804b17c438f80fb039d00361c28d0e80070034001800912d625bc69285e111d633fc46780251232053c029813f12da056c2a685510265014e4a98dd30e3e35f40b7887f09fa13fc51687630b8a32e43a24025870a343c0fb871f17c619aa010c0a70bb202946818336801b000c00488eb001a246420680210e3e2204443887f13d628b4012896d18b629f43a28c3903320dc478183a4804b1c7c440813f074a30e2010c8eb001a246406c89530e3e220444389eb0bd625b453f8b4b0a5230e2006cd49001a254c38f85bd09f621fc5a58a2d1542299c02d896c8007000c4b5400d86ae0e143fa8bbd00a5000e001800d0e3e21fc516888710e2220442b8a73108225bc45988eb12820094177805e801b000c38f8881001a0082029c5f104ad008615388b311d62504467817507a60084595400d8012000c0e3871f10fe28b444389eb11020aec45988eb12820bbc30985eb12da316c5198d131696111c128812f0355000e4b5800300a625bc4598d250bc22464475800d029e0bbc39081c3038a220443f86ef091e28b4088831f1a55014e0018009057622cc48c88eb05de2e34390888114e62b9464f872110fe28b4579888713d6220442086ab146629f42238c3b06f606ac3498150800700241c28d0f03ee1fd43ea8003001b25bc4598d2511d627f4177828c80071fd41c28357177a3b145d185eb17ae149400183f1001900260048970802b0a442538d7d1a8213dc08e400992d600240298031010e0cfc043800900a60d9c00a807902ce17843bb81de810f00540d44053802a002405c80dd172a1c84440887f145a272c029405f98da0a82029c9031232014c293822280a70ebc4a985bd01b500564b8801512d500a62a6809e802b00540048029006233647ad871f02ce25044408841010d00a600a831d01ba1c84440888710fe210442b8871145a00964b78d250bc223ac37e89fd0bfa054c050401592d6002400a80dd0e3e0094440401580520024390887f145a2204539831d01721cb448188cf004a23ac1448175002a1b4453b8a250d2611f2012c8410062017c66c892d1bee250200ac72110fe28b45f589cb110e1dc4438888110821cb4144834102ea07c43c48a43020e1fb41a7822702b200940ea870d18ce10f400a402986ae002405a802901ba00c402f8052805300a448140b183ca)) (q (ReplayFast.packedGroup 6 0x13c079c27d1259028e32a80a281bf0d1c6b2406d80ee23ac01b806d03f5021621084251dd2079a036c8eb006e03746a480a7010a037c05c80f305ba0244036805f004a2502036c327050a192405381e50a8e311c77484d30856131438b86bb049a01b2079c8eb006e00d40fd80df806e037416e80f2810b037468180850122238201bc755006d02a62708d7f1376245a031ca3900c634da02dc5970d1a1cda01ec881110e00044f5891d1226245c0e98a9a806f037c2f1807712ee016c03b8977006e037c054831d128200f43918881110e21fc52889eb145a2a844b688eb00be254c1d28af7059a104c2f2823512de0d243f582450f02375c140406b8b7203d201eca3b015200dc4a0803d12de08d402f88eb12da32343a2812f0e462204443888914a227ac3d18af7090e0d243b4877d0f5e0514035890305120c643f58cdf18aa069c312406b863a35242e9806b13de21ca037c3851a9201ba07ac135021e077417c40a991d6041c02f409f9876355201bc03700ed01c64b6896f0582233a01bc977006e016e206803d12da25bc4678721110e21fc4f58a2d058100f62f280de806f23ac02f80df013e041c01b872300b60ffc1fb85e5007a25da02dc05b0e46027c01b80df020e17944bb80fd00e2035428f85e7047e00f2038c5e50e46041c07e85e90bce00f4038823f0a49016e01b80df013e179405489770e460fdc1ff8107007b3adc14286490bd200f407a82570672097c19a8a1300b6085a07ac87f145a221c4f580f4815325dc01b80df0c921c8c43f8a2d110e27ac04f81070bca179c2f481b7007a059c0c480a901eb25b411a8c8d125a240c2e180f48153095c054802f847a08fc01740a98a4a02a402a81e506022c2a01bc97701be027c08380370e4621fc516864907fa17942f4828501fa179c0db8257031218340cb87470e860dc436283350e2e13ac75b40fd846a090201bc5e903fa152417581e90296179c35d8c8f1f7206b42a18037005e3e4411f80fd04c9027e06f8649020e027c2f2811707fa1c8c0db8189032e40944bb41178222027c1c2801d01aa1bcc3078523113a323c6df4111870a17a42f386d71b7d027e1c282fd013d041e390888101f7000448c40eb870a0cca071c5d3030e2b2206fc01300ed000e001826c8047000c011401f8006007a06dc0031b4902c600186c080cb000c4d04013802625aa027c065026a419a009c00312ea004c47580350a0e013c4b840138eaa000c06f805f01b623ac4bb80130069019611f821280271c8444389eb10fe28b4700888119c200044208a5101a2272c5398507089224644b780130162014c3f581b30f0a1df41a087c71206080c035838501c6233c17e806481c705d40b585ff00ae0f243af40b18e422204000891910822944068887f145a221c4f587710512240c071834b072a2b8409a858b0ba202c2071c2891206000448c83851c02338438287810f0a0a043e583c304e617cc05585d305b60a8c46740138026254a070c135066a097c7c881e503ba043a06dc0a512d903662968b9c809f1c844408a5110de21043488b59053a29ac3998ae702de042c13a80e68027004c0298719009d004e0e4872111023384528886f0025034634e8733045617f2067c72110fe28b444389eb1102009c1a386ea804f2944425844719c2180c61d8d628027004c013804e818b072c6a540c38d2e164c5a640c18b7a2d7a008c011018102964b5872300be029447540b58bd6152451080e50ad21c2a052c881006a141c2248cc4814328842a48270813b0ddc69082fa807f004401f4099821617f4573822b0f7500fe44487a310fe28b43bf87810f5a1e5c091803e810f2a8451684fb1a9635fc33b841104aa21a201ac077128200d44b5407b89ea1faa01ac03500be01d437f858f1566294437d873080f3001448c406380c6010a03ac00301bd00d601a807680df0a547764069870a01962f881ce808f0bf40344035928225ac02380dd00ca23ac02f82ef006a1c7c440800100d722cc6a4891880cb25ac3aa805f12ee019416e80dd11d6024403482ef116625b40c983a5009e254a034c5ed00d501964a0804792d623ac02f80470e45017e001897480271c7c44389eb10fe28b47008447110229444378809082a013c27e84ff0c421c6402f86030f1205a462580530ef20bbc009405f8b8e2ac40958b2080bb33c4118402789fa13fc0134053869632cc5704027804e1df43ff875f07da07b2027c71f110e27ac43f8a2d1c02111c4408a5110de2a845398d7d07ce19dc144828f19e2180c29a82310f3e05d41768d60806b013c38f84ef1102221c4208a39101200d41f384f302ee24aa027c0031ed624e41c082e1110201ba023c8810c2600d638f888114a221bc42084ef07d61df462a8d7d051e33e416c8dc8804b009438f402b9b9217ec116815480531c8c43f8aa1145a19dc129402580862202006c2850c7a2b3a005c8cf120625bc48c8977074625b2001c759000500264828f431aed000e03b875112ee000c012800b017e000c012800b00121c7c43f8a2d12e20034185896f03be013c0ff8e92801b0c2c1b381df01c2336474980d10fa200d4015824e801725c44e4805d004a011c014800b000600244b78d2b06e200340a7871f1102221c3f589eb00a60e9202ec0470016000c0068ca2808f) (ReplayFast.packedGroup 6 0x17c4bb807500262464032800b0e4621fc5168aa103c208ec1bb87411206024c00081b900e603a2049c0010e4621fc516823b03c21d0444087e705ea308c0a1848907fe0244090858b15c20c842bb84bb0361024600082f51846050c1ff86bb010613ac15e400b800202440058012812300040328013009e06e401ac0730bca00d2039c6470106045400d82ab00020bd450181430bce01ca047c4511281023617a848c80cb01d4000806500260234005c1b90bca002a046c00105ea06e40418e2504d1020e05f800080cb1c8443f8a2d0026020c03240898c6e0002041c001002621fc4e589190372020c4818f631c4d020e00081b905ea17a4134406580ca0814460800080cb0004184818b0c6a0ad2027c00105ea308c0a1823f0525011e00086350295004e02f896b0066013c0238013131a2584493891105221c84753888110fe12f44a7884114a21ec43f589cb11ba034427f84fd01b2069c57f87670f661f1473685fd1b863b3434d805b0efa0cf439a81010401004e032804f008e004c48e890712ae25141488ea680270194390887f145a221c4f58e011102210452880d11472011c0094065808e013c041806480f71c8c4e6903080cb0004027807b061224644b6872310fe28b43fe86d500ca25ba027c96b12da013c4bb40878d2229ac05787328083000411f81bd0276010415a404f9232011c0278721110228e4528884101a2221c4f5887f145a3804009c95312820e94009404f8e42220442080cf19c221fc5168a5101a2221c4f5804f1d9a22243d188090002033c2238e0119c2072417a8953000e180c3b58347102e2b84271858b021204140368087125a048420a8876810f000437188b30176022416a406d86e23ba43a385b901dd011e023805e80b30ddc1488a2d139630246808a6f00b101860198d3904d634da023c96b12ee25b4391887f139628b444389eb008e149c7008447123201b448183af0522016669085c880af13d42c78d3702060164030404f8e4222044208a5101a221fc5a687330bf60d1c07383e50efa0b5c169404780be25dc023891912da015c11a800105ea17c42f9825a808f25dc06d896b008e24644b680010e420a1444389eb030e015c06786c5046a098c0f28941009e14fc2a380cb015a00ec274807f83ba135a027c00105ee102c0428621003a24b40cc8832808f011c02f804f00f724644bb872110fe272c4b68079919e11dc481404f9232013c4b5897700db033c4b6404f80020c240238721110201b4004c04f0012260a036c001061225dc032c96b0002141c032833d02910196390888114a2212c3d88ae10e66126448187bb02022eaa031c00100fa3c2c11e823f02b9016e0768000808f011c02f40578e4221fc5168d130e8a06641b880f8808f011c390888100a7000417a8057000217cc2f88ff31f65011e0008721110221fc516888713d60bdc0268919008e0cf480282b300a6015e027896a80a700040bf86ce809b01340008a5105ee07e40c38489047e07940698ecd009e1ccc4bc898312f60d1c1a28447013d013e2a78000809b000417b891b03f2061c1e6823f03ca034c48f40478e422b84440888710fe16544f58a2d12da25dc013896a807b15240c3808503ca14fa019c29b000100a61a98be08003000403b401786f6358a009c19d00510006000805e801f1cc4002c58f12810006002800101ba178c0524001806623ac0028ec1012202943918881000224642f5807e800f171c1bd8746800b017c0038005002e055c00988eb12da25c448188cf1ec622cc3908289001e3f84443887f13d6272c163808d07062cda009c007002e055c00985f7000a071c01986ff11d625b44b8890311661c8406182891102221c43f8c4d00a6294453989eb139626e43c287810efe1edc00c817b00ae1d9a00cc1a70fe20b1c04685da802f001c01988eb002e0a9c00988cf001e006448c401791d6001c0fd81c7006623ac37f8007007a25b445987210186220443f888914a2000455087a313720e5448c877f0ba61eb4044804712a613ec0478461028a005a023c2fd1bc2008c1c880e318522e6a01ec00512e100662f28022800f017c00c8005007a001c475896d12e2240c4678f630e420a247f0800f10fe272c163812b0706118a01ec019006623ac01e8919001e233a01ec2ff004635247108037824a17cc0e0401980be00cc47586ff00320374009800512da25c4481872105122204443887f189a29444f58aa100f6250401b8953009a024c49640378a9a17a401b858b033500de257809a80330c5401988eb0722383400c80231da617c436b403380ea001603b8037000a0374019809111d500ce2f18046800b1d5403b88eb006e0bbc459806d000a00cc01ac95312da24b411a8415073d00ce2f28034803301e402f400592ee017c01b809101ba00cc09381af006a058403685e5042e00640028649007a0e144a0804f00c6227c11a823a809f0ccc7308eb701e2035c12b403d80da25b407d889f12a624644b783a512822a8c1a18d55097e223c57b834900b630ea002c11103fa179401e8065000a249a01ec05f007a1c7a01ac03701220bbc03680dd006a013c05188b2809f25dc38f888713d6220402f804f1eae3b34086404f8cca1c7c43f88810e0a000407e891d12ae24c4043804e81fb1c7c43f8aa11232))) (q (q (ReplayFast.packedGroup 6 0xf600081f9047e0a141fc852500820abc0b881af007a3fca020c00103f208fc1fc852502be00f6105813a80330004028855d04b207e419e817f047e1ccc0908ecd07ea01b4577400980160064004802b85ce233a004c0190016005405c8009004a00844a0401592060ba44594009800200cc00481b9038e006448c8527017200c438f8881110e21fc4208a5113d628b44e5896d128225ac1038977125a240c1d7844719c2287c00a802b01920ddc09681a70595002600081b90032246400582dd00c61c7c0ed888110fe21045168009000207e411f80d3008216e46048904806f010c4a040198032002c01b803b919e0bc445940378002023400cc001123206e438f8881110e21fc52889eb145a00644b5802781be25b40138976804300042a681f91b5a12a474f4019800206e4005891900321c7c43f8a2d110e27ac440818700760a1416e81e5009a0084065853f0a8610ac0e780ab05a205fc0b840218002061c0f28e1f014e06642a3840b1389006600081b9010a008400c8037116625044b5871f110221fc51c8a511096015a01dc0011592058a01bc0010a9207e427583f9010100660008021010a19540dc8187007a07942a380ad007612c42748019006e1b142678049111e02dc07240498a4e28b4504896d12ee323470088fd0e8900de0008019050a1c5c26b80b10942091c0ae83c71f0d0066374807e8017002c02f400d86e21d1c225400b8016178c00c800d0dfe02440494019809200dc02c800d0dfe024476680190e422d3419e810b1102164c4208a5112e22464467896b00ca283c2fe878102da140419140598eaa00360068074808f15fc0004045800200762c581eb0bf500360488037001a005e0228ecd008e3b34390888114a21ccc420896b125a2b6c04c400d806e0124006870501223b34005861b0e422d34440887f0b2a164c4208a51145a272c00e8733067a0d14032877d00b209dc00b807b01150166000858b0a0e3c2c4408a51006e02544b5400d801a012401b80911d9a1c94440884110fe272c528850711222d3400e833d02160d14032809b00b2260c4ca8961122207cc6068dc3092612540b6828680b302447668b4d00b2025c0cf409b9e9a0002032c0010aba0192024c00100160c240488ecd0e4222045288733067a0652006cadf0002149c28380911d9a00dc07287330b160cf40858f0b001a1c844408841003a019402c8983127607cc4ca88bf122230346e1829107ba12541f187eb0a4a05cc02a8049017901660488ecd0e4221fc04b80591209025e390888110820262045c08b1211019600082f51ebe369c0b3805500ca370c49788d10ce222d2032c933116e19c446a401d9d9a0394399810b12362b9c032400d800200dc00e809100160c2431e8285001a3c5c0fa819902ce1c8c440887f1082272c04b89831b86265204bc091012e389c4848dc31209025e48f8dc31235025601985950b26233c4598977125a212c01f40918bd6002a045c291013900de01b85e3001500de01b809101161bfc37c804681273b34023408b8002002c01b8091012600c437f87211102294404a872110fe2a844e5888114a224644b88a0f01861be45a685951206046c45989530efe0a4404540958002152423a82110bd60c4a049c001012e38ac0dd82f5150217b463d4091806e01d2045c5bb1e3a277a03dc6db0151011e04d8722806f1d54000800b008e00dc018808b123222cc4a9897700f6240a045c047001600dc391800b12ee24640898902806f1c8c4408a510bc600042f580370116045417a85ef1d9a1ccc19e809100360594200816281230864000408b80020bd42f780370bd60dcc2f18ecd001e100464981d702c5011e000800b008e00c404589191166254c048807b12ed024600580471205022e00080310bc617ac2a4813d014202d47668523095222541ee8a05171229c40b386010129011e00085e30c76011c19e8a03112213ac33e8ecd0dca1772023c00105ea065201bc1810001006620287208017017c01b804701261c8443f89cb110e27ac438888114a2006400586ff12da25c448c88b3125a283c06180a312060a44626809f169a0b7c2ca877f1e3a0b140458090813f3a3c4b840478002002c37f80470e46220451c8a511232250427a8d391a6e0cf402a8da706b1011e00c809300161bfc3918881110e27ac4b880a3008e027a051c0011c5606642f289f6803300dc049800b0dfe1c84440888710fe210452889eb13962464043896d12e225ac45989030186283c5ac82910b2a1e3c3bf878100321402043c00112e2021c4b5403780be00dc05280930e42221c4f580830bca3e9201cc025129100de049800b0dfe1c844408a51017e000400580a50e42220452886ff006e02ec01c807d9c5601f4540403780021bfc0188e2b1502028c03e800f006e3b3203ec00100fa0b3c7d940a580020c3c052818b03a1029604980a50e422204528800b0dfe02bc01c80bb017f1be40074039925a25b44a98039120502ee0008f0b1d3e12a46da40af80021c844408a51061e1bfc1c88a811c1a1b5c057800f0be23b32057c00103f215741fa833d071e3bd2052c0510001028e1ad800081230a446168cdb058901ce0488072813f254c27d83a6807313ec01c409b9102294400740938eaa002a032c0331236004e068834c8017) (ReplayFast.packedGroup 6 0x3c0088ecd000a0c7438f8c491102210452880e50216009400780030022002400b871f11022944072858b10fe28b4420801b000a004c01c802106e23e441c3802701aa00d402583dd0b723cb2013c63b1d4a05942748427037e11a428d801e8043001400180110072002438f888114a203942c58ecd1082004c0108053157a03dc00f8055004e00d41ee8ff5008a3012013c0f10c76127c2f7842304ad005e001800f00223b34002831d0e3e3124440884114a2039405a810b002e00962c988cf12d625bc1838036802f00042f785ed04ae00ba008c0050026002431e803b050a00f40138f91004a0cd2007c5eb0007003c00b80050006008c0088afc8053229c7f48720802f003c004871f11022944008800500061bfc18e801300820e2c01c8bbd0052229c02b89a309121be45a687330b661654115803680231d54001c0050006003c0048039114e1c9444389eb01661c94440884114a23b34002831d169a31240688ae7021600da001c0030022005c0048005063a1c7c00a888710fe22bc4a78945127a27ac5168aa10342380406080c4802f001409a80090022003c00980f51dda00842dc88a706e21c84558887f120623744c688bf12c2272c0d180c6802300140018007002a2502001c009001e001401c88a70e4221fc5508003000a00e400880090236254c2de8976802300142f88013001204d42f980f500b20332001c00f0012001401c88a7063a001c0168b4d15c225ac34d803101fe00442a48003002d004600488a70e42233c002831d169a25ac34d803111121e8c4598011125900b60028007001200e4453872111022104283858b0b26165400b8549125a25ac4678977116632dc0194003800600b425485f3009d00e600980eb157a012200bc51f0be6018402e8db4801f00e40078941002a1bfa007c0391282003c7668005063a1c7c62488811082294442b80e50b32165c026400f8072003c4a0871f10fe28b4550800d002b1c7c4408a510b1e005c398400d800a0024009813501ea3bb401085b90019003e01c8941001e016c03a8005007e002400a405b9d9a001418e8721169a22042cc85971082294442b8733009b00dc0688221130625ec7a1866a807f004c037400f800a003c01c89410012013401f858f002a2d32026c039128200fc00bc4f50b1e001418e871f1bfa2ab4440822f092e005a01fc0070009003e0078068807300140268167007216ca012c131004900e676680050026016a017c039005e0462019c033007d000609e800080c30aa4000405d8422000202cca890001015e0c8800080a7343400040519b4e0002027c2970001013610f800080933d7c00040438c6a0002020ca4b000100f626a8000807707e40004039831e000201bc033069900d60908000806300cc754402b97260002012c83b000100864de8000803f0adc000401d85660002009c3510001003e1848000801700cc398810b000a0c74573801280130004004800506a20f2c1858e93056600b403382b08013017c00080051eb6250400580b9001e1bfc002831d0e3e002401c88810d2e1a6400bca3914a20182007c0750017017c00080050eaa3d6c05c800b000200cc0028017001e3d6c1a880b9063a00c438f88811082294401b8eed026a007c072801d1891005e02f8001000a1d547ad80510172002e005871e801f017c00080050eaa3d6c05c8017001d002e4408a511082001418e8021006e002a010c03301ca3b444b5892d02160344580834c802f0004002801706160d440188385004200a40c1402180661c84440884114a2001418e8ecd01ca224400ec96b15ce042c0094017800200147ad80b900a21d5402f800f9282005c012800b800200141a88135137a25dc1b8806b1561001e000835101c1001600580050076001c002800b010600aa003c05f000e00f400e4007800a001c01a807d0001001602f8001000e1bfc007800500421c7c4408a3914a21cd419e808f1e35008602f803d001e007600380198dfe1be4004400f8002003c00e81d900310076005800f002a0004003875500a2008402f871f110221044b8896b00021a4400e8b72807b1d54003400f8002001c00582dd1502003c0208dd100790106044803d80be001c3aa871f110221045288086801f00cc003800b0576071c37f80b905e61f8c3aa803d0e3e2204528891900be00e4002800f141e1cd434b83470efd00f600081d90e3e22044208a51010e017a003c075000e17ac2f1800100be002c16e896f144e25aa013c6ed09ce1c5a004cb67001d001e02f80070012009a01ac02b0015009e005866d0e3e21fc4b689cb00f22462004c00700121c140e3801912ee0004018871f10fe28b444389eb101202e44b68903075e254c49684411c022e9426082328033005400540078012001c00c802700e625dc38f887f154203cc4b640278e3e2204443887f13d628b4528896b004e246200cc97700120aec00381c712da24644a9871f09f616f46be888710fe2ac45518103053227ac1bd837900b9001e4bb8009000e006402780348033001c004871f110221fc5508a2d110e27ac5288053074a25044b6896b1232254c33b8a1f109606ca003c0010012002c16e81b912da25ac4bb891912a61c7c440888710fe29444f58a2d1096001c0d98a1f1282006400081f9047e00f406a83170241)) (q (ReplayFast.packedGroup 2 0x2415f80508007000c000800500561c8443f8a2d110e27ac18e807112ed000e2f2800180be002c0008019000d000600280070006004c1c58053001a2af4000801e801b004c023400b8eaa001e03a80071d9a312438f888114a22104005896a800f003c38f887f154228b40028941002a001c006400f8006) (q (ReplayFast.packedGroup 1 0xac00180070bca008c01440078eaa000e005800300020024002802b000e229a005c0030002001416e801300860072001c0010bc6000a003c0050026) (ReplayFast.packedGroup 0 0x770002178c0048001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438909 : (runProg 6 (evenMask 217) (s2438909,get4 s2438909 0) p2438909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z764 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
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
  intro h32 h44 h48 h52 h58 h59 h61 h105 h112 h113 h122 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u96 := (R (R (R Z4094 u32 32) u48 48) u112 112)
  have good : Claims4 f s2438909 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3644,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1027 u5 5),(R Z1741 u66 66),(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R Z468 u66 66),Z3859,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1202,Z1889,Z2755⟩,⟨⟨(R u6 Z642 6),Z4067,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u96 Z1408 96),(R u57 Z2081 57),Z2855⟩,⟨⟨Z875,Z4151,Z875,Z875⟩,(R Z1555 u32 32),(R (R Z2323 u105 105) u125 125),Z3375⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3712,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1065 6),Z1774,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨Z504,Z3883,Z504,Z504⟩,Z1277,(R u70 Z1941 70),Z2777⟩,⟨⟨Z686,Z4086,Z686,Z686⟩,Z1431,(R (R Z2166 u105 105) u122 122),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z905,Z4167,Z905,Z905⟩,Z1578,Z2360,Z3433⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3776,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1103 70),(R Z1822 u52 52),Z2682⟩,⟨⟨(R Z553 u44 44),Z4032,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1336,(R u7 Z1978 7),Z2804⟩,⟨⟨(R u71 Z732 71),(R (R Z4115 u48 48) u112 112),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1487,(R Z2218 u105 105),Z3231⟩,⟨(R Z947 u67 67),(R u96 Z1634 96),Z2396,Z3517⟩⟩,⟨⟨⟨Z434,Z3816,Z434,Z434⟩,(R u71 Z1152 71),Z1842,Z2698⟩,⟨⟨Z580,Z4049,Z580,Z580⟩,Z1378,(R (R Z2033 u8 8) u48 48),Z2824⟩,⟨⟨(R u65 Z830 65),Z4131,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1517,(R Z2272 u112 112),Z3318⟩,⟨Z989,Z1695,(R Z2433 u112 112),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3656,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1035,(R Z1745 u66 66),(R u113 Z2571 113)⟩,⟨⟨Z474,Z3863,Z474,Z474⟩,(R u57 Z1220 57),Z1905,Z2759⟩,⟨⟨(R u6 Z651 6),Z4072,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 Z1412 96),Z2122,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z884,Z4155,Z884,Z884⟩,(R u96 Z1563 96),(R (R Z2328 u105 105) u125 125),Z3382⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3719,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1073 6),Z1780,(R u113 Z2624 113)⟩,⟨⟨Z513,Z4016,Z513,Z513⟩,(R Z1293 u58 58),(R u70 Z1949 70),Z2785⟩,⟨⟨(R u7 Z701 7),Z4102,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1451 u61 61),Z2181,(R u128 Z3095 128)⟩,⟨Z916,(R u128 (R u96 Z1617 96) 128),Z2365,Z3446⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3783,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1118 7),Z1827,Z2686⟩,⟨⟨Z557,Z4037,Z557,Z557⟩,(R Z1347 u59 59),(R u71 Z1994 71),Z2808⟩,⟨⟨(R u96 Z771 96),Z4119,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1499,Z2251,(R (R Z3236 u59 59) u64 64)⟩,⟨Z952,(R u1 Z1649 1),(R Z2404 u48 48),Z3546⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3824,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1158,Z1848,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z613,Z4054,Z613,Z613⟩,Z1385,Z2043,Z2835⟩,⟨⟨Z846,Z4139,Z846,Z846⟩,(R u96 Z1522 96),Z2278,Z3325⟩,⟨Z993,Z1707,(R u121 (R u113 Z2523 113) 121),Z3593⟩⟩⟩,⟨⟨⟨⟨Z161,Z3670,Z161,Z161⟩,Z1045,Z1751,Z2579⟩,⟨⟨Z484,Z3874,Z484,Z484⟩,(R u57 Z1229 57),(R u6 Z1920 6),Z2764⟩,⟨⟨(R u70 Z664 70),Z4076,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1416,(R (R Z2140 u44 44) u58 58),(R u128 Z2896 128)⟩,⟨⟨(R Z894 u66 66),Z4159,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u96 Z1567 96),Z2336,Z3388⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3743,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1086 70),(R Z1794 u67 67),Z2674⟩,⟨⟨(R Z522 u67 67),Z4022,(R Z522 u67 67),(R Z522 u67 67)⟩,(R (R Z1317 u89 89) u122 122),Z1958,Z2791⟩,⟨⟨(R u71 Z714 71),Z4107,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1468,(R (R Z2191 u44 44) u59 59),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z928,(R u128 (R u96 Z1622 96) 128),(R Z2377 u112 112),Z3477⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3789,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1127 7),Z1832,Z2690⟩,⟨⟨Z564,Z4041,Z564,Z564⟩,Z1365,(R u71 Z2002 71),Z2814⟩,⟨⟨(R u1 Z795 1),Z4123,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1508 96),Z2258,(R u128 (R u96 Z3294 96) 128)⟩,⟨(R Z975 u52 52),(R u65 Z1670 65),Z2422,Z3564⟩⟩,⟨⟨⟨Z451,Z3829,Z451,Z451⟩,(R (R Z1184 u8 8) u32 32),Z1852,(R u113 Z2732 113)⟩,⟨⟨Z622,Z4058,Z622,Z622⟩,Z1395,(R (R Z2063 u72 72) u112 112),Z2840⟩,⟨⟨Z856,(R (R Z4143 u48 48) u112 112),Z856,Z856⟩,Z1534,Z2287,Z3335⟩,⟨Z1001,Z1721,(R u121 (R u113 Z2531 113) 121),Z3610⟩⟩⟩,⟨⟨⟨⟨Z187,Z3701,Z187,Z187⟩,(R Z1055 u69 69),Z1763,(R Z2593 u122 122)⟩,⟨⟨(R Z496 u3 3),Z3879,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u57 Z1235 57),(R u6 Z1925 6),Z2768⟩,⟨⟨(R u70 Z676 70),(R (R Z4082 u48 48) u112 112),(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 Z1420 96),Z2156,(R u57 Z2928 57)⟩,⟨⟨Z898,Z4163,Z898,Z898⟩,Z1572,Z2348,Z3417⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3756,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1095 70),Z1799,Z2678⟩,⟨⟨Z527,Z4028,Z527,Z527⟩,(R Z1321 u122 122),(R u7 Z1971 7),Z2800⟩,⟨⟨(R u71 Z726 71),Z4111,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1479 u89 89) u125 125),Z2203,(R u128 Z3198 128)⟩,⟨Z935,(R u128 (R u96 Z1629 96) 128),Z2382,Z3501⟩⟩,⟨⟨⟨Z425,Z3805,Z425,Z425⟩,(R u71 Z1144 71),Z1837,Z2694⟩,⟨⟨Z576,Z4045,Z576,Z576⟩,(R Z1373 u123 123),Z2011,Z2819⟩,⟨⟨(R Z814 u49 49),Z4127,(R Z814 u49 49),(R Z814 u49 49)⟩,Z1512,Z2265,(R u128 (R u96 Z3305 96) 128)⟩,⟨Z979,(R u113 (R u65 Z1682 65) 113),(R Z2429 u112 112),Z3570⟩⟩,⟨⟨⟨Z459,Z3837,Z459,Z459⟩,(R u96 Z1194 96),Z1880,(R u113 Z2745 113)⟩,⟨⟨(R Z630 u69 69),Z4062,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1404,(R u57 Z2074 57),Z2849⟩,⟨⟨(R Z866 u2 2),Z4147,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1549,Z2304,Z3351⟩,⟨Z1013,Z1730,Z2560,Z3621⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3645,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1028 u5 5),(R Z1742 u66 66),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z469 u66 66),Z3860,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u96 Z1204 96),Z1892,Z2756⟩,⟨⟨(R u6 Z647 6),(R (R Z4069 u48 48) u112 112),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1409,(R u57 Z2083 57),Z2857⟩,⟨⟨Z876,Z4152,Z876,Z876⟩,(R Z1558 u32 32),(R (R Z2325 u105 105) u125 125),Z3376⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3713,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1067 6),Z1775,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z506,Z3884,Z506,Z506⟩,Z1280,(R u70 Z1944 70),Z2782⟩,⟨⟨(R u7 Z694 7),Z4087,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1433,(R (R Z2167 u105 105) u122 122),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨Z907,Z1579,Z2361,Z3437⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3778,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1105,(R (R Z1823 u44 44) u52 52),Z2683⟩,⟨⟨Z554,Z4033,Z554,Z554⟩,(R Z1344 u59 59),(R u71 Z1988 71),Z2805⟩,⟨⟨Z735,Z4116,Z735,Z735⟩,Z1488,(R (R Z2219 u105 105) u123 123),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R Z948 u67 67),Z1640,Z2398,Z3519⟩⟩,⟨⟨⟨Z437,Z3817,Z437,Z437⟩,(R u71 Z1153 71),Z1845,Z2699⟩,⟨⟨(R Z602 u5 5),Z4051,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1379,(R (R Z2035 u8 8) u48 48),Z2829⟩,⟨⟨(R u113 (R u65 Z834 65) 113),(R (R Z4132 u48 48) u112 112),(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,(R u96 Z1518 96),(R Z2274 u112 112),Z3319⟩,⟨Z990,Z1696,(R u121 (R u113 Z2516 113) 121),Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3658,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1037,Z1746,(R u113 Z2573 113)⟩,⟨⟨Z477,Z3866,Z477,Z477⟩,(R u57 Z1223 57),(R u6 Z1912 6),Z2760⟩,⟨⟨(R u6 Z653 6),Z4073,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u96 Z1413 96),Z2124,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z886,Z4156,Z886,Z886⟩,(R u96 Z1564 96),Z2329,Z3384⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3721,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1074 6),Z1783,(R u113 Z2632 113)⟩,⟨⟨Z516,Z4017,Z516,Z516⟩,(R Z1294 u58 58),(R u70 Z1950 70),Z2786⟩,⟨⟨(R u7 Z703 7),Z4103,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1453 u61 61),Z2183,(R (R Z3102 u122 122) u123 123)⟩,⟨(R Z919 u3 3),(R u96 Z1618 96),Z2372,Z3452⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3784,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1120 7),Z1828,Z2687⟩,⟨⟨Z558,Z4038,Z558,Z558⟩,(R Z1348 u59 59),(R u71 Z1997 71),Z2811⟩,⟨⟨(R u96 Z777 96),Z4120,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1500,Z2252,(R u128 Z3245 128)⟩,⟨Z962,(R u1 Z1653 1),Z2419,Z3550⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3826,(R Z446 u2 2),(R Z446 u2 2)⟩,Z1163,Z1849,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z616,(R (R Z4055 u48 48) u112 112),Z616,Z616⟩,Z1389,Z2049,Z2836⟩,⟨⟨Z847,(R (R Z4140 u48 48) u112 112),Z847,Z847⟩,(R u96 Z1523 96),Z2280,Z3328⟩,⟨Z998,Z1710,(R u121 (R u113 Z2525 113) 121),Z3596⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3689,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1048,Z1752,Z2580⟩,⟨⟨Z490,Z3875,Z490,Z490⟩,(R u57 Z1231 57),(R u6 Z1921 6),Z2765⟩,⟨⟨(R u70 Z667 70),Z4078,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1417,(R (R Z2141 u44 44) u58 58),(R u128 Z2902 128)⟩,⟨⟨(R Z895 u66 66),Z4160,(R Z895 u66 66),(R Z895 u66 66)⟩,(R u96 Z1569 96),Z2337,Z3390⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3746,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1089 70),(R Z1795 u67 67),Z2675⟩,⟨⟨(R Z524 u67 67),(R (R Z4024 u48 48) u112 112),(R Z524 u67 67),(R Z524 u67 67)⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1965 7),Z2792⟩,⟨⟨(R u71 Z717 71),Z4108,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2193 u44 44) u59 59),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z929,(R u128 (R u96 Z1623 96) 128),(R Z2378 u112 112),Z3488⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3791,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1129 7),Z1833,Z2691⟩,⟨⟨Z566,Z4042,Z566,Z566⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z2003 71),Z2815⟩,⟨⟨(R u1 Z798 1),(R (R Z4124 u48 48) u112 112),(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1509 96),Z2259,(R u128 (R u96 Z3297 96) 128)⟩,⟨(R Z976 u52 52),(R u65 Z1673 65),Z2424,Z3566⟩⟩,⟨⟨⟨Z453,Z3830,Z453,Z453⟩,(R (R Z1187 u8 8) u32 32),(R Z1874 u5 5),(R u113 Z2733 113)⟩,⟨⟨Z625,Z4059,Z625,Z625⟩,(R Z1396 u32 32),(R u57 Z2067 57),Z2843⟩,⟨⟨Z858,(R (R Z4144 u48 48) u112 112),Z858,Z858⟩,Z1545,(R Z2297 u61 61),Z3337⟩,⟨Z1002,Z1722,(R u121 (R u113 Z2532 113) 121),Z3611⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3707,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R Z1056 u69 69),(R Z1768 u3 3),Z2594⟩,⟨⟨(R Z500 u3 3),Z3880,(R Z500 u3 3),(R Z500 u3 3)⟩,Z1269,(R u70 Z1935 70),Z2770⟩,⟨⟨(R u70 Z677 70),Z4083,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1421,Z2158,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z900,Z4164,Z900,Z900⟩,Z1573,(R Z2350 u48 48),Z3424⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3757,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1099 70),Z1800,Z2679⟩,⟨⟨(R Z550 u44 44),Z4029,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1322,(R u7 Z1974 7),Z2801⟩,⟨⟨(R u71 Z727 71),Z4112,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1480 u89 89) u125 125),Z2205,(R u128 Z3200 128)⟩,⟨Z939,(R u128 (R u96 Z1631 96) 128),Z2393,Z3509⟩⟩,⟨⟨⟨Z427,Z3806,Z427,Z427⟩,(R u71 Z1146 71),Z1839,Z2695⟩,⟨⟨Z577,Z4046,Z577,Z577⟩,(R (R Z1374 u89 89) u123 123),Z2014,Z2820⟩,⟨⟨(R u65 Z821 65),Z4128,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1513,Z2269,(R u128 (R u96 Z3308 96) 128)⟩,⟨Z980,(R u113 (R u65 Z1685 65) 113),(R Z2430 u112 112),Z3572⟩⟩,⟨⟨⟨Z460,Z3839,Z460,Z460⟩,Z1196,Z1883,(R Z2750 u125 125)⟩,⟨⟨(R Z631 u69 69),Z4063,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1405,(R u57 Z2076 57),Z2850⟩,⟨⟨(R Z868 u2 2),Z4148,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1550,Z2306,Z3353⟩,⟨Z1019,Z1731,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3651,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1032,(R Z1743 u66 66),(R u113 Z2568 113)⟩,⟨⟨(R Z472 u66 66),Z3861,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u96 Z1207 96),Z1895,Z2757⟩,⟨⟨(R u6 Z648 6),Z4070,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1410,Z2086,Z2859⟩,⟨⟨Z880,Z4153,Z880,Z880⟩,(R u96 Z1561 96),(R Z2326 u125 125),Z3378⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3716,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1069 6),Z1777,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z507,Z3886,Z507,Z507⟩,(R Z1291 u58 58),(R u70 Z1946 70),Z2783⟩,⟨⟨(R u7 Z695 7),Z4088,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1439,(R (R Z2168 u105 105) u122 122),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨Z911,Z1586,Z2362,Z3441⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3780,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1110,(R (R Z1824 u44 44) u52 52),Z2684⟩,⟨⟨Z555,Z4034,Z555,Z555⟩,(R Z1345 u59 59),(R u71 Z1991 71),Z2806⟩,⟨⟨(R (R (R Z763 u8 8) u32 32) u48 48),Z4117,(R (R (R Z763 u8 8) u32 32) u48 48),(R (R (R Z763 u8 8) u32 32) u48 48)⟩,Z1490,(R (R Z2220 u105 105) u123 123),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R Z950 u67 67),(R u1 Z1644 1),Z2399,Z3521⟩⟩,⟨⟨⟨Z440,Z3818,Z440,Z440⟩,(R u71 Z1155 71),Z1846,Z2700⟩,⟨⟨Z610,Z4052,Z610,Z610⟩,Z1383,Z2038,Z2833⟩,⟨⟨(R u113 (R u65 Z837 65) 113),Z4137,(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z837 65) 113)⟩,(R u96 Z1519 96),(R Z2275 u112 112),Z3320⟩,⟨Z991,Z1701,(R u121 (R u113 Z2519 113) 121),Z3589⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3661,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1039,Z1748,(R u113 Z2574 113)⟩,⟨⟨Z480,Z3868,Z480,Z480⟩,(R u57 Z1225 57),(R u6 Z1915 6),Z2761⟩,⟨⟨Z656,Z4074,Z656,Z656⟩,(R u96 Z1414 96),Z2126,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z889,Z4157,Z889,Z889⟩,(R u96 Z1565 96),Z2334,Z3385⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3733,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1076 6),Z1786,(R u113 Z2633 113)⟩,⟨⟨Z519,Z4018,Z519,Z519⟩,(R Z1295 u58 58),(R u70 Z1951 70),Z2787⟩,⟨⟨(R u7 Z704 7),(R (R Z4105 u48 48) u112 112),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1457,Z2185,Z3158⟩,⟨Z925,(R u128 (R u96 Z1620 96) 128),Z2374,Z3470⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3786,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1122 7),Z1830,Z2688⟩,⟨⟨Z560,Z4039,Z560,Z560⟩,Z1354,(R u71 Z1999 71),Z2812⟩,⟨⟨(R (R Z787 u72 72) u112 112),Z4121,(R (R Z787 u72 72) u112 112),(R (R Z787 u72 72) u112 112)⟩,(R Z1502 u32 32),Z2253,(R u128 Z3247 128)⟩,⟨Z963,(R u1 Z1655 1),Z2420,Z3551⟩⟩,⟨⟨⟨Z448,Z3827,Z448,Z448⟩,Z1170,Z1850,(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z618,Z4056,Z618,Z618⟩,Z1390,(R (R Z2061 u72 72) u112 112),Z2838⟩,⟨⟨Z849,(R (R Z4141 u48 48) u112 112),Z849,Z849⟩,Z1525,Z2281,Z3331⟩,⟨Z999,(R Z1715 u2 2),(R u121 (R u113 Z2528 113) 121),Z3598⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3694,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R Z1051 u69 69),Z1754,Z2583⟩,⟨⟨Z493,Z3876,Z493,Z493⟩,(R u57 Z1232 57),(R u6 Z1923 6),Z2766⟩,⟨⟨(R u70 Z668 70),Z4079,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1418 96),(R (R Z2143 u44 44) u58 58),(R u128 Z2903 128)⟩,⟨⟨(R Z896 u66 66),Z4161,(R Z896 u66 66),(R Z896 u66 66)⟩,(R u96 Z1570 96),Z2339,Z3412⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3749,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1091 70),(R Z1796 u67 67),Z2676⟩,⟨⟨(R Z525 u67 67),Z4025,(R Z525 u67 67),(R Z525 u67 67)⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1967 7),Z2796⟩,⟨⟨(R u71 Z721 71),Z4109,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2194 u44 44) u59 59),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z931,(R u128 (R u96 Z1626 96) 128),(R Z2379 u112 112),Z3491⟩⟩,⟨⟨⟨Z421,Z3801,Z421,Z421⟩,(R u7 Z1130 7),Z1835,Z2692⟩,⟨⟨Z569,Z4043,Z569,Z569⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z2004 71),Z2817⟩,⟨⟨(R u1 Z800 1),Z4125,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u96 Z1510 96),Z2263,(R u128 (R u96 Z3299 96) 128)⟩,⟨(R Z977 u52 52),(R u113 (R u65 Z1676 65) 113),Z2425,Z3568⟩⟩,⟨⟨⟨Z454,Z3833,Z454,Z454⟩,Z1190,(R Z1875 u5 5),Z2736⟩,⟨⟨(R Z627 u69 69),Z4060,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u96 Z1402 96),(R u57 Z2070 57),Z2846⟩,⟨⟨Z860,(R (R Z4145 u48 48) u112 112),Z860,Z860⟩,Z1546,(R Z2299 u61 61),Z3339⟩,⟨Z1003,Z1724,(R u113 Z2537 113),Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3708,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1057,(R Z1772 u3 3),(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨Z501,Z3881,Z501,Z501⟩,Z1274,(R u70 Z1938 70),Z2771⟩,⟨⟨(R u70 Z679 70),Z4084,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1428,Z2161,Z3052⟩,⟨⟨Z902,Z4165,Z902,Z902⟩,Z1575,(R Z2351 u48 48),Z3425⟩⟩,⟨⟨⟨Z368,Z3763,Z368,Z368⟩,(R u70 Z1100 70),Z1812,Z2680⟩,⟨⟨(R Z551 u44 44),Z4030,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1327,(R u7 Z1976 7),Z2802⟩,⟨⟨(R u71 Z729 71),Z4113,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1481,Z2214,(R (R Z3209 u122 122) u125 125)⟩,⟨Z942,(R u128 (R u96 Z1632 96) 128),Z2394,Z3512⟩⟩,⟨⟨⟨Z431,Z3810,Z431,Z431⟩,(R u71 Z1148 71),Z1840,Z2696⟩,⟨⟨Z578,Z4047,Z578,Z578⟩,Z1375,Z2017,Z2821⟩,⟨⟨(R u65 Z824 65),Z4129,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1514,(R Z2270 u112 112),(R u128 (R Z3311 u112 112) 128)⟩,⟨Z981,Z1693,(R Z2431 u112 112),Z3574⟩⟩,⟨⟨⟨Z463,Z3854,Z463,Z463⟩,(R u96 Z1198 96),Z1884,Z2753⟩,⟨⟨(R Z632 u69 69),Z4065,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u96 Z1406 96),(R u57 Z2078 57),Z2853⟩,⟨⟨Z872,Z4149,Z872,Z872⟩,Z1552,Z2311,Z3372⟩,⟨Z1022,Z1733,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3654,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1034,(R Z1744 u66 66),(R u113 Z2570 113)⟩,⟨⟨(R Z473 u66 66),Z3862,(R Z473 u66 66),(R Z473 u66 66)⟩,(R Z1212 u72 72),(R Z1901 u69 69),Z2758⟩,⟨⟨(R u6 Z650 6),Z4071,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1411,Z2117,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z882,Z4154,Z882,Z882⟩,(R u96 Z1562 96),(R (R Z2327 u105 105) u125 125),Z3380⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3718,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1071 6),Z1778,(R u113 Z2623 113)⟩,⟨⟨Z510,Z4015,Z510,Z510⟩,(R Z1292 u58 58),(R u70 Z1947 70),Z2784⟩,⟨⟨(R u7 Z700 7),Z4089,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1450 u61 61),Z2170,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨Z913,(R u96 Z1614 96),Z2363,Z3445⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3782,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1116 7),(R (R Z1825 u44 44) u52 52),Z2685⟩,⟨⟨Z556,Z4036,Z556,Z556⟩,(R Z1346 u59 59),(R u71 Z1993 71),Z2807⟩,⟨⟨(R (R (R Z764 u8 8) u32 32) u48 48),Z4118,(R (R (R Z764 u8 8) u32 32) u48 48),(R (R (R Z764 u8 8) u32 32) u48 48)⟩,Z1491,(R (R Z2222 u105 105) u123 123),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z951,(R u1 Z1647 1),Z2401,Z3524⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3823,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u71 Z1156 71),Z1847,Z2704⟩,⟨⟨Z612,Z4053,Z612,Z612⟩,Z1384,Z2040,Z2834⟩,⟨⟨Z845,Z4138,Z845,Z845⟩,(R u96 Z1520 96),Z2276,Z3321⟩,⟨Z992,Z1705,(R u121 (R u113 Z2522 113) 121),Z3591⟩⟩⟩,⟨⟨⟨⟨Z141,Z3663,Z141,Z141⟩,Z1041,Z1749,(R u113 Z2577 113)⟩,⟨⟨Z481,Z3873,Z481,Z481⟩,(R u57 Z1226 57),(R u6 Z1918 6),Z2762⟩,⟨⟨(R u70 Z661 70),Z4075,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1415,(R (R Z2138 u44 44) u58 58),(R u128 Z2890 128)⟩,⟨⟨(R Z892 u66 66),Z4158,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u96 Z1566 96),Z2335,Z3386⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3735,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u6 Z1077 6),Z1789,(R Z2645 u123 123)⟩,⟨⟨(R Z521 u67 67),Z4021,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1312,Z1952,Z2788⟩,⟨⟨(R u7 Z706 7),Z4106,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1462,Z2188,Z3178⟩,⟨Z926,(R u96 Z1621 96),(R Z2376 u112 112),Z3472⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3787,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1124 7),Z1831,Z2689⟩,⟨⟨Z562,(R (R Z4040 u48 48) u112 112),Z562,Z562⟩,Z1356,(R u71 Z2000 71),Z2813⟩,⟨⟨Z792,Z4122,Z792,Z792⟩,(R Z1505 u32 32),Z2257,(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z973 u52 52),(R Z1661 u49 49),Z2421,Z3563⟩⟩,⟨⟨⟨Z450,Z3828,Z450,Z450⟩,Z1176,Z1851,(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z619,Z4057,Z619,Z619⟩,Z1391,(R (R Z2062 u72 72) u112 112),Z2839⟩,⟨⟨Z854,(R (R Z4142 u48 48) u112 112),Z854,Z854⟩,Z1526,Z2283,Z3333⟩,⟨Z1000,Z1720,(R u121 (R u113 Z2529 113) 121),Z3602⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3696,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R Z1053 u69 69),Z1760,Z2586⟩,⟨⟨(R Z495 u3 3),Z3877,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u57 Z1234 57),(R u6 Z1924 6),Z2767⟩,⟨⟨(R u70 Z674 70),Z4080,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1419 96),Z2154,Z2908⟩,⟨⟨(R Z897 u66 66),Z4162,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1571,Z2346,Z3415⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3754,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1093 70),(R Z1798 u67 67),Z2677⟩,⟨⟨(R Z526 u67 67),Z4027,(R Z526 u67 67),(R Z526 u67 67)⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1968 7),Z2797⟩,⟨⟨(R u71 Z723 71),Z4110,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1478 u125 125),(R (R Z2195 u44 44) u59 59),(R (R Z3183 u58 58) u61 61)⟩,⟨Z933,(R u128 (R u96 Z1628 96) 128),(R Z2381 u112 112),Z3495⟩⟩,⟨⟨⟨Z424,Z3803,Z424,Z424⟩,(R u71 Z1139 71),Z1836,Z2693⟩,⟨⟨Z574,Z4044,Z574,Z574⟩,(R (R Z1372 u89 89) u123 123),Z2005,Z2818⟩,⟨⟨(R u1 Z804 1),Z4126,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1511 96),Z2264,(R u128 (R u96 Z3303 96) 128)⟩,⟨Z978,(R u65 Z1679 65),Z2427,Z3569⟩⟩,⟨⟨⟨Z457,Z3835,Z457,Z457⟩,(R u96 Z1191 96),Z1879,(R u113 Z2738 113)⟩,⟨⟨(R Z628 u69 69),Z4061,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1403,(R u57 Z2072 57),Z2847⟩,⟨⟨Z863,(R (R Z4146 u48 48) u112 112),Z863,Z863⟩,Z1547,(R Z2300 u61 61),Z3341⟩,⟨Z1004,Z1727,Z2541,Z3620⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3710,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u6 Z1063 6),Z1773,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨Z503,Z3882,Z503,Z503⟩,Z1275,(R u70 Z1940 70),Z2776⟩,⟨⟨Z682,Z4085,Z682,Z682⟩,Z1430,(R (R Z2164 u105 105) u122 122),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z903,Z4166,Z903,Z903⟩,Z1576,(R Z2353 u48 48),Z3427⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3775,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1102 70),(R (R Z1820 u44 44) u52 52),Z2681⟩,⟨⟨(R Z552 u44 44),Z4031,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1334,(R u7 Z1977 7),Z2803⟩,⟨⟨(R u71 Z730 71),Z4114,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1486,(R (R Z2217 u105 105) u123 123),Z3211⟩,⟨(R Z945 u67 67),(R u128 (R u96 Z1633 96) 128),Z2395,Z3515⟩⟩,⟨⟨⟨Z433,Z3813,Z433,Z433⟩,(R u71 Z1150 71),Z1841,Z2697⟩,⟨⟨Z579,Z4048,Z579,Z579⟩,Z1377,Z2023,Z2823⟩,⟨⟨(R u113 (R u65 Z828 65) 113),Z4130,(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,Z1516,(R Z2271 u112 112),Z3317⟩,⟨Z986,Z1694,(R Z2432 u112 112),Z3575⟩⟩,⟨⟨⟨Z466,Z3858,Z466,Z466⟩,(R u96 Z1200 96),Z1886,Z2754⟩,⟨⟨Z633,Z4066,Z633,Z633⟩,(R u96 Z1407 96),(R u57 Z2080 57),Z2854⟩,⟨⟨Z873,Z4150,Z873,Z873⟩,Z1553,Z2317,Z3373⟩,⟨(R Z1025 u5 5),Z1736,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438909 ok2438909)
