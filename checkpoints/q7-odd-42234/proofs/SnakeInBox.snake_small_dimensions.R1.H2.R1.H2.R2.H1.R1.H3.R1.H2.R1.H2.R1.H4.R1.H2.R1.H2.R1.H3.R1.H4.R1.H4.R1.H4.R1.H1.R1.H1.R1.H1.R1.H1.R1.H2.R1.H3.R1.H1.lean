import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2313018 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 141304358969585) (lf 155655) (lf 155655)) (node (lf 128105521160359) (lf 128658162139236) (lf 128105521160359) (lf 128105521160359)) (lf 15235342531) (lf 4280131071041755185188)) (node (node (lf 663569) (lf 11275378728) (lf 663569) (lf 663569)) (lf 132503030849709) (lf 129206509461699) (lf 9150666052579048063144)) (node (node (lf 119309428007063) (lf 426001) (lf 119309428007063) (lf 119309428007063)) (lf 35737953542185) (lf 14564352197) (lf 140203907735727)) (node (node (lf 864779649745649808) (lf 15435874356) (lf 864779649745649808) (lf 864779649745649808)) (lf 69823350956091) (lf 1810525) (lf 8389566565))) (node (node (node (lf 1122437) (lf 3178761) (lf 1122437) (lf 1122437)) (node (lf 102815948431523) (lf 139654083887216) (lf 102815948431523) (lf 102815948431523)) (lf 56630687948871) (lf 4353927054535982596134)) (node (node (lf 14161207443) (lf 15301910628) (lf 14161207443) (lf 14161207443)) (lf 3557187603) (lf 14832771277) (lf 1062978719843958954)) (node (node (lf 102814874558611) (lf 15435874321) (lf 102814874558611) (lf 102814874558611)) (lf 106115288604825) (lf 4353854988144777773126) (lf 508967238281003056)) (node (node (lf 29139809902627) (lf 12214829110) (lf 29139809902627) (lf 29139809902627)) (lf 106115691372719) (lf 69825498701903) (lf 545000433883349048))) (node (node (node (lf 237585) (lf 3277083) (lf 237585) (lf 237585)) (lf 15906218155) (lf 13356277897) (lf 1071983720075411622)) (node (node (lf 47832446984211) (lf 11275395112) (lf 47832446984211) (lf 47832446984211)) (lf 4279914871868140847124) (lf 16040730831) (lf 132507057873125)) (node (node (lf 14832345243) (lf 105563317338136) (lf 14832345243) (lf 14832345243)) (lf 103916399648939) (lf 66526963769431) (lf 141303419347121)) (node (node (lf 56628540153895) (lf 125357211287616) (lf 56628540153895) (lf 56628540153895)) (lf 9371810785588483047582) (lf 1144036915261587614) (lf 8389615723))) (node (node (node (lf 647185) (lf 3211591) (lf 647185) (lf 647185)) (lf 12819243183) (lf 972891882010476680) (lf 136905372803303)) (node (node (lf 7896026202252887867526) (lf 15435874311) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 855785096552530086) (lf 1080978823360118928) (lf 62129856897103)) (node (node (lf 14966595743) (lf 119858042454056) (lf 14966595743) (lf 14966595743)) (lf 33539064504349) (lf 4501428942933745877066) (lf 974947)) (node (node (lf 8486322021408760414342) (lf 14630518874) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 141300197728433) (lf 15772459235) (lf 563013732344234044)))) (node (node (node (node (lf 1597573) (lf 141304291852528) (lf 1597573) (lf 1597573)) (node (lf 128105521160357) (lf 139653278580836) (lf 128105521160357) (lf 128105521160357)) (lf 1459208065340948484) (lf 130307497681093)) (node (node (lf 1712273) (lf 12214902838) (lf 1712273) (lf 1712273)) (lf 106114751766697) (lf 1053955576194228418) (lf 131407546245323)) (node (node (lf 119309428072601) (lf 12482723857) (lf 119309428072601) (lf 119309428072601)) (lf 66524279119913) (lf 14832836757) (lf 140203773485263)) (node (node (lf 3615787041520735256611) (lf 1015860) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 69823350956079) (lf 68725987057741) (lf 8121147495))) (node (node (node (lf 73735) (lf 3244301) (lf 73735) (lf 73735)) (lf 129204361715875) (lf 15503777987) (lf 128108608643271)) (node (node (lf 1220629) (lf 15704563818) (lf 1220629) (lf 1220629)) (lf 12550856883) (lf 15906611405) (lf 68727060930667)) (node (node (lf 120407194820755) (lf 16107044881) (lf 120407194820755) (lf 120407194820755)) (lf 864792845495894168) (lf 4353854988144777674774) (lf 508966138500743216)) (node (node (lf 55528894341157) (lf 119859250413626) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117023) (lf 69825364418591) (lf 544999333566283832))) (node (node (node (lf 1286289) (lf 3178789) (lf 1286289) (lf 1286289)) (lf 12684992677) (lf 14564253833) (lf 57731273498665)) (node (node (lf 87421443301523) (lf 12214919222) (lf 87421443301523) (lf 87421443301523)) (lf 4353683833214512447510) (lf 14966972615) (lf 130307900350637)) (node (node (lf 12684861589) (lf 125354526933016) (lf 12684861589) (lf 12684861589)) (lf 105015911276699) (lf 1777879) (lf 9445818464107210014928)) (node (node (lf 96218610196643) (lf 136352327729216) (lf 96218610196643) (lf 96218610196643)) (lf 292768064666533936) (lf 436900847076180048) (lf 8523833435))) (node (node (node (lf 1695889) (lf 3277149) (lf 1695889) (lf 1695889)) (lf 16040452267) (lf 1044953874766004360) (lf 136904835915945)) (node (node (lf 18143619768341) (lf 16107044871) (lf 18143619768341) (lf 18143619768341)) (lf 855784546461073558) (lf 5839151123) (lf 69826438324303)) (node (node (lf 12819095703) (lf 128654135607336) (lf 12819095703) (lf 12819095703)) (lf 68723839311925) (lf 122610379350219) (lf 1007699)) (node (node (lf 2066251531580122365960) (lf 131956025983066) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 9445602264933595545760) (lf 15504007363) (lf 572024230804963390)))) (node (node (node (node (lf 1335443) (lf 141303889133760) (lf 1335443) (lf 1335443)) (node (lf 8560118005452542083208) (lf 15436054630) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125907840311491) (lf 1062977070778040516)) (node (node (lf 3422724115) (lf 12885991488) (lf 3422724115) (lf 3422724115)) (lf 7084346957107568115856) (lf 7315529805) (lf 130307900137643)) (node (node (lf 7969822186296669536392) (lf 14362001425) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524816023577) (lf 990910679371776148) (lf 9372026984762366017742)) (node (node (lf 15235063971) (lf 117659958689846) (lf 15235063971) (lf 15235063971)) (lf 69823216705567) (lf 14832853149) (lf 8523800663))) (node (node (node (lf 1122439) (lf 3211535) (lf 1122439) (lf 1122439)) (lf 1053937981860438178) (lf 118211393151171) (lf 131407143526599)) (node (node (lf 10268876947) (lf 16644087928) (lf 10268876947) (lf 10268876947)) (lf 12550824083) (lf 6376005711) (lf 68726792478765)) (node (node (lf 981871590655615122) (lf 1015825) (lf 981871590655615122) (lf 981871590655615122)) (lf 1116998273120665752) (lf 122609976631447) (lf 132507192107185)) (node (node (lf 125905692565667) (lf 128655343566906) (lf 125905692565667) (lf 125905692565667)) (lf 140200551866543) (lf 140202699612367) (lf 136904835801273))) (node (node (node (lf 1417349) (lf 3309867) (lf 1417349) (lf 1417349)) (lf 3288719399) (lf 14027366537) (lf 66528037642341)) (node (node (lf 118208171548823) (lf 14362001415) (lf 118208171548823) (lf 118208171548823)) (lf 101717107957927) (lf 1712209) (lf 1080994218402152620)) (node (node (lf 1302559) (lf 136349643374616) (lf 1302559) (lf 1302559)) (lf 855787295844221082) (lf 14564384921) (lf 9445818464106941382832)) (node (node (lf 127005338443943) (lf 14362083414) (lf 127005338443943) (lf 127005338443943)) (lf 106115691421881) (lf 436899747296051232) (lf 8255135803))) (node (node (node (lf 1433759) (lf 3187075) (lf 1433759) (lf 1433759)) (lf 8781505959783715651750) (lf 58829979607107) (lf 132506789388457)) (node (node (lf 88520954929301) (lf 1015815) (lf 88520954929301) (lf 88520954929301)) (lf 31339772813337) (lf 1794259) (lf 132507192090855)) (node (node (lf 1318945) (lf 139649252048936) (lf 1318945) (lf 1318945)) (lf 106115557187741) (lf 122610245066955) (lf 4501537042519412064306)) (node (node (lf 3837174995301750325256) (lf 15301640288) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 1597507) (lf 8634112179769926238370) (lf 141304358887615)))) (node (node (node (node (lf 73733) (lf 3219847) (lf 73733) (lf 73733)) (node (lf 10994736881380318609451) (lf 15704490090) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1876165) (lf 1062977070777794724)) (node (node (lf 10403094675) (lf 14630821978) (lf 10403094675) (lf 10403094675)) (lf 1466419) (lf 13758980293) (lf 129207851638955)) (node (node (lf 10404368998033204142098) (lf 786449) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136902151184567) (lf 120960776175764) (lf 9372026984762097385646)) (node (node (lf 12013887651) (lf 126456051843126) (lf 12013887651) (lf 12013887651)) (lf 106115691405495) (lf 69825498701915) (lf 7986667575))) (node (node (node (lf 1122313) (lf 3277077) (lf 1122313) (lf 1122313)) (lf 7315365933) (lf 8486466157489704943750) (lf 1071984270166999238)) (node (node (lf 1237015) (lf 1187975) (lf 1237015) (lf 1237015)) (lf 4279914871868140961828) (lf 7449862223) (lf 68727060930637)) (node (node (lf 4093878293) (lf 92369177608216) (lf 4093878293) (lf 4093878293)) (lf 4501275802401721630746) (lf 972895731106496662) (lf 141303419363505)) (node (node (lf 1026915284114751620) (lf 139650460008506) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 7084410014100092207262) (lf 1144036915530088654) (lf 136904768684216))) (node (node (node (lf 1679533) (lf 3309873) (lf 1679533) (lf 1679533)) (lf 7449468967) (lf 15638143185) (lf 132506789404901)) (node (node (lf 118209782145171) (lf 786439) (lf 118209782145171) (lf 118209782145171)) (lf 105015642841255) (lf 12396716465226540220432) (lf 1957999)) (node (node (lf 6375858207) (lf 100066832859176) (lf 6375858207) (lf 6375858207)) (lf 1548349) (lf 16711884953) (lf 958563)) (node (node (lf 127005875298467) (lf 131955757547606) (lf 127005875298467) (lf 127005875298467)) (lf 106115691323553) (lf 7181492323) (lf 563017031416119356))) (node (node (node (lf 1187857) (lf 1187973) (lf 1187857) (lf 1187857)) (lf 91882494582086001678942224) (lf 120410282221763) (lf 16712081641)) (node (node (lf 88520954929289) (lf 10200743953) (lf 88520954929289) (lf 88520954929289)) (lf 66524816023607) (lf 14430134467) (lf 140203907735783)) (node (node (lf 88521357631641) (lf 14362001460) (lf 88521357631641) (lf 88521357631641)) (lf 103916332482716) (lf 999920078253867162) (lf 15168323762)) (node (node (lf 92919941079177) (lf 16643981408) (lf 92919941079177) (lf 92919941079177)) (lf 14161584323) (lf 4280131071041755430948) (lf 140754603065534))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 141304358969537) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128104447402121) (lf 131956697071716) (lf 128104447402121) (lf 128104447402121)) (lf 15235375299) (lf 130307766132963)) (node (node (lf 1187977) (lf 425989) (lf 1187977) (lf 1187977)) (lf 106114751783081) (lf 129207314800843) (lf 1925227)) (node (node (lf 101715631349909) (lf 1187892) (lf 101715631349909) (lf 101715631349909)) (lf 35737953542169) (lf 14564352149) (lf 140203773485287)) (node (node (lf 864779649745617040) (lf 15704342580) (lf 864779649745617040) (lf 864779649745617040)) (lf 35738356211759) (lf 68725987057755) (lf 8389566517))) (node (node (node (lf 1220741) (lf 3260681) (lf 1220741) (lf 1220741)) (node (lf 129204227498147) (lf 16644014200) (lf 129204227498147) (lf 129204227498147)) (lf 12027664488512300269574) (lf 4353900032388126785574)) (node (node (lf 12013756563) (lf 15435874309) (lf 12013756563) (lf 12013756563)) (lf 3959873587) (lf 15906513101) (lf 1071985919098699946)) (node (node (lf 120407060603027) (lf 15436226662) (lf 120407060603027) (lf 120407060603027)) (lf 136902151184553) (lf 3468384250458863616022) (lf 4169459615997977296944)) (node (node (lf 55528894275619) (lf 139650191573046) (lf 55528894275619) (lf 55528894275619)) (lf 106115691372703) (lf 69825498701855) (lf 545000433883217976))) (node (node (node (lf 368657) (lf 3178785) (lf 368657) (lf 368657)) (lf 11879686309) (lf 14564335815) (lf 1908841)) (node (node (lf 47832447049751) (lf 425991) (lf 47832447049751) (lf 47832447049751)) (lf 1499191) (lf 13893198023) (lf 132507057873101)) (node (node (lf 10805813397) (lf 117657945423896) (lf 10805813397) (lf 10805813397)) (lf 103916399648923) (lf 53332287348761) (lf 132507057660081)) (node (node (lf 56628540137507) (lf 126456722931776) (lf 56628540137507) (lf 56628540137507)) (lf 9371806279240076607646) (lf 53332690051161) (lf 8389615707))) (node (node (node (lf 9961593105864873607174) (lf 3342663) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040468655) (lf 1044949476048404616) (lf 16175145191)) (node (node (lf 7896026205551489900678) (lf 15436144742) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 855785096552530070) (lf 1728595) (lf 69826572574799)) (node (node (lf 10671579287) (lf 11275075624) (lf 10671579287) (lf 10671579287)) (lf 68723570860085) (lf 4501428942933745877018) (lf 974931)) (node (node (lf 8486322024707362447494) (lf 125358956118106) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 141300197728417) (lf 15369789635) (lf 2089087)))) (node (node (node (node (lf 1204359) (lf 141304291852480) (lf 1204359) (lf 1204359)) (node (lf 6789194545579406164104) (lf 128658296356966) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1614019) (lf 130307766132933)) (node (node (lf 1204243) (lf 12482723845) (lf 1204243) (lf 1204243)) (lf 132503030833321) (lf 1053962173398221003) (lf 131407546245291)) (node (node (lf 6789122479188201341064) (lf 12483436602) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279119897) (lf 14564237461) (lf 140203773485231)) (node (node (lf 11208532131) (lf 17046683700) (lf 11208532131) (lf 11208532131)) (lf 69823350956063) (lf 68725987057693) (lf 8121147479))) (node (node (node (lf 188423) (lf 3260685) (lf 188423) (lf 188423)) (lf 129205167055019) (lf 14430101703) (lf 128108608643239)) (node (node (lf 29139004497941) (lf 16107044869) (lf 29139004497941) (lf 29139004497941)) (lf 12282388643) (lf 8707854109071898132676) (lf 68726792478821)) (node (node (lf 120409073901723) (lf 16107315312) (lf 120409073901723) (lf 120409073901723)) (lf 1116998273120780456) (lf 4353854987594686316566) (lf 132507192107241)) (node (node (lf 88255274378863047984037892) (lf 12483035194) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 105015911309487) (lf 122610245099727) (lf 141303956185305))) (node (node (node (lf 1417361) (lf 3227943) (lf 1417361) (lf 1417361)) (lf 15906218149) (lf 15637995657) (lf 66528037642343)) (node (node (lf 100615582834835) (lf 12483354682) (lf 100615582834835) (lf 100615582834835)) (lf 4353710855362368028694) (lf 16040714439) (lf 132507057823949)) (node (node (lf 14832345237) (lf 126454038577176) (lf 14832345237) (lf 14832345237)) (lf 105015911211163) (lf 16711885015) (lf 9445818464107210014896)) (node (node (lf 100616656707747) (lf 12885917760) (lf 100616656707747) (lf 100616656707747)) (lf 292768064666533920) (lf 436900847076180000) (lf 8523833403))) (node (node (node (lf 1302663) (lf 3318163) (lf 1302663) (lf 1302663)) (lf 12819226791) (lf 1663051) (lf 15638257833)) (node (node (lf 3246879176145877778452) (lf 16107233392) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 1515577) (lf 6107586627) (lf 69826438324271)) (node (node (lf 14966579351) (lf 131952670539816) (lf 14966579351) (lf 14966579351)) (lf 68723570810925) (lf 122610379350171) (lf 1007667)) (node (node (lf 3837174995301750325284) (lf 136354072559706) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 9445602264933595480224) (lf 15504007331) (lf 572022031244836926)))) (node (node (node (node (lf 1597587) (lf 3162371) (lf 1597587) (lf 1597587)) (node (lf 8560118009301034123400) (lf 139653412798566) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15369543875) (lf 1062977070778040484)) (node (node (lf 5570207763) (lf 14362001413) (lf 5570207763) (lf 5570207763)) (lf 8855234388183685070992) (lf 7315497029) (lf 131407411962059)) (node (node (lf 7969822190145161576584) (lf 14362484822) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279021593) (lf 120960776290452) (lf 9372026984762366017710)) (node (node (lf 11476983971) (lf 119858981978166) (lf 11476983971) (lf 11476983971)) (lf 69823216672815) (lf 121510666272924) (lf 8523800631))) (node (node (node (lf 1237127) (lf 3244303) (lf 1237127) (lf 1237127)) (lf 1053944578930204834) (lf 127007486173379) (lf 131407143526567)) (node (node (lf 10537312403) (lf 1015813) (lf 10537312403) (lf 10537312403)) (lf 837769598262853778) (lf 7449747535) (lf 68727060930661)) (node (node (lf 1286173) (lf 1187964) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 122609976533143) (lf 141303419363561)) (node (node (lf 125905692598437) (lf 131953878499386) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866527) (lf 140202699612319) (lf 140754200363224))) (node (node (node (lf 1679493) (lf 3178801) (lf 1679493) (lf 1679493)) (lf 4228259887) (lf 15638143173) (lf 62129454227497)) (node (node (lf 118209782161559) (lf 14362402902) (lf 118209782161559) (lf 118209782161559)) (lf 105015777091751) (lf 62128917192783) (lf 1080994218401956012)) (node (node (lf 4228128799) (lf 10201563160) (lf 4228128799) (lf 4228128799)) (lf 855787295844155546) (lf 136903762043033) (lf 9445818463007429755056)) (node (node (lf 127005875314855) (lf 125358687682646) (lf 127005875314855) (lf 127005875314855)) (lf 141300197744829) (lf 1859683) (lf 68727329366109))) (node (node (node (lf 1695903) (lf 3219847) (lf 1695903) (lf 1695903)) (lf 1450033) (lf 113813212455107) (lf 16712016101)) (node (node (lf 84122774184073) (lf 1106044) (lf 84122774184073) (lf 84122774184073)) (lf 66524279136309) (lf 1728707) (lf 140203907735787)) (node (node (lf 53328528793625) (lf 12214255668) (lf 53328528793625) (lf 53328528793625)) (lf 105565801365676) (lf 122610245001371) (lf 1859795)) (node (node (lf 3837174995301750308872) (lf 15435874400) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 4765294659) (lf 1876069) (lf 141304358756543)))) (node (node (node (node (lf 172037) (lf 3227907) (lf 172037) (lf 172037)) (node (lf 96218878664867) (lf 139653681234026) (lf 96218878664867) (lf 96218878664867)) (lf 15369609413) (lf 1892455)) (node (node (lf 12013707411) (lf 786437) (lf 12013707411) (lf 12013707411)) (lf 3691421747) (lf 14832738507) (lf 1071986469458690250)) (node (node (lf 87421711769747) (lf 1187936) (lf 87421711769747) (lf 87421711769747)) (lf 101717107875993) (lf 1761367) (lf 9372022478413690945710)) (node (node (lf 15235113123) (lf 128655075131446) (lf 15235113123) (lf 15235113123)) (lf 106115691405487) (lf 53332690001999) (lf 2039929))) (node (node (node (lf 9739988966106397196292) (lf 3211543) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11879686315) (lf 14027382981) (lf 1071984270166999206)) (node (node (lf 30238650343447) (lf 10200743943) (lf 30238650343447) (lf 30238650343447)) (lf 4279914871868140961812) (lf 14027448523) (lf 68727060930605)) (node (node (lf 10805813403) (lf 10200973336) (lf 10805813403) (lf 10805813403)) (lf 105016045559987) (lf 999917878962077846) (lf 141303419347177)) (node (node (lf 1026915284316102788) (lf 117660629778496) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 9371810785588751548590) (lf 1004422578034032798) (lf 1153058409375531192))) (node (node (node (lf 918828892453732484) (lf 3277119) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449600047) (lf 14564335753) (lf 136904835916005)) (node (node (lf 118209782210711) (lf 1106016) (lf 118209782210711) (lf 118209782210711)) (lf 105015642841239) (lf 14027448525) (lf 62129856929895)) (node (node (lf 10805829787) (lf 102265856147496) (lf 10805829787) (lf 10805829787)) (lf 35738222026805) (lf 16711884953) (lf 958547)) (node (node (lf 127005875364007) (lf 136353804124246) (lf 127005875364007) (lf 127005875364007)) (lf 141300197744817) (lf 6913024067) (lf 563017031415988284))) (node (node (node (lf 139273) (lf 10200743941) (lf 139273) (lf 139273)) (lf 91882494649641645491191824) (lf 129206375243971) (lf 136905372803241)) (node (node (lf 101715631349911) (lf 10201735192) (lf 101715631349911) (lf 101715631349911)) (lf 31339772715033) (lf 14430134419) (lf 132507192058063)) (node (node (lf 106113677910169) (lf 14630469684) (lf 106113677910169) (lf 106113677910169)) (lf 105565801250972) (lf 999920078253801626) (lf 8389599349)) (node (node (lf 128104447402149) (lf 1015904) (lf 128104447402149) (lf 128104447402149)) (lf 15235326147) (lf 3984965149814424109092) (lf 140754602934462))))) (node (node (node (node (node (lf 1204357) (lf 141304358904001) (lf 1204357) (lf 1204357)) (node (lf 97318121808009) (lf 136354743648356) (lf 97318121808009) (lf 97318121808009)) (lf 8338874188302428700867) (lf 128108474425541)) (node (node (lf 1319057) (lf 1089588) (lf 1319057) (lf 1319057)) (lf 132503030849705) (lf 129207314768067) (lf 59930565173291)) (node (node (lf 101715094446217) (lf 12214255633) (lf 101715094446217) (lf 101715094446217)) (lf 66524816023605) (lf 14832787605) (lf 131407411994831)) (node (node (lf 864779649611399312) (lf 16107044916) (lf 864779649611399312) (lf 864779649611399312)) (lf 35738356211743) (lf 68725718605901) (lf 7852564533))) (node (node (node (lf 1351813) (lf 3178765) (lf 1351813) (lf 1351813)) (node (lf 129205167038635) (lf 139654620758136) (lf 129205167038635) (lf 129205167038635)) (lf 13893165251) (lf 4353927054535982366758)) (node (node (lf 14161240211) (lf 15436128358) (lf 14161240211) (lf 14161240211)) (lf 3691405347) (lf 14832738501) (lf 1941613)) (node (node (lf 120409073885339) (lf 15704342545) (lf 120409073885339) (lf 120409073885339)) (lf 136902151184537) (lf 4353854988144777773078) (lf 508967238280806448)) (node (node (lf 29140078370853) (lf 105565599039546) (lf 29140078370853) (lf 29140078370853)) (lf 140200686117047) (lf 69825364451415) (lf 4464643554372395663416))) (node (node (node (lf 630801) (lf 3211553) (lf 630801) (lf 630801)) (lf 12685025453) (lf 14027382921) (lf 62129454243941)) (node (node (lf 84022336846697872777953286) (lf 1105972) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 4353710855362368127014) (lf 14966972619) (lf 132507057873069)) (node (node (lf 12684894365) (lf 119856968712216) (lf 12684894365) (lf 12684894365)) (lf 103916399583387) (lf 66526426882073) (lf 141303419314385)) (node (node (lf 56628540203047) (lf 128655746220096) (lf 56628540203047) (lf 56628540203047)) (lf 1581121) (lf 53332690051105) (lf 8389615675))) (node (node (node (lf 1302673) (lf 3178833) (lf 1302673) (lf 1302673)) (lf 11745452199) (lf 1044953874094915720) (lf 132506789404841)) (node (node (lf 7896026205551422750854) (lf 15704342535) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 828762948696850582) (lf 6107619411) (lf 69826572574767)) (node (node (lf 12819095707) (lf 125355600674856) (lf 12819095707) (lf 12819095707)) (lf 68723570860077) (lf 4501428942383386017818) (lf 974899)) (node (node (lf 8486322024707295297670) (lf 126458467762266) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 7121298999747529801888) (lf 15369789603) (lf 572024230805094494)))) (node (node (node (node (lf 1335431) (lf 141304291786944) (lf 1335431) (lf 1335431)) (node (lf 8560118009301034123428) (lf 131956831289446) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15369543875) (lf 128108474179749)) (node (node (lf 1543675923) (lf 12483338298) (lf 1543675923) (lf 1543675923)) (lf 132504104607917) (lf 5436448837) (lf 130307900334283)) (node (node (lf 7969714099905612644488) (lf 12885426193) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953443865) (lf 14832672917) (lf 140203773452495)) (node (node (lf 11476967587) (lf 102266795671606) (lf 11476967587) (lf 11476967587)) (lf 69823216705591) (lf 12839366271999406604316) (lf 8121147447))) (node (node (node (lf 319495) (lf 3293453) (lf 319495) (lf 319495)) (lf 129205167022243) (lf 15503843527) (lf 131407277777095)) (node (node (lf 10182728842672787832836) (lf 16107217008) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12282388627) (lf 1695823) (lf 59930565189677)) (node (node (lf 120409073868947) (lf 16643981329) (lf 120409073868947) (lf 120409073868947)) (lf 1116998273120780440) (lf 122610110881991) (lf 141303419363565)) (node (node (lf 95119098552483) (lf 125356808634426) (lf 95119098552483) (lf 95119098552483)) (lf 105015911309471) (lf 140202699612375) (lf 141303956185273))) (node (node (node (lf 1679505) (lf 3162411) (lf 1679505) (lf 1679505)) (lf 15906349229) (lf 14564335813) (lf 62129454243881)) (node (node (lf 118207768879251) (lf 12885426183) (lf 118207768879251) (lf 118207768879251)) (lf 4353710854812276670486) (lf 16040845519) (lf 132507057823917)) (node (node (lf 14832607389) (lf 128653061865496) (lf 14832607389) (lf 14832607389)) (lf 102816351084699) (lf 14564384921) (lf 8892402629997261095088)) (node (node (lf 127004935774371) (lf 139650862661696) (lf 127004935774371) (lf 127004935774371)) (lf 292768064398032928) (lf 436900847076114464) (lf 8255266907))) (node (node (node (lf 1433735) (lf 3285391) (lf 1433735) (lf 1433735)) (lf 16040452263) (lf 58829979623499) (lf 136905372803301)) (node (node (lf 3246879176145877778440) (lf 16643981319) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 35737953558581) (lf 6107586579) (lf 69826438291535)) (node (node (lf 14966841503) (lf 136350717116456) (lf 14966841503) (lf 14966841503)) (lf 68723570810909) (lf 121510733439131) (lf 811059)) (node (node (lf 3837138962656239321096) (lf 14630748250) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 9445602264933327044768) (lf 15772442819) (lf 4686022498755334094910)))) (node (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 8560118009301034107016) (lf 131957099724906) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1679557) (lf 1044961022799544484)) (node (node (lf 5570224147) (lf 14362386518) (lf 5570224147) (lf 5570224147)) (lf 8855301943827497320592) (lf 7315628109) (lf 131407411962027)) (node (node (lf 7969822190145161560200) (lf 14630469649) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288719529) (lf 118761350267028) (lf 8855513644349823500462)) (node (node (lf 12013854883) (lf 12214599734) (lf 12013854883) (lf 12013854883)) (lf 69823216672799) (lf 1826911) (lf 7986798679))) (node (node (node (lf 1368199) (lf 3260687) (lf 1368199) (lf 1368199)) (lf 1053944579064422562) (lf 127008023044291) (lf 127008828350631)) (node (node (lf 10537345173) (lf 1089660) (lf 10537345173) (lf 10537345173)) (lf 33538930286643) (lf 6375989319) (lf 62129722662989)) (node (node (lf 4093878299) (lf 17046683665) (lf 4093878299) (lf 4093878299)) (lf 4501284810151336230954) (lf 999917878962176198) (lf 132507192074417)) (node (node (lf 774711505958748292) (lf 136351925076026) (lf 774711505958748292) (lf 774711505958748292)) (lf 140200551833775) (lf 140202699579599) (lf 140754200363192))) (node (node (node (lf 1417373) (lf 3211569) (lf 1417373) (lf 1417373)) (lf 7449468971) (lf 14564237449) (lf 66527500738601)) (node (node (lf 100615985488019) (lf 14630469639) (lf 100615985488019) (lf 100615985488019)) (lf 105015777091735) (lf 62128917192781) (lf 1067481769849749676)) (node (node (lf 6375612447) (lf 139648178307096) (lf 6375612447) (lf 6375612447)) (lf 846779546229620890) (lf 2040025) (lf 974965)) (node (node (lf 100617059360931) (lf 126458199326806) (lf 100617059360931) (lf 100617059360931)) (lf 106115691389105) (lf 6913040483) (lf 68726792364093))) (node (node (node (lf 1695919) (lf 1106053) (lf 1695919) (lf 1695919)) (lf 62126769446953) (lf 120410416455883) (lf 136904835899561)) (node (node (lf 101715094462613) (lf 17046683655) (lf 101715094462613) (lf 101715094462613)) (lf 35737953558569) (lf 1728659) (lf 132507192090831)) (node (node (lf 53330676293657) (lf 12482723892) (lf 53330676293657) (lf 53330676293657)) (lf 105565801365660) (lf 120410684874907) (lf 1859763)) (node (node (lf 97318121824421) (lf 15704342624) (lf 97318121824421) (lf 97318121824421)) (lf 13356277955) (lf 59930430971941) (lf 140203773386943)))) (node (node (node (node (lf 303109) (lf 3326211) (lf 303109) (lf 303109)) (node (lf 102816082665643) (lf 136355548954736) (lf 102816082665643) (lf 102816082665643)) (lf 1630279) (lf 61029808136231)) (node (node (lf 10403111059) (lf 1089632) (lf 10403111059) (lf 10403111059)) (lf 3959857203) (lf 15906480331) (lf 1071986469458690218)) (node (node (lf 102815008792731) (lf 15301640209) (lf 102815008792731) (lf 102815008792731)) (lf 136901614297257) (lf 52232775721031) (lf 1974385)) (node (node (lf 8338730055520019054755) (lf 131953610063926) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115691405471) (lf 69825498701911) (lf 66527500640313))) (node (node (node (lf 11342651529) (lf 3227927) (lf 11342651529) (lf 11342651529)) (lf 11611234469) (lf 14564253893) (lf 1044962122311188646)) (node (node (lf 47830836387863) (lf 10201653272) (lf 47830836387863) (lf 47830836387863)) (lf 4279896855820162596884) (lf 14027448519) (lf 68726792429645)) (node (node (lf 10537361557) (lf 100065759117336) (lf 10537361557) (lf 10537361557)) (lf 105016045559979) (lf 999917328870719638) (lf 132507057856689)) (node (node (lf 1368103) (lf 119859653066816) (lf 1368103) (lf 1368103)) (lf 9371810785588751548574) (lf 1144036915530088606) (lf 1153058409375531192))) (node (node (node (lf 253969) (lf 3350935) (lf 253969) (lf 253969)) (lf 11879702699) (lf 15638143113) (lf 15638257893)) (node (node (lf 6715326495144419672198) (lf 15301640199) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 100617327796375) (lf 16174948559) (lf 69826572574827)) (node (node (lf 10805829783) (lf 105564391079976) (lf 10805829783) (lf 10805829783)) (lf 68723839311931) (lf 1794139) (lf 958515)) (node (node (lf 6715398561535624495238) (lf 14362312790) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 141300197744801) (lf 6913024035) (lf 563017030879117372))) (node (node (node (lf 270353) (lf 10201636888) (lf 270353) (lf 270353)) (lf 97318524526761) (lf 129207314784459) (lf 16175145129)) (node (node (lf 119307817394327) (lf 11274616849) (lf 119307817394327) (lf 119307817394327)) (lf 66524279136297) (lf 14698569923) (lf 132507192058031)) (node (node (lf 106113677893785) (lf 786484) (lf 106113677893785) (lf 106113677893785)) (lf 1564735) (lf 990912328639266970) (lf 8121131109)) (node (node (lf 101716705222823) (lf 17046683744) (lf 101716705222823) (lf 101716705222823)) (lf 13624729795) (lf 4280113054993776934948) (lf 1153061708313116862))))) (node (node (node (node (node (lf 1335429) (lf 141303956250817) (lf 1335429) (lf 1335429)) (node (lf 101716168319113) (lf 15301836900) (lf 101716168319113) (lf 101716168319113)) (lf 1613893) (lf 128108474425509)) (node (node (lf 1450129) (lf 12214255621) (lf 1450129) (lf 1450129)) (lf 132504104607919) (lf 981897982156300482) (lf 131407546245347)) (node (node (lf 119309428007061) (lf 12215001142) (lf 119309428007061) (lf 119309428007061)) (lf 31339638497305) (lf 14832836805) (lf 131407411994799)) (node (node (lf 1335331) (lf 16643981364) (lf 1335331) (lf 1335331)) (lf 69823350956087) (lf 68725718605853) (lf 8523817079))) (node (node (node (lf 1613957) (lf 3195149) (lf 1613957) (lf 1613957)) (node (lf 102816082649251) (lf 17046683772) (lf 102816082649251) (lf 102816082649251)) (lf 14430036163) (lf 4353927053985891008550)) (node (node (lf 7748434236364146507923) (lf 15704342533) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691405331) (lf 15906480325) (lf 62129722712165)) (node (node (lf 102815008776339) (lf 15704662122) (lf 102815008776339) (lf 102815008776339)) (lf 136901614182553) (lf 4353827965996922093590) (lf 508967238012370992)) (node (node (lf 55528894308389) (lf 117660227125306) (lf 55528894308389) (lf 55528894308389)) (lf 140200686117039) (lf 69825364451407) (lf 545000433077911608))) (node (node (node (lf 9887797121271134814212) (lf 3277089) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906250925) (lf 15638143175) (lf 66527500755045)) (node (node (lf 84023517438318590189256710) (lf 12214255623) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4353710855362368126998) (lf 16040714443) (lf 130307900350669)) (node (node (lf 14832378013) (lf 10201333784) (lf 14832378013) (lf 14832378013)) (lf 105015911276715) (lf 66526963769369) (lf 141303419314353)) (node (node (lf 88859811084653856798556166) (lf 131954281152576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738356228129) (lf 53332690018385) (lf 8523833451))) (node (node (node (lf 1433745) (lf 3211601) (lf 1433745) (lf 1433745)) (lf 12819226795) (lf 1044953874766020744) (lf 16712016103)) (node (node (lf 1253401) (lf 15704580202) (lf 1253401) (lf 1253401)) (lf 855785096552431766) (lf 5839151171) (lf 69826438324327)) (node (node (lf 14966579355) (lf 126455112319016) (lf 14966579355) (lf 14966579355)) (lf 68723570860061) (lf 122610379350227) (lf 1007715)) (node (node (lf 1384489) (lf 128657491050586) (lf 1384489) (lf 1384489)) (lf 9445602264933595545776) (lf 15772475619) (lf 572024230805094462)))) (node (node (node (node (lf 1597575) (lf 1157564758855909568) (lf 1597575) (lf 1597575)) (node (lf 8560081976655523119240) (lf 136354877866086) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13758931139) (lf 130307497435301)) (node (node (lf 1812111379) (lf 12885426181) (lf 1812111379) (lf 1812111379)) (lf 132504104607913) (lf 6241787981) (lf 130307900334251)) (node (node (lf 7969822190145161576596) (lf 12886089792) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524816023593) (lf 120960776290500) (lf 140203773452463)) (node (node (lf 12013838499) (lf 105565330604086) (lf 12013838499) (lf 12013838499)) (lf 69823216705583) (lf 14832853197) (lf 8523800679))) (node (node (node (lf 581639) (lf 3162383) (lf 581639) (lf 581639)) (lf 837765199746654370) (lf 15503909063) (lf 131407277777063)) (node (node (lf 86321931657363) (lf 16643981317) (lf 86321931657363) (lf 86321931657363)) (lf 12550824099) (lf 5436465223) (lf 68726792478797)) (node (node (lf 837756402579759250) (lf 16644186232) (lf 837756402579759250) (lf 837756402579759250)) (lf 1116994424628641944) (lf 122610110881943) (lf 132507192107217)) (node (node (lf 125905424130211) (lf 126456320278586) (lf 125905424130211) (lf 125905424130211)) (lf 140200551866551) (lf 122610245099679) (lf 141303956054201))) (node (node (node (lf 1286277) (lf 3195179) (lf 1286277) (lf 1286277)) (lf 8707709976289488486564) (lf 15638077637) (lf 66527500754985)) (node (node (lf 100615985504407) (lf 12886007872) (lf 100615985504407) (lf 100615985504407)) (lf 105015777091763) (lf 8781650092566125297862) (lf 1080994218402152652)) (node (node (lf 8117414157133615939732) (lf 131951596797976) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855787295844221098) (lf 16711885015) (lf 9445818464107209818288)) (node (node (lf 100617059377319) (lf 119861129461846) (lf 100617059377319) (lf 100617059377319)) (lf 292766964886405152) (lf 436900846807679008) (lf 8255266875))) (node (node (node (lf 1695879) (lf 3252619) (lf 1695879) (lf 1695879)) (lf 16040583343) (lf 58829979639883) (lf 16175145189)) (node (node (lf 3246879176145877762056) (lf 16644104312) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 31339772813353) (lf 1761491) (lf 69826438291503)) (node (node (lf 8191210140627843104918) (lf 11275305000) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557187757) (lf 121510733373595) (lf 679987)) (node (node (lf 3837174991453258285064) (lf 139652607492186) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 9445602263833815416992) (lf 15772442787) (lf 141304358887647)))) (node (node (node (node (lf 873787397950718084) (lf 3195139) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10994736874783114616866) (lf 136355146301546) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15369609413) (lf 1062975421309026468)) (node (node (lf 10134659219) (lf 14630469637) (lf 10134659219) (lf 10134659219)) (lf 8855301943827497287824) (lf 14027432139) (lf 131407411765419)) (node (node (lf 1269787) (lf 14630920282) (lf 1269787) (lf 1269787)) (lf 106115288719513) (lf 120960373522580) (lf 9372026984762365821102)) (node (node (lf 15235080355) (lf 125356540198966) (lf 15235080355) (lf 15235080355)) (lf 96111964126363120197550110) (lf 53332690034775) (lf 7986798647))) (node (node (node (lf 1630343) (lf 3326223) (lf 1630343) (lf 1630343)) (lf 1417261) (lf 127008023109831) (lf 131407143297191)) (node (node (lf 702645114753925252) (lf 17046741118) (lf 702645114753925252) (lf 702645114753925252)) (lf 2213861519564692815892) (lf 7449731143) (lf 62129722662957)) (node (node (lf 6241361947) (lf 17046839422) (lf 6241361947) (lf 6241361947)) (lf 4501284810151336230938) (lf 999917878962176150) (lf 141303419363537)) (node (node (lf 1026913085091496068) (lf 12483264570) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 140200551833759) (lf 140202699579551) (lf 140754200232120))) (node (node (node (lf 1679517) (lf 3260721) (lf 1679517) (lf 1679517)) (lf 4228243495) (lf 15637979273) (lf 66528037642281)) (node (node (lf 118208171532435) (lf 14630838362) (lf 118208171532435) (lf 118208171532435)) (lf 101717107859607) (lf 12396644407632502292496) (lf 1080994217999302828)) (node (node (lf 6375596055) (lf 11274715176) (lf 6375596055) (lf 6375596055)) (lf 855786745484361882) (lf 1777817) (lf 1007733)) (node (node (lf 127005338427555) (lf 128657222615126) (lf 127005338427555) (lf 127005338427555)) (lf 141300197744825) (lf 7181475939) (lf 563017031416119388))) (node (node (node (lf 927837191354318982) (lf 1187845) (lf 927837191354318982) (lf 927837191354318982)) (lf 91880723694654925561987088) (lf 129206509478091) (lf 15638241449)) (node (node (lf 119307280507029) (lf 17046757502) (lf 119307280507029) (lf 119307280507029)) (lf 35737953558553) (lf 14698602707) (lf 132507192090799)) (node (node (lf 87045020344130017658339344) (lf 12885426228) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 864795044787617948) (lf 999920078253867210) (lf 1728691)) (node (node (lf 101716168335525) (lf 16107044960) (lf 101716168335525) (lf 101716168335525)) (lf 13624713411) (lf 4280131071041755430980) (lf 140754603065566)))) (node (node (node (node (lf 565253) (lf 3350935) (lf 565253) (lf 565253)) (node (lf 129204361732267) (lf 16107143280) (lf 129204361732267) (lf 129204361732267)) (lf 56630687883331) (lf 4353927054535982596166)) (node (node (lf 12013723795) (lf 15301640197) (lf 12013723795) (lf 12013723795)) (lf 3557187619) (lf 14027432133) (lf 1071986469458493610)) (node (node (lf 120407194837147) (lf 15302008932) (lf 120407194837147) (lf 120407194837147)) (lf 136901614297241) (lf 48934106488855) (lf 508967238281003088)) (node (node (lf 1351717) (lf 136351656640566) (lf 1351717) (lf 1351717)) (lf 140200686117051) (lf 53332690001951) (lf 545000433883349080))) (node (node (node (lf 6198790635083801870468) (lf 3195163) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12684992683) (lf 15637995717) (lf 1071984270166769830)) (node (node (lf 47832447000599) (lf 11274616839) (lf 47832447000599) (lf 47832447000599)) (lf 4279914870218672078868) (lf 14966989007) (lf 68726792429613)) (node (node (lf 12684861595) (lf 102264782405656) (lf 12684861595) (lf 12684861595)) (lf 105016045559963) (lf 1777753) (lf 141303419347153)) (node (node (lf 56628003282983) (lf 12885688384) (lf 56628003282983) (lf 56628003282983)) (lf 9371810785588751483038) (lf 1144036915530023070) (lf 8523849851))) (node (node (node (lf 385041) (lf 3342661) (lf 385041) (lf 385041)) (lf 11879702695) (lf 1044953874766020804) (lf 128108608659625)) (node (node (lf 7895918115861830975622) (lf 15301927012) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015642742935) (lf 16174948557) (lf 69826572574823)) (node (node (lf 12819112095) (lf 117659019165736) (lf 12819112095) (lf 12819112095)) (lf 33539064504365) (lf 52233044189211) (lf 1007735)) (node (node (lf 8486285992611741450374) (lf 139652339056726) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 141300197728441) (lf 15504023779) (lf 4612235521360850026556))) (node (node (node (lf 401425) (lf 11274616837) (lf 401425) (lf 401425)) (lf 106114751783085) (lf 120410416439491) (lf 16712016041)) (node (node (lf 101715094462601) (lf 11275477032) (lf 101715094462601) (lf 101715094462601)) (lf 66524279136281) (lf 14698569875) (lf 140203907735759)) (node (node (lf 725166411895472272) (lf 15301640244) (lf 725166411895472272) (lf 725166411895472272)) (lf 35738356244535) (lf 999919527894007962) (lf 8121131061)) (node (node (lf 101716168335497) (lf 126459138850916) (lf 101716168335497) (lf 101716168335497)) (lf 14161600707) (lf 4280131069392286416932) (lf 140203706269886))))))
set_option maxRecDepth 524288 in
private def p2313018 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x17da1b9c37500aa0dca5e3c7bf0fb52f1604f80dc97870c545e0c1d304252efe251849f0c212ef637e8bbb83ae18ea5dcc31505c12ede3fb87fb07522af25c5c43717152ed627c8435176618e429e86fd0df6036c03b4bb3802a10d431c863d0dfa07725d8c04b009a022436a8752975f22944508bad8bbe18525d5c54b13bd2ea629b84430a792e9e1d387010ff92e9637f84dd0ea12e8e1d287fa974310b431c4b9f8ee614525cec30f0f4d2bfe2a68afe97370c3c3d04b998cc618ea5cbc77f060a2c525cac5410f452e4e0e582e497231ddc1714b8f8f961fa25c6c6430f3d2e2e37d863897131dfc41b4b878efe1e825c2c6430f412e0e36c87e4970314fc3d34b7f83b20b925bec78d0f412dee0de82c496f30e345904b778a7e1e8a5bac6550f412dce1c387e696e3195c3d04b6f8ab61eda5b6c5530f712dae1c382c496d31bcc55d4b678ce61ee241ac7931069216e1c38b20906b0e1c3f4439780c60e5c41a886d10b52d961c087e896c717843bc4b6186162c8a259c4b109652d7e17f88378f1a1e8a40fc063103e20da5aec37d16412b4e3c18ad296b71dd434e4b5986fa1fa25abc12d0afd2d3e3c78b4e96ab04b41ab4b538d96016a5a8c64f0f412d3e37687e4969b1b7c3f24b4b8b3a1faa5a4c4190c212d1e36f8b458baa187a300c5d50c4517ee2fd87590c012d0e33f87b4962f0e6458b4b4183a618ea59fc2a9075e0d4259ec5b516771c343fb4b39885e18e259bc6ef0fcd2cd61358076966719843d94b31883a187a259c4b30fc92cbe1ac83ca965b19e43d946278dce189a595c2a305892ca62ca87e881df006c00c80ee964f1e3458e4b258fd212e43f3483f90e620fa591c77f0f452c862ce8b1f8f221fa258ec77b0f452c6e15482e316330f7c1a84b1785520b8a58ac78b0f452c4e2d287e896230d743ed4b0f8b562c36241857e961719a4584c3230f692c1e37c87f8960b10d429e4b038a961ee2580c54b0f6d2bfe277853895fb153c3d94afb8b2a14da57cc5af0a792bde36c863a95eb1dfc15e4af3890a15fa578c32315df0a3c1094aed803a006c15e4aeb8b5a14f2574c5830fb52b9e15682ab002d212e437884a95cb0c643da42b7856e1d741604ae386321eda570c42f15ad2b7e20c846895bb196c3d94adb8aaa1eca56cc42f0c792b5e27785490a712b563bf87a495a70a741b182b895a317542fc4acf829a164c24d84a90d412b36277854b0a6d2b2e30a8613094e1b3402d4abd89962af2564c70f099601da563c22d0d452b160e686690c792b0e37886a295831e1c3f34abf8d56297255ec26f00ed2aee40087f6957317ac00b4a5d8f06297253eca7d13ea1f044fd4aad8bc62ab255bc6db13e52ad615d80a90a2d2ace0e0862095631ddc1a18578955f13c42bc4aad8bca005a555c5eb0ef12aa62f28778954f1a9c2fb4a5394a6000a552c09f0ef12a561d985b70ffd2a0627a877894ff02a415e4a7d93f629f453f822b045a089448d88db113a1efc3e189fd13c21214241847d1502005c03b805b152a04b415883b3154705341a84aa186a205b42bc4a9594fa29fc115822d1236236c44e87bf0f8627f44f08485152a005c54fc12d0af12a761ce835094fb29fc11688db113a29f427984f5002d2a6e05f82c6950f07041624a85817e149253eca87150a29fc11582251236236c44e89fb0f862784095812d024a2a5453e8a6f00b615dc54bc4a90d352a1654b857f15092a5e53f822b152e2a1254cc3470ef12a5e48d88db150e2a562d985b100ed2a4e2f387789523185c308867503692a0627f84fd002d29fe5438a8114fe2a443ba83570ee6246c46d83b3076201dc4fd87c313c216c42bf4a8194fe2a443ba83571236236c54089fd07660ec403b848315092a4646d891b150227f45498a7d0d4629fc44e8a9113f61f0c4f0848300ee0ec4544835695272a044fe8a7f11b622741d983570eee0abc1588017152227ec3e189e10b6615fa548c48515092a2615782b1002d29fe48d88db113a2a2409f8a85025604b45378a7f151f1a74351824d093a016a544ca89025a2a12545c5510a712a2644e88db14de2a241578017150a246c46d812b090a1a8c53fc9fb0f7e29fa544c89d11b629bc48d834f02ca2a2434e86a3093a2a2c00b8a85024a120c02d807704962a36135819c9517246c46d84850902278403b87c9076227f2544c1651236236c13780770e122a1e54089fc950b2784541c7c313f52a063df89fa94ff27f453ec70b0e1201da53dc83114f3011c40cc819104d29de36d862094eb0c145204a739026000a538c5ed090a1a82537c5ed0bde005a536c6510bf129ae17c8a4094d3120c2d8857694cf1dfc15c4a658c961e7a531c775148529863c9838d0fcd297e3598a5d86d21f6252dc42f0a6929663ca861e94af109452ac47f0809294e031881710e620c2528c83100c5293e17c87a0949b0fec1fb869a8f530c6c08947a78f521d543d34a4b883a188a524c1cd0c79291e0698538948b192c3c487a09487074c31e4a418efa19443d04a3f8832185251ec9810c96261251dc305131d28e61878958946f14fc51ac4190a1d28ce517898f14630c144b94a2f85e60be44bb4a2d945a28145078645143928b651689ff0c96280a516c6470ca22832515c9d30a8227c2514c023013204f4097806500b5) (ReplayFast.packedGroup 6 0xbe45934b118f8a2c42636cc6b18da200449788051236311448789130a822e5c4814c6d926631ac62289130b2a1604655890f18da24bc65a866d123e1e0464b8933193b0da44814c6d92660224043877b196e1bcc49387c1193a1dec6364cb78ef60224043875118db190c3c58c6c996b1ecc29f8cb38ab223ec61b891a996319f447f4cab9266022404389030f0632ac3fa839f0e9e242c3528caf8f8a32b61b187de9957240c4998783010e02141f58359192f022404387db0fc21f043528c87924e1bcc3a74c858ef6320e2a28b1498fb069c0f74c6b988a01a403285c0988b31ac64b8c45160224ba622cc9718d631144838c85190e24cc49b85950b021dec64a8cab190615344878c7d1235325e6358c45190a321c49989370b2a16041758c97125e1524655ccad12562904655891e995b1dec5c287bf0112021c64e4cab8ef632a604480830f4232863218ade992f241c3df854b0f66328464b891e994f1acc3eb4ca580ca22e407a809701b932863c087bf010e02143f4883506fa243c5eb83ea98d731146438933190a16542c0806900ca16fc2b48c6b125e152c6508ca38f06240a64bc66d0cb6325c4954ca1926e24cc3df8ca1100e24ac65187ad0646241c03388b90fca1fa460e86d90dbe0e3449389231216179c31d8ac703b9328e49b89330f7e1ee43eb892b00d2019c35286b30d52247c493865b0bc21c6434d4c538c86314c3dc4ca1920e24dc3df8835121d314e4038323125623fc3268c5298d7321c48d8c45120e3214499879b0ef6202c64a8c6b163a1e8429f854711f60c8447f8c9f8112020c321865508d2106448f4c6b988a241c64a8933190a2c742a38c6b11f532561798902988b321c49b89330f7e16040438085192a24bc3bd8c4505d631cc48787db06b20f941cc890b06c6240a641c7bf010e02145ac83ec988b320c4958c8712663254497877b126e1efc64285810112021c58e87a10c86311464ec75319371a943eb4c458a7e32544978c871016246c622854711f5326632184689907321c49989370f7e32142ca8c83192f2d344914c95990e24dc64284ef0b2a01a4032854b192a1ee43db85bf0ad219e4495880d12661efc0438085009601243f287e9183a1b6436f837d124e248c1f285e70d460de41a08778992b321c49b89330f7e160418c890f1927240c648c369191f1e0c3ed4c85990e24dc3c3878f190932363dc83191019322e042808301a6322618f8112990f013402485ad0b253216629892e98d715240448085010631aa641c54909de022404188b910f210bc570846101b2102c00b8ab919030aac3bc4c7f8db6176430f4c7d94e623ea63dc67f11fd31e614d82b898ef0df43fc4c658152319263ac785120531ce042808305d60be4188890711f6034c638c54d022531be0698afe98db19f45cd88fe98d7044c08a85330a1a1182539c54714e531a632387a098cf152c5964c65880e1452631cc390ef131863c281a715a1317e0d385fc98bb1a541ab4c5b8cc21d4260ec7c7183931663e387e498af1a942fb4c55885e248a629c92318a30224041842f0cce153c2334c4f85361dc2626c1a70571312e13a83c89893069c2fd4c478baa1dc2622c0850106310e0698317022530f6042808305d60c2c61e4c418dbe1b744918927187f179c34d4c3d91f630ee06981129873004400985f0986f05d42e54ab9917221e42f48ab8986b021404182eb0622044c47d4c338c8e247a618c1a705792a163cc8a84985f09d40f84c2d883a1182615c065009202940984c2984ea1c82613c9270f8e0224043804d00961f9436a86d90e99309635585f8984719e44954c2183221de260fc08701060c745e04c1d8dba1f92608c5d70d4e17e2601c6d90fed2fbe5f7855711f52fbe5f6853f18222fbc6014c1b8f021f5a5f7c9330f02249c2eb8bef126e17e43c387810c86195432388ff12461e8c5e8c08701060bac17f8bd097df249c2eb85f30bf2190c328864717dd306632887a6982f07643204c1583b218f2609c64308c529b63be8a6c9823249c3558932981f12242bf4c0d810e020c3218655042a23fa605c5f10ef1302632185f8980f1b9c30f4c058b3a1f925f8c78117e12fb65f68c038aaa24ba600c2a3058d2ffe2a7891297f31df45fbc78917fd2fb629f8bf9121e1df40cf8bed17ee248c5ffc6470f3d2fde3be8bf70f4a0bac17c830f17fe241a5fbc77d010e020c321865517ee23fa5f6c5f30f0e1e2449b892318021e9c321865117d930063c689070f12248c175830f17ff23fc043808303a6082a5fec6e70c412fe60cf8bf911fe2fee0d3890297f3021c0418bf90f121e34491890703a60c541054bf98efa021c041879f0c862fde10a82eb0f452fd63be8bf18f822fc2273c4e710292fce35587de97e31aac3ec4bef92462fb65f3892a97d71df42eb86a70ca217da40bc873102d2fa6217846294f729ec0314be78112021c026804b0df21b543a64be5817e0b225f1c29b058d2f863e386e7070e2b025e6c087010a0c141798bcd121d2f7e05582ba97bb0d6c1e54bdb8f121e92412c825008d2f66179883697af0d643ed4bd586c61f6a5e9c39f07d52f4610981d3120d2f3e335831311fd29ce18887a2902b20545394bcd920e0e941f64bcb86d21f6a5e4c6a90fad2c3e27b8b0e9517034c54543758d56)) (q (ReplayFast.packedGroup 6 0x13dc29b80b9010e020c0338065009621e445c8069009a23ec06e82f1013a025c28a8d21126e1e4c1638069009a3452690c4f70a6e027400885350ef234642bf85e10bce1a4c0dc81e50fee10fc10788031a3f0ca43dc4d1d955a0ee268ac37d071a242c61583570ef21a642bf4d138f7e32425a3c93312260b644978ce709ee31140248879117216042a58acd0a6a322c06c8b47121e02dc28a83f515ce1de453789270f82324a67ec7b70f7219e44064b478a96328418c89370f6e1ee43df880712562d1c3aa878f19fa248a5a3c54b168e314e3c08d12968f152c18c87b7100e24ac6298ca1126e1efc3dc8cfd125610744918b471a27337448f4cfd8cb6329c48f42d99226311416c89370f0e24cc3bd8cfd1a2a1e7c6898923186715246194d1599ce13dc622853f0a6e034c47d8547123533f64838933192a33f416c89370ef61e1c6228d150f45346e29f8b2699fb248c48382d9126e24cc3bd8787192a344c3d04c7397f2248a16cc9330ef6339c67e892b09ee311448d82d918e53466009809d181d0b6667e892b0c86344c49186f905b2345e2f38b3885b32f9c2ef82d89a27191c48f854919c90b6616c8be698e7344c3c68789120e248c37c87ff074a243c63987a71a2b14fc6194d138f3e1e8429f8547192a14dc688c8fb01a6241a16ccce709ee1de4622806700ca1be432c87ff0fee18ec4028aad05b20ee267ec54919f934063bd8d009a1f1f1c3f34d0d8d320d52685c69906ad2ae66228ab89a1301940248d07814604ba573c87911722b9a682c06500920aa4156812e9a071c0c3fb4d018a7e33fe3c4879e99fb339c27b8c4518aa24cc67e853701a623ec67f89230f121dec48d85470f3d33fe6228ce709ee296a67ec9070f1a24cc3bd8c55192a1e8267dc32107c933e63c58cf78a821e7a67ac089010622e4034846708d2102c21c4cf385661de2678c6470efa1e82677c275079d33b633387b298831b646204ceb8fae33a604480870d4a1aac3a686f1124d339e024804d0b2533963218ade987b325461e890699c70e1c1634ce18db21f9a66fc65b0c7533763398ade99b71b7c4954c558112020c321864b18aa119a66cc4e50b2e15042904adf8112020c56f4cd78cba184266ac77f0f3d334e2cc87e499a313bc29a4ccf87021f9a666c5d70bf120ce4198062999719643084cc98f620fb2663c4e50a49331637387e499870e343f44cc18efa17e25e8c31317a223fa55ccab90ff5327627285970a492ab60268049155a164a619c4ef14b52ab64998ab9073e243c6228581117221e42788aad0ef22a241a489030afe0da43c1848519392ab6278891b12662ae41d78907073e243c3f88c450112020c5568abb125e1e3417c877b0f461e8429f85410c86244c29a842f08d2248c20c8c32955b1dd42788933188a160445c887912562ab453785e1025a247c2bf87810d661a641aa8ca386b21f82556c4f1188a1604034804d155a30ae009812d181d2ab645c887918562ab448f4c2b924e1aa43e08c1a95733114026804919462ae44008803126624ac3ff890f0b2630ac49386a90b0232d44814c2b89e224cc6228581117221e4615834f151232f44818cb78d4a32d61b487830fc130ae45c88790d2a1a2c3bc8cbd15112ae6622892f157220144998c2b18d71bcc3ff4c2b8ef6243c2c089270f8232d25e4c7c117912ae66518c4500ce019402580490ffe32dc1a78351157204c4615801118d61de255cc56d025a2ae43bc4cb7925e31143ff8ca3196d32f63bb848514e20d342bf4cb792061dfc154890705e624ac02680490b2632dc3818a45124532de48182a9120e0bcc3c682af117221e454487770eea24ac0348067009a012c38a86d304620d4c520856f123e104c308862d0809328e622806900ce22e4026804b009221e465187750eee0aa454482af06861ffc483890306f62014401892b125e164c3c682f30afe12141fb87150da6290448f86170c22197c0da4ca3988a01a4026804b00920dec402859309e2328a659c2f31489328e3ff87791572004c096857f06ae1a5c2444ab980d2019c45c8879157229bc38a4c9d924e31b63e087da98d71a541184c45996e31ac622858100d2019463687f30fde16ec2b4856b121e24cc025804912060dec3c1836916221f6c3f0890b0f821a941a889270eea1a6a636ccb7121e327449785950b0233046368cb30f6531b62c08933193a24bc65b890f194631b465e892a998316044998c9d125e32dc4878ca318da24ac29f87b3197b240c1b48cbc997f1f0c3ed4cbd8ce6247c35987e099771f0c3eb4cb98ce61eca65bc933194631ac4998581196e0e7c4858bd5120532de6358c9d125e200c0438085009601241f5837906b231b449589330b021f6c3f087c10f861a943598927122e247c2f0856919560d043504ca19006021c04283a506320fb264ecc9d12052f563e28bd4993b327448789330ef63114489878b18da24ac043808319420bcc184890711fe246c2a0879f0c86192c5e1892299431e2c0448083162a29043d0853f1942247a64ec9330ef6160464e8cb59796240a655c4f10ef132762c089330ef62c444858c4512261e2c636892b0f821f0c49389170ad2246c53988fb195632743f04cab8aae0224041804b10f21a94359891f0bc21064350861708d208b433b81b4992f) (ReplayFast.packedGroup 6 0x31861558d7897ab0c5c6b54bcd8f062f525dec64918c12e9e4028ba6972f17ac5de4b8985d62f32564c2f317112b0e2a08b96884700dc56440c78056031a13dc07f04f509e62f38ac282ef01fc13c40ad80fa05da00dc01b015909de03f8276818b00ac06241c7805a071a204c02f0845007e00f840889af020426b4ac58bd62b1201dc0190075136604084d899171efc52e4c1f847a37125e2c55319152af63348c1e909300cc5e24439806e10e2270c08909c102de01180b68527021c1494291810e0a4214bc087052d060e0428182807f00c401f4185810a06120bfc08502fd204e01b8abc81bb00cc06e40df8066037a071c03301c5038601980e083c700d40f141dd806a0772072c03301c90a560438294837700940dd4181810a06020f0c03503c1079601a81e483bf00d40ef41b9804a06e20dbc025036d06d601281b48bbb02146cd45db893234f20d5c5d50bb6177400181ab102621c44244e1585523612709c17506060f2a708c05906f5383e01e81129c1b120c2bb4e0b8ca21e7a704c4830d41381e1be87e69c0b10dc3204e0389061a6a700c4cd097e1d426ffc77f148937f624185e70e0a1a6a6fdc03d08cd37e624184ce9bef1efc5604df58f7e1f9a6f9c1f908c537c601e81149bdf1a2c3094ddd8b4a1f92418c3231b31209e2a38b6080c71efc6f086e900c620c443988271bba1ac435780469bdb10342024deb8d8e1a6c24c86109bd3059c1a84de78d861b1402d482f905e018a6f2c2410461378e26885ce9bc3162c6efc36d0fb537763ec87d706da0dac2c4804684b3096c12c82c49bb70e54435c5a30fd102ae055836d057520b6023886b1059376627285209baf1f046eac6a90fb1374e3a584a30ea136fe14d8799017e36fa6e8c2730e51373e33a87b89b9b1efc3ec4817902e000a6c7cd8f0b9d372e2c18bc8903309dc023881910a92d6e5ad834e9b9308ac1a74dc781520aea3ddc67f0ab61eea6e2c18d0371370e01e810a9b8306540c9834e9b7f0bc41644dbd8ab6044a6ddc7c31b73160c3eb4039807203b26dbc3590fb136d62ad87b89b6709941ab4db18f2e070c2ee86209b5f12743694dad8cfe153c3dd4dab8b3233126d4c22d069d369e21385389b4b19fc3dc4da3881a18426d0c4070bf9367e1798a409b3b16b43ff4d9b82b604ec0bf4d998cea1ed26cbc6b30fb1365633f8b029b2719fc3dd4d91890210126c7c4d108cd36362128d8b881a11926c4c4170c212d4e1ab834f027e2a3a368c6cd16a51b3e36780590da1318e0528c629b0f17543c786df0c4136160e982e09b07194c6144a6194c21f9c6c0c381131d35fe6bf87930f32277a6bfc9910f22268a6bec78b0f1a26426bdca130f2227526bcc1d905d135de2ef8d75885a18f21dec16902da2b321ddc3bd00e20eea2d4c3950b521fa260ac5eb182935ce1d68abc9ae309a411842078412081c2344d6f8b36173c25785209adb0f7c1e982e099e31e246784d6b8746033c1714d698f2e359e2ec87709acb26c41ae89c49ac7009c30a4d618bb218826afc2a31abb0dfc1624d5b835e184a6acc797150d2cd601a8b349aaf1c041d887f89aab0a1438087509aa7008c01385149aa319b430c4d4f89ee15e26a6c29d053626326a5c4ef0a96144a6a4c3b70b6e1fea6a3c8ef00ed35160b4853c9a8713943b84d418baa175c5054d3f834e17e2417c871105d34f61fb84889a7715544f54d1d8046009c28b4ceb99d62964497891f0efa0b64497878b1a3934e63ff87f71a6f0e7c4084d1d99ee246a675c92319d624dc48f8a59125e3114044808700ce019432186510caa24ac47f86f917ce1d443ff85e7100a18ec0e98d1c99d733ac48d4d358efa1e7a675ca59125e248c48f877d05b21e2c2c085410f3e24cc3df892f0efa190c3288ceb125534ce14e82b89a630ebc1744d2f8f2a148252cc55514b134b614d8a9a951320043d94a5994b224ac16c8a890a3634ae33c8cf499271f046914c538f7e30125ffc7bf0fad29664998c451512248c52c8bff0dbe24dc556890b0f8a200c48785811925296616c8a89124624cc2aa8c530a36342466e891f0baa1acc52c8c2d1a53101c2fb4a599512248c2ea82d90aaa146c52c8d098c8633d2616c089010630b2673c6450bed2ffe36c86df0fee24da544ccdd1236199c5ff85e719ce0b646228879117224cc27887791a122a24573890b120e1f142aa87b91a522de449b4d098bce012c02684850afe34241a68cbd15861b5a694cce717fe179c2788779188a019c03287030fee1ffc5568803059e0ee266ec55519b9309e1a6877897ff199c2aa892705b2339c49987c10f662ffc2788c269a4f150c61b4c279236200449b859d0f22201c4878b2110b6309c1c089070bbe242c692c2a90ef12ffe493893312561aa43e082d90b022ffc55688031216243c68ac35d0fb92ffe48d893712562d1e2ce86dd0f8e1e443f24ab982ea0f2a537c7cb14c10b6653782d917fe24ba537cb4712661604481878314de2ae45ea890a994b200c3db4ab98b02339c622891309ee14dc29a8087010a21e445c8a8907fa0fd42bf851506860d246528ab907ca24dc689890e94df160467382d9125e24cc5a38c45122613dc29b89030f0621e445c8d15019a1de4537892719ba1f0448f8d238d561f5a690c8071665345648389030536))) (q (q (ReplayFast.packedGroup 6 0x13340b585be9e3b1854308824b03693c6e06982e29e333c4c5ca4f1784ea23ca78ac1c117f93c4e2a58cb89e231fa4739838113422b944e54f0f89a21722786c7e91ce60e044b98ae512ed3afe3f48e730702265457289be972b3afc5ca8f0b8ce62b6a784c66d0c250f2613a830107913c1e1c682c69e0b177c32d8638972b27ec4c48a2313ba25bc1848b949bdb13cc6f64f038bbe1842779c5df16913afe5038ef31312288c75f896e9e030e441c78a7a9dff1dd41714ebf86123afa779c9dd1de627b277ec6610f693bee73989a09df31edc18c831f12813bce77989fa9def156418f87b69de73bcc4c44ef581720b8a779c96f1dc23bcc5908a269dbb156476e4ef3853a139477087710baa289c5088ddb071a272c778c9a11ddf0c6470b4eed860e34ca775c55519d93ba6040807d0b9d3b9e4f889d30b2e278a48bc917001e002c00688569dcb28243c889d29dc7199c18f87b49dc31f2c3e889ee907b20f44194edf8556077a76ec3250f6d211e056881d108d3b6e4bd859712f13b664eb870313a93b5e76b830f060a255a76bc95d061225da76aced505fa0c244b94ed592ae0bcc4ac4ed386121e8a6edc35b1bb53b463e587c913513b3e3e58d809cf339e476789e10b4a2742767c5990b3a273a73cc9fd13be165c4f74d819b0239e2766c21f0d3d3b2e28a83f50a713b264fc858313d53b1e2da85b7001d3b1625f84c908cd3b0e4ae8653138d3b061168b529d7f1e8c3d08a2b0caa3af64b18ebb8a82257a269c4d509a629ea75cc44d08a61d3275bc8c1119e325c4644eb5817e14a2759ceb312b20c4c49e4eb385fe0bf449c4eb193361aac4cb4eaf8f3e1e1c3c689a29d5b059c0984eab93fa160c4f74ea980d201942df4ea7941219544b84ea582c205fa751c6d100b6106c30b4ea184d209b40ce4e9f83ae190274eca0517e2285a74dc22d1bce1a7274ccde70d353a5e03a84c51d2b1a8c543822e9d27198c31c4e918f8a1f044d84e8f9afa1e7a746c4c9098a1012745c037006614e2744c16b01c53a1e26484389d0b1f0c3e089e697fb17643c78bfc9d0727d42c189e69d0339e46c08e730f1e266273fc381071a263a6c0c7e91ce6360273dce7b1cfb286c3558a089cf7286c73a8a0897df2fbc48f43759a820dd273cc9a5106a263273bc8b910de39d62eb85f69cab395450a86ab1405358e0128d629ce71e4c6614e71899a1c642dec0710b8116e62de80730b7139be037806b0b8139b6399873b0d3539ae3e287bf137139a627985ed0ef1399e0b580de9ccb1da42924e63882a1182730c40b08c138b671d8e2c9cbf05ac0724e5d8bd218e255bcab713e9396e32986571409396628a8513094a164c0a384570229395e72b895905ee24e272bc30d05ea24f272ac6a90d662802729c4f10bc2104c24285170d362a1c2be86c71451394600280070565393e4f88547129139364f8858313c5392e4a280bf132538ee71d89d10a8a251a720c5ed0bde005a473ce3f11ce39043eb4e499c8a164c2874e47804e104c7144e458a2a052c2874cbb988a163c65d4e4381b20b8a720c7d906c625f42c1897a9c7f1f0c3e289a89c7b08ec34e4e3b8a82151c4a14e39918a15044694e3790ae160c4624e3587ee103c7114e338f8a2f34718c7d70d6625fa717c63b088e1902716c9f913b6150c4a84e2b92fa25e42a089869c530acc019803505cd389e2be8e2300ae04ba712c037006a1902711c69b150e1b5a477c18d11dd388649d831f12e5387e2f0869d0c2606644774e1d834e2b4a70dc64512cd38664cb831f129132ee2b48591150e016a473c8e7197626a270bc5551bd7199c3dc4ddb853a37161808c4c9a330dfc17a83c8983f17842788413176b12142024bb38aaa2d9a543c69b04821a8a47bc79711d523ce0ba830d079d23be11e81b491d70a8c1bf82f5150d239e4d585831351238e2a18a8491bf17a45da48db8bd22eca313c78f0c4d235e3bd8d76802f22b400b48d3912a234a467c891119d232644488c8919722d446b48c5913a232a460c8b1118922f645b88c0917322a445e4899910a22e2439c87d10e521c6452887090df2284437486d910221b242ec88d10b9215e44c885680ef21e403b484f90f2213a018c021006121d60128c1e807f008401f403b80f600a401d407790ea01da007c00f00ed003600680768017002c03b401791d6005a469c8d3002d233e46780169193232400b48d791e6005a465c8db002d23164778016918323dc00b48bd91ce005a45cc8c5002d21ce45e801690e3238c00b486f91be005a436c8c1002d2176465801690af235c00b484f9172005a036c06d002d01ae0358016806f00dc00b4035806a005a018c031002d01be0378016806700cc00b400390ba000a40ec86d103921364368856904721b4411481b90de206a41ec86f107920ae439884e905321c442640479052011a40ec82b008d000e40e80029037206c0014ac78bde2b1a5dac00f17692ece0078bb298c7028c6314c2b89fe34625dbc4ff18552afe01b8bb694bf1e0452f41ab8f822afa00ec01d035502ae3c180aa9b371e4c6ed45a98f2616a26c3c7831bc135e62f08dea98a71e446294d2b8aaa34aa5d8c08717612de63e58b7896370ebc58d46278bb2189a6bbc7870f411eee19387ba9ae719146c34d6b806e35ca69ec65d1aed) (ReplayFast.packedGroup 6 0x3e8c5e685811f3a1fa45e6883b0b8622bc56488869f472f342c08f9d0fd22f342ca859d0b86171441d887f81de224c797887a90772f342e182550f4623b215fcd870fd209562d085a3179a16247ad8a7904aa2942049c3330d6a39ac1c8838d071e0e04049895912ba0afc4b6831915ca1edc2a5895f1b0e22fc47e883b14a221fc47e8363179a1f642c48fa314f120ee2ce883b0fc93e8e35d86bf12d619b44b2483b8dc61bb44b5866112cd0afe1c6895911020df41998ef905d60c2c49c82bf071a0e3c1c8837d018b256449c8faf06c62f343ec8589018a1f9225bc54d1f4d03163528d8712b224e47d788bf110221fc47f88fd0db2018c4b48fa312be025453c86bb0d7e25ac4b285e10d3a23bc3378612812b20ec52884b70a52148404a80c49f5f16542ce8f2f12bd3be61c6895907020df477c8fad8a8e2c7277cc95d11020ccc49c8317163a0afe2a0895f04b3034c57f825905c5024e19986b51cd6024c15f838d060e3be473f8edd12793be61c085551df13eae3598ad08d0b29e43428a50908b19b457242bf8d6a0ccc7358093060e0c2442282be9f53178430b4d6f8dce283a422c53f071a267c4a8882909e20e044e4892d11da22bc1c7839106c60ccc5e68d870fb216042c486a5146a281474e86bf0d6629e450e8a510fca2d3c36c8a0f0cc6179c3a5863b0d3a097c14681d9045d0afe35a83331cd6024c056c3331cd60c241c6899f07020e3c1c8837d053a0d8c5e68d870fb216042c48307061225442ab80ac834b069415f40ad861213c41838951125a23b445888af05d63e9c4ed8fa9034e1afc15f8a79103a21145288839015a006c2748d6e9f530c242788a3514093e9e06982e315fe0b9c15582ad0a1e0fd401a4fa39e5e034c2d785ab05c60b9c3ba82ab0d3a099441f48298b2a167479789da81273e84049853f053a0d8c15d80a909e20ce628982178b022f32049c381071a024c486890506321edc2a5891103e31674774409387020e341be855d0126023c0158029005a233446380ed063205c41f687b504e6190c0f8408f86c60a740558f5b1a662bb41c78391179a1624047833915da02ac2c48825105e168441481a11f46085a049c55d0125211e2a5855912851a162d08f670966162442385ce81270d8c69981a1053a0aec7ad8aed071e0e445e68d870fb216240478825103a20a441c801b01261dc419c8685042d3e9620c86189f430a741b18bcd0b020aec0548fa10a7e13c42894fa380c61f927d0c29d06c60aec0548e1d163a28142788f9f8832145a7cec363125a3d2c278891d146e2c727cdc54116290cd6209850e811f0a747ad82bb103a023c420811884ab1f9c14e836304aa0cd27ccc4f70aa63caa7cbce1d13e13d9e2d08f668d6b1ad44c44f958bce19027c9c9850dbe26027c8c9830dba26127c7c66316711ad635a89fa9f1b177c2f089f31f171b9c4fa4f8993ee1b744fa4f8793963e161c08f789f0717843094f81832608ba7bfc2c70fd202e457d4f7d817214927bdc1bd03d53de61ad8e129973156c65c4f77939a0dfc4d14f7585560ab445e4f7381a63dba7b8c4f71ed6076429e85ab107d3dbe2a88f6d885e14e27b5c1d9086e20fa41ec07b00fe07ca12cc2ab055a109c71440c7858e096441e80c69e5b13dc7964f698aa214da7b3c4b30b913d960b885ca9ec71b7c4e14f3193823cc433686df138d3d8650186dd14013d7e4e286dd138d3d76192831912793d6e1af81a51a653d662ad8cec9eaf153c2344f558cda1ed277dc5ef04461a7235ac6b5172b1f2c51346b5972a3bec35a4f5382c20faa41fc00f001600d235ac96f144613c418486b4905720fc41582170672023c08c4f238bbe1b047914f518bc21b2430b4f4f8bbe3c8e32c86128d6b1e843d186430caa193c29f85410a8e281c50889dd1e46254a26ac6b509aa1c7a7a6cc1d12553d2e0d38d329e230aec3d180a90a7e144a77dc96f144e3bec2ca859d13ba152c57e8acd0f6e02e47888a070cda196c50f8a110dbe1f9c537838113420c644e54f118f6e3d2c14e8ddb13960c6478389a09df73bec7888a069e970bbc1808f4a9e231f94788866d0cb6287c36f8a109e970c1c4d089530ab23be277dc96f1bb6272c77d89dd16f2268418c8f498aaa1eda77dcddb1df53d1e26285da9e8b15542894f438de218e27a0c9bf11ee265275fcebf0fca3cfe32d866d13e61b7c4fb4f3d855a1de279dc5390a6e10d421885bf00e2077a798c9c10cb6270a5cacb9513f53c662ca80b915992e565ca8988903713b440d4b95944e3c645ca8f3112dd3ce62cc89ec9df73bec4e54f378a9633b279ac0d315c13cce76a87a09e633b844f68a070b323cc4321865515fa288a798cddb13963c845118efb8a961edc18c8efa9e5324844708a7a9e4f05d40764f2186121e8278ccb951e323c842ca8f2912c627e44be830918663c9a797c4ef1e5b1534795c0d30a6d3ca679085951e322e54794859912c225ec4f5830918662d444f24f299e42165478c8b95144a25c44c5830918663caa2e8c0ad0ba13c8678c8b951e4228944b8898b06123ca4795cb5114253ca64b885df1e3e0c245c24f2796a227ca790cf19172a26244b78a2306123c84792cb5114213c867708b851e413c8e20c8ae1085e145407984649e43177c3f286d916713c7e6198ae11672)) (q (ReplayFast.packedGroup 6 0x1f6474e86bf14f212b45a78a0f0bce387a056c0c5047225b441d82ef060e27e43e58829015a1fa241dc9f912da3e8440ec13713d5031611c80c512c60c2440e8309092b13c441d40c590d20c2411c849506122bb418582f31daa0bac5e687cb0fd20e3c1c8837d09e224e44408581096e257c2a080c490d308e443487cb1df21fa458e85c3179921a611c8fa110d13ef647786129f77174c3104fb989fe3cf211cc23913f53ede05c82c69f6b0aac79dc5ef0ef108e611c8a229c3f1de428782ad0556102c46042398f96387c739808f12de202c40489a1104e254c18b82391e5e3ed44ee423992a61f2c73989a112de22d43f4837d06663cec4a987cb1ce6268449988b50fca1b643f4837d066613c47da89dd01a612dc11c82e30b2215a450887751d321b9c50c4fb586123e6a7d9c167014d3cee79d85b89f63059c2be4f3b8a9a3cea7d6c5cf091e172a7c6c1db0c813dc6795894a9ecf07541704f25827a026405b4e1f9c3e288a786c13d0a2d387e2ce859512de27741848c331e492f7e4c789411e5e26ea5c8c99d1e5e276235ac65d16711a161be838d070226544df831701a62e4479545d186b60cda1b0c29d06c22f7a11cc4f701a60b8c1738c61055a076c7148f71086a2be2049c4f71e55023e19986b51cd6023c4c58093047225f44bd85990b060ccc73987e90fca3c344b98391071e0e044bb8e1f12fe239c3ed85d106ce3e3211cc23912ad12462648842847325f44bd85990fd20e041c7839106fa39cc4b989870b060ccc47387db0d4a08e41b38f6709220c4c46b449192ee2404461888312fa24ec2488317012912b61c8838f14a1024e04786b5066639ac4c580931202230c441897d0d0a16042c4858b1f5a39cc3f487e51e1a25cc1be8391071e0e0477b89770632387c3db897f0a9612b43ec8f8d9202230c44186bf0d663e32256c35906ca0fa453c85dd14a22abc25681610b813eb62c085950b3a17142e189790a962b346a587b7017202a417580f501d624ea783c2a31e0d3e761c08ab88d0b240446188830fb61f5c588836506ce25dc3428e730fd21f94786897307220e3c70f85d11c663e3653c898514a219845a789808d0b2c444bb897d0b3a1a144bc8a6f0a962b8c4b94093811e261c35a83331cd6262c4be895701260c4c7d64f118166053a12cc5571469025644282591c55024e49d898709e224044618883110a25f404985810b12162c7888e730fd21f944b9837d07220e3c1c086d912ee0c5c25b8e2b12f2025453c83650fb21a9435f86b112fe260c2f0869d11de106430b4f118b2a16742e189791e5e3b543d140939276261c48088c31206220c442897d0fb61f5c588835906ca0d9c4bb8f111ce61fa44b9837d07220e3c18b84911c56034c04982ab05c53d9e32186550c9e25fc77989809e2324ec4ab85950b3a25e47978ed51866260432788d68d0b1f6c3eb836506ce1a1270fcae50cda196c7c94ab986ba2ae2421c9030016003c00688988d0b25f42ce897909ee16842d186a51202230c44186d90d0a294453c86bd0d721abc4bf8985130619b42f08e1f0ef11a1636c86ef0dd61b944c08983130a179c3308b388ba31af435c897f108a2612248cf67105e1a1442184910ba1024e069831707d20f9c173817b04be3dc40ef408f8d6a024c0478eab17993afe2a089de811f024c35a8ebf011e0c1c18482ef1e2226544fc8ef7128d3c46047830705de024c35a8f11026e264c77b89449e23023c18486b501263c4279dc4ef01a60b9c17182ab055a3cec7144f119d922f32047c0930d6a023c75fc963092b04dc4b0408f81261ad40478495103a0a741b182bb01520ccc7358bcd0b02352c73c87e8903b0d8c4fc8f4b103a27c224ac3331cd60e341c08995137e125418c87b70a9639e475f8f969a6710645d6449586c634cc0cf8f5b13f23d2c4f889e1071e0e4448c889b11b20ccc4738bcd0d4a12542c38a7914a2169c46b87e50c860afe7c68612811f024c19986b51cd6023c09b891511aa225c15f408f90d204dc1c688d5122a264c77b808f128921a609b886890ff13bc28a486993d60d8c7a589e3103b0ccc47386a5179a160414e83631a66067c78888d70ee6190c30941378b062f32049c09312e204dc1778309060e268c5128ef712a904de04986b509e220ec5128363026e2f322c6c5d50c9217f209bc581053a0aec0548f448127157419986b51cd6024c4b184f1103a04dc1848301060e27e443489be826f246444d829d06c62f343ec84951eb6163409b8336903b0e044df881d06120c1c4fc88699dba251a40ec381137e246444d883b13f23b744a380ab853a0d8c5e687d9092a3d6c055858d8b1a2074434483b86c60a745e685811e21024e35a83331cd6024c41d887f1f3a1fa27d3c00f00163e8e006886c9f3b0bac2ce895f15da2c044b64aed9daa0c2c7d7893890ff1fa42ce895f053a0d8c5e685810b861e8c4b68dc71a9520ee1998e6b10760bac1778309060e21fc3f44ac9801a230243fc59d1052211c3db4829933e20a44a8483b89e215746c3883b10831fa4000c29d0b3a00045768119120a24442a58f7e8233361c14e825500560b1c4634001979a17142e1859d0b2a21fc000807b12223cbc56688f9017203b2000cbcd0b460d8c7ad85891b0e0a7412a881d0002210408c83369077) (ReplayFast.packedGroup 6 0x3cbc06983a30742124457f42bf8cba3bca0e3c08f066600044b881c71cd60d8c15f8a2506c20c044e68807144212546cb8a08892b25c415f8a2506c20c1c4aa82eb01890d864b883611c3a28221b0c971057e2894569819f06c60a7415d80a9059b15543398419173e185215fcbcd0612125475541c78002289a0d2c6430c9e3bcc50940ad89de152428740ab833e29fa000c08f015a00044b189fb0156201c4df87cb07021f9c18083630fb21a946ed8ad313e2067c33682be8157000405689fb0f9627dc05587e70dba27d436f89f30bce1b641b187cb0fb21a9435989f10d3a3cfc7de40c58ab62d9a055c08f015a0004406838d132a0c644fb89fb12c603145e68595071a26541be83630f960ccc2c080ab128e15643428e790fb21aa435989f5034a27c2055c9191136236418380ab0b4e161c2c28e53095902ae183891911361f2c05540c5815a023c000880d071a265418c80c513ed06962f084f10a26143c3bc80b10556391a062c7cb0fca1b7c70b89f28003000406280ad0f960a7404781a5038e25ac403895d0fd22c842ca895f159a02e416689391f5e256417682c6859b0c0c55c41c78f9604dc4b084f1117e23f414e87e916422c943f385950b46257c37286dd0dbe152c6688acd106625a44b384350172212c2f38779013e21b40c382ab038e0b344ac41a5815a0004062808f071a0e044ac895d0632201c1b089391f5e06921b0c001015a023c1c0895d100e031407383610b2a16642ce8961110e257a1b0c38112ba0e344ac8319034b2f341c6895906fa1f2c19985810b0606944b043398c863c720d2c4f112d622043f28c1d0db21b7c4b489670bce1de415682ab103a38a2077c6730c25000606280ad0f96023c000880d01de16542cc859d034a095419c884106020bbc5ef43398b321f2c183884084ab13bc2788e78834b0e0473f89bd13763cbc44340ef8f9603bc3f487cb07220e3c1c08e7f111e243446689410ab20c7c3dc866d0cc227047e089c281df1f2c3f4838101de04dc4de411988321452077c3070f9603bc3f287cb1b0e04640d0c5550f7104661c088cd121a223c3308f3113862ef435f86ed0d7a3c02077c4f106c60a743d782bb01520ce2000c0ad018a0d8c14e808f100e06842ca8599000239e44f484ef0a9603bc44989450f723cbc72c899301520bbc15d40ef8b32245446a88970b421f2c1838d8711ce0952000c599100e1f2c27880ef034a04641b082ef00010d867ae8bcd0b3a211c2ca8fc31eb616842d187cb0b12162c3f383630f961b9436f8a510f721f6435d86b31f8a29e208cc59d0b2a1f2c4558929129e27641b08f2f05de04620d2c59d108e13c42ca838d1eba3f0c0d28bcc9f8722ec4638f2f11a106961c6837d0b3a162c2ca8f5b0b4206942564f5b91f224145c8cf2f12210d865c8894e81df13c42cc87cb060e00045e6830701ce16742d085950b0216242e185c501de3d6c1b08aed11a10d861b084ac9eb72bb44884887842e2bb20d0c0c50342221c09b88d4910f221c3e587e50dc61fa406281a111cf1f2c1998bcd1b0e239c2c485830d76225c48a8f0091270c9409b8944910f023c05680c50342201c09b89e8834302b404780c50342221a269c08109a5221e40387cb1ce61f947ae8f5b117623a436f8deb11c106966a985810b12144c44380a9034a29e2443c887112612dc43d4f5b8f9639cc7ae88071f861fa43f286e30dbe3d6a7e2c89f0cb6228a7adc38f07221f2c2aa8e17114624844178b671eb627fa7e1c94f0f96156449488ab0fd20e3c1c88deb16ce28345018fc1969e20bc7adc363179a361c3ec85890d7e20920d0c0ad018a023c403855d034120ae32d87b883431f2c3f28e730fd220ac4ce8905118e307437181a090570c6418387cb1b0e1fa47e087e483430c1c56981a11eb60d8c14e82bb071e0e443e58d87105612b27e0c5551c2e2d9c7e188e91f813f0e70e86df13fd3f063e588ab125228345018b4f177a12b435e86bf14f10316062896e9f7f0444089814303013ec61c08b8e9f43199c59c4f87907e0ab406a82e29df30c7c6f5486190c210226f5c55b1bd53226069855319112d9615682ab119d296e2a78a5a86bf174c3b840c58f960d7c4f68599018a2d944e540c5815a0d7c04789ed100e287c2cc87cb1ce61f9406286df1c2e28421b0c30706c2394e7ad8a7887930d6c1e44e27897a13821afc0ad011e0d7c3e5829d0fd22c842ca89dd159a02e471389531e5e268417782c69c4f1f2c59089dd0fd216543f38e27143e201c7c34e278dbe30cc50848b59e4a352a1afc0ad116a023a0d2c29d06be069270fc555146922d61c0838d0f960ccc70f88b50b2a16744d089531f32277270fc381071a1f2c19988b50b2a16744e580e709e203144d089dd0a962b3466887b901b22bb42c880b7087e1452576cd4b1e4a2aba45ac4f10fca1b64576858f14b2164445a89cb1342016c4038a1f183a1b7c50c8a110bce1de454382ad055612144654aed8fca272c36c84f1100e287c4d08c1d0dbe286450885e70ef20ab415588cb103b394c2428e2704733ec42bb40c586322682056c0c5047227e4056881c90d31064337883b8d821842056c239179a03144b6823910760bbc4fc830710521f2c3f4899f06c616042c4858b015a14fc2788a35140a24b447688af0f96)))) (q (q (q (ReplayFast.packedGroup 6 0xb6e7fc82da95ab098c14943918f960e4443542db8012001c0028fd71182358c46488990efe0b6c3d38ad50f3d358e0048007000a3f5c460878d1ac6002400380051fae23047e5c2f311093946141827095ab001c002800911323f5c460830911020c2c43e8ad5119e0bac3c387890f1622dc45288d31ca2074c06982e699ab073c1d082e685b70024003800505b6005c7eb88c10eea190c3288cd496ef009c0128fca95ab002400380051fae2304182888485b72ddc16d8ad51ffe002400380051fae23044058ff91fe61e7c1758ff09ff31ddc01380231ff13476115869c98d3160468e4b7795aa20144488005000e002416d8fff1fae23043bb8899060a2ddc6a942db95aa002400380051fae23043af87870f121e2c45b88a511a6201437c88cb1122226416d87ff0b5a38dc64842db800a00240038fd711821e2c4698789114a1e344648787116e1ddc3f983b5076e0b6c29e843700ed2b560048007000a3f5c4608ad518d240043c3878d116e232416787f8a0032b541758d638eee009c0118d6298d32b541758009000e00147eb88c10eee009c0118c69116e1e1c6b1cff91fe5333e3e58cce98d32b541758fff0012001c0028fd711821dd401380250df221c43c48d630c2e31a44504d638012001400386f910e23f5c46087891ffe1dd4395872f1ac6228432387a5004e008429f84689fff002400380051fae23043bd88ca9ff314fc28a4ff78de23e3a7f9c009000e00147eb88c10eea1e8c3d3877d0c8633566b188a095ab001c004800511322b5445b8ff3119e3fc47eb88c10f0e1ddc6a9853f19a93fce0048007000a3f5c46087870eee354c29f8ff295ab2b547fb8ff915aa394444880050012001c7eb88c111321bfc3fb85b5113a2b0c44a4ad580461ddc0028009000e354c29f8fd7118222643bf80210ff21fec37c87010dfe227443880770f1205840b5810b10e60c2c53988cf1fe22b52728c39f074a39427f7c021004a3fba7f8c009000e00147eb88c10eea008401286431ac6228432a8ff09ffb1dfc5ba4ffb82da059c1a94ff980ee355c1da8e509fef0ecc1db8e509feb2c544604ff3860a2c8a41bc2f9106d3fc64408fef851e08527f6c7010dfe01da7f5c6390c7a1bf40ee4f7f8f263dfa1e6c27507993fa60288021004a084410a825f05293f9e0e087970c413f9619387b69fc70da415d4fe186d2313268cc2751a313f7e2aa85149fbb0454088815d03013f6e2328e2708d13f663ba82d10f6218f27ebc7770aaa354a7eac803119d3f4e1cf88030ff53f4636c8c529f9f1acc00b4fcd86d21f827e5c6a50d66185c4504fc98eee06040ad8fbd0af13f1e262857c9f8b008c010817b019e042a7e1c2f71f831e6454d4fbd82c206027d7c77b06262c52666c1a919993e1e36486c700b53d9e02b80550da93d763ca852694a719e423443ff87fe12f421c441f883e10845294f5b824a15f27a5c3f50871166e2a1859b1d693d0e1b482b89e7f0d4411f83569e631e041b48301034e394a779c5d30ee62c9659285f69d2b1de404d82af006d39663c288869ca717e4462c76d0571218e1d7834e90971f1453e89aa903f246c006800b118912362f38f4288131e041b586bf0fb10fce2ea86450f1e1b7c30f87bf0dbe1e3c3f284b5005e1f9c72981590c8a1754359878110961c7c417881f10ca218c2fb84b507e61234204859d09ad394e12b8d729c8f2afc29a4dc78b6a1c343ff4d9782c603726c3c8071089332e01e846494ef176453b4c4b8eea3a52608c00d001e00ca5efc3091e952e7e378863a9707008c0138518964b101c2874a7f8836332a514c097016d239e6e3851291bf0a343a748978ca22592449c2450525223e3298887834e3042441c029005a31f446e484b810201fc3934847907a069c48e4821805e00ac29341f3905e208401d41ef83e607bc128827a8d6b177c35a481d86120c044e4436186b6312a04ac4ef1469023e04781c7131625f440e809506c2211c2ca85990b4616842ce897b12f213dc403897707021f2c48088c30a9e1f9c29a842f13021b9c377898314a213dc480888306662c441b385810b1215dc2bc8a7908fa08dc5148d4a908f201c34246b98cc21ee21c7c30d1f390d8640e81c713161f2c48088c3110625f44c283610b4616841c786b910831b943f3438f8b42168c3e589011186220c1c786b9905e1aec1b388250b121ae43eb43678b160d9c3ed483385563d9a1b0c1c713160254047880d06c2261235dc3650d761f621b0c7cb0fd21f2c1be838d12e60c643f28903110a1b6436e86df130626042f386670c7618e40ec81db085210b47c38034812b20740e3898b12fa023c4058809012a20cc2ce8979130e0ccc1b089570caa193c4bf89810bbe1ad436c8df6906702545c74361930e255c1b088d6812b261c4be895706660df41c68973106616542cc859d12f625e427b80951206255c321864f130210bc46f8c150a7a036444c4833871a25cc1be8957066620cc04ac98711ae1e7c1758313012a24ea419c7cb17060e344b98957130e193c4c0865512fe177c321837d110a2ce431d8e931c5607640ed8429085a389442182ad01aa0b8c1758b1c903b071c4c446859f6225da2d3c65b0c250f361868175079912560e08b2a86c31e7c1758ed506260d8449d44919dae1e821b0ce2b012a) (ReplayFast.packedGroup 6 0x21163528c8a8e870d7c01088b100a2009c0128743115a2004422866d0f6a2eb418e8baf076a0edc14880771fda380455d474397b600240028007004222c438e8c690cb621c43218be910da232c5bb835f05b6009c01287430c2e178445486db1852233c18c880305c21fe47e5c26d03bd1d0e634865b17d20d7c16d805100a6001430186d30ef21d0c17082e9063e1eb43fd85311ccd1d0e004800700a6077c03a826d04ca1ffc3a186a298d301440138053004a186430a85e10da52fa61af831d1b3219d44018fe897b70014003800911962ddc1af83a5075e224444687c514ba22623a1c571090d008e0de82e8804300240038005004221b43a18c69004521fe3e287d88047009c0118009000e00143d3853f10fe38e25d7c35f05b6001c3fc87fb1fda1c040b581df05d1225640288948e870c2444240218012001c0028be910e21e2444c877f0042233c3a18bdb002e2ebc3cf4bdb86be0c543388fee912b0e943fc47438a7e2f6c0048007000a38e2010c007000a002444c877f17d221c43c4835f060a1e8c29f8021063621cc2a288948043001c002800911321dfc5f488710f120c143d1853f004e008401290111f9619c410a874308d140460038005001222643bf8be910e240061828a45002d2fa6013802517d10d7e1af888496ef0024003800516ed2dee2ca883496ef1aa43598b7711721784450489597b6234a444c29b05da2dea1afc889202a22543cc900110fa0d7c44882ed0012001c0028b830a7e15648085015a002405443e501d8f92166441a501b8a9a21fa80cc6650c75405e1158356a02b15345ed5013896a187a808cb231181403e132869ca01b0a6c1768fb6a01709bc1e0500984560ec41ab4bdd85da0dfc5ee50078dba343a802c6690f714006800889ca0071f0c64850018012001c0028ff1118222243c688269ff309a41ab4ff38cf60ca21afc35f11623fc62aa8b83809e009c01180530a2a2e0c27885929faf07046df4e59900e19e43de451f8f061f621afc35f11090e560ee864086bf22241af88b70a3e0e52374c6e9105d31a601380251cb10e560048007000a21b463488a1004e00941ca8e598c86193c7eb4c698caa0e56179877f0f261e820abc793072a0b1c0ab87e88a3f396428f8c6881771e4c1ca80bb058d326e29f8b1c8a3f002400380050a3e38da634ce5906be22dc444889d19363fc42a3887d0cfa31a27f8c2f30f262c7264dc7bf05e61dfc3c98009000e001400b8a411142009c0128677193618627e5c027004a19c430c4e598012001c00288ca9ac713c428b4c6986423fba5f4c65f17592f6e2778d528a3f13c4634435f9112002400380050a3e2fa44658bdb06fa1fcc1cf83a7075201dc44280050012001c2d888570b6a22542728799099222343e282a30f06358c72c88b906be3a5a72cc2a30ee20b142e985d9037a19044524bdb800a001c00488cb0a3e222472c88c10f1a3f2c3bd8ff1100a2f6c00b4ff18a3e1fe272cc8030ff12fa628f8be91111358e17982f111623b7443e4be98fee001c00280091132200c40288cb1182005c3c1878d1f962f6e5d787a08187030c292451f910a22240048007000a147c5ed8d6311821e341d4807300a60bcc3bf8e5911a616dc3fd8805002e13843d080270042190c3258be9114939660048007000a222428f8bdb1ac623040388021004a39643218baf115a1be443881e50c9e2204147820e975f190c01380250ca2192c5d74fd7975a229272cc007001200146b188c10a3638e43bf82f30f1a1e92723c5b30aed358e1d48009000e001440187fb0b2a16dc0b58161113a22546b188e310e5359e3298e589ac7008c010832502152f6e444851f1ac6138c3ad8769075201c403982db0012001c00287fb100a232c00b8d670e2a2f6c5b188a09acf00240298703115212243548fd69ac7002400380050b6616dc7f84bdb8ec600240038005100623046cf88988a3f222428f87010e161c3c6b18d67001200140038871002e222472388c11f96192c271875b17b6354a723c023004a0b326b3c8a91fe60024002800710e2359c4654d639112147c38588a900120014003870f10e222842f88e4720023fe46b188c0a003147c38780090e1601d400385f1200213c427785baa0030b6c3bc4e4785b6138c3bc48798f2e0bf45b8451f911201dc37f84cd0996131c260870d0e1221e47238009000e00144389003115240047f9851f1131400e01380211825147e0048005000e21c42ec87fb0f2e1b640048007000a0df48018881106223047e5877f058e187c3d280b90a3e14fc29d88d2a0071e5c0e082c505de22126b3c7970f82359c3c18884a0031e5c45485d90012001c0028803119623047f9877b0f821dc2723c8a90012001c00280170eb6138c4658e4717913ffe1cf87fa9fe3215c272889490f301dc38488a9000e1c34004800510e2131c26584cd1112013c4508ff11162200c7fc87fb10f20e7c0974ff990061fec1cf888d05461f3c6b4878511093fc603b87091152002400380050dfe005c45086a70e1a21c426384cd1fe2358e4448009000e001446587c11ac63fce14d88849fe31df40048007000a1da427188cb1faf1f5c723c009000e00142c085771c6d21e627188790012001c002857f10ae13944698e470a7a153406e4d638efa35a25edc53f17b5)) (q (ReplayFast.packedGroup 6 0x244c3c58c55123e177c532892298ab18d449780ad12261e2c29f8c238ef6382a56fc5ed0bde213c31a892f0ef61dd43b9806700ca01a43eb87e10f861f141ac8917121604b4686857c86eb308c1ba892b0a92101c31a892f0ef6174c62a9079123e181456f437598460fec2038635125e1dec3b98ce90c86181448f8549087e198c2898539012e213c2f78375124d308e31a892f1226308c48f907b125633a43318923123615045fc507b8c6a24bc203877b0ba6194483c4c238c0a33a449585df1246244c3b98a37184533a604480870e9a1fbc3a94c238c6a24bc3c5877b14c918d62aa8634911f1ebc3d582148c6b0224043808300ce01940258069184624ac674891f20f6179c2f58667124e119c42181b90c6a1e14107888f11fd41ee3b98a590a1e33a448f8c231256101c2e9806700ca01a4491864510861e1449990798d6617da83bc78106e933a63b98a591c3d308e3b98a590a1e308c044808700ce01a44008ce9123e177c2f086050c121c6a674cc23100224dc49988070cf241dc6749078a0ef1dcc52c850f07f619e46118801126e24cc40385131a5641dc83c471b8e361d3283cc9330f7e41bc48750778ee60224043806500d21a94355874d124e1a4c2f7884f0132025c2be85bf0a6d41d61c387ea98f704b42be4c238f6631ec6114c878112021c35286ab190d31ee3d986731206247c49987b30c8631ec35987810ba634fa5e9c087010a2f4a839c3ed073e0de2050c0a115492f0e6848bc2a0e3021c04181d30636084a837c06700ca01a452e8842a0db0c840894c2d822a044c04b80e4978730b4491878b20da247c3be906f0c862f0a837cc2d20da247c3be89230f16146c044808308ce11a41fa87a3010e0214041806700ca01a41758bd111f6044c08a809701ca213c0ec884304260c2447f506d985a248c835c65d15bd30b66168d098a82246a616d06b0a3634243c58bf90f3e247c3ad8d2f083230b2835c59d1235342630d8d089787146c04380850106019c03280690f421e7c175854511f6045408980b1108603941828309121e23fc3358bc2a0d3119c7a58468a0cf1b1c208869b09961012832c28f0e9540b632f902ca0c719ec830c31d0f69417e4c689b91e2a26c282ec2e5004e0b8a82dc78f1a1d416611686a0a0af19447574a8d8bde1a241258a8d16a5415615782b11191414e1d8870b0ffd41461298840a09f00fc231504d8eea0d3c756c357027e3ab2825c4ef0a96143a824c4a9029a016a40dc4eb1035411e2178ae11f1e18fc72e80cd0bd600d2462c8c50bf94116332904383a218ea820c4290c7940fe2db903d87521fea81dc70f20730e9c3fc4b0b90062c2a81bc907001a002c00788c8a06b178c2f288c8a06730cc570816b01b940c61478752a05f1dec3ed85c58b8a0f2a6aec9cb136e35744d0502d8cca1b5a815c63b0c7210a40ec80369f8f13c47e38aaea0530284733502791f60034007800b10e5409614d82ed05890ffe23483ff08c9408e0a480b6918b1d6446250218db6260a608c957130225cc4bb88f712e900160028c109f0f00147c34e95800a3a5225bc005096d3dae0028f6a907f001441f4ea3800a3a8a74dc0051d353b060028ec080db00140364e6f800a39ba74cc0051d3132ee0028cba80d700140354033800a00ca714c0051c5101be002806e806b001401a4e8b800a3a2a01bc005006d38960028e248da300143684b53800a2d4a6f3c0051bcd2b2e0028aca95230014548405b800a016a547c005151d31163bb857d188a15fa80fc14d02820d4a6eec7c91bb9405628785172023155c05b500f8aae04327f4c0050eee3fa27f8c5430b953fbe24c84869fdb091414a4fbb800a1dd401a80370c86192c7dd4fe98a963a2a7e2c23d045d3eee31e88709c2b050c1f54d53828e05fa634c2f316f92fa62f387030c812e0e17587a696270c541cc8e1491430e94442c31505cd071e33d87bc800b001429f8b82809f179c3838d1c800b001444240218e061fe2004c16301bd001e0b18130800b00844508785009e002400380051fe2230458a81c6916f19945a048a98caa1e9a452c58119212276011862091231e146ed488d81b60ba2440c3f3002d21f60ef826d201d149627285a50a490d7e1d787f885b71f2458941c791a613bc2a48d52809f002400380051fe2230444c804f060a2242027c009000e00147f888c1004222840278bf910e1013e1758009000e00147f888c111320c2444088a5061621f401088a10efa0d7c16d8d85074a22dc1af8399111a1f2c44e8007000a002444c804f038d01de40187b4809f0d7c7e282db009e0024003800506fa0e941cc83a1116e04bc03b87e916421f9c2cc88d310ae034c58782e51152074c3738870914b0d7c16d87890f0e229445b83a51b092f6e2bb8baf899a1a6a0aac7090b621ffa0a9c15302aa1fa25bbc261052922c61b187d8915b0c143d047438ffe1ccc3fd4053862e034c58b40518f1e023a013c26b03bd009613a864d0e410086003800500120084458889906be0b6c028802700a6009446587830e8622dc456801718d22ddc32186750cb621b4438878f0dbe023c614885d119e0c641cc82e1037a077c03a826d04ca3eec30b86d316c61a8c1ab8575090d22b63a188b7000a001c00488cb004222c444c835f004e00946c38d511122) (ReplayFast.packedGroup 6 0x1e043598e748bff0b640558937173224ac0448083192a24bc2aa866708d218ec20387031266249c3c086b30bfd325616c80ab126e2e64495891b1833151c60c4b998df22e6261ec0b9017e2b844894a818f0e1bbc6fb8257212902ae034806700ca210c540892f0f0e246c3be882711f602ac3cf87a1181b14fc2a08c3d122502ae540892f0156243c2f9804b0c86195447f832121263032628c7bf1b6d310676e80b6978b004c05b4a818156243c5408923178a24ac1f98932978b201c6338d2a95031554055890f123602240418c511c2e199c4898319064a119c2ce8791120e23ec20e85431d6902ae64a80ab1502244c5e28a590092352c05b84ef05b23cf25a5c2d90ef12a063c8851b192a2d2c36c80ab0fc6336c55e8c4105b2199c540902aa137156435c4cdb924634ac66d4c95925e1df43c38c951246191c61a4c95925e1e1c3be8b4b0db202ac64a8c349e6b246c2a38f3511f5325616c86430caa3252849d09303714266628892e96972d2c3c3878f0f2224bc4918c51122542562ea862096972d2c1c0890b01560aa416c87791236019c03280692136244c84a84f72131426e48d8c53126542666698916a12f13c448b4b4b92362d2c84b80aaa12b0b64033806500d21f2c84a509785b2019c03280690fce333c84ac7c91216245c847c4f71a49353e497877d186b246c3d0879f0a7e150461a4ce1861e29aa620c06700ca01a4154890b10862f463c2808e96eb1e4c2ea8649156529ae3be8b748157241c1c383c50fc6022404389330f7e2f4405586b314d624aa055cbd112661efc05588ff120e1e4c1c383c51882249c670892b0fce1f8c04480870db21b9c3a6874f124619844054ce18dba360a620c06500ce01a448d89071266407448b8bd10f7e02ac47f85f305b2338449583f319d6360c36c8c410d3a1214847885b106a244c2ca8d4e99c3241c4998bd10f7e0e1c1e287e30112021c535ca6b0e9a1d3c33c880a97a324cc3528c8b120529ae3c98ce08157241c535892b17a224bc33d89030f260e1c0555093810e020c10a818b0425424610a8213031606e25e8cbd10db229ac49589070f26423617c908ca11f0194024908f002208b4097508f80ce012c427812d045d42363be891b05b21e843d186470a82248c7c7891297a3241c3c983870fce1efc49940ab94b2021c041878505da0a6c8128bd1037a244c10780ab1a952f46043808305da0a6c8128a9b037a23ec193821296972d2c4894a6b920e1e4c5e88a6b125d422e33481e504152f4652c8907070e0b640338065009201a42aa867f10861ee4176829b064e23ec5e8891309de352c05b908981361de25e8c79315352f3e5e78bd0a10f02a415d8902a10b1dec3cf50838f0641fa840c6a9185141fe1b4829b057541f6034804d09e213d42798487158e213a71ac4131c6941ee1178faf8e321a727a6c31116293b7e3df87e89d530b8c76f82e698b7022404386f918b534460c983569a1b13f43bc4cf585ee0a6c67a4d09862a361254fc4ff153d34063e2835d0fb112c625884b90e3d33d61c38a9a99d312142bb4a438cbe290a672c3f90ef117fe2eb85fe992b2d0447f4c3585f230d41888d11122531ce3be87a297df05cc2e54635880210e2296c2e904020b8a1bac0890106106423142d992660dd416c861b0bbe33aa16cc37505b2146c034892317de247c2f184390c6a24bc296878b0ef602240418419171a118a5f7c635125e0dd42968bf88c6304b41aa452d9a120b621bac635125e1dcc1ba852d123618c42a08547122623ec51a8c331e5e247c4918907192a33c2318c52d0c6a24bc3bd8ce5123e31cc3238651124624ac5f7863098e71dcc296850f0c6a24bc3bd837519ca247c1fd840718e6174c033806500d217f42fb86b30d5624ac49385e70bde213c04b8537108633d4658c1a71961339631a892f0bbe248c3c48ce50f3d31ce2968bed8ee6144a296c7730a5a178c2f2884f17da23ec0588f9e98ab021404182eb0216032c64a890697db18d44978bed0a5a18d449785df12461e2464d4bed8616240a5e1c677042914b629f8635125e247c29685e718e52b7e359892a8a5b14b448f8635125e1dec2e9892717da3092296c91f0c6a24bc04480870106012c32186510c8e1954495892311fe17ac5f7874d0c6606e4107437580ca01a41ba852d0a92170238dc775062a0b8a296c635125e0dd449b87870b2a2b7c4938f4d15be0dd4044808700ce01a45e1891f0bbe19bc296871a97872b7c4938635125e1dec025804d0be61aac36a8ef30c6318d44978089010e020c32186470e9a119c318892295bf179c4918375126e178448f83f3125617b42f7884f0c6a24bc5e189130ee602240438ea90a1e144c04c80970afa2b5c3468693087e1d321bac04b009a0dd43528bef18aa14b436a85ef0bda1a344278ce91a02343456f4d018ee6019403485bb0afa02642894ce986ea2fbc62a89230a5a18d4497891f0c8e3402296c0890106178c337860908c611a42968e8698ab012c02686d30bc21b5a5f7c04b009a179c2ef86d486eb18d4497837518aa24ac674866312461e24337877b0ee60224043891b0a1e155c5f788fb0de629cc3a78805121d382e7d788fa90cf219c26c4c558ee631542874d0d80ce019403485ad122e160c48d4c558a7e18d4497877b015a))) (q (q (ReplayFast.packedGroup 6 0x13d40588c5501060c6c4858906810701e448f80490096021c0d7884f015602c462a89230f1202140418c9b0229021e0558923009601e448f808701060f2c5e187890ef601e448f82eb020e32a21e5c04b12060bac18d89070796242e034806700ca210c4858d1b0a25240e05589230f121dec0258087010a020c08a82150a7e2e32024c079123e104c27989030a2e143c00980492021240e481890b8b021dec5ff8fcd179a1f8449b890f12160d645568bd291631e0c45849278ab2244e19387b886eb1dec3eb40ab809601e448f865f1236019c032806919ba41ac1ba842f125e155c48988fb10861e2c413404b80f2247c47f804b0c86249c49180ab125e327c1ba842f0a7e155c7058912924f01e448f864f009b3374497404b91fe02ac497804b009a248a1e5c06700ca01a427883cb0f86245a026c78912061dec790404b815624bc03c891f05b2012c0268adf124e0f2c55e8b4b15ce0aac6828413188a06d478e84850c2e196436943cb8ef60f2c3eb4abd92361dec033806500d22af2493c079123e019c03280690f821f0c3e28927122e242c2788b7d85522d8a56fc0ab125e1dec47f89070f1a0bf43d04a59832a0772447c1950ef117fe36f8c52815701e466e891e8113200c76e407980d2019c0328089108602ac49b80791006243c49985ff111e31d416c8fcd07961de203cc06900ce019442189330112296463a807911f62e0c77b8edd0f6e241c5be890f05d60a6c1b490868bff2b7c2ff893295bf0224055893710022b7c4994b8380f223ec2ad8088911f0224055893712662e0c40088031256243c359888e970724cc044807911f602ac49b85ff111e243c1928c00911f01a403380651086223c483829918ea17cc02582ed06d22e0c48582af03722f9c62688fe97cf022403c88fb010e020c0338327211608525c1cc751a01223e0448c7500f223ec05589370be6021c041804b19420c7c155890f0372223c16e820b1a5623fa447c08900f223ec04280831b79022649780890f1a241c3c589130f12248c79a888f170601e447d892f01121e34483878b1226034c042808318e12df6042808300ca144c5be810c811301a4033806510860224447892f18ea246c3cf8c0d14812e262ab8512811324ac0558937011220144878c75125e223c5c48c34973b08b434e4b89973a02ac49b8089100a243c447892f0f1a1e243c589071246244c79a866517112e76055893701122014487888f125e01e447d8b9d0f1a1e243c589071246244c8388f3517112e760558937011220144878d4f111f0224497807911f602ac49b85f30c86191c3288655124624ac47f907117ce20143798907121e1e348464089925e223c32186510111223e447892e97132e7447f4aeb89ee2baa447c9330bfe223c4878c75186a1d7c837488f815624dc034806700ca210c5c48c7500f223ec6008317111d300604380850096012483983ee96fb13d427780e49687072c170488f96fa241a43bc37f18010226044892a8bff02ac49b86b3190e24aa1e5c91b00ce01940348583212d01e62ff89230baa02ac49b891b111e24ac499878100f2316c4998781015624dc6438c09011101e6447892b015624dc033806500d201e44878805011232c44214079911e24cc3c0891b02ea01e4033806510ee01a41e58843034e06a418183691f9a16242c58a7910aa05da1e5c5ff1246223c49580ab126e24cc6438801125e1e2448d85470bea2d0a0bbc3cb079e094c0bb4ceb8de6336e4028c73873e1fe262dc801125e2fee2a38bf6976319e45444089815624dc2f98089010e1d443798bb0957b36e448b488f8bfe248c2ea89330d6619143c085f7080e3eac0cf871d0112020c55e8c5b10222fec47f888f0cfe11a2447c0870106223a62dcabd0bfe248c49986450f02246c05589371006316a55ec5ff124624cc322878112362af462dc92f0a8e33fa5a1c7810f3d2af62ff89230baa24cc35986450f0217dc7d5819f00ce01940348843177a23fc5a18c5b063a2af262dc087010619fc1074abd880e17fc044808300ce01a40f28201002a1ecc2a7843908c5221e2a38bf88bff019c032806918b624bc3be85ff124e31cc55e81d311fe195442181a70bae02ac49b8089010e221c2fc892b0d4a1be4331874c98e7316c4978907015624dc79e8cdb1236151c6394c3d85360b222ffc5f30c3633ac07380490bfe004c279840b016e145a2ffc0ab126e1c0c2ff85f305b201a40268c3d152613c427a8487109e1a8c0c98b991c4530f614c8ae7120e336c79e8c3d0591316e2f9861b19d602ac49b82d90112020c033804b009a199c62d855508d2119c20586d71bb61c0c34e863b1f0241f474a85129bb724cc49387c1015624dc33385550f66200c487893318b624ac033806500d2297c4214c5b9002316a695c06700ca01a415488431bb6242a5e7c3a5177117fe0de85ff120e2af655e892f179e246c16c80ab126e2e644958d2b157b0b640558937173224ac6508abd0cce243c47f863b04ea194c36c8703124e1a9c39045ff815624dc2ff8f3d85ee0bec17f890f11fe2c2c49745ff837a17fa66dc7990f1a426448945ff85b202ac49b8b991256246c2ff819f19b634ae60c892e99b70b640558937173224ac04480870106155433384690c76083c203870311fe24cc4938653192b) (ReplayFast.packedGroup 6 0x365a889c55d1c7e2ba2888c0b11711443e88689650c9e27fa886c6470caa259a824ca070caa25ba024c0492091413e024904e800b01240024f8780923e1a7b5c0491ed53a8e0248ea29d37012474d4ec180923b0274cc0491d310036024800c80170124005400f8092003a763c0491d8d1b4602486d09ad701246b54b5380922d4a6f3c0491bcd2afe0248abe884701242114acb80922b2a01fc049007d204e024881280b7012402d4a8f80922a3a5a8c78916a1442e33186fb221310b431f510780920194005800f001a00dc31f51058baa191c2fb4c3b863630ea881c7971afe10d45095101809216442c7805aa1ff1dfc1828a44984b175c61250fd849206e287dc31b1e3543e62f185e511812b26024800f1591351e02485b10b66351a87bc7f91a360ba287ac773094e12a428b50f394420e1c4e34ce38eba1d5467150f18f060002877c4fb01b93e9e2f485eb10d93e8e02487f90fee2cf40b683b51f4d365e024800f1f452c9e02482e50c7a365c31d4b158a7e1dec53289c3164e275458a83110aae252a593c53f0ef629944e1871d0f3643c450990ef10222c9a878c53f14ca1e1c3d183110aa2252a593c53f0ef629944e18c9713322c9c3fd83b7076a24aa877cb270a7e1dec53289c3192e266438e879b0b6e16b449589e513e620442c18e5321dd2c9e2da853f0ef629944e18c9713323cbc59350ef9792282a593c5b50a7e1dec53289c30e3a1e6c4a5831110222c9c3fd50ed898e13dc2bf8aeb0aee43ae0a08fcc94cb1e245324b278ef60df429f8b27148a252c4cc89c3075e26bc55c89f2a1d3439c2778536a1cf025c06e50e587620d3c13487fe9bd305b46f44c5f8c9217543c28c5ea1c709b40ee50e18f1634d286fc58f0af9437686d84ff09fa232c3df88bc950b1da42ce8a84a1b7436451387c313dd43663df87c913d9435e50f87bf144143563b48a84a1a71a8434d8269045d4346024800d0016003c42e50cf8d361a7c2f790cd84ce08ba865c049083228d430886151c8a12a4125805aa19316745a641c78646201c0e34fb38eea1dcc0b58fb2a18f130c1fe8486a18b00542408230a18719a431d4ad98cd62b62860c0d905d142fe0d78ea0a17b0ac41578898a177004c06f50b98e1e1ffa7e6c1631f9942de32c863aa16b197431d50b3885614d2858c6e7130534ae33e8d2aa15f00f461650ad85fe25ca527c78d149d42ae1db83b5108542a65178b26a14f1bfc3fb50a587520e9c42150a381ae01aa850cf0f0ea1427e2c08bfea13b03240355099811e25d284bc3f31309424e0e78bb8a11b1604604508b83b618ea843c18b1ca206ea83ec249069d2a36024848508fa0494096805b151a01b283bc7bf0fc941ce3e087d6a0e32f244c1506f92ea0a8c4b9506b89361222833cdbb12f5416e4d989ad12b633744d75059935a069c4ad504582d20ee2810c57f0aee05040974ffd93661acc4d64fcd813a04ba7e2c0490ff6365c3fb4fab92ee25cc49d89751f030bdc1bf8ab89e7b0124005800499cf17546734f35930a40844c04f29844e0d3a769c4bb092e1382767c0d10a6d3b2e0e782e09d6b06040c18143007a044274fc14906f53a5e18e83570326077a74aca8512a539ce0b58d1a9ccb06f484a4e53876a382a721c5b51c6b1c243fb4e0b8e161fe26f6cbbd12dd376e13787149b8b22444b74dbd80920034007800b1195365e0b488129a9f00f410a4d2b807a084a68dc26d00c9341606d853680cb01240324cff809216dc763800d001640dc01a803305d133763598bbc999b079c6664ca18f1e3282239c5ed08e5316e3419076989b0bc462d4c458c8a3132356c6ad1889301e3c78c0699ab0ab47214713809204f402d47118e2201d43894ccd8fc6023a662c6b30e4132c63c0907899531e2c58e441f805e107a000c7e3000132863e38cc4986f151c61b447388e6419a64fc7851ca52f7e3be8bde99370c247fe4c9387f638d2643c7991cc931e62798eca9147228c7944c7586663b3a530c7cb14c131c63c387e496d71e4c5b54c5b8f3234b262ac77f18d131363c08faa86cf1f141b34a7f8d9629fa2cdc7990b351aee3e286ba988b1e1466644b789de12da61ac4cd1d2d30363cc8eb4980f17646034c098f02324a600c6e720b52f9e37e904485b71e4416d45258f2214925e9c5eb1d3d2f0e3e58e72974317bc82c4b8d862a3352431c2a910c52e0e2f18dec969709947c04b35831a3f12573c09d1b2d24ce23284bd08d124ae024800d0016003c43849238602387248fc3690eca1d546e248ff80920034005800f119d20fe5d082d88013027400442d98092002c007800d1c4901e64b681d3141d01a605880a680cf012459a4065801a20fa026c31f0189012603c891f009a01e448f806511fe19dc0244065809201a4033806510860c243bf8079123e19bc32e892b12461e245b84049926601243528079123e0b645a44adf8f060da455ec2ed18f12ab61c3893783824092497c2af0ef1246e5618842921f13bc3bc490b8b32160c2e449078efe3b4a481c2a9075e0b8247dc59d0a5122c600880b6909f062c30a43cb8f7e216a055c843010f1f14458408586ba3462024c079123e012402640838cea249a024c0ab1246246c033806500d21e244218049104e23ea025c5a1169d0126024804b00f2247c04381af109e)) (q (ReplayFast.packedGroup 6 0xb743c58979236e1dd415682ab113210d4320870f1ed645828dbc2dd0f1625e40e9890f111a17ac2f48aff11320ed48bf91930b6e30628d9cbcd135d46be007843122c146ae7bc894aa3470ab41da81cf218144263869108a33f0edc8cec0cf05cd406637c9018a337121434d51958d52021a7b6c435006d3dae06d91669833464c2da800a95ff223417490c122ce45bc8d68032911b0edc44642dd8f0e1e2c4ef84ef0f0e262c3c48a130f16277c57f89cd060a46547b680d301b603644aa82dd03b607647b58065117a14d460c89fc85bb3db43c3878914261e2c4ef80d922de034c8ca8aff0f3610bc56c85350c7a1904198866323360b741704f6d8f0e1e24509878b13be3db48cac7870f16277c8ce852f232946763c387892339466e8cb919a9487177c521518b8cbe18f257fc7870f12284c3c589df15fe462c0ed919f23462e2c03280db15c1468e3c387891426198c57f519f8f0e262c3c48a132316074c4b8830903b246bc3c589df0bd2177c45e8ea701b246428c5caff235e1e1c4c5878914261e2c4ef918b0eea0aac31e86410c86199437d86fd12e2466418480db23232e0429c518ba35e1e1c3c48a130f16277c8c69191233e46641d086fd2356462c174519f8f0e1e248858a12a32317ac32086fb0dfa00328c6c0db07460ba27bac43707460e848c64aff8f0e1e24509878b13be467c57f42dd8f161e1c4ef878914263dd421a87751316255418582dd0c7a464432191b4a3231e1c3c48a130f16277c21a852f15b200fc8db4aff8f0e1e2c4ef878914262b848d787870f16277c3c48a1315fe036c8d988bd2322076c0e98065007e468a8c8d16f15fe464401f8549236f102c7308ed3080946ce3c38789142645bc3c589df01b646bc0ec8c1515b21e1c3c48a1322de19048c491b3143546d65c08534a3671e1c4b8898b14421e24509865d1ace28228d7c7870f16277c3c4842f14252bfe0698aff062e46ba8d8c1d315b146be21a8f7516fe22f28d6c4350c8146ae15681db074243028d4c39906a1469e57080d922dd46965938d08a34730cc2a484bf1cc14686130874ea33f03645704c198f0e1e2450985e90f16277c2668f8f0d6a288460c8a08a33b284c3c58ae113bd466e0b684cd04de4666005800f1179465e266816d04de00328cac7870f16277c3c48c331425464e06c84fb0a7946468b78ad8a31f1304230518d801a45fa8c5d16f0c81462638387051e79461e37d86fd1e7946163a88749048e0a428c1c5b701b60edc0388c610c6e458429e84fb00d5460637c88050ff9434e24290d2a2ff10d421b800b006d38160ec85eb001a1c34702517d801e002c00688d28c53441c16c86290ee614f28bdc583186d45e632b87a6a2ef20443fd51758e021bfc0024dd59baa282a8b9cf3d076a346c3ff4295842608441218294a2e31c243ff516f8bd617a4019516d8c76076c41f516b8cd618fa8b4c1db076a0b828b3c70d0e1e3cf28b2c0070ef1458e40887f6a2c33b1c27c853ca2bf0ebc3ff515d850a1d328adc195031e083a8acc5dd06a5455e34f869b033608ba374c6eb0dd1455618b8b16a2a70ea43fc51519aae1fe437f8f3ca29f074c172514d80ea01cc02d81310906452c14b86cf049d452e3a3873b049d45266a5904b0292129c02d514789e245165578577024a11f402d51438ee61a8c8a0ca87169544fe2a08006a27b201c633513b863e0c7401f51398a96334289bc67f0aaa44d618e87b8a2671e243c68998a26344c44a082f9127944c618882ff131d2ec62aa8bb0a25f0ed485c512d8ee613cc27a841911a644ae0d78614a2531b1c32d8f050c76431c0c986a2a24f274c448895e800f13bc4ee84f1139e001c4d389d10b062f344bc512184520032756c70f0ff1001e27780070efe25e26b5c37106de016a51fc65d107d001e890879b09de13d427988d30eee1dcc75686432256275400389911afa1e8c29f8a3f0c7618f46b584cb224e274c5208a6b13b2257c5f386f1001a275c894819d044244b41a8811d00b6105426f8469007a38b2896c4ef06b22fc44ee5129833e06341a7897906b20a6c53351279d5a190c277912b13aa1dcc51f84f31ad6001c6be912109ea234c3bb8419057e18540c681af069e0d5c4af813f16e21b444ec4a3f89de44ac4ea864309ea13cc4698773031607344af8655147e274a6b5c37d09de001c6be8ead2256275432184f1139e1dcc31d863d0db2204c1d989df0f921f9a003c4ef1d5a44ac4ea864309ea13cc469877303b2305431d8d6b1d5a190c27784f509e6234c89589d5182a1dcc0ec863b099644843cd84f10eee318489489df0f0e1e8c893818d069e0d5c09f8006a24f13bc3bb87731d42449a895c64309de13d427988d30ee6193c323895f13a606bc51f51298c8613bc27a84f311a61ddc3b98c6103b2305431d86f9084627640b1865106ae274c0c68a3e9d5b44843cd84ef09ea13cc46984f10eee1e843d387870f1235f44ef89d5075e31840ec8ead224a449e79e80cf1c5944963b9870d0ffe13243204ead875e089c85c8ead10c5448e1b48dd4a24313bc890899105e625e2890c2eb09de13d427988d30eee25e4184830512be26ec0e5911f87320b8288ec221069d446e17587a0a2331e043c1897ea22f0d2c8665115a22a17b42f7886ca22b1a6c35082690dea) (q (ReplayFast.packedGroup 6 0x16dc81b517b8bbe07348c551758bbe18e4320865f03b945ae76a87a69d8f179c3818b388f1714d429b843701a23cf23c4c7870f1a0b744d191330e1e1e244ce8d7d13421e2c3598ec68f170b743c68787134635f4899870f0f1636744c9899513421d546dd4ec78d6a265a5c0cbc91335247e3598dba8f171e1c3c682dd134644cc3878789133a35f41be826b074e263c48f8959085e19043b98b810f16265248fc26b0f0e1e3416e89a322661c3c42b8d7c91cf177c32f863a90af10bc8b5478b879a24f40668f6e8f131e1c3c682dd134635f489986f90f12263c4028b3d0ff2454c1d390368f131e1c3c682dd134644cc37c8d7d0eaa1e2448f878b0b5a215c4ca899304ca268476388e71b753b1e2c182dd0f1a265c89985e71d8d1e2e48f87870f1a0b744d191330df21e2c8ba85eb22f5464e13581dca2f7077413587fea2eb1e3416e8d7d0f0e268c89986f91f1d239e352869d1d611e2e3c682dd22661e1c4d19175123e239c6be86f90cca07348bd878b17023db431c517b923e0b7489981cd03a219948ba88e71afa01948bf8b8b0ee646d28bac91f05ba1e343c48997226635f43c389a30caa25640e8904690af16dc42b504798662b842db85b51e793b6633190469d8f30244cd4b818bd617a4464491f8f1a0b74899878713461be448f8a3f8cc618fa518c0cd014d247e16e8d7d085e44ca473c78d05ba28c242bc5b500c91e2e27d80d7170214da3c4c2dd1afa44cc3c3878d134618a637c86b485bb1e2c3af82dd11ce18a44bc87890df228fc44a89bb1d8e27744e8885713a6196431d863903b613248be85b3139e160c64848578f1618a44bc82dd0f12239c37c88951376215c4af891f13b93b1e3c5862912f2215c4af88e70bbe274c0d386550bce275c3b087550bf21aac4ee4a3f85ba239c3c486f90f1618a442b895f12f21fdc40289dd137628fc2f385df13ae274c32a86ab1e6128fe3c5862905ba239c3c486f922be269c4ee885712be25e41848a3f1c3a274a51fc8e705ba1e2437c87ff076a0edc51f4d3f8bbe28fa3c4c6290f16276469f878913a61acc4ee478991ce177c3c4865d0c7607647634d3f8f16215c314895f13b2195c473897906121d843aa87a70a7e001c89f8d3f13a51e26314878b13b20b7447387891db2215c4af865712f20c243d3853f000e44fc6b389d2a27f177c32e90ca9d8f239c2ef865d1d8d3e8e0b382a906ae37a411f82309d8f215c20c8f1c8c53239c42b82dd0f1a18a2702c9630cae27da314c6290b6e16d470287f30fde2bfc67f877505b12bfe2db85b51d8e076c57f877505563db43204aff83b60ba457f853317a53b1e156800b03b64302702c6290b6a16dc70280d9055a002c1da90f69c0b18a42da85b71d8e1fe47d183af076a0e9485591bd21a2381416c88ff0bbe22444374ec78c5216d42db870f0df21fd47638cff1c0a210c6cb80170eee3eec1848b811d1518a68ba86290fee1be489f51758022464c8ba83b5076e45fa8bad193055a1ffc31b90c08c5318a43ff90b91ed631847b6853d22c21ddc01a82e88c530ed41db87f11c0a45fc314806f0bd246bc16f86408c530014314513f967a2e8c3fd91bd1dae0df41d783b5076e42ac8688e05001623fc4368361002d239e3c4913f141a239c3c589d510ae0b743cd91750ffe1fec38086ff100a24ac06d8f2f06623aa28bac8e722f545ce155806aa27f1e244c0885712ce195c47383090f1627544f98f710f4d41362a490ca9ee314fc2a3913f1ee1239e3c4898110ae259c184878b13aa0b743af85950b6e16d42d689f312562794508858311ce252c8268c91138541360698583130245548d948e78a8e172c2e487a702ea13443218657138628343808805050e1d4242bc2dd0f121e2c3b2875510ae26044ea800722ea45cc2ca85b70b6a16b44f9892b076a073c8d18871055643ec5e782e105d2252c4e182eb0a5e1de40cd904d135e0d6c61b858111cd46ee3aa875f06d22ba28b9d1750f161e2442b800713aa0b7479791bb0a9242cc29a853701b60364495917310e20aac3bc87ff237206441318441087e083a8ddc85722f71e243c589d51e5e252c16e83a513860ebc4d7837d22f62602859c549216545d63c488570f1627544c082dd22ea0df41d783b5074a26bc76389c31e5e252c8bdcf7913e545d63c4885705ba1e2c4ea9175138646dc009800722f63b1c5c6852f081646e28bdc78910ae1e2c4ea91bb0a9233428bac3c510ae1e2416e878b13aa46dc4a591bb0026001c3cd8a1122ea16542d689f322f627928bac53d0ffe1fec06d9175102146fe0e782e8a37b0ed41db800ea3771e2442b878b084e27528dcc5151c8a02da8dbc0d31e5e0c6c76388a1839e0b9a42bc2dd0f1646dc42b88a1055a0aac60c88d281ef145c07b850e983319ac2148a6291431e2c16e91b710ae074c5e789bb1142179c2ef89d71832274a8b2c66b221130663c581ab13b922863c5916490af074c42b888d114217ac70283b50e1e31843208533217122860e98857111a2bfc1da83a522fe306445086410c7e1dcc2f4916f0c8614e4467853f060a1e9a450c3b522fe3dac3fa84ef0a79215e0e98775055a0aac7b686410e1e0aac15687770eea074c320870d1ed6228457591610a7a14e4467885700d616542a69027103e45ec6de51b783a6) (ReplayFast.packedGroup 6 0x16ac007800b1d154a8e21f840b15ae036403652a19366021c4c2529fa41e492294ec09d01bd4a6e3cf8d0113914a664da8087130d4a5e4ad8c9b12e94a5650c86e714214a4e6de88b910de1aac3c08e74a52348ac910528f936e371650389cb1b8a2622946c9ad136a29044d9528b8f1a059491584f124411d1e3a3867d100a06dc944c373049d4a1e0db824ea50b3a2c73752838016005a940c8c1117221bc5f58016a4ff36f493ec8b910de1aac73b4a77838229da51dca3b133e0bb44e44a3b945e28ea93dc5b10aee49e627e84ff00dd488e911926d85ba49b4512527785ba283c3c78a24a4eb281c50c9273943e25bc938cd67131149be0cf820a9b3f28946cf898aa4570264915526d8f22276a935c3fb0ef11f3e74889b70f9e2862934ce550fb1499e038807524b214bc2e05253a236082a928c3f31439493e91c9200a39b0b7424843d587aa496c0069251249e494c8e6524f8bca183492751cda4a20f5492d800d076213c42ed85770b2a0abc1d5837d080e2aac931920d0c8649843f491cca4cb27041b4897ea4c748d44d18797142549863f48a26a4a30f5492d92510019497692e925f8ef61e0c4c3525d94461dfc4c4525b82da0594557525987420b5440687b69b3f0b745048a211b3e268a92bc7850bf9491e72a9247140d495616e8793133d494692892538bde48da928c07109e200443c6922b2441493e157826b249b089c0ce524b87620ecc0065249a41a1fa473d524794321a9c50f5245a2621e82921c9ff1802280273dce7b144d48368e4920ca483257c67089baa47f023c79989b4a47b48e491dce6b0f9626da91cc7e90fce0f6436f91f0a46f09bc133869ca41b483451352358f1e1e4c4cc5203a4062892553ca07143e2a9c50c523382da05942bd5231876e0ed400643d587aa114c03984f100223f1c9158512a45f00044ad8c9b13592f4691689b7140e2f444c4522da232023c4dc89ad135e0fcc4d9522b827a04ba640c5e5190148a651189b713120b74913c77f011d489616e879ea4471fa4900522188a6144a447c88f0c81487e4b389af13860f244c0521d84ea1b6c90dc6a90e4146ae4f989af138646ac4c04aa985ba2aa44ed5163874a458a90cc4f70a69485e27b921588a6308621f853495530b743ca8a0e87ab0abc2788aa907aa19e461052139436289c62d8a08a413477c88c85fd18b6260c0d38968a39b446473d4d379a6e479c4ef4c2187aa0df432191cd241216542d584c5174248049068c210cca479c3f452118f3e483e3bd920e98433f1c19f9209098a2e8432183d5239a16ac900920d097e13342ca834b09e20df461083991afe1fa2907c77d140d48363df87c71431308603a8643163e198c6104c258f023092904c3d51f8e0cfc8e68125069613c4321857708ea120c331867d2411482e51289711412326c4c5520980b642cc610c2af06fa48241468c21049d482690091e724063b5c9038e2b14561e143d05207a3f6480a902ca1918022842901ca171802283a900ca25144e3afc842c2dd210947fe2fe8a049adf35bc50b51fd94021b9c4ff51cd9f8e049427880730b624734261845308ae19f429a83af073e0604289832b185a3c928fdced70f4d3abe3bd8eaea3f32b0c4e551cd8b6247328fbca2514120b7469a4b1f8522202c3a743d5855e2c7c2788fc7067e04941a5801123ee16ac22984570cfe105428983d500b547de1578b1f09e23f1c19f8125069600442bb84750986016c89c845308ae19fc28983d598420f5262fca07142225bc62f8988a3e70f648f991f5944e27742ce89faa3e747bc8f883f323b347644e951f193e616744ea51ef92e2282450991ed99ba262a1ecca2113b216744fb43d580ea01cc127829707aa0f641cc8c2d016d47ae5108a0d17fa28528f4c1e30339479e3c78d7aa3bf350450085d913fd47765138a1917fa28428e4c7bf0f82286a58fc2af163e17946554d378f2a35ea58fcd3709e23f1c1a5833f23be130c2b98475024a016c229853509060abc1be864315561a040d6824f04e60a248e48b1f14ea262258fc2dd2232477451089d913ee167458f51e5940e26244b791e385ba326a8f0c9db0b3a27e28efcfc7067e04941a584f11a6e101c5d085770b56105402d914d06fa0abc2ca8643163e2aac34081ad049e09cc144911923920b748eec79f0f4238ac75f8a2b060a0fcc4e151db9456281275fc9fd1d7e28928ecc59d13e1475e0cb8778963f288486b8b1f13b147562f5892ea29b287c5118a1917d6281a69bcd370ce616c469b839f055e00447e384f106960cfc09285770ef211d426381910fee19fc8a651d3a3a61e643cb89d4a3a726443ca89989a6f34dc2d884f10aee131c3fb51d19d1e267c4a88c4d13b5473e16e899f0f32276a8e5d1cb130d4736278857694eb0b7450f89cb14ea281a8e5c2dd12e626144bf8a2f148147265078a17140a287451186db1989471e0038a34a38b0bac17982e5206d2206440886ea387016c23e8e98a38305a40b18356a37b058c04e80e4a36b015c02c8378a3671e0c04751af85ba191c84a51a38cde2d22674c4fd19d14666325861ea31700348cc51338d66330255ac28f0cca084a3c6c4f11f8e176c2be47878efe2ad216ec2dd0f1a1e1a6bec6f50dee3cf23c4c7030ffd1e1e6be8787134644cc3c48c330b6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x267a439c37d076e0ed491881811b7a002c868881f1592365c47f92930f8a21cc1ae830f205e30da5f5c39507aa10fc90b816d0ad216ac9708f3d15ad0e561ea8581072a3a3c9448e8f17d605b41ea83950a0e13c421f85810b5614e479e930324ce19fc33392631a454c0e33c8e8f87aa1f3c2c084071d1e4c0697b92470fae4532747c643080e0df41ca8beb0b2a4bdc3318e8ea5f30efc40591a184de46825f5c39507aa141c278843f0b0214d45f592898cfe199c69b8d23a5521f3c04789b1135a348c4db4beb87aa10fc2788507072a14d43e7837d080e190c97b926d2512493c5f5866b011d4a261ca83d5087e13c428385350c8619f4660d26d25ee023c4d889ad136e26d482c86ab0bae3302924ce2d1a690e561ea91010a0e14342c884f10b02101c321839502da1fcc3fa85ad0b6210fc033844f24924a2497c800f001636f4006886f0cf24bfe6588016a5f31edc1338261076a0e9c3a781810816491c3e784570cfe199c97c85f10322093c1ac87dd25fb26dc4d089cb142223dc4b752f98ef24bf404f92f8a5fb039497cc10d06514a262d885ad0fea1fcc0b692f725124bce6de927d801e0034005927ca51309841da874f239e28aa924c5d30c82477a1cac4f107aa0e5400983f715310e5627892ed07aa4404283850d0b22101c22b843f089e492497983950cf219fc333928910061fdc263857f18c604ba944c3b9052e4a6c3bc85f103360644944529b85560ab40374395a432190c94d83a5239e4be451585d323be1c3433583949457491c97b92230f3e17dc51552fb93f615044ee4395911e0e5297cc8050dfe237a94dc3b903024b94949929b22c61c342638c3915314a6e97b86430cc64a6a97bd20f25eb28143c08a22a5372aa4716879f140a26d450b8a230d564a6a979d2ed0bb64bc60058a98a5db01cc0b285db0afd4b961db83a503021de494982ab055a2d944398e2d11a6232c46091191e9949261ea859109e201d4038826f074e176c2bf812f0fee318c33386631021488e5028a2319622872747d27724912a662bf85fd8282059409743d586fa0f549118e8f0bfa181491b841309e2496c54c92ed25aa01bc46588bd0f7e4b74336865b0e324b9434e4a9989e24bb43fa8a990d394bb62788aaf06922d8a972c34716c547be17c8b508bfb4b9492d8e8f0bfa47bc96a84f107aa0df4229840b25da234c45e879111962ca63df8b28a5db4b5474552e5a4b63a3c2fe91ef25aa488c1ea8407075e1fd42d685b1206e293421f806717d224ac43785d50c8636f43c092e5118219e497952e591a61e64321929ea3df17f492d84f11d1e488c1ea807507620eac9768453087e444428990e715ae1702779d1ef144117f692d8e8f24460f546748a9f228e01b4437806f006600dc11284531b7a14ec46985fd117a1e44779869d0bce24ac1f980170cf24b945644ef3917a01b40378dbd06fa1b6497845fd87aa488c7478a9f19d201b4037925b155e0cfc6de803708a6451c112803509e215dc203864317d224ac2ea92f50d261fdc3c086431de617f4359819f2296005a97acce900da496c0378035006e2fa449585d50f02101c34e86f325e741e400b52f1a5de37dc56452ef8cf2199c38c52ed84de29340364e8f88323a3a96ec00b15920b7496e52eb89ee4a92973c4ff1c1a002a948c16500d613fc2bc4e8f9d1e496c27892e325ce002c9488fc6a5cf3a3c1ea925b25ce13c4229840b254a39ba973ce8f2446496c2788a6925ce36f2974ce390f3d4b9e1ea922324b63a3c2788a69001e002c4378067006e2fa44958f3d15d645f43ca90d125c61fcc22992e5118219fc3db886d05d6387442152e5801e002c3218e391a694b8e27892910af13a3e1ea922324b613c4203807504de48dc9708a4d0ba611f40368453087e144c9158097155e2b5c74785c0a587281451292519446494450751ff932e0bfc4a44e8f89e2444413082670c860ed41d392c3033e06dc33f925d1c5a3a3c8ff52e184de3b3486752df882e016a96ecb2911794b6e3cb8a76a5b31fa445e52d7953e4ae42bb52d58016131463dc4ff18f5488e20c9222a32b26d450b919514454b4e9658a2525621e82968d27724714b3e50c89a114223c544b752cd9e66480a82fc9af20be256a965c2dd24aa2892666c9b5144a33344b64f919f22262a8caca1d232a261a964c9b7144e288c4b782dd19994b1e4fb89f313ea265453b8962a58b26d44c3829d066d4b0e0598373049e016a960c9891ef2254a95fc2dd0f410f361e68a1ea57b286c3548a208ba30a742e852bb9a6e48e2949c10d05aa0452945ca270f1e2842935c0750771488e1ea837d09e2496c945878d025a0d2495c857724460e6c1cc839f252649ac7375293a41a16542d5918b206e1e4c3f4522389e24a2c1ea878d025a4ae42bb834924b6101c321922325260f0403683fb19554a4e32183b124f6003c949529f9c724842911c3ab075e13c4911877907f639bc2a58e8aa44748342ca837d080e488c2ca837d0b562b2416e929ea573176c1fb806ea56f023c954d1192551416682c8974a49f34dc9274beb936226b44da8beb13654ad692e808ea16342c44c052b3934226244ee8c4d12a54ac64d182f313154abe7e089dca55b1aac04352ab860e3872954ca070f0a262258ec2dd16394a9e4038ae2a54b) (ReplayFast.packedGroup 6 0xdbc1cc84f10b020df46cf8225262a17bc3ba86311d15367e97b920d248e367c3eb92049e9b44042c884f10b020df47a691cb262a17bc3ba920324a20f040b4812b25e149461be8581239649dc97b807104de3b3403681810ade029c0718df105d64b4c3d09250a4074404278932304de3b342b48cd0a3974bdc90692472406472c3eb8a749e9b49dc97b859109e20eb41d592a503024a4c7168f4d0f3e49469288a049e9b38b451289cd13be3d344aa524fa41a493a013c4191fea0e54966839925960f54880839d0736009c2c084070d024cbc9808dfd1c124c2a997cc3315c24cb62d58f3ca59b106496652ed82da4bb2995c77905620abc74552cd87aa0e547fa858108a6009c96684f1080e1a0498085e7009e0f043bc82b1055e01aa980d20d26014b3627882a9259a4ca63028778a59b0aa41d584070c8610fc340932324da1de42e985e71455009e20c8026a40330048f8402787aa3fd4880839506fa190c331802707360e741cc836f051a480269ac86f1a6a2302900d201044a38249435201a4ee4bdc966402787aa198c2278457087e3fd4880850d0b2213c422983950c86202c8d09323004e0f040b4812b02da4bb4903877924024c9e15781b6a40f1dd42f792f0a40308943bc869d0e6a0cea013c37d075a0aa40c09293066238b490082251c12009c1728f3d1afa120c34f5201a40e4802991d2a5078205a40b6853aa54b0eb490c85ab001a4a927fac4191fe94c8650b8a1d1792288a98dc5ad262e204c3fb52e18c863cca7fac3d5072a0e7c2c883b303020ebc1d891010a1a13c42298581080e190c21f92f708ae113c98b92e126364c8433581ad04124c8c08a93251c5a409c005917d108640dc1788ff4a6434c8449781b6a5c30ebc98b91cf25ee0ecc1cf83b10c864b8498d93210cd64c8c704932500163cf4086924511814c962d887091bf14c863ba85d3239e190c3408a9314554c6e97b86430cc619f462f832b022a395c716931b044a3824379869f0906002c4958d97263f2d4446052e1a5ee0ecc1cf83af0762190c98f93210cd64c8c1128e090d3a1c24005917d11fe207c79e88c10a8204349705323a39e477c5155321873e0ec414b833b0ef14c7e32186630cfa317c19581151c5a4c6c112931d8de61a7298dd1cf2422285c4e49319930e1f0464853178b5a486298ad237044a1a7435084830e314c4e90e8a22a6230d2c2bf530fa4ee285c4b68a0f143a29dc4cf530d93361aa44ce521d942e25b45078a1d243a2722983c6db18510cee1a3833b049d4c162b4869b099a1c6297fcc53134d4be64da8bcd130d4b961598d07161a002a970cf4d204d2a6627e8a98a4b30bf45a84a998026121454c439588320e52924cbcd20e341c44c24f95979226c2757c9a7017e24fa5f5c26f0fed21ce0ce806c892b272c5088a1f078743fc4c4439587aa0e5424a816d0ad24b841e18a4d099a003a1e1c39507aa12542b492e102da440470485070a1a16442b5856717d61604203864308ae113c4398eaf0b820f0c7378dfd099a4a6c69b869f014e2cd411d82d505be082c5e84eaf82da1fd42d88cbb001636f42e992ff10dd21ce0b68e090c8619e4331867d25ee2aa443985c1078639bc94d80a7011e032c4d69249136921ce0b687f30fea16c446f8873077112565f5839507aa10fc203845308ae113c27885910a1a4404205849525f23e546bf8eaf0cfe199c5e850e1811e48b44db4eaf9afe190c97b8eaf02d2057c0868e2d24b219ac8705259a5ee35fc3cf923d940a283c2ea92229d5f0df432183c3246e174c2f392231afe3abc8fbca0713f627742a08d349d5f35fc7358eaf24723afa7cad2e51f2a19fc3338d3723ee09bc97783bf1c12120c94d8319004e15fc7e682e4a3ef37e477d91f7245a36f28fbd23725c201b492c93069f2b4bdc93688090c863e5413783bf1c1247dc0058dfd09061a042bf8289062a3f3408885dd1c5a0fbc11f86a10ba61e7c91151f7a4da2304437930511953826111800d0bde38227cad26d06fa190c6fc930d00ce0e847ca8181252638b491e91f6a5f3440427886430cf219f497b92f924da48fa870c08f135a269c87089b4a5f34bdc93693110dee1bd497c83a3261d4be697c92e59f6a4b92988cdf91df64b9497c83a1261f023c86852e582d205940359267855a029a24ac3d5072a102c880850d089e115c2298beb087e101c321849524ce0ea41d283a7261e199c9728709001a4a22987d1cf261a1c24006930aa61b37e477d930b9b7a002c460930990de4c1600b8e391845499e880859109e2499c982867f0cce160497e8c11179a416a983c7750ade029a982c58125ee20443fb826f077241140af810d1c5a4c144ee89cb14463d344a953059c5a4c144d389a5127e3d344da53058f8a1f6c981c36306ba25da978c0a700d5499e32183b7076a499c33392e50e1248c494452e59bf23bec944cdbd001624ac00b886f0baa32c2933c3b5076e458c97287090d264bc224ac3d5072a113c22b845317d610fc2c086f3149a164428691011bf2125490bc80511bd12563798abb25ee198c33e837d0c8621cc90b83b9208a057c08684951caf3b5c72b89c8892b2aa424a52178de6099c13092370e9e17bc3a34e8f96a2256a691ca1114462d444b74c37935a2c444e044958f4226d44b68a0f092a)) (q (ReplayFast.packedGroup 6 0x4c8c05b80f526a306b4105534fa53e485c9a74881801622029a7c055043e1a74136934b00da02c499ad3350f4122066de892b001a22048c5533b843e4d3c036507ba53e016c05a81490166050c83d529f8bde4c8a83dd07b00da4a7c15590e70a714a7e90b929ea0f7003483d529f80da4c7c13183eb248948f664a85fb0cd61d1c21f906d0b66113c99292f7080e190c91e93510eea4a7c880934320dd4a7e32184070e8e32542fd866b08a641b421f844f264a4c5c91e93510eea105455485b30a264cec04d805b2686003494f50798baa41e29a8cc950bf619ac321845320da10fc2279325262e2aa42d99351220232ac2b485ef26a6002c94f53538e163b329a8c643192a17ec3358453087e113c992931720da16cc20a8aa925ee144c99d805b0f3e38b48888e390bde44840d6800d269f07240ce506f801641ba99dcaa9247302d4928506f9b7a24ac006886f002e1acc882506d8e8e32542fd866b20da105421f845708a6009c321906f0b2214348808cd124ee4b0c8648e6b10124bdc9088ebf1c5a38ac3d0923905d60bcc18281111be24cec7e6815d051215fc1f3848304923cf410581cf269b26542a08990a19326dc50f89dd142227ec51387cb21914d2e0d6819ca693403c0888321030141be2bb84830a264b8c83792c980e21c62836c747192a17ec335844f087e115c2298027080e190c98b906d0b224b2488053478fc21f6c3e28ffca68b26cc5e68984a6871c2c10f869ca5934c943ff870b259217bc349857f240604a403552c98ff620443ff870b247a2aa4992877926824b24035809f014605bc0bd9250a6830a240cc81ad032a093c1ef820aa2e70ab48b952c99e7a346c006888525c946263598086a0db15e42fd874708a6115c013851325c6058c0ad87fb1e4a41b440845fb992a1d1c01384070d02114c21f91890bf64a7694e87888bf7190c93692f70bf64b2294ec5e71bfa00842d987ef17d21a7413282d88bf7023c4d690591ffa17ea8c4c5e71bfa14d457085af1e7a462434e8641043e2d2a64ac4f11929001600281cf05c20ba418d929c9c131ffc9988576992b1d1c3e792f7080e190c64a8e0908a639ec7fa843f05ba19ac8ef833b14561f942ca9218a67f190c908533d932e0fcc4ce533b93864a944e5933987e6271a99bc28307cd4cd61758ea522620a0c1f65333810e25f2944c33b0fc938262038643087e114c335931723be2aa45154c95a5ee1d1c20386431c123fd416e808f259226b44d88c95136541c6838878d2512144a998c4c70bb538263a3843f08a6101c32193171fea0b7451585d30ef2382497b8f32a65f26941c3898c8e8f13c4331867d0e8e190c93b92f7011e26d44ad89b712ea26e4996c30911ad4c8e29c80971d154c7e2f791210d394c2e2f782230d41395e11c847d00e24c04557816b014e395c58f5301823e04a472b805a980b27344dd89bf24763012978d3011b79485e29c877901b217bc0194cc18aee4a242be474799821bcc3a39101089e485c6608747087e113c99280270cc61bcc8808efb0cfa4bdc9788d23261616cc2b48ecd26014c2e0138742a603002c6cb90d11592210c437930317bd4bc637992f10e8616cc2b48ecd00091d1e66086f3004e1d1c8f7c8050ff141be2bc92e30e26026472bcefb00d51d1e229906f0cfa330433186f325ee1d1c3ba869d0332144c04d8871119e21b446091ef11911d1e0138cc10e8616cc37987f90cfa198c97b906f08a61de42f787470a2602d40598e5710e24c7c436506f998219f4379889520de4bc615582ad16ca2264465886d10de21741ae8bdf118141be0138cc10e8616cc37987f9112a114c33e8a690ef217bc8378747882a144c02d922b0afa1a643a3506f8a2602d4059833125e135366a6906e998313c466052f185c60b8401981d51e794a260b3922aa47f281488dca1718b6288a6b2c1db05d10016005800500ca0ba2660d28925ee3594013864308a610fc331867d24ee48fc660927725ee446c6664cc199824b362d585af0a72335479e88331d15446e93b92f722354ab65178a3b12e54a964d6838113814a2633e843f08a635943219219198149fe4db8381139549467169210a49f26c41c089c4a447069c4c45209850e1d3a902c5b10b664bdc9795203801604ba691ca2312de268417e8d22a0e315dc97180730bb535963318453087e4c5c55486431aca198c321867d08a610fc98b8407155241c490491daa0e348249088a049c134bdc94d82ab055a01b4035927e9acb47dc5114b57a55a261a1eacc370fb630246b243958fce0cee19d86df0dba282a19dca0d0dce2852013c40b004d03be993833a804f009c077907107aa009c33c839506fa101c321843f09e24404227867f0cce089470493150bde2d5c2b491391a6e317c77987bf24712d5e34f826f25de13345ab806e9c130ec41d993251c124a22838c02720e203be302860d01dd472e2789139265a14e2838c3d5004e19e41ca8581080e19fc33392472552472c1cf8c5f0fae41c43e08cb51389472e92392a9241a1f5c62f40278816009a7faca05142e175c9114f4d932e0bcc4bf4d9f844a1a82013c41907aa3fd4013867d101244042868453072a0df4321843f08ae19ac7a6839d07320dbc1448d9f249e089498a824f0eea08241aa83ef237a04446a94d9fa202) (ReplayFast.packedGroup 6 0x2e142789145044a181434e860d24ba2a7c6fe802727a20d3c12782af05521cd48f653d1970a17ec2788ab116c5475e24888c0a29b4d743d0511b839209c25cdc9670dce25a25c2d14d0cfa475c9e885fb09e24f647a3857d024a37f45c282af004e190c9ab92772552101c9eb8b9b27aa446a9ebcf470afa04941b793d6a7b345346fe91d724ee17ec5c282af27a213c40138643279e19f4110834f06de4aa42489252a7ab4aa42485253930e285c51189c9035628128a6c5fb09e2009c6fe93d1170a475c9298f470afa04941578407255248348a6926906b24d5e1a7822127ad494e15793cf04420d3c12292c30d0206b422b92770c864aa43bc819724a5475e9ea85fb09e22e149e880270c86113c9ec9357024a0abc20392050e02089c1a7920906f60a048eb8270a4131c044029208a7b313c40138e08a7ab17ec2788b8527a237f401386430d02114c22b843f262e4f529ebc41500b54f569ab812b155238242d8800d0392049420392a9082a016c0d6827d04160bac3d0923ea7a74a043d053d189e217ec302892f17094f3e2bb85790932049402d53cb93360e1c4e2531389224c4a5c2c5fb09e24b5c7a38c7b11820b74013889925021dfc5c25281806600d417582f305ce23226fec5fb004e4a046fe804f27960abc116800d279b04ac1ab53cba5024a742f384f10bf6190c33593c91182226445e886d0efe0c246bb53c985621de29e3c2dd1e414a76013843f25394a06331865d09e217ec3c6812d23aa4a029e2c4c9099a1902940c40725014f0e15793c18bd649340eb800ca77f08840ce53bd9e6623029ddc29b1ad147164608899006a00cc036886f00de01ac00b91c51481488e911896ea773326c4c450f3a1e626729dbc9c3070e26629dac7c11386448c50653b3845a0d5a921c99713820e1c92153b193821aac4e24b9b940a25945cd89c0a75f2304036806f00d641ba926d24d00194eb65d0806f27131a6c64a8718a3db23044368871002e21e44644f419e8226aa2fdc5fb0cce17ec33c91ec8b7b01d42de52cd89e2330428951ed89e24e2483885fb004e114c21f867f23da4aa48708d3724c6485418c92cca74301b4037806b110147b62fd867f08a641c49c4880d255243848f6928b0f1e1edc4d789ff12ce4e844c04b759422281c50f896f13421b7c5ba53ab87e626b29d4c1db05c14e9e738905ca3db28245138a13144247b44b853a58dbe18929cfd39f144d2ace4ab8ab312e54e7e4dc91b313154b3e9678a26a72713c4660878d0bb601cc915528f8b2a3a02838c5fb0cce009c2fd93890cf2114c21f867f251e4c5c652880301120bac18c92a920e216049c98a1112de27744c489a11fae254a9c9d3a31c66280c4b58e1d130941c63fd85b10b661fe427890710a264e4c660938d8d261de2947d3890bf619fc94785fb0cfe009c9c48679273e16049d192a927194e7e33f84530cf213c420390710a2633049cf93a3935a41644d78c4513654e7e9cf89ff12ce270c4918980a73f4e7c501896b138e22444c2539fa552190c9cf9079272d4e7e9cf809b055621bc714886d11324e861758e1ca73f1de434985ef0ff239c43d6905ca73b1acc9cdc7811a014e664b589c711d626729cbc965138223dc4cb539591ee40da9c9c4f10a26330404d90c905661c2c0065391852e093a9c7c9c306fe26629c6c7c527094e2e4488988a71319cc2fd4f419e82258a683c7770afa08e468353879cd61f6c98189b912ea344c4d253858fb64c0c4ba8c9113494e0e981930512e94e060678f3ca6ff0bac08952279372489c4c54f638f963ec47b187e4a6fb256c7908974a6f70b8407a82e8a6ef28944b8898b06122e1a927c7e926ee493a9bcc0651e7a0b9a9bbc6e726dd4dd65108a25142625c443c89a2a6e726cc0008984a6e302740194f779eee26e257cc4f715f14dbe4d7838113854db61c389a4a6d747845125369a2e61de297fca250ef6289a602cc05199e26dc97f89aaa6cf0e1c8174bdb89062f6a9b2c27f049d4d8e43888c110da49644645361a24221ca9afc033006a22125d7c483175d4d764c5830513993d8e7b189c6a6b709141bc48738d3a346c4398718a6b3346c17353578af215f42d885daa4a31ddc174806524a200d2677c9c319de259a9aac11f00b54d3e0058123266b4d0c02d530586d22692951c6f30ff917ee20c85faa53f0c14591c2dd164549463bb81d505d138560a48e14a47b05f4086523987ce0fac19085dca193176c99885b10ff941ee6838778a0db26d44b68a0f139223dc4cf4bd385b22f4c7124e71812e00ca2fdc4f10bf5325634d82690d411d1e179830b127917ee64a87470c8617ec335845320da48f493b92c31ce201cc03885af02d6059c38c907b1cde43243ba806924a1432693b92c3260a144c0589250a0f710542f78efb260a016c93b92c32472144a738c747192a17ec335845320da48f4203864320f639c42e084830d36174c3ba85ef1cde43242868cc0a19349dc96190c90b2a144c2b59211014e3afc71691db019632c494f507b8e8e32542fd866b20da48f4961927710124bdc83d529f933a2f0c4d9507b8cd616ac4408453087e105422b80270c8641ec2898591220215a42b5821f26161a8403692a30eea029c0669334a0f716ac440929f20f6015413e821f0d3a09b49a7809b0a72))) (q (q (ReplayFast.packedGroup 6 0x19f46b5928525d20d441a7812d044234d471c88c0a5d34bdc99382af056241e40378c5f00d649f2942cd6b044a36a40db9284a40b181428384f1082617ec92e9204a55b4404350856f27a24ab479f5285851a35ac1275205a5d20ac49944567a40a16b4302856b0ace009c2839101081617ec79f93d105624a129eaca1f0f02280a955c96b143e280c4d989852556253a9e9cd6b06a54816902866727a64f549eb860522024814013856b27b641c62059070a7b73cfc9e882b1081619fc85e886d002e232c4378cdd10e14f661f587ad07c94f563029101081618142b5802727a94f5e3399204a7ab17ec9e88f3f056239ba9e9c67924094ef65118a1718122812902c40b0c0a009c2fd93bd24ba15ac229856722024f4479f82b1080e190c9749204a7a30abc1108356a40b01b49029284a5d3190c99482af0552230474591cf25d14ef630280270bf615a49de877527834ecc35053bd8ad60d5c9d9c22522014d964db8a2713ba1e4404751cb8a96472a9b0c4cd0e2d49c69388a06a6af34dc94450799ad641e402d52ef936e4a2c0474c419c2a310296ac9b51446285c50289c90d56340294ec28f062a0f92927ce9d14452d5e4da8a23142e2d5c502521386620b8a8f6c28307ca080413851e9a49e1f9288ec36f20f144563f48ab1183a43ca83cc21d26c940064cf838713913f564e08835132d3f260d38c249cef073c1384dfd83ba4f12302c40b0c0930a625f84cd0e9d2e169ea923e9563271441a899a8f5713f411c8bdb192a003a306c2832235181630684f10bf6009c20387ab1cee0d645c285770af24b5c9e78ab10bb60d1455582490cf201d430292a90cfe317c704920d24d1181630286751bf92e162fd8e7709e21eac7a3857d068608e41ac860d004e30a45558b850b62003479493291f92101c33f8c5f0f82260c5058a0112d2337450a4fc99e524aa41ac84070cfe49a462f4f299002355a5c2c5fb09e2183473b87ab1e8e15f41a1802706b230a45558595080e190c5c29329241a484c19d87e525161e3c5058c5b13fd37f669291e898533d1c63d88b9113201bc46587c10f0637f433c8c2924d137f67a38fc91bf939de3d5860d09e217ec0138e7725ae4f3c157911c9cef101c7a38c7b047240042d88e77055e3ca40064e778c8622e444c88cb0f0619e400b86a91cee30a645c80170d5201b4321865b0cea21c438a886d0db61fe46148fd4a0033d1c2be81250cf237f415793569bfb3d1c63d84070c8622e444c88cb002e1e0c3548e7718f622f432186050cb619d46fe4fc98cc219ec3368c7b0c8617c445c88bd1bfb21c44368d251e2a23223d5c60d09e217ec01387ab1bfa2a7c2bb8579228a2ac4095834504923f249c687fe9f9319e424185fb1f9217bc9e093609f9319e4241806d25de1a7430290009bfb009c2fd9115170a1eac30684070c8637f494e887310e2005c44c88cb0ce61e0c83c886e9bfb009c2fd911509e237f47e48c7b23da40062f393a09f93009c2fd91150c1a13c42628d0b0cce0d043bc4dfd804e17ec88a860d09e2181432d8bdb06822d8a3d5c60d09e217ec0138da91bfa2a7c2bc9145006601b4035803100de00dc0928225069e2d6c154853d25de3f4c3fd8fc90f561eb461680b70a2537f65c280270bf636a43068dfd253a21cc43880171132232c3399000a3df0d34350500190de19fc72bccdd10d937f65c280270bf636a430684f11bfa395c63d857d2742179c613cc270d41395e2b983510cce0ac49d04dfd8ce618325c2c6790c1b2e146fe84f10bf6009c321860d0832445472b900123de342c63d88c1113221c400b92811bfd47be20391ed0932445492e8faf10e64eba800cdfd0832395c01385fb170a183488a8407200231ec46088990efe4eba800cb851bfa106472b80270bf6183488a84070ae60d4492e82b1275d395e33e9001004e17ec5c2860d222a37f42788643089e395a88acba10ae641ba72bce570eea342c63d88c1113200d401982e918aa2322685c7750ae6342a72bd1ed0932497472b86f30b5a21cc34e8aa923ae08941b8805a9caf49748f6857324ee4ab41ab822504561a5c02d83710292475c72b92d4a0032e142fd80271b5219f48004da9855e36a2800cdfd087e114c3068b8509e217ec013864324ba400437985ad10e62aa48f791d6a00349dc88a857306a2144c15893231cdd3ebe8f6857320de2f6c1a08357044a08ac02d81491f5e400496a4fafa4ee497446093d311310d06158834100da3eba99dd25d24ee4e242b98351056242f49e988c0a22b497463d8239222a23047908898a55b497415882a9277947b62be83450d4141be15793b2a00305ac05348738b660ac4096900925a918365c28dfd09e217ec0138407153e15dc2bc9145090604ac112925d0c1a400433e8873069e0abc460806d20dd21ce112812b153e2ac412491ed10e617bc9d051eda4ba04ac829906f159140063068b8524ba17ec2789145044a15e40958577090637f401386430d0231ac93b9001069e2d6c9938735049d400654f8ab106de09248eb85ef1d823a84006460d970a49742fd84f1228a089454f8dfd004e181430691ed0ce240041a7824f055e0aa414488c110e2005c9568a44a00315dc241857902564514112869d1a362a7c558836f26764d2c4678ac91256400442151ed8bf6) (ReplayFast.packedGroup 6 0x1b9c60387e5083a165499d532d92ca4cb44bf537792d24cb44c1537592ce260464d89fea677152490c531581b2109c01b52e98c861242970d0ff13154b660a48d62892b19dc24a92770c864dda8bbc57f02823e1a24ac67722ee288c24a9277136a43c44c352d1819600ca92cc96b24b228328bbc49524ee497433b808f0c8619dc9be514d8a7a111c29b508f92fa0bcc4ca471185f60b22301c309062624ea2b8c60b0681125632185710c0619bc38886c71f0e45dc09290dd211e0aa43528591092a289451192d9130d125693b925d092a453286ecd6b2351125692e8495024a1a9493b87bf25a216546db83550d224372968c1250af61a243488b5306fa4b428bbc5710e223e1c09286c90d8e1a9492e867722ee2894511898725c2427c8a25177a4ba45da8a2d25d24ee35ac8a2859521ba1a4424283550c620abc9b152e1944a4b6664589c8a1bb31ec2be877709fa0d541a8822d06fa437496c5145a28a15ec3bb869106a94b764c482f313411c462b8860b25ba190c301866f0cee1c44154839921f21b4c02b84a9093a31ec80a50f986de09041a74711a4ba1c44906927726ea4b8419d92e90da61274254931521f215da98ad25d09c63ccc5078a17130e4eec4cf52e9a4ba01641b78247048218c41a793d30eee0abc0958a5703c24ba41389204a62716045e452dd8cde19dc92e92770c864c4a8d4c2a9235140068008a24a4f744045574ac987660ebc1d8800b159147ce092837a95930ec41d98ac8a17b42f493d4ac9a4ba40dc4958ac924b2365a81ac5b1214d3ebe1d683ab00193ea6157835704e22ebe095800c8c630ac43184571804e190c33790350bc24b747d78fa9262a22f427f91f3175e15c491b816d23154c5627e93ae9f5f3ebc5d78571246e05b490252dd8bc20abc5d0822d274211f4241869d0362016c38c8125246e41ba7d7cfaf09fa13fc4604fafa75e47cc4604fa9a06a178433786431f522ebc9c484850ae20df491b816d001a36f43df92dc8ae32ebc9c484850ae615c42b4847d20de3ebc99d4fa9a4ba40d42f0866f24ee190c3d08fa909fa13fc9d684830aea4c549eb4fa9a4ba19bc93b86430f4240d42f08027275e47cc7d493d7036244048a253d791320c2433b886ca62b08b4837869d246e1c628f9c2b1025a4bcc54f857f262a48dc23e848300b647cc00553af890a101434d84cb27114e865d0822d033a120c34e826d0e3140d693b9035144a4bfc4c586430f420c2433b8970a723109c20250358cee40d2994ce710a294c9e27e85790aee049423c805aa61f15dc90ec5810fad40d692e866f241a49dc970921d0eea40d497990f98b2a4a2281ad03521f14bce0968853153d40d62f285e30eea159c00b8871006a21b417488792069487633792e1004e4874095861711de17ec1578356a5c30cec90692771c0d48769708643004e19bc90e81b5055e0044477834f06ae04fc80ac4f122024052956c96f1e42262290ec8ef24ba0cec906871124ee0164121824903624ba4511921d255a4f4c1a7812d0eee0aa44608a5703c209c400752e99c0e0d3c1548f3294af295c03752e1804e185a956c399261d17ee47785fb036947ce0b491f2a40b002c56451f38296029a82ac2a920a9347637b8d1c9b9348dc6e4507da0fa06d28e2c4830dea1a6a3d3c79f0f4e1dec4b7831312a545de93b92e090a73cfc880427b905e214c13d50bd88fe01ba838c47f001d414e5118ff5939232444c34e7f942225bc51189cb1caf0c3c5a8460584920dea2fdc24906a5159e2f185e50065009e1a08667004e0d042b386050f121ffc998870d2172395c2fd92f7080e190c278857f02564bca73dc4fd001e04ac2bf46058bf6181421f83410ace009c32184f10a0e440429a926d1cfe0fdc2b78f3f25d219ac3ba8e7a9cff13c41a085670c0a395c21f85070a6a49b488084070afe04b473f8ff50eea0fec2f591c49feb49b497b86431a4a367c7fa866b1e6539fe33183409cf708949564e578cba0d02613c9c906d2261a610ce7f1eed28ae4af89d513ae26440e08d60889f0b745078797133d0d061a090711456159c3029177087e0d0401387fb10061d0c88084f10b02101c227840b0cfe3084096856f184e491c72b87790be208841a7835925521f8462f4e57a64e0abc1a1834d00da4e42613c12b025a414c9928c272616365c6de892b1086390466e886e98434f4479f90bd0562317c43780171cae21c21a0c3410bf7102c2fd43419456159c3029177087e44e46108027080e190c9548341241a39ec33f91f326ad0d068808341044a29c28bbc6731455308633c8a2b8c0a44042788567094a009c2038a2b08324bdc610840b0bf64814974812d275e0abc110834f1ad645da902d2f7220248143ba85ef1e7e04b49d75205a20208946cf856f27a645da610c0271456159c3a14b858bb2188a515c6050a0e13c42b38027080e190c93b8b85083210fc20585fb0682477c29a8a2a868344041a087750bde3cfc09693a08683367c112856f09064f4479f834106a52e16302850709e2159c6108b84a3af1aac4e04d35806e00cc29d4b85881634d4302920524ee009c20386430bf619f48eb8b84a5d315fc9e88f3f05624ae28ebd2f724ee440411292ad0eea17bc79f812d23ad34d6205920524ee18148808591094a009c20386430bf6)) (q (ReplayFast.packedGroup 6 0x1eaa974c67d241e03bc974940b0de62014a018df9281a434c44a90350ff20e9ca04540d8de62014a018df911be137444a87f9074e003ca04540b99d603ba974d20f05ba4ba2a04c00b26c5501e6858742919f233c46554058b5a1fdaa01c3a90b661ff25dac4fd1769233e42e8b11119d50060668032a22f1fcc88b857ea7ff02d45c453eb844a4fac53888bca7fb33046b153fb8a264fdc90c53f99e4a144a9fbcf250f194fd64be854712754fce4ba830b127d4fae1128630a7d309940c981e4a5c304b40374c7189e2155c2874b8989e22e22456c249048a082a24ac8ad13850f0e270846081df1254077927725860f0c4fe898b18e2209c4aa4c718786190c93b849525ee03bc961868118e213c42ab921125a63afc79580d30b5616bc5c6918a9ee32a1c7374a3189e204b41588a3098e30f0c0778a21092a284c96192e113990f0e077849525863dc450189ff140e1b7c3df83c323b231c21e1c4951ee20f0c07792c325ee1a0493b864309ee48443d0853f1c9e3d3401e93e89ee303bc24a92c324ee190c7b893eb24224fc41f993dd0a8227ea9f8c9f30a8227529f5c9f713b24f9e2a092109ee303bc1e1849525864bdc34092770c864fac7b893e6a7df27ec2a38952a7db27cc2a3894a9ee349dc24a80ef0d024bdc96183c327d6190c2a88f7113121e8417989a10126034c2d585af171a36f27b8c3f313e6260490887a105e626647b880d30b5616bc5c6892aa7d727dc4c293eb104e253a9f5c4f70c86154401e87a105e626749f4c09301a6310c0b085ab0a722e340058427001a00da9f3d3e707e64f964f993e512954f9e4fd895327cb151c90853e387e627da9f0c87504154f7e116819c878703bc24a92c325ee49dc1e18a0313fe4f7c4e043c38c860f0c4e187a1115b0c144c043c3915a0f0c50f48ad8c860fcc45689c687870f0c4e553dfa1fe25fa456c8ad13094f764ec83f313b9482e5de897081df03bc24a92770cfa482a9edc30b12a94efe15793bea7af379c6fc53c9855e0d529ddcbbd141d4516092857d098a45127a9c16d1ea545168a28350a773099c1a853af9e4a358a40fc00f103d3b366f386f71d994eb661c93c8a6bf0c545a18cd526bd4e864d3829d12f14e464d5829d12f92d0e1558b42a3373b04278919b11821b146f3848522023d6a342c68512e94dde154839906cf35ac9ba436586ca0d9a077c67d01dd4cee04389b4a6231a940434a31816228c2979c5890d7a2ffa96cc6ef212a095c3f34f2d9e5a15fa90cc4f10a1d0d9635f83651b9947860378488a38b14448a3c53f242137e62f791c51bf20032869c0150bda434a6fcc6f7263d37a60d68223049d35f62f68485150d2c7e23e8ba0868317b424291c51a3a39ea077c34101de1a944b68495140a2c7c50740ef868249dc51180ef0c8635f450b8a0f0f7e4cec8f04d7d941e285c3739076963f2ef44c340ef8682125497b9277199a2c7c93b849506824bdc4b68a05130e069c6fc8a230f7e009c0774b1f892a0d0497b896d140a261c0d38a23004e27246138891228e26d41548d7d243216f458f85c102da04ac6f48f3f22024b641bd4b1f9016120c37a84dd18521a7c11d8b1ea4330aa42789219250a466c37a86f7240a4a5e09592879e7e49ea8cdcec1118217b48cd5219875a0eac90284830dea4c4434f4d7d89e215246be85af0b56481437b822b1a3a0eac685869e9bf31cd42788a23004e1654047936b136a15246fc8d7d243235ac8a28da9250d48664c38c27228d35f68a680db1afa4862943c4f70a3a230409682b125e62c3c1ab85af0456002a760c5ef055e3b02942c2b125e5451e4e48abd133d45161cd839d240937e637a84dd085637e284cc3ad07564812796cba1025a23021a0c4950682259493b864325ee3c844bf4e6fa202451a28ec5ed090a4e421a0c51d0e6a0d043628de70efa49dc04791010c864a5c248812506e246a48a24341a4ee0d043df93b912dd0d063219277092a14741a080271e5a1df4737808f12b603be3f287e90db20df40774e6f8c8649dc796877d011e1e7c3d08f330612180c7158c9b80a625d2077c7351ad64dd407792851b521dd415880ad228e1a6c2428e6e97f7151c47c43418c8649dc3be851d0e6a0d0464d47358d8611f426f84150b1e12aa1a0c51d0b2a1df439a86c5220249ec38985d50682358a39ac4950a3a165493b873524761efc4b78ce113964a1c37a86f71b7a0e74095928524f51cd62ca877d24ee190c39a89630b3a257c5fd89391e5e3cca796c77d09211cd624a851d0efa49dc3218ce10f420bac17e830906263cb484c8d6b250e1b6439987350fce0df41f352879ad616540779147051a089477d928681df35ac8809377250a0a340775377a20208949bb869ea6fb002c6cb44af895e187a9bbc56f06a90d9e1b38f0089b3219426c537586a20d3c092932c9937326c4b34f2d8b2a26fc4c789410b3a3cb44dd4bb58bda2ed290cc4f7243214dc215842701b24c7c69a41bf837e1bbc84a532d844a016a311c02f005a188a956c47d09550d06321840718ae0d0264dc5950f3e1e8429f82fd062626644a5809323e12b061be8ac090bf358c2ab8f248a3b125493b864325ee4ab424a86430a3a4dda00fc85f003d147693b9375241a49dc373932d2676301c90887e50a3a257c64d8978a677) (q (ReplayFast.packedGroup 6 0x19dc22c80ef0e161c242f085710c8613c492491771b2e27744fd8dbd0a821de48b9916a9b2f03bc101857108b219dc32187090e16365c3bd917709e217843bc9173183d45de27891770d923d44790c23d14e1365e3bd82dd0016365c7908842a49313c42a4914d121e14547228f3d01a2027c05b5177890a33a48bb90d2a2c713c48b1910124f6358c2bb847d0e25458e0d98f5088b3080c16e80ab01de190c72391631342287c5088459143219dc53b896e88b3080c2b885e122661164a0852218cee080a8fbd31f269e01b28b1c2030ef603bc0558e47228f190c33b8c1e9e6716047ca4c1f85ba3cca22cc4f1226628d45578459088e307a899c59122023e1c7a8823d0d39307e08f8f87183e4ab49804f95a4923e549a250ed89062a1a747ce8f135d391e8b187fe8f4343b43fd42039c8e080c97b82dd01de190c899914722a226843d091c585e626228a8c7fb04de4c6a8a3c4f113f60b7485993e6a267391c4fd820305ba03bc321940527cd391e07780ab04061fec3fb90ed04de4bdc321914722660edc723514789e21c2426387cf248e4c3a876c26f09ee48848a6881321da3cf283dc9ad06ba27021bbca8f047e0dda7e7c15f02d2044a54bc00b001a3f3c437420b88fa2a5a101c0ab04061b3c01384f104160b740778643102241ec22e87ff0e2a01c48a889fb05ba190c9f38c0f8b1e16442788549181d41ee05582030d9e009c278820b25ee0b74321907b0e2a01c48a39151955e48ac8e25147a48e1f3c90e4c0fa29a4c5c7e68427181d41ee055881101de41ec1d487fe9c8f4bdc16e92111c8e1e8283dc0ab0406491c97187cf25ee4872723ce2b0a3b0bcc9a64203841602ac34082dd01de190c408851d040647da22ec3a7075236f2101c0ef01561a0410588110c8641ec28e84f105ba190c3ff870b226645446748aaf1c8e10e4094811f1da611f4344869700d6016c01381ad0512093c1ef845d0406451c230445d915a117428751518ffe1c2c89991010b1e0a2427091510a7e38ec190803d02f604541f2850d049a08fc2308a710871454616e933ea2670b74007800b001a4c2283dc811074e0ea41ed83d7001e002c4958065001a21bc01880170baa49bc899451d89e2190c2a4914d242a4c5c28e841d089641ec6ce86d90e163cf406880d702c634d42bf927b044606b43448289049e0f7c45681bd05ba18949f2507b874e488479e420b8156082c367802700e61a04077864309e220448a892e90ffe131c2bb857f0b2241ea974c073102213c416e87f122c60f5c1ee90b3242242be29f90af1c754546278807500e630e48a887ff2337131c8105151987213c41ed83d3068217f4880857f20e217c40cd8191049d082e055848301de1c2403a80730d0213c4534857f0b224404915812f1022004414487ff22c60f5c0f291510496082c22e84570a29454627880270d3e145443a845d041502ae33780aaa2970ecc942806aa11b1b34368812524f53dc60ad813b2405347624d857e8923210c1b190d086832abc6b18165245502ae24880ab01de0d046a38d1d100a355a68ec0ab01de12441a08d4724a6347439d8d569a3b08ac38083b11a3a501c34f48739a8e1c041d8919b10e63cb61588852868303bc3a180ab01de12441d883b3240a0d0481a4cf78d5631ae3e089870f3f309c28f447589063dc21a0c0ef015612445118a05141e0ec41d992050e7613c41a08a170d56423454f8aaf0aee42f4092833f069611d402d914b035a261c5de896c8683120c1a08f2c892302ac0778491100a1e7c3a18d4711d71c043fc479f8156124407783a9074e481440290348e8b0594a084491815603bc248844f155216b43a183b7076a481427b90b2892302ac4da8a2313920d745028bf1015626d40778a170de61244a0487f9015603bc6a389c9141e0ed44cf88eb0cfa25b2248c0ef0156285c2488d470cfa1cec2d98df9004e1bcc1b981b725e21eaca06449181de02ac50b8c6b0156272450b873b01de009c3a286f3136a283c248910115323bec460867d12da4c94475899f076e0ed490244918f564ab455793012456358a055c0ef0922201497492f701560b7432191db0f3d1cf61549150815703bc248880525ee0b74321867d01561e8476a8ba3055240d42d99150815719f439e80ef0922201497b92e905ba190c90887a11c5602ac18486ab12dd02ae40282dd1e662e8c44a90350b661c04055473d8e7a03bc248880525d2275c97b82dd0c8633dc4fa5151875e454487b541d801a003c437541b85361e1a429c56b10a55056901800f181d502e1da87f8a7cf4f9c4ee531b876e36f2974c4f10b5a1d0c9108549263548862d681692299124697b84908e7b03bc37992e90e761cf46f3940b19d603bca0186a5282a16c42c880ab074e4882055c0ab1b7948862788e152442358aa0cc32107d902ae05590d0a82b1644a0a541787623b04036449185ba190c248487fa60621faa0ac4f10af2047c971d2e32821504e00590d11086365c437836317bd504627885792456145aa07d0d11b7a2f3442148cf8016003c467540d8e6a13c4036940d00b6048c0598511029e155c0c1540d843e452a978c5b30b6244042b48cbb26a617b4978540b8c860b7490784918cfa1242992c4f1004e4c9424184470afe026428a54098de61fda3d5c5ed090a) (ReplayFast.packedGroup 6 0xb749134881801e220257fc70f15fd223e2f5888e9f4701c47d14a8d8d222a3267fc5b519fd2a063238a80918b1e1446250578efa415a67ac79919e938ce88c8e3287131e3c1c44a97801e2a5a899c5e12265295e93c8a56837f19240df53938a1a4e4a948c16d2521481e3b99206a8930b74908524d855e4932896c4ef22592a162a18a8498470b746114b7185ba2dc2539c2dd14e5511e2c893fe9d9b015476654178e16505a9ccc61b27312a6654c8ce899b30b7466c5149849a4522888c4f52221305e2f58c16a88b13bc85950b58bbe42d2a21c4a90da542fe2f290be80d313d403450df89e2437a882c77d2209440e3c991029e0f1e4c7834a6b85ba29aa670c2dd19c1209e16e8826920f0b744834e9b8bde3a6a5b0c2dd16c11e9616e87a48f470b743d14a4185ba2902610c33318414d1e1e29346a18b01d48624a7f8bbe29fa91dc7e32475479e3f191e6a05314c48144fef87ee3fba024c24d0091353e1908d4ea88301f403f83ce852b2d0c0e583b5052950fe53289c6a87b29944c2438987121bbc3f5543b8ffe0b8c38086ff270150e62618466a62b153c29b93150a6950de18f8db4a86b498c0474d7b9af625e2a19c64d0c49509e43f89a5131a256c3cb89369b5f18446d7840489d30e1c60044e789d2139a388c1c10e2150960e08c3ca8471b9c68753e38b3a32829a3d2af05ee24ea99fc19f15794c2664a92e9966a1a82972d26b0ffd4b8e4a38fc386fe3f0a957c2ed05e225027e1c2a31f85492617b837f05464aba90ac3030575463e1b49346a2ef26fc52f897ca29b32d44ba4bf3934a27044e2930317e543864fd89f113e64f8c4fe5081986e281a7e2cb79137537561e589a48ea712a425087529af7269c4e889bb1ef2250a68cd2e91365318e631845c96cb3de4813445d802613fc978857e8683023c4d7420384064c2422e89af141a28443e28d7b1f8a15c433a89810f060d8c6ea8967130226bc1b184f10bc21de45b28999068234644e14b65a64a2d926bdc20309e2117450889af14263f142b8867513021e0c0008d7b24c63e642a58acd01b246e27e2d30908ba28444d789ff13024624506445d840619cc22e434189e2200c3fd87f706820e9c1d487090b2200349724b6589e217848bb877905560ab48b98b6510da217444c941106024404569819f1ea128ae8e98a2a981f0bbc183893c957f25d44ab8973214a23dc4bb4ab3a102275a53bc97500a2262a22ed309040613c422e854b159a44e453b914d1f8a19fc90a90b3084e200c2878515181e39c460891010bde4bf492493a326224d0a53bc20308ba2b342a584f125524c2433f92150a2a438404b92631f3246e222ec2032612190c33f9435156626dc50f896f13ba26243ca8abf13424bf422e8a7714312afe5039325284d2ace98482030cfe50d42aa92a9156625fc971939710064cfc55f80890ff61fdc3678ddb007e009c8c752e38aaa4c94a194ab3a612080c33f94350aaa4aa4a1186b3284a4e8c43f87c50baa080c32188030ff61fdc97186d90b0232b48e98ab2a84b080c98485550cfe50d4a1186b32552190c992942504064c94a0f5423936627644b58985053a508c4019325011232943fd899d129e0bac1be8fc0a86b4aa469b90e0a86726b42788c37010e16043529431804e143a971d25b25c550be6268946a85b143c2c09384a857021c4c55429801621ba8a6c20309ee45342a780d901b614d421584271f8a3cf469a87ad076a20caa13c891139550964ad89a51e6225d2a11c923138d50861808ad2a83f1acc43f520b94121acc905541d85de3872a06d0f112fd501e13581e4a7cf287c36f8a26a7cb280c36f8a08a59301cc964527f936e289c4fd89531396262493f8f78a75701ac037806d28294e5e9cb89ac878700dc03783c2a7330cec36d8a1aa6d30f944065283801a4a0a9a7c0e3014d4c5e98b89b8a69b34044e6445d90061fec3fb870908b94cfe40187fb0fee0e9c1d487092677002ca0e532590062e8a98bd3ab13654c2633c8202871f0e3c4a151fd831600d28fbd0b11315458e8fe8a089c470bbc4c342038156080c7119194a1d715dc875857e9c4713c410193090ae203bc98b8ce914d215e42bb847d1c461c2c9028129023e47da711c0ef262e15dc23e857914d233a48b18203261217847118f87023e4c949025317a2c6080c984857101de4cec98b89b514461c243859205075225b48808f51033e0924121898715a60bac18383e502f6254299dd3090bc215c48995325874e1ffa98dd2f914454c5e33b9308a3ef230402d81b11ea1458e0778203261215c48fb87090e1648142f0916322ee4da483651f7a61215c48b18203015603bc723906c90bf217c2bc4e23a60247dc902420b8416388a987c3a707524812984c203130e080c50280ab143a288c359933aa5e3131c24452e9a7322832956c057091149ae039926aa4df0ed43ff522180e6004c23f812f0afd486632192be90bf217c90c516b81ae3cf2799c97f0baa2602701c4cb098e10140374d9780e601c438a4cf98e12380a615c6432449116604e8c2b0afe126c2bc420388b202ac6cb916b0e2a01c4101857101de190ca088c0f1e6627ec4ee925d19f13cce3bd8f32a2d7488422c820300e6131c2b882dd0c8613c42bf922b0a2a14fc2ab87a6915b22b41f24d978406))))) (q (q (q (ReplayFast.packedGroup 6 0x2602aa3c089081615548dc5545a6fa003c4959037002e4b6c45c5543874a0c647545541900616cc81e50438e0e410aa9fc4fd090a4082a9ec7070d4554ee01b803500da543c31f85e70e2d54e637c9106aa6f1c3c03684291cb954d61d890b8aa67128427055318e1a10cc31c552f900e2b92a96c1db0c7d54ae07f803eaa530f04a40552780e201ac1589480972f2e5c00645738ae611e49e9552593960e1c4d055238992133431c5481a9020d5aa90c26504d218eaa8fc2250d8a1a727b0cf6114112ede0968bb7153d547631b874c9c23015c708551b864a37aaa8cc4830e0a2b1a68ec4c70986305a5dbcd1d176d545e224820eaa2b541403388130c75544e1378716aa2303840c2816eaa1f00d401b863c94ab10cc52a5273a4e6281aa86c07500e613f48388576aa1727dca84c97d2a1227d27c4cf8913f954264b18d6713e1541e54f857725ae00dc0188ed308c5541631e8d1b0c71540e26384c30c7154065de937ca9ff0ecc1d8924b28e2003c99d800b1b7a4df400b86b31b0553f62bf812d069253c43bc4e03898e53142bf812d29e2380aa7dc3b307620df442194711a6224ac49b937ca3e7130c22f4fa9855e3ea41a78357048a47caa7cd4dd12a5535ea4f834ea673535c99c5279a4f23b7aa7bcaad144d53d69dc8631055e01b299cd339138537b65088a071bda2622a79c5e30bca01b29dac981276a282aa78c5e30bca01baa77d489293d53b652b840d00dd2d561588b54a9d70ba40048356a3af3ac49e5838723ad53a6148823b048a0d3aa73c24b03715396120949f06a953864ef89a329c2262a99bc323266d538e2f082251f0e1a82a70cc4d12a9537ea6c8611093a016a9eed3dd13a953764a5894f07e6252293cd3b721e60e1c93c545fa8be270a93cc3f31381494627e927900664942a6dc04906a9536630a824b0c21535e19d8b72a9ab268c99e8998a9a75344095928520de01aaa68c07100e651b2983d247260e280aa3ac073152a0ecca3a8d969c6738cc9a250979302262c4c4909712fd533e02b80550dad0146868918b00a224aa492c8a711ca249453d489f913e237448e8a7aa99b0c8c6ca549d81a60c7ca4e8f1aa9970efc9bc54c9850a531e0e7821296db19ec5b654c58bca24ba9dcd3b906a92ab65088989139625bc55689a0a98714dc29a80cd084e159c4978e8a96d707045b554c18d56260aa5fc0db1e7952f674580dd1b4d13a650889cb134213a450c4f3b855e3ceaa5ad4bb276e1fa2a54c4f70a6a14dca54842b296952ee6508ab0a9731b4430854b7992225ca24fc46708ca127c270536d858e3c1c9b64b6d864e2db2a59c54f2965366618e8d98a96b2b9c835c57f20d615e26d6c31d1b5952ce18e8da4a5d716ac2d7800d25d53b2e15483ab1d9552c61768be2a95f0e1c68754ad9386257478a89c4a9571eb406254a989ee14d429b83fd15ce15faa53c249037552962a794a38cfe1ecaa50c3ab075a0194172549f849a0dea5c9c0d3172537261248dc8a93b019c172549b806600d41725499864e154c6d25497870e37d2584c8070cf62c229f2ca0927ca314aa4ac48324f215f2a49c325018952464e58a1912de1b6c6c1530793fe27044b28a010c9a4c1aa47d243141141d63f287bf139641d44d0548da82e00349259474a91716cc8a54d898d963622a44c05700aa1b4aa43cc7b1179445e30b80270c2533e62f09417290e0ecc8be85b119f2120c38487f70d92445aa43d41702aa51d48be5485a82e0554a3a892a9a6301940078f3d206e41546985117958e1a8c93c9116a907505c0aa947511fd520679f8230a8ff0da478b5075944e47d483a547d8cda20eaa3dc5b307661fea40cc32716cd094e12988190d6f191435b547998723ee2a3bc3b328e950a6a1494752676505ea0b82b1025a4022a3ac12b20de51caa14c3b124960ecc0079428a8e701c42d9946d229551c61d883b311fd51be2ad89138cfe244aa36c4851cf5505e385822b282e17b4a35c4850d453a5e15482e31d2e0ba2a34c7e90fca0df436c8ec09a1b17b46865467863e51962ad86790f71518e6508a18a8c3328450053dda7ba274a99ed33d13412e563e28b94a8bf4ce44e0530f900a517c81a8d47261e23aaa2fc8050ff640d4987545d9da650e2a2dcfc312a1363e20e8d8e9077178441d5459900e19e45725249a492254aa2bcf8112855156342898aa8a30ed4a2848a1863622826c9c3231b25514e51393e70fc9382e1d38e0a9cb30c942ad8e58a8a32004475544f86fa384aa02c6790ab62a22917c4a309c12b4614481b31a9d1bae12486188d6f1adc0d48ad086cb1e041b240638dd6018a748d20f245d2fce7488bf2a69300f49a452bb8fc64aea843d08703714bae2d792ea95ff0ed457f4fa382da3e8a0dfc78f037d4b6e32692daa40f17b4903512d8cee44b29ccc71d273145260249148a1830ab486051038586440a133c703280a179c0108b3d0fee16dc16c82670d4648dc24e8067218e1902917c2dd245d36be2f18daea28b0dc48a2527d8ef649f25f9d11917e544563f19114a693155c9a44c058fc63012894c5eb2251513632a8f30a8971e445a643c380620f0a9abc7e326ad4ed63c193b487ab3a441ea508790ea421a13dc07f04f51e9e16e87a6a2471f04891524585ba4912920c2dd24812e1e16e8b86a44f) (ReplayFast.packedGroup 6 0x509c61b8a0c90ef11fc2b882030ab21ee419382cf04c6200460892fd23a6416c3d0cd1920f6270c4e08cdd12b911fe2b88203059e200413184f10f42152c56687b901722b9ca5482eb0af216048a6847f136e28444e589a10f2e21da8a6c5e1219511fe23f89c713821e04359833e986f30dc4b389ff0ca632c261bd3971537191465847a184c61e84167880104c6416c54d89c1138e30dc4d24a9b9536416e2aa857104060b3c400826309e2387c20c90352196163c28a807324d61784a78922b08ba1ffa54dc2cf100230e42b882030aaa1ee417590ab2552472c02c8a9b06fa1ffc631914d02aa10e4270845f080e34044d78ce71359318e8e5805909e2365c6319021266246e254dd1d320b6353454d51cb89e249ec88093f8a3371b24309514d802600541598e689537269c4c68a9b127d15c6167880104c616b42d885710ab2472c8cd89a5131e25dc489895d05de38748a689c0a397156448992fca33715648e98913182241ec8a6c673206941ee68c93a30f8a41ec1bf921f14be4e5a83dc999132e33744ac4cf9816214522b8c2cf0fde16b42ca880104c613c467c85710bc232ec70f45718ae2271c4d289cb186e27022b8d07b0ae226da83dcc39215641ec82d89a7131a24fc4d6854312ea435452f505ba0f6416c7c0939b132d42ae61c8ffd0d6627c44a48f81132d41ee4e8899525c626aa82dd39b1291384e3c089d299f316c42d682cf1002384c67c8675206b13c42aa8e1f0832432c2c7863509c2117a709c263059e20043e792471c2626944e589772606147a709d2a9248e1f3c7098f49936e26841bf8b649c27340452e897499f300fc27885550ce6387c834858f09c130e64a7899d13ee3e044d948b9a48e22e45084c378f02507a167cabf059d11fe9548c37268a1acc23f4b65936e272c96089fa90ff13c42b58cbb0a121dd42f680a700d91e864db89cb0ae349244d0433f88fe26940438976859f0cfc2b882c31ca60b3ca3d83af02aa34c2167c4f1067e15c47298ef71762098c16787fb02aa16cc8688dbd11fe002c9be800f204e003440f93031e2e005a167ce53076e1e843fb82030e121ed400582cf271a40823d0c3b706fa16c486888ff103e2d94421457197620cfc278857128f6505c79d87a102aa52146de800b26fa003c421801719ba3c2ca1447a1867e15c4a0b947b1762098c43f87f70e12204c3d094fb1256472c3ca8cf890ff16b42d891d329f51e8636c870929fd15c619f82630ae2098c5d88c1125fa1e848e9837d1e16416c68c921f23124e5a3ddc55906511e8657e85ad0f421fda2b8c7fb0ff205542d9870b11fe24ac9be939521a111fe43f914c867f098c278857100ea16c481a87fb0fee131c2bb857f220211fca7e8349067e0d2c3bc8e130f763c9461c4e138d9e0a5c1278191036d22e650f9491140d11fe2b885b108fd15c62b88bb10e2a1fdc3fc85b3001e002c006881f1172384c495800f0016003400b86db04c6155478587b30cfe53fa709c26311fe0df41dc90d11b7a3bdc1ae90271c2642aa664c3b90fea05942bf906b002600542018cf28ae32ec42b848d39292265c4d68fc313a521c64a589d5135e3f0c4cc483187aa1f743c0907a816f13c428b8cc1016e100c956457184c613c441887f907620ed43e788710ab23f942b88c1127264bf4287858111a521c61da826310e131063d987b70cfe0ca261cc5550ae120c613782690ff616b441885590ae202d405887b7020a3bdc3d98fe509e230e43bc8cb9248e1b3c9548ded004e143c2c0858f0ad613842308e87002a0acc6518352987318d4a7986cf004e4054230805909c115c63d984f10a2a15c4664483189e220c42aa8f0b0f661b3c01391b8961b408c1a9483184c620c47dc887190e22afe2aa94a291a71e0c9c2487186523d222b8c4f10f6615c428a426390065504131903b11a6003c0058065001a21c401b8be891a716c459d48719006098c81d8b0b176255049be800b001a003c00b88b910e2199ca874871801a002c00785df2676359c44c42639006098c2d88fd308ff080c56d426384c611fcaa088030016382c418cf0b1871098eaa0880309e2098c2d88fd32335098e438847f176255040448803264a20c41d393370ff61fe401f85ad04c618d42aa849f18822c32418c00d1006003c2f888312a8921c623f95410112200c2f085ef0bda382c465886f00de21c499288d30ff20e7c42e8555194a0bac6c9937d1c3a2afa469c5ed0bde01bc343803700622ec42788555093e009c04491b888ff550440184f10ef211fc00882af11a600342d8919ba3361fda469c8032a8211fc4698011176202241d387f904c64d6471ace15016d234e705800d0b6238d223fc4f10ef25504401847f0146234caa385b11f8e1fdc2c7845caa8f13c4401954108fe1de405188d301362ec4044800b074e1fe4131935995b62c362788b0d0ae233263678026961b145c28a8d531991234e705800b0e2316c4586447faa8213c438885b100de11fc7e990208e2313c43bc95410112200c99295471c16003c49587112a9621b2388d0370112409c0078fe911a602fc3cb82990e214c96aa08803264a0e9418c85ad0ff2399c9ac5547aa8e552e191855519494cde1918803074e4cdc14187fb07da0514752554789e22ec4aa095452a8e01b2aa4ca0b1ace)) (q (ReplayFast.packedGroup 6 0x3024511505baa6a0b0c8af83af05521c3494b8d309e9313c42ef94c50c2253643bc9443264e3b0e158950e9d6f540c2f590bc99f705ec67d4c6ba0e6288a61cca17140a1aac5114bf394661e8a555ca1718d6288a2b8c1d111cd0b4675b8dbc859f2874501898523c625aa131c9f912fa478c4b14115822a098c2d68c3284c7155408a866709e244fc70b8bb104c6472c16785e70e062a4c31c863b085210b41688195006a026c04f85150a264aa4220858119761e241be806702be043461c8b65067e1acc85589c0859f472c08a8e170cce098c16785710e1a416c88482d30ffd15c6167811509e2155489f86671762491c8e58e1704c64924205939320d63f3428985810ae204a400587a10e1e42e4033863f088204341be92a91f2a2d922b8c55509e2199c70b913f248e49249c985130b02102c8358fcd0bb64ab481085eb155615c40ca815b0c7a4aa4220810d1d862fcc4e54ec39f2a3d22167c11509e2155489f86670f662ec492391cb1c2e098c2d885b30fde441c924840b059e01b42f58aab032a18ea167c55509e2199c70b913f248e49249c985130ad6160420387a125c23ee489b831f0ba64aac16789cb13823b0c65842cfa5523e5416752e18aaa144c2c0913f0cce385c17592e10eea029c744891325523e5450f89cb134226dc1bf8360a5c3441c3bc95050c76027c22081d1201e0ca2924c55509e2143c28a85810b1e1384234913b020a4aa419f8f491395472e2aa81150cce2ec470b84f123aa472c9249535258201cc386842d221220fc8af8e5d03ba1dd4a83806f122607fc09680e308ca143405352c189e22edc956d2ad081600c401b849ea55b13c4287858f07861384214845ea493472c278811523aa155433387b30b6216cc3f987ef220e54dc158812d10a6487e3c6850e9f9b43ac244906b00ae3f328e5c11509e22a4c38185e71e76505c15884751c4a1d84a36518f81360aca8a5c1d10c7d448e3ff816520d615fc1fe8e5ca0b71c349724f9990023bf261cca1f1872271a7a5c6f915753cce2788013056204b48a580e3153e14240534ded876604aca884cb7a0b6271a651c7a11859318e1da8d64946313c428791b910a64a12418c3b51d5915c61558aaa852f0a5c810447f80125202167c96f140e4e2c4db4155a25e05543ff83b72042505414bd0711a3a47820aad12f0e1a18bc8cf9414822b13c4167880108fe04542d68f990a962b3406d90b3262a44dc9188f3d19023ed46ce8269248e318c9548aed10c637b42c08ca2822b11fc167880104c613c42aa91371e6620c42b892a9022a0bac18f87ad22760a5c2038aa714d205542c0837d255628c41b0c9cb12de26dc1b08988946328c48c789a5138238744ae4a31930225fc3228a30954f3d2c24f429788fe045489d82cf0f5a0c7c4008f33226e13c44188fb5036e15548dc829708ca004c7434115859e200423f8f3309e244dc4188fb50ae2155413187b9154e16c42d987f30fde1e849bc81152246102c013806d0d4a3ee42e9868d259a16049558ded080e190c5188cb71962270265bccb7004d448e28a91b9055a025c1714115a06a102c22b806d0162045281ac4f10a1e14542c78cbb016217b41e14f338aaa2d9c3398419227624cc81a483188fe44dc2aa82cf100213c49238831063e3ccc20591232726144c2c08ded25523e52891c3af1a4a0aa42f8819b032e53aa83dc00905d120c616788010d9e491c23f91370aaa098c27887b9004e143c55387f31a3220c46f64f3388fe51e42aa84f1237120c692385550f7213c436780270a1e16043e788309a330aa44294aa78406457c6928903032e3f2a518cf33196225fa14bd1cb04c613c4167847f0ae20dcc400851523723c947dc857f0d261a3434c87ff049e0ed414b457185860ebca0b8f3b02aa15c244cc30112711d862d885b3001d11fe167880104c613c423f88990ec228c42d6854b2952244ca6188b894630b3c23f88990ec2200413184f10aaa34642aa8a1f142228642ec93ad140e22e43228913255246e42038aa68ec313c4a0b8f3b0ec211d46de489988fe0b3c400826309e222642d6854b159a44e4a3a907b295242cca61842714623cf495492471a6a0ec411382af069e0d6470884890aee16043f0505b942a416c4c2507b89e2505c79d84751e79416e3e08bca913311fc167880109e222642aa8d198ce6106486590350b6253c4096857f1da647ca61bc7832245226623f82cf1002098c2788899138e30dc79d948308ea51c261bc9c1138619142aa89c5275a25dc66e895d122646e42038c5a9133155423f82cf1002098c2788899282e3cec3b0871108ea50a4495800b152e003c43b8037093e19fca80447589e211d244cc555248e22644899307276a30dc68c896919ba260a68cc7c10db6360c52e8956986f280c4c28bbd12d5226627893ad0aaa4ed492392a92372101c44c8ce7140249946eb4899942a26143e08a5c88eb16c4384848308ea15fc2f692e08e231d84a0b84f10e22210c2f685b10e1211d243bc00b001e00c23d0c1810286051c289476180e651ca388d41729162264421812d0e2115c6a398d3088ff0b3c400826309e215c4101847f0ab21ee41938c1125fa1e0c43b8acd2272034406680f521d60ff48598f3d0066406c24c84890e164c7c20384190ffe1a943d0837d0ec2) (ReplayFast.packedGroup 6 0x1fe2288c65d264913564c289c726b226ca269c98113864d644d7426396aa20c20b9c17309a5094e7e1899e800b04540028a17140a287435389870f0a094c2c08c6a84a704540028a1704a6101c20584151e8e1e348ca8a050b6616c463d81251182016c9cd824914464f0c5168c5a84a704540028a05142e094c2c0907284a704540029195022a001450b8a051a8e0ec4511851104a609a44184253822a281450e86a71a8e0ec451185110bae27e42d68263155228b450786db09aa094c29f8e2d0c3e1c7c20e84d10d01094e1e28115141e16b45028d4707621444278825289ab045467b8a2284a7094c8a2901084a71b6c3538511130e1e1449688af09e20aa428790110aae04cc66e91d10e4213541294263822a351c1d885b30b621fe4131857310211446158812d06a20d645f84263918254dc9cd94a7278500162d985b10b5a551c08a82630e1e28b48ef86cf0b6616c468d87f50db216b4002858f09c214442038507004e2a9c45693f88a3b15ac88093d11e5914462b48a2d23be4bdc16e84f127f214fc71693f10a3a405495f82eb05c21dd453a400584c61c3c2d68115000a4fe48888e2c800b0454131870f145a4bdc3fa85b30b6216b4288840b082a3d1c3c6806d000a4fe429f92cc800b0abc9cd8d6b257e47340028a328a23098c38785ad022a13c458693f90a7e38b42888cc11da63a1c3404b0d84c609a43fa883094eb2cc4202483189e2143c6b185571e4a2c32131c8310d9e16c42c784e10ad644042c085b30b5a045427882630022004c0058f2d2a22101c9c98507004e2eec5918e2d23b638ac53a92672ab929d616e827d03a200f4109820f05d60c840cf928d15a629d2591cb23076a0ab40ed82e105d63aea591d2f72ab209f40e8863f08825124109954d05d62c8aa88d5110a7e38b4058851d24cf032c9335337a66e0b82a88c7cf25ee491ca2487d72605098e2d985b10b5a098c3b0951084c720c436785b10b1e13842b491010b5a04542788263080e102c283802700da22845ddd1df145a4fe483488ad9c5a476c01e82cf19624792450d087177520ce2a0896284c74bdc1318e2d23724fe484395371c5e076caac4263a5ee155c28a851d076a1fe44088317106601b4aad8a2d244a476c71591e304c609fc18b803d1142073c07888acaab7421caa9451da5ee556c8ed8e2b2aba00f423486430a3a4afaaaeced514820b3aaadd559007a30ac23455599daa1e8a418c5b30b6216b44189546aaaf066c3bc4e8787fa3a1aa9bc66b03a254dc2f5863aaaab0bac76b8ed5074e0b8a75dd20f0f45098e75d8262aaa710a420253ad807a307a80ace870d03117c230803d0d0120c680a82dd0b5a045427893ad222238b441893930a26114c21e9211145a54b46b2d54d0e8e2c8a418c1150b5a44447168013002213c46b1809b012e302c41883a71aca5546907954fa89255343a387a2aa9b2614328897e9063483c408883122614eb680a82dd0b5a045427893ad08164e4c0368b890a2638b421e888f145a48429d6c5b12a96483c80a811509e2143c6b1853f0aae330405b848907fa005467993aca09f1a048274cf39f1a33caaa5c057082a404280ac5b30b6216b480a95478ec2002ca88c00d2676005c71c877d0ca248929d6ca2d2449421e2f485eb00d94056a88908709e240549d685b10b6635ac9cd806d0816045451692f709e2530ea61850ea02b421c80a55459c5a4892aa0c0b10aae144280ac41500b2015c27893ad2029544608a83b12a0320443fc501189e2143c8088d62a10f0ec42d985b1022a1fe44088573210e12246b59500a10f20442788059082a421c9e1806d056204b45aa93b904ca09741ef8d6d2a0e3b548f2850f0a7e2c722b9c4f1081610a42f48641080a09942b955078cd60832a80cc7b273601b2a7fc1650ffd53f6a8f8e6ea9f7210ca75cb61204d530e29f9224a60333a42bb857908fa047c6f393008b3736743fb83a910211086210859aa94704a42bf54918bc2536223ac70909062b1c23a53af89e24ebc2bc548b8d3e08ec3a6491b903e45f448d88fea90b24ac6de801729071dec53254758c963152987c115261d4c664e48a172632288a9adc3af26b551ce0968bb708ba15fc25d874d04760914318535b85860aa48af8f3f0e021bfc0958d308e8b1d1440284f10af21ff437f8f712822358c287811f1e4a041c9ad5471939626844c489b706fe1742a36c9cb13124d644db5429900a3ffaa13c5e50362184a168c00d05a1507e1548d6d10c5507638083b10ffd4fe65169448a76b191c1828b86a7470a2c10a824b0e994e6e157800d044e492c1a7539794222fe45035395a4ba2fca9c6c98106c628429adc3e926b60fb29bcc3050f454d6614e835b060a1e1a9a2c12920d54cde17587a2a66714fca2442d98e061fdc3c485e7022a440487690b910220ea416c53258bbe540c2ed86112912537a898d1310f454c1e76b87a2a24701cc8915303943e194450352e585120f940fb824ea5c717a42f5806a8c17182c01350b98e1e42e4970c7f7074e2042955c3d5144540ee402903aa52f2814511896d136a267ca0e8986a4934ccc4d545d1936e17444e551ed8ff247b440851cb8b6216cc16c4a558bd229540074f2d87623cb403650bd86de09fc1f24ec38bbe104ca628ec30ef142ae3d193bca0e7))) (q (q (ReplayFast.packedGroup 6 0x42cc2ab8509269d0acea6c85e5046a497404c85150a7e155c2ee955903661864024824705661e8c1758a3307de1fc41f242b38fee1ffc40883d7074e079410642358cba177ca6c4155816e04548ca811508c202dc00284f102aa28b410182351da615bc131933308bd098e26183fd20d508d60aa8005022a13c42bf8235013228b49998514846b13c405b800521d615fc08a8155145a118481085fd1b2e166c0ad8e470ffa1474408933302fe46e20aac00509e2098c2bf8ed31866045423090b9016e1b3c2c79101056608d40aa801308ba12243fb8e470ffe130c408851d07b60f4c8b2866b1be6093a159c01509124bc4261888e82ab001427882630afe3b4c05b84610b1e16448f092210bd210a43bc82b318321c8428a8e6123724ab408281548e4314fc2ab9449007e304a131c115000a42e497b84f10e4204a400580990e1a145472382628e4311842b78005186602dc3679101022a13c481092e30bfa1de4aa987fb22e60acc408818f032a14743358289268218f46a784492371147697b95592aba476a230c005028509fe6cb94fe84c714fc2ab954e82ff0c84707414389e2217a05bc005022a02dc20c82630b0249740a1817f2641050e0a18419022a13c472382a9075e1de47018715250a53ca0bfc005016e1064278817f0a2a147413f812d016215fc76984c308be118433b803e8787003c1e1451d89e200145db817f016e1064131811524ba163c88094c50786178c8a394d882ff001405b84c104fe05fa260c5490aae0044799427f883213c4a78892f14ad05fe2ab853f000a02dc20c8263022a050c880859109e22edc69c8d970e2a376c13f817f0ff653644088677065e42f20a1c4190cba3d2205bc005022a13c405b8a17143a28144c385d70d4e1e145118143145a2f242c08579153e0494694901084c713c42bc8a9f024a40420a1c1151446287427895351a721c34902812b262615e205bc143248e1b3c2c791010b22483c002811509e2098c203840b0a0e009c26091df145a1c8434080b70a3a1e9c85995448f4f045451684f120d604ac93e472185520ebc3bc87fb0be2065c4088221283d02de08a80050286098c28386cf004e130451691df0a1a491c2c7859109e214743908073216602dc01e9349237a51742bf4681943e281c4c489a10ae70bcc52044c1822a13c4a9a8d3926621c342bf8baf2581098e0a1858f2202001408a84f104c613042b98e4705520ebca3c87fb1b2e1de451888110a9235ac06f90e510c60ba438d822103bd15ce08a8263098228b4907800509e24ccc8dc9285073e4912260c005022a416c6198e2d2aa1098e0a1800509e2155c28a82630ae6045400285570e4234e426584c10d011c8608a80050e2a34e2375c56f025639ec0068e388ae700140a18263022a0ec42b98e47055209b49bd4573828616442c78115145a477c92386cf0a3b483c95f8f4d146617e40cf907884c7155c2c79101022a13c469c870d09c2098c1d9812b28f615fc835881107fa39849e98d6b02f6041411d83e48a23262462a89a084c754d4211800d10ee11820a1c4f1000a15e409285771da62a7c08a901125ae176c99890b30986457c4478a2d0d9e009c05b94490a7e37ec71640b7a41e307a002c0b7000a04548ca4005822a02dc6a383b1000a106427881432202163c2b587f510a6087415893d30a3a1c848dc4143822a02dc6a38a1d142e001420c84f1146a358c2ab8f2502860ac49dc8359144649746eb414389e228d42ab84191ac63c942be81151a8e0ec4131822711820ff40a1857284ff178c2f285df29e6521205bc0b72202001420c85b30b6216b408a925d0f4e22b47168d530a22002c1d3827f244a1e8c32182eb07ca012437545118b6616c4a7d841929e61444a6c48ad822a02dc92e858f000a10642d684f10aae14540588a3729e6432c3218677244a4afc71583091d791e9e3d38115016e49748808581000a16cc2d885ad14ea38b4a0788ad2262503c408925d076a0ab43fc8d1b266d22b620c94f3115a536253ac115016e49742c78005083213c42ab8515016228dca7990cb0c8619dc8e64a378b6616c43b0800d078522b6321867723f51e9e05b856b0b1e440400284190f4e0e7c9e98853047a09043ba86168f4f02dc3fa811524ba16b43d388319c5a44c228ec569220210641d894f30a3a53642238b828f4f02dc3fa80050b6616c42d687210f4e207c2a0917c8feb0ebc68c47a7822a4e52390c41909e2155c28a80b10ad216cc2d68115076253cc28e90cb170619dc225832b1945144632186770f4d13562ef8778816f001420c8d6309e228d42ab8a370b620454792857d24ba1444390883109aa02dc04d80970fe91e1e18587868feb1fd45c695550f451fd63fa88ad14ca287c4c28363136522b69c689ae816f13c420c8d63146a155c792857d2022552c05b8055291212245a48617002a19dc0da44d5a8da2c5426a4831800a13c420c8d63146a155c792857d0e4216b42888e87022a497451b85b30b620ec42b981430562025c9dc83590fea2c6c87b47f58fea26144ce874728351fd69128a650f4628f4179899882871064131825d044e08746b184f1146a155c79290112a96408c036814321ba0f946d78677065d15ce08a88110ae51c862d985b10ec2002caa584888ae710641d8826304d2) (ReplayFast.packedGroup 6 0x45419f845305b2101c20c80050f3e10fc456820325ee28b427885fd0e12002c09485790a0e2a9c60f803d2a8917f643f8115067e106422982d9145a1e7c4698e2d0bf9234e002843f022a13c42ab80b10ffe1fdc40883a907ae0f74005810f090643aa43fc115067e101c20c845305b222b497b8a2d2a8a0cfc20c80050e16105408a84531c8e01d4270840705b21e7c21f88ad04064bdc5168557275a41a221fd4170e210b6600284f105b21e242f3870314d2496c21f4871807a41a242fc65512d510fe0339515087e1902229c0050f3e16b419f8419080e045497b885f1c5a114c51692251159114e2d885b300161c2c27885e7152632ec04d84530a25217e08a833f08324bdc00285b10f3e16cc005870b082a101ca23911100b615ac2b48cbb26a6174c3ba85e70d4a01a451688ad01964afc2fb8f4c8fe309cc1e74453887a114c31c479f800a1e7c3f884f108ea217a3f8c115067e10643cf887f145a10542058407000a13c497b887128ee01ac10185ef1f6a234c45687f11462152429a890f088206544978c1e8fe313c4002833f081621c40358fb528ee1e7c43f81150aae3b3c3f848ad943a281451186b3115928c6716841927f124be0d6820f04220a2419648d3a6aa49ea3f8c20308324bdc5168557154e00f43f848718f3e0cfc205800509e221c446985491a6a14dc7da80dc91a721c408a833f08321e7c43f8a2d0816101c0028e2d11a617bc00691210e161a7435294491159234e5169449118121c63cf833f0816001408a855710e234d4390800c90e30cfc2ab811508324bdc3cf887f145a102c00284f110e2080c4694871945a505ca468871240921fe205800509e20b643c485e70e0629a492d9515087e2f4a3cfc87f0f3d223e2d985b10bde00343858cba8f3f0454002833f080e106420583d325ee28b42d985b10b5a38b43cf870b00da4c7c3529225115921fe08a8005067e106420583d310fe4bdc51685b10b5a13c42ab888f11a72a9c018803d1f6a1fc2447c33f022a0014203841908160f4c2d680270d4a223c456d2f7143a28146738a0e911f4bdc516922523b644149f8487f945a16c42d69417291a351c438ce3928911e1e43889c287a716cc2d885e70e062f4c8e58e25087e22821e1ca07168a284219fc33f07a61e1c00282d9220213c41e187110406524443f90b30a9245ac29b487f822a001419f83d305b228b427883c308ba38b43c385fc8feb497491245fd800a1c4408a925d244a17f2388c47528ee002a22ec55719f10f0e002833f07a60b6488084f1078646e429f845d0406524427883c3237214fc08a83d30b020cfc22e800505b228b492e92252635117608a8005067e1e1c23a948d28ee409c3888b6124090f0e19f83d30f0e001416c858f022a13c42ab85150786080c8a6885f09c21fd4767845c90bf01cc24190208feb28b4101925d09c241a422f80f3007a041421c80151532077c17387f1983e4a5a1e1c00508ea5234a3b83c28f0f001408a87218e164b843ff4491865a083222ec20309e2155c28a845f08d202c4079953f0a6e10e21e9c143067f00141e9845d0ad20cfc88085910bc244cc7c38f510e164ba219fc45d0e42045492e85b108ba163c2708569220216041e985b30b5a00146a98e2d0f3e1c2c10f935319761a9402487750bce18d482784911d121e1c22f91ed06fa0e9c19f8b648f4f28ec51989868f3f16cc2d894fb1a8d1e1e385887f0bde32ea390c58f000a13c42ab8515016228dc3858cbb0bde40d2248c1cf1ca62f3c408445d87a616cc2d8811509e2143c2ab845d1a8e36f48688843204e124414e87868d0319dc895445d800a1c2c1e984f11ac63304242811524ba16cc2d8845d0bc21de404d806d263e063c35286150c86530c28e445d88ba0f4c278811524ba28b4a6185fd943a261c4da8a052312288a2e8c3b5237d166e3a390ad1275117600285e70e06472c1e9845c8a3b261c4da80871445117600287030bce13c42878d631526330404d848500da065471743d38b6616c42d68005022a505ca468d470ec201946de800b1c7200dc00b877b17d2299449543b9a8920ace4da89c9133e516c4ed4155930e1e7c51140b791a62702002c0b7022a46540aa8419016e001408a84f107a6160415983b91c8e51e46cb933120410ee69078f950d010ace1e9859102aa105420580b7000a045427890b90566391c386941520d63f34976812918c24eaa159c0051866045485c815507a644042c884190d9e009c05b8415081613c428e82b30e1a505483592ed02521fec97193ab10221de40e69341088218f2159c11502aa10641e980b7000a30cc28e90b90a0e1b3c01382dd272613c489187ff0fee0ee41eb83dd215e37c415943d3816e1f3c0aa8419248e483c16e8005022a13c42bb93310bb6391c859868107a628b49089269249238ac2a08363134d0f4e27880050aee05542ed90b3022a4cc472384190d9e009c16e8eb7222238b4159cd652421055605b8115232a00140aa81430b1e440405b8235040653642f2859109e2178c9d58775022a49742c082b31c8e4bc422e90eb022e166c17483d31f95166e3e7837d074a3e54230c5d113110f4e3fd871b10210ace00281550286163c88080b7046a080ca6c85e50b2213c42f193ab0eea0454159857f04c641ac769845f00e6)) (q (ReplayFast.packedGroup 6 0xd48dc4109807e118c21684d3021100d626e828b27461d34224949f04960904267820d0ade41c49e4803490ff08c443142d9813a045400280ab09e2155c22c82d902560ecc456857f0ff6098c39b845e88b32edc096832b0afd0b6604e8005022a02ac097855708b244049ad858124ba13c443f86eb09ba42cc234845f1c5600f42168a3b01460b62375c00f240a00348358d350dd522b61d987fe90ff49745f982d89067003c168445989e215dc2bc8a9f025641c4195800d091200dc43b84df1cc50cae26e91f2825f0454002925d013a02ac278807500e21c045d381d50b021644880832b0f9e49bc097801308b241ac915860d0e4238b43e086d1046a18640d993851a451c862a494a88c1b06042ab8720825f0cac0ea858f0b2201c403a809d022a001405584f12042122420194df022a0014055870100ea07542c78071013a13c419590210912164409782631cba49bc2c08ba7021e10fc06e8aeb10fd10fe2ab8cca8657001404e941c85b3261c5118c39196a27220eac09d0285043e92e843f021330e4497409d800a16c42d9810900161c0416c8115000a02ac08485b10b66002c0ea809d065600440098f2d0b0210642d6810f10fd0cae00291010502106438083b528f2076c31f8271087609043a6410f813a16447de8005021200442d885b30016004c796910103aa143428384190e0216b408a80ab09e20cac2f88aa5021d115e95f87a323b6191c9f8432b8656115c4b68987136a281451189231391115e97b8ed70f46115c8ed432b85020744195863f049610ec3a6445794d620cc920432b83a2086e01e820e813b07547a38415000a16c42d9810900161c0408a80ab0f1a22b4091805b050202744028751089a4b32055c6630155043e20a805b0502106497b900f021e4d2422b844108a20bac1958f8d0e9a1a9449780a3a21e4afa04ec0050b6216cc084800b03aa10543c6812300b60a0404e80a3115a045420c92f71e8e1c042d69111259a38b475c86a50bfa44c428e41d5822a16b4278810903aa117471680050cde16c42d9800b0e02004c008925d043616042c891011e5a1b4414086190e9606cc98d8805260d086e002866f0e02004c00884f1115a358c0598cc10da2122430c805909be45740da41d5800a16c42d9810900161c0408a84f103aa16448808281043640ec40283a701561d2c02483eb08ba3a9210dc0050b6216cc084800b03aa4404140801100263cb42c087010b5a0454278845d1c5a086ca3c82ad076a17f4331916903b61834738833104e2145443a951683ab00142d885b30212002c3808013022a13c445681d52076201414380ab1ba612249fe41d58b6204242d9800b115a07522fec3b50bf9075608a85ad09e20424aa08e2d0b6216cc0058d63012e026c0ea8c6328f122b60098005025a31ec15883b106a2122426f849d2412384243fce2d0435183637c8a3e84671b448d1421ba5ee44c495541d5a5ee22b20aac265069d04262d985b1000a04540848407083205546a38dbd24fa4cec32186472a7224aa0aac1090816106408a800524ba16b4380806d02aa1644880856b0a1a0a0410d81d510fe08cc81d8805074e1834055874b0d4a234c497c987140a4eec4b648d3a21e307a119d25d1f7a08cc71688ada2620aca43fc3b127a107561da81d504e10556002870102aa0b66402903882ab0424205806d0832045492e85ad02aa399c71682d908a61f0689892d488a70ed40ea82ab05d10b663c681150b5a00143808419080e16cc2d883b12736049411383590c0a3ea49e181d50392317c74e8e2d09a50556084878d081601b47a3855702aa4b32119c5571cbe075e087900f007a0caa0aac557000a1c042d985b10b5a04541d8939b024a089ca4f837b1f7a3ea4013828103aa07243a6832b08a230b2084c5b30b6216b400281150212351c3b0800d108638e401b887703ae4cec337815483af003443b80371086478c436867d02ab11942ab94ea821316c400284f1021219bca7990cb169218546c494d90a7e155c35291011ac63c94811857d091200540da828502aa20141d38e3482ab16c488084f11ac63c942be8489002a0454002925d03ae1f3c11982d92262055216cc701076a0ee20ebcf25022a497459f9131155504260028701022a13c416c8591220215a414081d70156114c40283a70e9601241f383eb1d4a0424081851488a713c400282d90ad2075c08a80ab0b5a44042c093bd03ae0a04380925d087e114c1da879f039e0ee47338875043609042e8820f00da1d343ba844508091e7e18d803d2991114e2c084528e434d24195810e88a728cc2298a0724ca1c820ebd08703ad1c86500897f140e1f04647445399e2114a2fec5d12425116e3808285042617f422d87f31aa917f6106887504e1134e92e913088a728449f88b1c83af554c5cc81d700d90b6600287010b6216b408a84f10a1e4044aa58d630aae0154811813d0afa122400a840307fa0b641198cf308a6201414383a71c29114e5ab870124ba0cfc1da83b9087f443c8e643b9850a39da19fc4d30a1e14fc1dc8647016d0b66278850f0aae14fc0028701022a49741d88b3f0ff220148989252800b114c3cf8005022a13c416c90b30a9214dc06b872100150b66229879f000a0454278887f05b2391c7dc87090d26528c00542d990fe) (q (ReplayFast.packedGroup 6 0x2746a387610016003471c818283ab0a343a54183800a0454055809d0de6210c0028dbd0ef622545ec9036813b001440287350de613c414383a704a61d442c88e151ac611342894097806a001404e8097025f4404081c5691d99027608a85b30b6216b40974097800a045405580350e6a1bcc04b8253288e001401a86f30e6a0454055809704a6394c04e83730206102c20c85b30b5a38b40c1832d03aa0f4c0368df90d4a0a5c6aa8285039211441094297a4ba44c449742539bce016c140874a816f379c99a40978fe6001404e83730206102c20c85b30b6216b401a86f3022a0acc1688183016e26d44ed809703aa23041e98df92242446c352892e812f001420582d1022a25444e487350de613c46f3805b1bf23ae49a1806d0a261dd404b85fd04a502de2d98005006a040c20582d1030602741b982b3083216b408a80b703aa0f4c14b40b7822a16b400280350b66040c20582d11c5a027420c87350de613c46f3805b1bf23ae49a1806d0a261dd42f380970bfa02dc5fc878685a34444a2393d700d90ace39a8741050237e402d806d288e060c0ea41038b6616c408a8005015600d4379809d02061644880888f226615a46f38d7d1d9a1a7c6a380651b7a21dc59a823b041e504a081c1150b6616c42d68103025f246c6a3410f958623fa081c103000a02742d68115015600d437984f118e2394c097826b04c21d443a586a50d820cb4287845b08862fa4087412f804220ec1594103822a16cc2d885ad0fe6040c6a387611086002c6de800d1c724a0458e41038fe6001404e83730b6616b401a87350de60454278810318e204bc6f3805b1bf2087c9a1824f0bce17840db83b905670cfc159412f8b6600d4002873502061fcc09742979c5a497422c41d582463c42097c03518e202742d985b10b5a045400280ab0de613c441d8517198202cc242806d1bf244847da88a122361a94087c33f125d040e2788741050237e43d5805b00da02cc28b409d8b6616c42d68115000a00d44399417291a1c443b08d311b7a38e4854406987d6040c1f34035813a045400280ab09e200d420c841500d22e9c402810f025e15dc2bf859122020a345d2920325da1fea097c8052662176c26e8ba50e920a3436a410f800a20145d384150832101c2788d6b261e0e7c8c087fd21921bfc2bb857f220204ac146933b1b7a49f491c910c80d300d420a840b08320274002811509e204bc9c980690df24cc438086ff0aee15fc8758f710b22480c08784d325da4eac084832b22e6072c1744109807a403a034c12f006a105420c8115000a497404e80ab09e204242c0859100d20cac93787ff25da1302034c0350212141c2c8812f272610542058419013a045400280ab09e21ffc976818103aa0ed494994150882114401e929b099e043c2b79109052e0b7c03441d589e249ac7e6860c821300d409780050f9e106408a925d013a02ac27885770af2176c08b90b303aa38b40848e0906fa118422e81b08213045404e84f1006a15dc2ed90b31c5a04bc20c810883ab00d40979393171104be01a840b013a001408a84f1025e4cc438086ff0aee15fc5db91010a0e04ac9ad86eb05a104be01a8415022a001492e809d0156457c09785810b22440428688ad03aa18343908e2d22624c620ead15f000a13c40ea83b11e7a42cc8de80e505625394a3941d5a2be4a146ce80e4825f02748af803508320454002925d015613c42bb8579153e176c2618eb709ba42cc227812f1c5a3c940ea837d2262261c4ed8951133e28ec69641d589e24f3c96b8221055e00141a7824d048a3ae4289412fa4ba155c233803d24a628cc0514035813a045400280ab09e204bc01a81d5100a0b6437f87450b22163c81e94148e8b001427887450af10b66002880509e2500ca0885912202163c1468ba52829075601a812f013a045400280ab09e207542c891010b1e0b64368942729b218642f182432756134c37f84dd0e99134e9a2941485b30b640ea858f0b22160401a812f013a001408a84f10656134c3ff86f90dfe50543e085491a091f0692e8e2d2636116622c87a289a700d40ea858105b20cac2c78591025e0454002925d013a02ac27883b7098350548598e2d263611763d1930707aa116624a814317f225fa1eac1d322110cae08a925d013a1c8471687c085b307542c791010b2200d404e8115000a02ac27882d90da2509ca6c845d0bc64eaa16cc55703aa163c2c88035025e027408a8005015613c416c8f2f065650541db87ff0ff61be439b8871021d0cae26e846908be00f4216810e85b3155c01a812f013a045400280ab09e20b6437c86ff021e00f4234873719921fea16cc1d50b1e164401a812f013a045400280ab09e20b640399123021e10fc195816504c7098c2bf432b83aa04542c080350f9e497404e84f11b3a10e41fe857f022e0f54a3842d98aae001427894150656117481041b1984e4b120a1cbf916c22522084d25d0f8100d604e8005021250a401a4109822a001492e80ab09e242340a182bf0c322d24880858f036606c42f1935b28e64d8a01ac12f013a045400280ab05b207542c8910126b61c847168109006a1bfc6f68832806b045400280ab013a0754880935b02120b64390812f115a00d2084c00509e2130422c40359c5a0cb48808591015613c441984dd0212) (ReplayFast.packedGroup 6 0x5d493f8c5f09d226844c489cb05da0e1c7238b2f1c79391e1de85af29a538f62778e3d08563cec6de822b0c6252f271ec5350a7216bc2d58ae71e7a21249dc4e359342289c3c98aac98ef14542528d4a96f719844d08b09139638d4277854b18ee2a242898a2724fe383c5bd8c329c6b2684584895313ba27ec6798005153227b263bc66118ee13bc3bc809b206531de7128989161217a42f58e7115c231dc5448e2f99e627ea63bc9dd12a626843d789fb19e6313437c8c769c4b0ca44038ada9c2b33cc4ee946f13421e64a7b4e0fa1b6483488085e70de2547a679ccf313b935766ae89b705462682704c0d1019a2e5c0194e038a6605aca824dfba1c618f26f6c03f08d1376e7b78f8f01a2461a6ebca43086a074c32f85df1aea0cb4860950f0556318485f94be9b87001c2894daf863a373a6cec4bf2a1936263d594869acb245400289349aa71f0c6a94d558b3a165c6a9c9a3000a264a6a3c5a5289534e602a85929a6b3ce45134d31a2163cf2679ccf312a534b63c08dba99e7272c67989a09a0b3aac5134cf993a227742c189ce99ef13145184cf3944e47d466bca851069332e4a98cc993f626844f68ca395322772631c5e918c531ee2c189ef17a63b7a638c9bf132a27f44fd8c6b870e3b7a631c3f51fd5317e513901d13d930867bb8c21265d316e75889a0985b2cac75782ca982739f45134bf393c627b435589e697b3392c4e74bd393260e1c4de4bbb887a1eca5d7c7930fcd2d9686d945296af073c5e74b55810e4c1428f4b159e7e3a7c1a84b0d961a165456680b916292cc64e6898b134641fc5134b0da4762c343c98d80962b2c543c98b0d961a265258acd4d16292c8e9dc83c094c3298499787e6962b2b249b68b0d92e624f4575c98f1f0a2632564c97d137e2a944ca4aaba1e6271c4c294b113392a961c394b0953302fc3cc8543193929d64aa82f105360b0c3c2897106520cbc0d382b9057a0d640548a371442194c6b38a1b14ea0f5c5138e1d0d6626e46248da9080e0a9c28a4a75947233b45094a698f061f5a52bc51508d21dcc27784f50e6e40ac1ff4a3f81720b2251cc1a7188a289a51bc807165928ce1fe9503091128c60b585ba925f2b4496f49238426084414481b88fd7177c5a08a430746204a20bc7eb144a4ac43d140c98852103423140af807a0c84467828f156a353c032817b015e092c11e824925ca155c7e740af807a0a3c1908ab51a9e073420b817b00b606e405791fd0852103423180c90e220fbc0b481490215032639f888e815f0c8405780c8882f015c02c84df0372105c368951d08c5246e3ba877708091136190803d089a084a212c427084a16ee2dd80050b8123ae0be8df081df001407748d38506531a467c1d10506084a460c42d09b6118a45eca07143e288c3289448915b4f744ef48a1883a1802064c0c902f6370a44bca5d1399223e2ef8cd6854f13cc27a88bc854b44b48a640c38ede0a9c15285270186107a43bc9a9010e25ea439c98d010e25ca438c1950eee1dd46ba863b0e0e1a2411c800c90bf3c84869483f837a18fa41bca65142520ce75f922490631b1471e874a8ffb003c94147c18e1649ba3c3c1b315951d861d787fa8e8b1c3c3fb47218c9e1e92388c17b28311bae1d388ea8c1b1c04a054097812e27622fed183111916ce095906a8b631bfc40845ad8bbe196431c459f839a4062269c0d11ed113067a089f288eb120c2f3827921da39b45a5863a88c320dc4d0445d900a4a8a22dc19303b91166112869e88af0b7450c8a1f0c963582226cd4f03160792221c99d05e626121e9c6f9100a1fda19fc23d04610cb60e988e686570b6450e885f14050b6672d889712d90b463238a4e8567177c85b4297935626541bf89be849f2b2c0d9805a8187167c06141d78bce2e620eac2f91471060e2f38669208504561f383ed1ad609340a28378821f264464b89dc81af272c17c89a0816f0d6c5ef40978f32267201ac66b2295001600280350de60454055810f0b2244046f38097100a075204bc10f2202001401a86f30b22379c77d8d7d0b0202dc04b8115015613c40c1824f00d64c6c0eb854901ae14da0ebd25d0ffe057c1db90451062155c05881d6849f00d408a80050156025c05b810f0306497437991010b22379c1278efb0b02233a127c4dd0906522a0d8c5e7107d060e88080050de616446f38efb022a11d4a7e9477044a441c3ba806510ee1a7c3ff856f15920d541458605041d043e278803514d2045405b8097000a1bcc98092051b7a1dec00680ab220e4b9c6748843021e201444a87fd073e4d8c868931120c9043e278803514d202dc04b80050de64c044218f3d25ce33a4006803715d645f440f8115021e481205bc097022a001405580350e6a1bcc2788071282e2e9c937809d030616042c891011bce060405b8d7d043e0a046fc85e10e9a01b414b8373049e067c0d881b6852f152429a853708764ca20d8d2f70362155c0588df105d6115c4c389b515a6288a0d8c8312635060e01a941700e213c404b8579245606c40c182538a92144a0d8c4f1012e15e408b8035000a1bcc9378ba7282e04544da8a231392267c3e2837f0361060e08a8005012e00d467486f324de2e9c92e807105a220c204ec07100ea1e242f39514812f045400280ab006a16b42d885b3012e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b641be87e7137131c61d6837d0d4a1b641d187e125524d341d68e6b0db2381a3f0ca27251648ec3f043d18e5a1cac352804924660f441d183ad06e51f863f38a2687a30d6463887e107a2404263dd0db144e27b44fd85990fd931c686d835925ee1f645118a07142226844c482f3155b191c95f47e1a4c64aa41de8e7918e22ab463d87e0955b2ab44d050398ee61a7426386a0a06f1dcc27c84f7206b1a74351849d090d392e203858c89f713ec27c806a8a4f1fdc3fc8d5702da002a290c5210a4e165c7255033862a2c5a815c4a50a29405e1d59016a04f09d432981eaa04710dca919138a043156481050198ab24064810c3250f7140664c58c911399405654c89eea02315543de4a6394c6453a807c86f1311400e1aa834f02ca0f027f5d53320d13ab61d983b100152cf659e87fb1d5a16dc0054fd786a243e40a0805a9f9b02cc0354ce98a1e144c20a8f251ad60d4254fcce9153e01aa5b2cb6514212bce27e8af29f9708b49e443a787520e9c0054fc389ea13cc03587731f7b10643404569835a15a49a54fbb88523ea6205845e9f2b253c2a289d89f1b14e470185349eef255436e894c9bfb37f40054f718bbe19747b4d5232a093c4678889e29d7b179c24e90c71d793d4650489f10b32278a7a4c7c30fb13d061ce834e9e7b1c1c0054f398c7207ec3204f33873a002a796cf6d0c82351403347178c7635d438b4f2189fe13f4035406f9c9e01ba768ced10fc93c4632889e89a8b05b46a2406fa3fe1e8a036c6dd143901ae035806f00da002a767ca2513d6267c4da89db0b4a2f0a75ec6890c713ade75b86c125ee3aac37885e7144a4ac451287a31f1e3afa75bc6f10cca3adc5138eab1346289483289cd0bce3e3c75f8c969d6f289c40586650de2179c75589a3144a3a440578f8f12aa277c17f8c849d131bc402b86c30e9a125c7444eb5823e15f2758c875041d0fae6b5839d07d53aae0e98665173d3a7e37e86fb00153a762f386fb100a340c67584c5278a450413c4e91885a3a4a745c2dd1d224e7a5cfc5e7173d3a262f38e9895cb200c5724e8793c6194c4b04e7d93d226144fb8a1f1cef160c8014e6d92de36ec4b044918b6a16dc21780350015086e10d8490852708ec1494e678ef64afa730c5470f45397e00991b89cb726ec2a287a49c8f062c0ee4e3d894a38e60a685929c6f273400289bc87ab0ed41db83d5001538d601e8f2b01a630ec0b08eb494870cb46eb81d31486204c0b482e5086a45ca712c0d115c138560028e150d3a1a6c8668059218d385600286c70d92431c86686a29b7b16dc2da800a9b0f44049fe4d478eee104c8dc4cf3805600b461e88c684b71f9412d87e899cb19dc5a44c1b92d20c744cd4b7b876e002a5aec9bd12c222444f14af1a4d61fe426687fa95df129c2874a9780ea0f02495c50f0a26129c389491f99ca184248bc54b085e199c61988cb9d8a127a464c8031c16390c81f801690df1e0448f481f8b323ec23fec6551f911896358836b1b9912d65a786ed096a1892032c39900c9003602c81b480170034007800b006e232a028c65f00a115a611d820e80cb415417440518bbe18f201bc017240a1ff42b44017802e207a018c7c91a8d005e028800d001e002c01b8031002e155424f4017801e00340058673002e001402888cb001e0034005886f122e38dc3e18a971835005e006800b001e014400b918b119224ac36f80649193199ca9d406580ca45f4464918a910316545e14065801e002c006888080a3003c006800b1102207c03288ff00a240dc8be8bb119e6462a421c6d91fcd01965d88065001e0034005803115e22bbc4214af18cf62bc2577d18b103e201c76e902700160034007888122fa4df40289037006e01947eb892b0cc218fc36c88c998a636f242ec555146d0146007800d0016210c42e88071b0e21bc3c28ae51612198479e806506320b9c1d28b1700a121765d8881f00160034007888122fa3cf4032884323162dec18e885d119522062a588c890bb1e0c3df82c30f22000442e905516ba0ba23fecf3d001e0034032800b10da22043fe8aef204e385477b831f29360b9c400880705520efa70ac8810ffa21b47128e151762462a712caef204e22043fe8e5910d93856005800d001e14fc464917d206e23fc40f8cf3879636f25bdc00f001a002ca4d82a929952ad63c182ed20fd220638e886d0a7e0034007800b006e00c44408ab50f5a127a55ac86d1e1636f429f8ced12562afc9be800f001a002c4378cdd1085220638e886d0a7e385c5d98ab511fe32944404ab5956a409c577c00d001e002c01b8f3d15ae207c2a1917c956b0f1429f800f001a002c0188f3d1f7d23262778e8a90db4814006800f001600dc79e8ad71c7115a63bd8b1d10da15a447f486da44a190c175800f001a002c0188065119224ac532864f0ffa2bbc43648c985d6003c006800b00623cf40328b7b10da2ad400b8fbb10860bcc8a788c896f7241c4214569963a0c1442144058a1e15a42024b2f965e1eda556c2c313f62dec1e68a270f2638545b68aac89d3203479b43cd934213a471a83cd0cc2389435c43cd92de272c4a98a27070e0f344fd4b7b8a96156467944e989d228448028669064e1ecc5bd880c89d313a462fc3271fca2cbe3dc867b101913a630d89a1139627ec513895319e6) (ReplayFast.packedGroup 6 0x20fe6098a5c8c63401418e832305d64aa433487b3167213c4002883f176e04a42e0863b0c7206f40e681fd085201ac0028d7f0f660f344068deb08761d343528f67293e37943188c21185a21ca6f5c06b09e2422428a43bb877605ba5dbc42d0c7e07fc23384dd101904a6094800a907f19a43d99005063a0c8c59c84f1000a01d40e8803510ae430c3ba90ad079a20342de8285176e0eec41f827108823ac241fd2a90a1e14542c08f25162a4e1a094d0ad0bd61dd4002900506460c7459c83cd09e2423409484ff02da20fca40939328592ce61938dea8b83170459c44ff89fe004c0399344a15f0c7480250ad8bd217ac03550a9886a3972853c4f127f5423683180052419421e4e287c713991d163fd8b3b0e8a41fe1d9800aa0c73a148318a189ea70d549dc823096e725dc14d8b7284d709ac0f14d698cda2a225b9cd6913890a363cb861b12ee262c7c98b72847f0a3411f8f52a0f3517c4e55073a9f2255244cd0731282226449d5073a0e60c1c181895ca0e725dc18689569fe71ecc7f987b6a0e316d485350638f9a27b26dcc6a91b7140de27d9121206d3f5e384870b00153ece9188437182d3e9e71f938489f313e400a80131b2a153c213831d0a6a14e40b594bc9ecb4d1c95789769c8727343c889ba95e3179c01087031a0605b42dd8af1186a132460b4e298016033c1d18ea89b9b16042e54d9d912226f247bc99112be275447b89a696d70a6c1778b6a814f029c035483f9f664b8a06ac41d107d00ce06a8032951709b412f874a8b83153c333842f14b613347c64339900631ca013c957004e258419c895b12c604dc4b7433992c63b5476b839905d6255c185893905523c6c4af8541004e258416e8e4322a9009e4ab830b12721dfc76b8ed505d60b74002808f12b60aa41cc802701960b8a013c963000a25c476a8ed705ba255c3bf808f12b60e64175830b12720aa478d895f0b3a150419c8e290b8246a41a7812502563d9454589691f4e4ea46e6828d0442002c74f928124a229540138d9d0e993e9e00289711942259a7b2c399055243e46f386d112ca37345fc89669b9b4ea417081d904611706714800512e23b5476b82dd12ae1dfc047895b07320bac185893905523c6c19c879b06b235ac4b785c11b990f863a683e10e91170635285c108fa126423c896900d61aac4b28a7f0bca03bc30845c18d4a13c400285770afa08e42e084bf099a0d14255869f08363bd64b486ab12c938a6002897112ae1dfc2c0896f0f7e2f5c2c78ed71daa0b744ab877f000a023c4ad8399055246a409283390b02258c4b882eb061624e478d895f0b3a150402d828d1eca0f92611c4a900923f5a19cc33912dd2a2e6d487ab25010ce64b182eb1daa3b5c4ab830b12720ce400282dd0efe418c047895b05523c6c4af854112d629944b393a917aa4554170800b019607647d38c2329da259219cc2dd12ae1dfc831833901a63c6c66a91550eee0aac714842715150ce616e89570efe418c4b5896312be150477a877505520ab41558e2912de308c4b29225081a0ce277ac96312c2257c16e89570efe418c2a082dd1dea3272831c3a5073225c4000895a9bf737ec31c4e43817232720b9c5cb02e617226a4ce431ca635240054edb92f23b6c2ce80051315247e465849f0a6a14ec03990ee8823104402d45678196159c48f806aa0b72a644a950559946254a827c5e5036940fe148874c90fb21f4174503b9f4616ea292c0b90a4940663fd87f91b2e404626685ba8fdb39e43f64f5b8b323282784c5e10d823c22776d4f527720664158c2b100d53b86264816b0015381e0e986651b0a453c0b48b27230e17ac0e986650c7e442c00582852992541c22294e70e99351e18d919c98f70c2c1788303144a268c4e6880720c50a9e4dc8d47144e1784309819f054e25c44dc8c7b12aa4084a1089cc98f726e41b187830bc2184c0cf82a71dda25c2153c2a7137217846d789a31c0e1844309841b0826067c0d981af00b601ac05985130b02289c5ca8ad3203231ea703c9b91a8f1a940438a2698f70bc44aa4bbd8aaa4532153c9b90bc213c41538ee1177a06bc3098a270d4a0d8c63d4bbd937213c47708a2706c62ef43528c7b8a3e289a5dec5e10c22184c98488ef14d33fbc263869c833b28240ce8a27152e13c41538bab0d4a27bc3e18d0514d12eae11685e10c2240e47f78ba0833b0bac50485e101060c744aa89a3033a3cec5b182b100d6104c6a3861117563e1c4fe90150b2212147ad419d934617843bb84ef054e277c6bf822d035e02fc0ce81bd18792a5e2f08f3b16c63c74158841300d5225e7618f1c8dc31bd437b800a82bf057c0ae82e8895f191437084af0e3d1f860398a9688ab19f410d43d18d82379c352837d0db21bdc34586f50de21cb439886890de6002c0b2816d07a21f849318455112e0eec1aa87770afe31ea44bc9891422281c0af83ef177a25bc44b83231445225e1be8a07142226245de896f06424acc882840709de152472244558de61a9422a889718e350ac4dc48978d821bdc34586f10de61bd400581650d120f440b686a5073a0d543bb857f21b6225c4c544558de61bc436086f70dea002c3f08c708893083c2248455123531c636c87bf24c6381a3f0c72d0e561f8493b8afd1a6d1f861be86d9075a1f8463883ad1cd6)) (q (ReplayFast.packedGroup 6 0x26c03540a5814a01aa04fc09f00d50ab627a806a813302640354131855a01aa045c08b00d5004e00981308023004409840dd8022037206fc01101bd039600880e48a7710ac2a8853aa2233e1c81c50f3a1e62832886c53b0a7216dc2da9036a2132914879d2bf0c9e25aa5b2cb6513f51fd687986c1054e287c5088f8709de1fd420c8e448feb14fc3fa8a22a1e70a9c3608a2325f6287c5118a110feb192c3fa47c180ea01c42dd87c08f5300f43d450c193da27ec2cb89dc96cb4a2c69a8b64854f2ef4070419d833a0a9a5dec6751f862ef209dc14502763f2a070d0eb0d82038486050ef8196253a875c6730aaa10645de949309de00fc1ff50e3aa4a289a869c63112e500960128958a1832034785502d992225f27f4c9d50c9a257a7dcccb513793ace4018e0b0fee1fec38483a9002d39f64fd89cb02ea254a364c6731e3903867c385e101c21b2448784ef0a960aac1568e4508263fa2364c6c901c12b8e4018ae294c3047483748719cfa271a364c04d0ce6155420c803f07fe2ef2070c0b31f0e1b1c36085e11e16200c3398bb30aaa10645de83291e3a185427784f3016a063428c804902823f2c364845f218e10e426586a28143028407046c989c212fc93591708b4b16944c883871375147636f8a60816702cc27886c92202387a059c6c922023e1c9ff80050bc213c436490bd21823d64965925d0d8202cc9cf8ccd256a4dcc7598b7112b502ce364910109e21474363902d016621c426a40b38d9242f4860910109e23e1c03580b31f3d3d667dc8fb500d52b768028d5515b917fe7ac951b1019147636090bd0d923e1c352851d0f36497488090d30bfe27ec9ff879b142249744a9854714c917fe87189af12ea26ac2ff90e5904e24fa2ffc4f1000a12d42a685fea1c713c4043898114ca14fc25a93f4a1af27cc413894aa1a74a8450f4cd599aa2d0c03550d189e2387a28ec6c9217a44042788e1f0a3917fe4dc89ab0bfe269a28ec6a50a39048e091806a972b2e5473589b6a1933b5c58e50c385d63212860c4f1090a104c6c342a7854e262a85fd06f232e2b1a85ecf87024a1b2427891010afa1214811cb6305630abc1584f8d89520fa41f381471c83091c02d41f38a36165c0f983d898fb45ec8ba4a3f8eea0b940cb905c8f7b28fc08844b5816a1644289427b943e1f0c86b81f3800a27a20abc58317fd032e3de855b012e2b14192827b13d200142788bb302ae267489b87b917a2190c1cc82a905c2349406581bd1c8247aa0abc27b13d2261414d800521ae2b1419287bd04f627a45d98a03000a288404b8a0d01ce24a4474815728de25aa0abc1c105de192463e81bf096a055c0f9427b958a0c9413d8bb3140509ee5628a1f130a1e0c192855b0f7a28347c6899d194a28843e4829b078a025c474902312d60bbc0d382b906d607ae32481c103d6055c0df84b504f5408e3de8a0d0baa2b1450f83250ab63e344ce8985194a28843c187c90536025c6ca8d4313b131f60e082ef0c9231f27c6cac50ab63e341928ca49f1b013450187bd141a51bc4b58649158a0c9450f87c3012e28847c689d90b4a48b41cc82a905c2032c0de91eb1cd251a40354f8d864a034c58b8bd0958b51bc4e38a1f158a25ac3de8a0d1f1a26740e089c7012e43cc81289849fc30bd414d8fe09f1b261450f831f138e27dc73b89e9000a42e2065c01101964172771d49310191ef6a8d87bd1f1a20323decee30f7a32e45018b6f05d60c9c4ce89c7130a0a6c3c2896b034e3d0c50f47bd864a1ef27c6cf8d1eb11ef62ad86670f793e3650f88031edb271c562c00513d227dc2c187c315892dfe3338f6f0b820336066916e9027408c99584351f19154e18f80d30aa61ddc5bf84fa8aa70c7c2a98f2b148e10dc796816d10261dd4a4e4f2d99aa3db2409c553148e10dc795816d293a204c15582ad1e593c9e1868f269edb3db42998c60a15b05b4a8a409785ba287404b8a210f1e1e443c98a0d13b22674333842f15ae13bc06c90ad0b81025e04b8a0d0f2a276416e8a1d0f2e26742a7800513d227dc85e8ae3130a271c8dd8a1ea17b27dc00289e905ba287450f85831006271c3af8ac59922261204bc2dd143a199c85f80970a9e10bc7638ac513ee287c4c284fb217a44fc92350bf85ba287470b8097122e54ac570409785ba2874333809715ca271c0028e7c99af28841ec8cd713b142f63c180051b7627a2389c4f12202143c289878d082a1c4a85cc55519f942de84688729f1727cc7c589fc991700140949163252a1aac37390891612270c64590b0a1674a543c091629c27384c4ee50898cfe4222616ca090f02289a603cca1185a301a844c00503420c8c7ddc80d15b53d962ed84bb007a50e2758c54b15fa37ae3dc8d5586462032616c595083a44e2094c55502512ede74f863e8e733d9449e89730606263a318c977070e262a0ffc9951aaa2642094c669000a40143d992a9064618c40ff880d0dfa1bec09444ff89e213fc2bf92b9237107fe31886690f6600148028323101a1cdc39c81ff0c6e119a39cc6690c621ecc00290050646203439b8fbb0e723a7c59c863d176e13c43bc84ff00d646e4220915a976f19a431887b3000a4014191880d0e6e3eec74f831d16720f3495484f102da059c5db8581270e4754a934bb789e2487a439c9cd1316) (ReplayFast.packedGroup 6 0x3da2524c773149213ea704c435086e38228f0ce9f0e9947460698a63229e467621a8120a0b341644f851758d621aac44f505f8a3616748ec90598d5627d27fec9d70d56274a7ecd05f1fb23ff49238ef520b2404a875c8071df9417e7fe8fd9248e25bc4c490598612396461c43a387420e8c005504f817227744fd92fb19393ff67ec82eb248e413c4b78ffd1395413e7ec82eb248e3bd48278ffd1381413e77a8fd905d6491c35589c51ffb0c3ca328c389fb33ff477a8fbb061a4ec47ec8c5b1ffa3eec77a8313187251649235013a98225fa7fec96f12a60c1c4c44fd99fb225bc17d89529fb33bd417d8fbb929a1aac4a44f4f900a1be43a484bf07a53a0633184dd0e9131ce40286f918e52a2e37c86591e9e20141598a8b1c8d37563d18a229b0f361c0b180109b0f4dc40b180129a0f1b348d146ed969e1bb48094ced964e0b82646c66b01dd319632f80ee980b199c6468cec96db067c8a3491f8a9e10bc48f803f064640124adcfc32195030e061895a934b165461941ab8bce3d62061c0c31842217406181ab134a00fc4d9c65b0aaa10642328469085a0ada0d5c1ab10ba26ca0d5c9ad12ea26dc3598783239606ac3eb42cd833e0b324d2c0c30ab206ac4ad8edd064a201c41589b723964aa48ba495b92ea06ac4d289b7239632420d5c555035626344d5895b136626dc2c189a909e2030c4ba86610b021ecc289880701522ad44d241ab9356256c4d989b70b0626a406186610b0206ac2a58d4b2096154c57692eb03b62e7c9c941ab92b626cc06186612a5e26944d589b70b0626a400289b90b02269c3c88b6d136e030c4ba85df0bce26b40d589b096db13c433087790242319402a8b6d07ee0ff42878fd90c723bf436c8807180931962788d0707ee358c2878c498ab22f125b6c4f10472361c2bb83f51ed1256e5b6895b13712db64d580051352160c4db495b936e2db44d58583135213c44ad871d0b02155470f850f135a3ff420389750ca631225b6cb6d134a030c610c3231c2d2db63f1871d01860f14586c6671f7506fe0c581b4825f199c27b85c08187030c0df812f150b0c645d949af8ce62d22097c9a5135606fc09780c3009a155478584190ce624fc01f846908ca05d426884bd056e1cfc5a487730bca18d470f8cbd0b02222e2ca85cc856f106491784e11692186402c904e837f26bc097895b037e26cc326898d018625d415b89b916d62694875905e856f25d400289a9056e200c4db89ab0f0614769c19112856f3c2c06141bf976225d406189af025e256c4c681c10f2e06fc4038f0a837f26344d28c21204904be0618675226e0adc4d3854b025e26cc5448281137104be0978975136e1e0c1919383239644dc4d781bf000a26a488989aa837f26343cb81be856f44dc0978327127e0c8c4d2898d1356216c4dc8005153226a20dfc51d137104be5d980c39356030c5d889b3135a030c002919d1351030e4d582b7025e269c4d68a85239626bc4dc859d16da256c0618543127e478458640c3935e26344d389b90b3a472c3c781bf0186396458640c38382269c4458909127e3abc17d80c305912db62aa898d134e26dc0e38dd4856f2a1442e855523a20adc74089a8856f26bc4db84f1134a26b432481e712ea41649c18301118a319415b412f950a152c09789a916da4a9c74051d192b6473618e8b2e9d0326dc4d58583135a1e048e5938496db26b454289b9135e0a044ad86491d010a065b682809d0326344d789b90f1e26b40e08e810b2a228489c4e81935e26340e0854b09de26e43c789ad1d0202e445085389d032a144d789b9239626340e0854b0f1e2c3440387b71a9a0bac1644b0d9d0226e2097c9ad150a472c4dc89af025e2634586895b0c92070433c854b0f1e1ecc4038601083a4a3c89c4b0d93724734140cb090e722c32097c54b150a04bc33d9134825f26b44db8781135e26e42ea895b0c9204bc4d886ab050234a482542818d561e0484f412f8a962a1409785ed090a4b342c891011d323b3437092eb01b62b32097c4ef12ea3ed42a58a85239626dc80a812101b22b3482e85af25d60c6437089a514ba1cd4352812f0cf2412c6a5843b1f9a1d34140805a950b47444d7485b950a216a8f0ce5923a34c5c4db51cd864e26bc0028559165e156400281c7136e020c98b51cb936e2e540028e3ea3770c4452051b983a60ab4174519d90de26da8c3c3a5062a0f9a8bec305148145d67fe87d697df168c5f751738fd634228b7c31b0aa238d28b5c5e90bd639c28b4c05b284e02c28b2c1310ef13d0e3c18f429fc71e0c7f14417a596105a061c765018545763df933880c71e0c03150758fc641d273fd25d1cfd452e3c28bcaa28f1e0c15c51458a86173a257c5d5095d36260028d88880b13f420244758de211d28a0d235296944b600293eaa02b048490b4d8789e2361a707c3cb20292aae04b8aaa98c70054631427f82ce09fa68ace0f172918963c1862497271f1468a4065858601920d8c70303610aae1558b92a257049ca93512389f64c8a80bcf2125ad12d627884b49bbb1e446ee4a5589fa295265ec4fb262930fe65e82b098330aa480b44f58e0630fa19ac4f306690ab660c8120826313cc1564121855604c2035c12100d5046e08d806a824f049c03540d981b201aa058c0b100d504b6096806a8137))) (q (q (ReplayFast.packedGroup 6 0x2fca1243e189a217320f5c78f0536069c0f54287850e00dc16987cf0c8e458c72a910f051e190c1f08ffd2392304c3bd886d18b601bc22685511a9e00f4190807500e221d410980671a36446c87e8baf071a148c1a989ad26e226c60588110935b109c205843e90db00dc3e7910f0c860f847fe82d31caa21b448581432025242e18a8551007a0aac3cf8c4309f605ec7958ec5001521b616987cf0c8e00dc887864307c23ff43cd8e550a7e393c01e8f2f0f3e310c762816110d91f3e1f08ffd050e304c82c877b1caa235c9128fd90a7e151c33e8fbb007a404c1798c5b1e5e310c3cf8ec50e03058400543e1a0b21504a2482871826417c169864728c10a1e82c877b006e39543528005100a2fcc2c182871ffa15042cb92251e1e3862143ce55050e2e9c40290590ef600dc35283e11c32489495f85471fb23eec147867d1e5e11321f0ce55050e201426e83a70ff50a1e82c800517e6160c72a8805006e1a941f084d10f9e3ff46de82870e021d2c33e92028f9f16542a085c887c3416472a8805006e1a9470c92091b7a3ff42a0944887b7161c6ef42d3a42200de1698c5b1caa0f6c37c8c130f261b6401b8c390cc242343f287e723ae201c57e905f1ff90f6e01b8c3905a6316c72a83db18260f8440393b120b247fc72a8037187219841f09059100e4ec41ed8c1305a6316c3e783cb1ffa152c3dc81290651225609680a68f9f00dc61c8e5507c241641ed8c1305a6201c8eb93b118b61e4c330908d16724adc06183cb203a1fa47fe8bf30b2a0954854913923aa04b413147498ab22cca355c3291df90f8601b8eeb18710f6e72a80371872198435288010e92416417f80c3226a404a17fc8010e8a12fc2934037a0b200dc9d882d318b6325c72a85470a821f3c7dd8ffd1c4a3a7a01bc03720b20bfc2a385411f7638947fe42ff9caa00dc03986ab05a6316c58e8fd905fe02bc7dd403785a600dc7fe8895202500de4d680371caa3a7c35286ab20b21f3c1f08c1307b62fcc1698437171618fc2f581dd121647ea4d6ce551d3e1a9435590590f9e0f8460983db17e60a1c3a6890b89a2242a3e7ce550a8e15047dd8ed91ff90f864028f4f23d90f6e16986a51caa1aac00283db0a460f847fe8c5b18260e3474f82dd085e18fc0de87cf1fb22caa3e7ce9f051e00d43a684dd006d0f86609905916f2316a1edc6a51caa1aac74f83e1073600dc26e83db1d010f863528e550d563a7c1699013112a3ff485487cf05620d446b584df07c1225662d82f311291f3e74f90a9025a17ac5c58b968d5739543328fd90c86399a291c9b10d5626b2283c5831a25118e2c08d12876f305c06c82df0bd21902169cd4521863ff41698c391fb22252169ce5505a613742168d450cc63be401f855508cd0b4e1698e550852198c72e86f918261b6486191fd1ff90b4e72a86630a0e0b4c74f952d00150b4e1698fbb20260edc2318c39104e4162231c0c3226a41621dbce550cc630541d6912a85a7395423182d30242430c7fe9013076e0b8c18b831f18724ec45619058876f1f3c8618ffd1caa198c1be90590a460edc5908c128a473a7c033863e85a7048416994a105c50b4e3318c1502420b4c17481db225600da169c2d3075a2eda283c52321863ff46a28fd91df241642838c388a4710748618ffd1a8a3f647dd8523190a30e2291d0c31ffa41642a18e55202644d40618bb118261e4482f8dd917e613c48ea812d207641aa231d0c31caa198c231841d085a10a48858fbb001202e47fe90591462150c8978bf30b2e1394291512f89e241aa885c0cf172e4b4244ad0590a0f150458e4463a1863ff46a28fd91caa198c60a8463019e00cc7dd85e90c7a0b5c82c8543163a385c61c44639caa198c60a8d451d3e3a4c31f8e5d0eea076c16f92d126e200dc01f9481202613743e7846308ce22549d8850720b23f1c745cc910b062fca44ad52f112a3a2c61c50c39caa198c2178c1515c2036c8f943db87b61d326a2ce550d4a074c156910b21863ff406d91b1085e0ba43b98d44a18739543529213063a30e418d90c31f75442e9098315063a074c885866300163a7c142874b10ae202c2dd912ea427074c88582ad0cc636148a7816900163a7c13094c9006a11143a651fb9caa0a3c352867d0e9947a62d785ab001544d672a8679226a00148fd8bf2a26b44d48f493b11caa201c60992b70f222bf47fe51e986c61e0c19991e922262fca8f4d1351caa001460992b70f1e47a4330921193fe1aac50551e9982644d495b879318b61e447fe854b0f720c7c7c28fbaa26b3954199867b2422304c8f48ffd0a9644d4140521186c60ccc0028bf3240b1e0c88951e9a0be1e44902858317e604a472a83330f9e2c248f452059caa19ec3c186a520ee2c4436c93b1100e4192901cfd9221e399a8fdd0590b063954199885d22321f3c9c250318f224ada70cc6432062443a5b7c79b1c322dbc19391faa3ff40745f94e19863e47ea5b7cef518722dbc4ff8e5518b647fc0e0832520263864a028c129c33270462d91d720492dbe4ff80e70f2e1e3c70c8c1316de39528ffcc391caa47fc6098b6f90022dba8ffcc391caa396492151fd98a641628fdd4651ca946061d49180a3e73a7c85480d8a3db3a7c01b82870e9547ae5248538a3a30c6c8e840cd949214e429a80d1019a) (ReplayFast.packedGroup 6 0x3a604b8a1b211a28640028e8301d10cee7d48f3501aa1b6c04b8ffd000a0cec88d908d19211b6e04b80d51ffa001419d86d906723f64061436d9f762c0a19dcab71d06160c36d89e482e7324461b8e8281d3260c64889c481ab3eec04b8a2101aa287c4c28783000a27a44fb8583196e200c57e40d5800a27a44fb90ef13b221c457290c2812f05cc04b8a1e817700fc48b409782e63eec19d87e301d23d7c7c480bb13b20f647c88e1721de150c04b86d905d60c644ce80bf187a035429440bb8fc63eec0748f5f1f1205cc50a90ef125222ac4748b0305d60c644ce8f91053602ec03140e98fc63e441e281730fc63eec438880d155603a43da41738fc63eec0b98db50ab21ecc192880c82e71b744fa87e31f223ddc60d8f5f0dba286445388e50dca0cec7dd86d9226a25a401f830722c61b3c9238f610ca6069c70e8c9f01860db41b58555122e30144eb859d0a8605cc2c08e831dd6385c1eb855509e247540db8713223a077431d877519d1458e4d9833aa26b1f8c7bb8c1b1ebe308419d4c1b8fc63e4436e8c1b12d251fc50c4c1b8fc60f1440686dd1f76079c57e87b513ae216c60d511b938e271436d89c2a21743bc4f489f713b2430e54c899ca0ff25ec49d8a9912e541ae6b38976a0bf2a644d0503b9b7627c27e0cfc113a1404e8bb89f09cdb4aa4736901324e2160c4f18d6712f540c64de85831395404e9548bc924e13ff69cc8a129fb32f3479a4fbb9f76199c19d8a2113ee3ea400289e90b0619cc9ea9247211a1f5a7ddc6730cce3ea419d8fd9143628040028fbb13cd3f6633986671f520cec36d8a1313fe00144f28fbb90de2ada7d4ca11143e1b6c50c4d0b855234346854f71a7ce28427b7d20f257d3db63c089c31fc22662685c4f11a4a3ed454f812d183215f47e3800b2522342a781c65b1e053d3e56980c29e7b19a427b85e703061bc45c591e92602002a787c6f10d39335e2f9879b1d4e191c75b8a1295432a849dc85790afa13140054aa182562a825e0c7770a1d2d563358bc09557001451084f1138e09ec87789f716aa34944ce8aab19ae390678c883496ab27dc13d89c721de032c3ba8f0f16aa3902787c27b114a032c79284f11e89390627888a5155e3f1c2be8d4b0a2e28c42dd92070bb52d561b48f25289e2c52525cf25162903a67b680c3053a1e0c4e390ef05d6025c51080011fc60c744ce8aab01d22f72303c9770bc2292c4e4908d0bca178c3b9850f0a2a391404c860716aa19cc30c4b558eea1a9402484a900b6272c120835516a9181e52589c90bc617943b9851501621ce404c8e4512ee17843ba819f0c0e1ee419481b313960dec5698f530185292e2ef89c30ee6263c7878977145e0a6c52586430c96271c20c85151c8a02a43688e5b0c31292e4c7879b12ee0a6c5178f0f0bbe270c2f285e30ee6174c20c850f0a2a391405480b1149606f40e0895d1c82396e0cf82bc9c8319dc10d861909523902525cf0f12821ce472d898f0f2e292c6ef4f0f8efe25da71bc5970b3a38da39bc4190ce615542348465097a0ada35cc7e31c861e4c4c794b30aa600fc3308f370a961ae416bcae1085e119c16b87370c7d3bf68378ec12a3204ac79e4ef59e3a1854308818b0e5a337a772c2b109a93a2e20986169d033dbc2a880d11ee214d272ec7f70ff20ec46de4e558f26023a146c7e30519389630a86190bca178c36886cd06e201ac7a94e19a2b607342b44de39922262a6efcbc51162448a6a2c14906a534661208352851b26041468972990b22440614c0b814a302a62dd2a917c2030c3f1936518b64624818897898b71f8c772940c982719a45a04be1812e4dca5b7c5e7055234940278131174208b468e8faf0016470463048b58bd20362169c997133622d41694b2d883a2d1245ac8071dd6201c4cc88b50c9225642aa8d92916b26644ca8bb11346301c45a4aeda0fe1fea169c98f211a00dc16941a18cf6068245ad3e313211f3e2c18c088b87423401b94671cb2263ca3280e714ba3882169ca5d12e509ce52e80379caa21ac61c82731f7600dca338c5a806f21ac61c803704e63eec5b78781050e4ec48098fe128de3bd2139ce5510d630e41398bb1182509ce809827320b20a1c9d882d3211a00dc3c183690fb6170c8a042d3850e4ec44358c3904e614fc809911905a61e3c3f180e7211a44dc82c808f0a86030c7fe8e8b055242343898aed25d60eac10e83571a3222d2139c0e71caa21ac61c908d050e4ec45d88c1320b205d413987cf0b2a16645f9901315db229457647cf90d630e482c85cb0b02160c6a5904b27ee2fca139c287276221ac61c8b2d20b205d47fe87cf1bc621ac61c8e551762416414393b118263ff41e58c5b226e19e42aa901306d2039c01f8ef5006e1a94233906909961d3413988f2965b21ac61c8e550aaa2cb2436cdbd288a134c005486b850e4ec44368c13000a2fcc82c858320c63244809438b871621aa595c55109f638d2436c28727622cac4368b1c96570b4c59586470f362f8427791da97c314fc01b82d30c8e2804887879b050e393c8ed8be1063638d25f0c28727620b4c5f08c5a9667109c7d44b2b850e4ec446b886d860a404a3e7ce551002417c6094287a0260a1c61c8e55100e0b4c01b86791cb22ec42aa8c672a5e3eec69b81c71ffa316c77a8fd90a47)) (q (ReplayFast.packedGroup 6 0xac41aa48378bbe001432f91010b222ce40d98acb0e01042e002898b202e042c4d192b105e20bb45128955139a19d4810410b800a262c80b810b07ba27349ae8303144a020c4aa43dd8cbe20da085c0051316405c2b3810b0296440428681b307ba1b4430c45678cea03ba1eec10b000a262c80b87010a1236ba085c005021602cc1ee8a250676164436843dd821600144c580b30d4a4834513877f2439042e002898b202e042c88b81b32201042e002898b202e0bac2f0810b144a373c19d855918f62552085c5e50bc6177c3ba8773000a262c175879b26ba4ac418580ef12aa159c05382e305ca048c7d280051316405c17581b303ea07e402d810b0e020f743a95017907e25c41848a249e8f3c8480b8f470af930ee32c80ee953b04ac54e40dd98662b840b580dc8e03406c5108241144a19442f992ff13fa5124520853f0a8e3afc4aa898b25a60c2479780d318de25c4215803d18762e343804241944e4bfc5128a211412090435292bd0bc20afc6728a1312e22914184898a9ac72e840da4cc18736325423e8366906f0ab48b942419412090420c89fd144e4bfc83542419412106497f8a251442160468284f11ac6143c83388370166434485b86d30eea178c2f2824d0482330404c8354906f13c4287853f106d434650484190b023414278850f0aae358c24e8f2521bd430e11c85bb0aed42de30894d90da541ae6dd87d713de472483385e101661842833c65d01dd20de15f8836a03727345128a2113fa262c9ae877f148a1e8c95f8a411586284c29f86431412001c2ef90ca9fb30c1495f4eb59e4205340a48eb5090a029a7afd3a927020b8a7a8c0b10a293d3e00a85ef179133060988509198202647e384889c9709240a4805a9a6b04843bc4b358bc226ba56fc1af0366016c091927a843f1bdc34e821f238516962d287e494d343847a88a690b3234d41f989e494d327a42cc89f68b8317042178c1509f528ae33980e10bc228aa2d2c7e70b4a2f4a51ccb3500ea3fba515c61311de184453486a0907f20fc439898b145621744e64a2b907e289c339841910764234515483f92e228244c581a71ebe284c7ec89cd060228e433c8a2715be50dc01f883f1c963d3a41fca27211a20fa725c679286e262c2aa87b3034e1e147258fe98552295c2348f2509ba2c5460c83ad001528e64c58f5f1472284a7ecca271316155451b8a211ebe482c5094f61a6ee163c6854f5f9ebe289c85b8f5f144e27344c58a091ec213c468290db22953d863338f61091a10a42f38f5f144e262c4b889cd060228240d38f4f1f530ac43bc4f918cce13bc2e04f89837a409a7b0cb0d1ebf199c810885d12aa0cec4b8898b060e28245138e1d0186155470b8eeb07ae0f7c6d481310676179c3338c051bf63bce3bc842905613b8e2f38caa9d2b4f046c44adf878a2b7c4d14e838536451a73acb11018506764c58a090cb606744154e6d8162144a5ddcd25055239a4098822d179240e45dd4d2d82ca0042674ca8f1f9528e64b88a211472282265bc2a919552b7e4e68a2712e228240d38ade97931a7435084c7090d2eee7088aaa97033a8438c4aab869e0eb41d5800a94eb1f8c161897912f6434c16d4a2b992216048688d04943735fc3f248ab9fd228aa439cf0b1dc6223a19dc33b10e6223e7858bb3101a0c8c01f873690e7286c5108a270d5227f45048c2d10de30244f7858109e242244b886530aaa143c2038e7486770cec7718f0a86770cec513908d10e6546c779433b944e27f451083271766282484480e990de27ba06ac67308322c0c082901a812f03a444789dd01d2223c4e8809713be035419d8fbb0db200144e789d7211a296c7098db8911f0cec4478b0d0676308453a488f955629d4455833b01aa3eec36c800507aa30dc44789930b062e02447c6d91f760cec4558a75177630dc193800501aa2aac04b8bc9111e36ec6964c3794b64aa25e4c005211a30dc5e4858302e625ea61bcc3712992eee70b833a955729d4455833b01aa2aac7c443d587aa0c741568d849557001458589bf114e25f253ac8ab06762aac4478a751f12327c4df488f8676035404b8fbb0db21a9495e86a9248e2714782888f10062eea53acfbb012e035419d8aab196e29d46748a1b15ca2712674c6d91c2e296c18c906b138129d6555833b012e3eec36c8ce9000a268c4e68e170aaa296c8108f6114ea3e42674c8ab15560cec04b8fbb19d234b64f78c9f137933a636c8eeb14b633a44018d2d138133a66168dba996f25c44ae8c9f90063baa555c8ab01aa0cec7dd86d9211a2aac4be8a5f14b627c2555caab000a22ac06a833b1f761b648468a5b248e446464f8a5f20cd327e88c8dbb13c52f260028a991792279a61bc6a91b76251260dc07500e216eca9a4aab878a2c3419d48ab8676035404b8aab1156286470b9137227625bc4c487371ace281a555c005144d22ae45584e513d922ae36c8fbb067622ac52dd0b5142b155489f84190262062c5d648ab943203a486089fb0aaa22ac2a18953122649ca455c9a124e651bc74a48a7a11a05ca372c9d1132a50bc4be46dd8c2a0db60c58f1c81d30cec7dd80e906da0c64192891e81d30cec36c80e90ee63e82074c33b0db21ad436e833b0db203a42488a5a81d31b74002924701d2035473695088dbb3eec36dc80d15f9) (ReplayFast.packedGroup 6 0x466c11741bb836e2404030805f00ba011402080431e46227c1ba81bb037a2e7a0ddc1a700fe01ec0f4830106120c1c486892d1cb223e20dbc5e703ce018402f805d008a010402188ef0ace227c0db81bb0316092c4198f0f125120ce49883750bce01fc04086b30ca620cc31d45679262240403f807d0ace0f3e486836906020f3a36ec6c10775159e0f388ef12020dd42b386dd107624a236ec90103ce23bc2b3893106ea179c03f808118e224b478186dd0d4a18ec36c87248acf183c49885e703ce330400281c714e213c42b38fa9120a24243c990f09983179c34e86a10e0a3fba638c78317130c245b849fd96624afa423c9010612211a1bac37513fa2cc6184890086eb0dd44fec667125920ce36c872286eb010c022805d00be0184020865d14d6227a10fca27252a0f0a0e3c0e9144a087c2f085e71412284c0e38955110e27f20e3c21f0bde0dd40e387ab01622e2210fcb3106ea071c3d580e9144a1dec4c5821f1066282462f9225257e4b4c175830b024225542788bdb07463c6c75f4833835e445a10fc98b06ea03a4512877b043e20cc4aa830b18e24afa419c1c706ea3c845ed8b310f5603a4512877b1066277c6608a0918be4b4c09083a321f533061ba821f222d20ce10f837501d228943bd883318e3317c61d8a089067146c07488331449317e66b86511441087e074870106ea071c7908bdb13162cc43d580e9144a1dec1478c5f00aa06cc124821f1412002c66b929119f64f6c95f4c5f837203a441f4b3181d21c044b8837501d2289459885e70de21a744c588ef164a190c3098ea6966325c40748a251426193c4c58b258ef64f1a0e3c1c706ce2c944dc80e9144a0b7475b92b4964b042c50480e9144a0d9c0e389b905ba03bc95a80e9144a335c0748a250ef6262c73392b1061648944aa890b1d7d2a762f38ff686eb1a940e38c7086cf03a438041c7953a03a451281c70d4a02cc50483670eee0aa415892b1090a0dd42c0857d024a379c5208a2086eb03a41ba8a2486cf071c1b387730bda17bc346868f025a536c2be4367838e1a9454e80e9144a1dec1b3822b073636dc1a74367838e03a459283670d861c02592cb251e420e748c5848316622a1c351833d069630b68808aa09663071c07483d10e012c960e380e9045a2c945638b310dc21c02598c39d27992c9634484831e663b0254ed0db239239ac07484f1038e1c046f38591024a0dc46e741c7953a17b42f7812d164a071c86f91011ad644b2592c5ed0bde04b43ba869908fa35ac1aa4a9d964a3304598847d090635ac54e800a96632e8474a4b2585620abc2428e94907f1784059906716910cee88090c2838f2e846c440e9907e15540e380e90cd240146aa87b281d3071c19d883f01d22ef450440e9838e28844fe8a2701d2071c5108a270d6617cc6168a130c8a17542aa803909e22c920e3c83f0aaa071c62f85551662341401c90a69bc74fdc2894b319662341668290db107e15540e389cd1bc6289a598c83f0aaa071c4e689fd007213c42898b3113724b3423e84851df625540ba898b107e44dc5ee89a29df7071c25a80b106e6379c02d828b1bd12cc62aa883f038e2cc462f8954966300e4685855509e2144c4d1883f0aaa071c4e682f70152289c4c587831661373e2be8aa1090a0ac26a8cec31e0651f4352920d14b9341e25d8fee9877178488b4be38bc24c725b6d5232159140620985011a692b763fc95430e1228c2565c3231b9d159e2f08f588777179c78741a1800a235204fc29b1ab100e60028039021620fc2c0809f030b0c8c081c5551b49027e5048a21144e27343598cb5131500e6002883f0cf6159c08584f12202164401c81290de230ec59c86c51df6179c54390ed197635f40c290430ef2547c2b78017013e0eea01cc0050b2213c40858c2d144e159c4d1883f0b02498c2aa81c7139a0684175832713160da43c3803913be040c5ca87da82070da400291010b020ac40c8837d077a0f045f187db017242340818acc832344044298f3f15ce2b3201cc4f10b221554002883f0ace44040d083270f0e071c4e68a2713fa25540ba82eb051619ec4d1851b0a8602fc7c094e113720df415887791e7e04b40c881970072083a3c3c40b178a14520d0c005034220fa085c7870216159e0029137107d042e0858567159644040d2c1b31f49042e00292ff144a042c4b88acb034a4afa565c00525fe289c2c090168acf001408585670cb6196432f8a2525fe28845b88970906f04b41aa4787800a1e1c5134567800a03bc2b3883e8f0f00143c385e1106e20fc2c8833b0da244040d984191aa120de00287870bca178c3b9810b144a2c7429f89fd0a8e255420c8f508f0f20dc002878714262b2c56e833b220202cc0d9911695bb0014510810b144a4bfc5224acb800a2884085883f12e2289497f8b70906f341c8804787800a268c08585df106e27343c3901b0cb2289c4c5829b06d216445b68aca8f0f001441f85df0cea2b7488085910f0d2b76002883f0aaa2b7280bc00520d530ee584883e906f20dc32c85df2202164456581b3187520de0028837111e1c0241bc005131620dc41f8a250efe25c480b8a210cae4b4a80bc8371877001441f8c3b144a177c80b9226a0d71a94059920d0fad405e880859129b21b341b78acb0826509c63dc23d025a)))) (q (q (q (ReplayFast.packedGroup 6 0x2ecc47883f311b91e2e47a88351199169e3ca802d005e190c3c585a70ce623b22d3c61b0f3603bc46a84e5005600bc2d38f5c8f17180446e45a78a822362291c7730a4317942f18f5085fb0bac67941f19c7e1f444f64081a44a4afc9bf8e3a80fb3b6c4be407b845a0894093811d08f6016a03bc07100e62aac80140618cfa419202fc87529ce1a7202ecb390bce1c0c609805d000a018466480610cd21c0c2f38c130c7606f402e800500be273c4c98dbf12f5017e03087031616179c609805d00be07fc4c789951322160c693405f80c22c2c02e805f137e2a644dd405f80c219a438185e70c7606f402e82f700be274405f8799187a25f202fc0610cd21c0c2f38c130c72107402e800500be160c54c866912f230dc5e540618cd21c0c58585e7182618e420e805d000a017c4a08947128a254c2c18c911275017e02f89450f86254a02fc05f13ba27ec86089a1017e150c643405f8ed21d7c3e1884b139e25142a1852080bb179c3818fa0808b36f43c54019808200640148a7a8083011447c8041125a01eca3788fc808b0174488807d0102011448c405d9262017448082eb03e201ec47e8041299a24b202ec07b11fa01046ca892c808b148c8a24043864601da020c043008a017402f806100820bf444f89150c8e248448c877d11462444217864300f623f42a480cd17f6169a48ac043008a017402f806100820bf444f877d12291ca62f08ce485fb0bf4480877f0f4601ec47e8729124214fc423491d89f610bc740491585fa4afa394c9010efe24543948928922b246403d88fd0ce201f404089310ef6228c48880070a9210648268a350a2a17942f185811ce22bec2e6490d8a9210647e18e4492131dcc27d818b0c2524162f58f50914715042d348479f8644fa41ec9ad219610642f28f5090673f0c51a4727851e1c9a394c2fd14891c9e1908d2a8e4b01ac02d47238a7e102c72f46fd81a643ec56b8f2f0c1f13241d145a785fa1e8a291c5970b3a359217ec2fd121a0c1448044118f8e1fa21b6c2ab16550bf61b6892908220bf448282f312010bf617e92250efe2402208c91900f623f429f85470a8223e4488890109de0bcc01e89051886034c7958a4702f62e34264800a879f36f4808436d926224041798905061623e43bf891906da24d41e7891912020c2c47c82f3120a3ba403d88fd0cfa01ec47e8541121624421e7c5950b3a2e421b6c07b11fa0a3c3f18805230e35941ac8583197d0bf603d88fd0ca2192c48e83dd124108be14481cb26a107b6090840b178101fe154911e80f701fc49689010efe017402f804300c20104022807b1146193c4fe41b789de15647978c8902c21e8203fc931120215540db892903da2474339805d00be010c0308041008a01ec451864d045e067c494807f01021ca439386a51f06025a117c1b7125207b448e867300ba017c02180610082011403d88a30c9a20f417587b883db017402f804300c20104022807b19ba228a0dbc36d121a240402e805f00860184020804500f6228c33c8e59227a54bc47c8c0f1222474c291890480f7240403d890d045e07b4498407b9202010c030804500be010402e81b7124a0bf4496807b113e1ff4498407b879e24a448082fd125a1dfc16e807b0eea079c32c8d33031e3c74307840d056204844848a8b000224d21e7c90105fa24b43bf822f16e10bf60218061008a017c020805d036e24941e7885d1252025c03f808105f90f3e42e81e72a3600fc49486530e6e247217ec2fd0e450dd6205850e85fb1aa4498422f92022cc449683cf126101ee021804500ba017c030804100f6227c117892d0caa211a117c043008a017402f8061008201ec44f822f033e0bf441e865312523bac4988807121a0db61ba890085fb0bac70b41f1921a07b61b4944080f7079c11782fd00f619742ef8e930c7a3a7c37c86fd126a391c0f681f1122107b606d8ad680f719742ef819f00f624b450a863c80f724a432e85df0cae01fc03d863d037a07b217ec36d125206dc03f8081057e1a9417e841112590bf61b68929085a08bc0cf865700fe01ec41e81ed05d60bf418781bd120a24341d182e08acf19747758a5b0e5a0afa1b6c5df083210bc488865d045e079c0f8893506da2e620f8c5670a7e07c448c4567926244fc098818b05661b646298918845f010c030804500be010402e81b7124a2404117892d12621ff448e822f125a2404184877f16e224a432c8d3289331dfc5c4422f926206dc480804300c2011402f804100ba24941178375121a01fc040885d1252104604b8724879f06dc1ba890d05d60bbc183890511f2154c48889192042022484d8fbb18a624d21bac36906025102117c06100be017402280410d4a45d42ef85a683d300dc3eb41bb94b61c0c43941b7926201fc030805f00ba01140208081008606ec49481b7113e1acc3298728836f06dc49889010f060dd42f381e906b2184c35280b31e9224520f4c1e9037624a40db83750bce01fc040822f0c261b643528724845f06dc1ba85e70c2602cc75e86a283d3240449883750bce01fc03e822f0c7607a41e7422f836e0dd42f38dee83d3179c1ba9521036e079c0c981dd03d208948d4822f0e0a1a2c68d8619024e0474208422f8bce18e41178f8700d60474219800a845f186434d83f5093204b486341e98326) (ReplayFast.packedGroup 6 0x1dcc01588f5078a00b401480450a8a22ec5cc88e9052a22fc32b8c2e852b19ac01e831b05290116017812f11da138c00382dd104100be022802f11a1011601588f5061e04bc47688d9008a29cc45d4045854a23842a68f2f15fe0112187c12f061e23b2015c8d9025e23b4017800711a20a94470802b0a8e3dcc45d402b8a5222fc014802b0b4e3c9c45d45a7825e23b4017800711a20a947b988e0805f04bc47682dd11b215040174529854a2384294865f0b4e22ec8e888d1118623640978ac311d9169e09788ed0622230c3bf87208a53237409788ed0efa0a9447081d30cd60ab429485a7085a10a42e0860111760c6c7af92d10c1b17ac593460191a204bc47683111905170629488d1054a2384156812f11da453c461831b117615145b045a7854a238433581d3025e23b431e8c150c7e179c2f486d911ca1f1c2d38ac12371169e09788ed054a238401992d11d3e22ec8dd88e88a530a94470866b03a62b84217852915b114ae217866b062a46c45318529982a22d2283c31514850c4e5ea8e9f22d90bf621785df0d6a1974386863d230654120d0c66b085e1544066412f8342233415288e1193e230c0d088cd025e234415288e10cce00b442e85552042301445d8dbf118d068609788d1005a00ac17e88c70f32230c14d82ed059100be015802f0a5232742ce81a085fb0a944708667025e2344014802b226e50dc45f88bb11b2150c79341a1834223d2097c2a511c23cdc2a582fd11e20a94470831311d2200440388f5119a230c3df850711aa04bc45f8129114a3cf2097c80111ea201c46682a511c2230c28388d509ee19840f3842f160604bc5bf85390bd217ac06c83288a0f141c46c43138e3a0a944708313119a200c1b6c6672a36301448f431385fa237447886b30e3a1e0446c83c5101a00146dd88d485fb0bf415288e10cb6177c2e042fd91e2231c18982eb11860bf447a879319e50bf615288e10c5223641b688d511861e0c47482fd1192372c47242fd91f20db446a87c305f90db615288e10bbe04ba189c2a511c2153c41542fd8b4e2332152c52b11a20bf41528f1311ba0c4c45f864906da0bac44188c286db0a9429588d105fa2c02189c2a506260bf429588d10f2e36b44634313854a0bf429588d106260db446e8649294a22fa1b6c52b11a20a9417e8f12862714ac46882a505fa188c2ea8f1311b90a9647682a5061f1dfc46142a591da0b7417e852b11a20a9447a83130c0222ec187836d0a7633cc461453b974618346de436d86da1bf445f436d8a56234417e836d0a76231a1b6c0d30c4e2e8a187c601117623b429588d1119a1e2c17582f9061e231c1b688be8f17180445d88ed19e2237429588d10f4620f495f460191da1804390ce6111b1180618588c2862723a418988bb0c022992189c313117e442437ec30911850c4e474864b0a5623442a882a511ea4afc1758313118e034c15584fb0a6e38d4313cb8d1b790c4e29d92be854b0a9446383130a770bcc4614313805a0a9446382dd005630f446142a5862614ac46882a501a61bf43bb84fb055622fc32787210c4e0bac172853b0a56234427d802d17fa131426688e5158e450a155c31b05551bf6152852b11a2154452384270856048431388bf063643ec1d18e348c4f0c4c152852b11a21c84175830f1e360e8c4664313854a14ac468853f0626001c6378419084e32047a8431385ba00b4017889e854b22ec15288bf0626180439042a5917614ac016802f11860c2c6788b6111ba14fc33b82a511f918062a388d885fb230c17e88ed0c0223d400288d50c4e192c47488051145189e17e88ed0efe189c7ec88cc8c4f180447a82fd11da1dfc29588d111b24afc413862705e60c2445d88c7117e0e948db81208c4f236417e88ed0efe14ac46892bf104e0bcc18488bb118e1bf445f460185fa23b43bf852b11a200b4017880f119a2404175830b05e60c2445d88c7117e0aac27d862711ca1e2c47486010c86242a300c2fd11da0b74016802f244a180429f88dd0cee45323c5c2dd0f15245663786fd1223109c090490191b20bf44768cf111ba1dfc29588d1104e1e8c95f88bb107b14fc321864f117e001c41e48fd8c4e239247dc30505ba33ca407c2fd11da0c1416e8cf3078a1f8c17e880f11da0c1467888dd0a56001c47d867111fa23945b1883b0826048247ec02d005e189a47dc2fd11da1dfc5a888be85fb00b417e88dd11f623d447e8d7311d123f646188fb05fa237440388cd11ea1e3c016802f0c021e3c29588d10056190c32488bf16060c7455288c691f70bf446e80051002235447888d910de23a21bbca8f045a0dda17ec8c305fa23d4002880311aa228e47888d91cee233217ec2fd11e2230c3c1878f0fc622fc29588d10c3600b401788a311d219b404780c30c4e2394153883b1e1223bc2f0869d0d421bd41fb8fef09ee408a451c78f005a00bc45148f9800a23542c188d891471b7ca1942fd918614ac46888a311ea1e3c33a854b160636bc17e48a391e2001440188d511b223343e185830b4f3244461452b8b4e23542728795005600bc295859711b1169e3ca802b005e001447a85a711da23642a088fa913f237432386008f1700b4017864b2749169e00288f511b216742d38795005600bc29585290ed2150c45d9437118e1e2c72c832511d2)) (q (ReplayFast.packedGroup 6 0x1b7c3c78159183a48943eb871f0b8e0a520acc64b0e2e1f1c36f878f10ca1f943c7882d02b2508a38bc7c70dbe1e3c828921a8c1704b47a3406d812e01b22fdcfc31f3d0576154815d001513fe4a5854513a911e64a4854513a5101629f84250809100e4d08a0704730b4450841078bc61de2055c239015601dc00a85fb025601c40838263080616540b68fa329021dd423c439da41a4aa42c0839c88f300146bf80e9241a2ac48a0911520ea322c0ee866115ed100e038812b0472041c1318005241a02ac2fd92a900ee13c4557857f0b02100c692839d83d20a1e6bf80e9143247d4871841084c713c48f482632271041e11c80ab0bf601dc095807109e2041c8f48aaf0afe098c2c084031a4a01c48f48005241a4aa457c8cd101a214fc8989052847301dc27894d1090a17b411c9101044a367c1268ffa820f01dc00a812b00e2041c154815d875a5202083c005241a49b405585fb255201dc00a812b00e2041ca40816d155e16040f491f502b9041e00285fb0156483495480770256041c2ca91f5155e08362c081e8820f4834936810702bb438c9304107820e1e9c0ae8ebf16390576906926d20ea450488a86d90eea10a47494107a4da289445f8a2320023b7a055c077002a17ec095807109e200141ce874f29021dd408382a9155e49ec13185810b1e0dbc95493d3047621d4143817b02ba13fc29e853f1afe1c5c1f38555101211e405588bb041a4fa431c86d90b3622fc3054853942e260c179899a8e2f14fc175855508f348344294287873a17ec0958107155e163c9e9927b04761d3c002920d255201cc278857f0bb60dbc2c08077002a05bc1f583e505d60a1c27f853f0f5e214a143c10101ea1452083c74f073a01dc00a812b09e2058414382391e8e11e428b850f118e35ac9e9805504762f1408383e4850f00142d78077002a1d3c7d18161073a04ac03894810eea17ec2c091010b22163c954920d06de4f4c11d83eb07ca0bac38b828714b20c8c67d8e2d10a707a46ea47178b021ebc29f82eb255242aa143c16107ca00140b58071050e1c5c404866320811c5e9ec88070e2d0a1e2788287064a1e1a143c005241a4aa4278878702fe214c14387d690a7288c82492ce8e9f0e7403b812b09e2121411c90df220216ce11293d281df04ac0388f3f06a2520475a837a80ef04ac4298aaf056249ec79f839d000a234440585b3044a01dc1228049075a05a4278857f0bf63cec3bc80a70bce1a4c28480b101de1d2c29b901b0e9e5352468c12b10a62abc2fd927b000a0ac479f839d0b66089403b92a906b20eb40b4858109e203a479d80a70a1202c45e383cc90a716cc15884f102da05ac42988d104711e36320844b0c7516ce27882b100e616cc0b6812b06ae555c895460b944a316450b406d80da285a2fdc4f10f1a182c2fd88cc91a304ac1a88f3f08fa41bc75a805a8bf717ec85e8a7127661eaa2fdc4130bc600543c6860b025617ec463927a8bf7536463285fa918f005403884f1220208c411c85171ff611e40a48d6b06f51e36095807109e25314463910124f608e40b6878d0a2e233423c848500b608c40a48ffa919b5314811912a8f1b13c420990230f19231e09584f1118e104c158902325da3cfa463c4f1298a04ac4638f3f0eea536433a85fb8bf6185c1268d18918f0014074812b09e20df40b683ad077a2abc4638d7f0cb619b49649133211a0e52305c12b02da49ec27888cd0c16231c077816d025649ec46682350c1704ac0b6927b02d213c430592ed082642f41589427014d2336095816d155e49ec278850d20ce231e03994d92922178c2d948c39e4204b42be48bf93f2276c9b58597000a27aa45dced512da388c4cf48b59382216c4f848a993c2383c4de48a5a0b627ea451c97909ca25ea40ac815101d227e4ff89c112ca2dac4bf46018c0227fa441c35501850e5e4ee8ab512f107ae3248620805300a40f54041805201041cb44e78052139a1b2c04100520d92374c02900821ba240dc0291035107e020841e895b00a402084ac907b01040148f00818f00a402080c6800700a400148178052205a40ac029102920be014804114a120b60208029105d2096020882c808f01040234821808229e2407c04110490076014801c80c7010401480628f171b8474c474fa1c241e4456885b20e51c8642d893a8dfb0bec4b3896507e625aa313c9bf1c6e26ea311cd591421183653a8e208c0326044b38f6d142107560ea8e668b831d3c8d082908b4f1fe41ab81672021117e33e845e8a531a8c262903489af17a42f590a283e307c48e54045900a41c4022448f9b0e14e2187c5511bb610bc46d85390bd65002149c25d05250b663cd87a505b225ac4548a02854b1e6c3d18a6b23b50a5624784d6825f2904504402f92be2dc44ec402b8f7e354a014c02b05d600a4466812f11da0a9447088c306120bcc18588bf118e22ec335803d055a0f740e98d090c1a248a015c8d9005e22fc09788ed11e21dec3d18547005622ea017c295025e23b4478877b0caa23740178f9b11b10a5609788ed1cce23c2022cba7001500be09788ed000e234415288e10bbe1974826402b825e23b415288e10a8200aa016c2f916e100a601488c2805706844684029825e23b447d812f11da00a418288c280530a94470802f0262076409788ed000e) (ReplayFast.packedGroup 6 0x18262f185e50ee61b443048fcd00d6145c0248350908b27b44bd88451e160f143f191a310192a962f080e1177524de3c783c513262f4c49b4a8b93da51bc4a2897b060644dc4c9829b156a3d0c166c0a905991cf61d787f9099a514439e816b14f3059c74b43bf8ec22da41df40218bc2196c0108d02924b232470583a515b900865b6802092372f0c4c943bf9ca61fdc1df87fa9217246c15848e180ea01c42dd48d994463b242b0488f9f1e30cc57086630df6380a3adc9a10f0625ca2e3c4c921d112f64a9878312750efe1df870910c90f861ab826529010a3609080d920b90036006828d24ba0a542aa83e1134244dc01f92a916ce1064339831908d20ffc26884ef209632042c08cbd13f639f444543e1a4ba003414a846b25521e0c2aa8b67083219cc4b98daf227611a41ff84ef20963914250873707c2164a1ffc41908ca11a425e863507fe432a006c28d24ba00342e392a9124a19d42aa8fc316ce106446c45c7801a49742e38b091249171e161828d24ba171c954866d11ba18343acc555079918363ad8783127629e44bc45c7a55249742a5800d05860a3433683cd111e2492006d25d0c1a00342e3878310ba25da2e3c85d13950036306828d24ba0a54235875d0eaa00342e389531396284417d81c10eb22f944ee475985861d622e3c00d0c1a497414a87810b8e27042f082a7135d171e00682c3051a497414a846b0b8e1d66277854b11924aa42f082a70d361de49c492c91092132c29c45c78f060a544c0828d03ce00fc92e82950b8e200c39b878121c24f9470945c79e164aa2006d25d012e00343ac8fe724ba0a340f3803f052a1cdc2e348198eb23f9c2e3460da4ba0a3416181e7078a4aa41948bb28b8f27fc3c08a10851b497414a800d08d615649548819124a242c18f83250c1a0a346b480cb0b8e1e0c4bb8c1104ea531442185e1054e3ea46cf84131521210e4c18f352435171e92e8559001a0a54954828d1ad22064485831f124a1d6450889a10b8e025c7f345c7a4ba242c18f89a1052a284400692a90ab22064492846b0eb2178415388430d350a3614a925d001a4aa42ac881912160c7c192860d11ba2494073846b01d20a3433685c70f0628444d08f151432178478482a7152e4c222e3c0e90eae25dc71090d3203a2ebc46886d923ee02cc2e3460d89de49742ac82952552235427784f10ee649744858325052a4aa407388e51e1619cc4d782a72886200447080e90f061832146c28d01d1242e92e8bb325510a363aa8757051a1e0ca7b489f8eae242c1468785113d24d606192a5070224d253dc7731e8929e676d88e2877f4b241df48d588322ecc70f867307fe14647e188d494eb1dcc5a44a639ff616fa52ccbb314a344ec39b4a4782420ba2521c3591e2d28fe2da9444942b178c9688a3e93fb01d437f903e91cb016469c4883816630ea14ac29511ca220c32e92f4926b1e144bb4931875e41ec59f492d8bce24a2472c6671107220c46ec9fb0f0625f2468c9ed0f0625ea441d2a924ba159c95488dd24ba220c468878312f6001443948dda552497446e88e5110524a638286a291cb159c95448dda4ba4aa404185df11a21e0c2c1893b120225e42a188e511ba25da492c96f0f06255a441c4190aaa220c5d9492392ca1e144ab492192f61e144f141f383e6276248cc0750ef229646ba490b932e1e144b947218e4225da480c4ef209923f6205891a91f7025c3f248f9882623d60988fa88e4325cc390897891e3251c4e88995017e2b22476c5bb00162fac3fd48e9882634d206ac0d50e6d22d62f4955287970f2c3298e1a879725ac3248a0c801b0034954419d93e222d454c80e9000a278a006c19d24be067400688dd0c860f2c2aa888f81061e0c49d897712fa1d5c3dc8daf15120bac4b980e910b625e47208ce2879700340ce88dd01061e0c49d89770c8625f41e5898b000a25ec2c1888f12f2150c472488f8c86020c2a58b03083202b4486888e91cb020c49d81751db6172a1e5c97d12ee1f8c758880d12f236641e5897291bb0c8c5d9400d8aaa003246ac105007d00360ce846b0c861ee43c18419001a26042b38883936608d401f81bb020a1462006c7830c86255c20c87b90c3619344c28a371512262c1f0800d09de0ffc53a913b12e50f863c18a89131628dc4bb84190eaa13c451a90cb0a2a391488087750bc6179404c86d10afe3e942ca88ef04923ec4441419d8c860a542358a23033a284495488d511ba25bc3268a1f083228dc4fd88e109e228d486585150b02178c2f280990afe02c42ca803f1cfa0f8423448e1883220ec50c8295144627ec5d88a2714223d6c4f6400d883228d48658e450bca1b442c9800d1f49237632187b92552020c6d78acb079a10647e188d98a1e3914447c207111e00142c94207883212a425082071f49235614a8555144506769548295144623440ce43cd95120f32468c2951446231e2aa8846833b15542b3819c90eb177c77a419d9056177c3218419169208d478e81bb0a32067485b9489094622c40828468833b44fc27889ed14b61b642ef8f9113ba17cc3818ddd033906ee2ef8b490376510a432c3b516f51d3e098850e8e3f2e2c74f908b00151c5e3378fa48b8f178434d44b18bde1a8214ac79b24b9056632581590f8e1b7c3c784b10fc905663bd87c70c96))) (q (q (ReplayFast.packedGroup 6 0x1e6c71680f3007a38ac3bf802f0a8226fc1828fdd0a0a143413085690cfa100421f81b3035a27c47a8842909c227ca2b4c05924323f6a200c67d051608521cbc84b192109863cd8e2b005e15044df83050a7e016c97d84a11932399a079c0b5028e37c2017c79b1c5a14fc0798e2b13220bcc017826112be1dfc152426184c21004054839688032644179802f13a61dfc2008aad13a9100600385130b021054200805b2202051c4ee88a7139d1006335803d13220bcc01789d305ba100442d8321137615a44ec828b041e092c11e83bb13ae15cc36c86f9295e277a2b9c74d087618fa2b4c5731321100620582f3005e274c003840103a20734335803d118a02bc00589bb213a04340b8815b014e0ac45ee89a6872f2644179802f13a60e5c200ca4113b10e5e4c8863513aa100401e840b082a001c454805b05160e5c28980b122b607342f58568872f10544c888a900b618d44ea840108160e5a462c42d09ba119a1cbc5810516277447280051a2a0e5c64789bb06b20d8c3938d4f134e073463d48a9896a02d44e78dc30b02051c4ee88a79be21f0c6478369064226ea31ac2f3005e274c270c647170d1006179877f09c109864c8829b05e600bc4e9877f000e145405488a704c21004270c67d0cd6276452289d4880300f421f89330802241431a426193220a6c179802f13a6001c28a80a9114e00f42878e4504c210fc23489330942016c270828b18aa191c4ea84291c323d42453c77f1862257a130c64318aa26420c0c15b02c6044a017c77f000e106429090cb0cee19bc01740f38f36001c716853f030238ac13088a7083244fc337851521960ffc3ba85e5020a03cc82e48a792be478c4e9449986122e1a130c79b13b206044af84991c550606130867713a6274433e89d90302273c43789dc845f0c6c0888fdd045e4b42130c8a70f36001c716853f04c2073a453c79b1c5a14fc05a86c7028e370a0e7c03d063609f400581cf10b6016c20a84690942143a130c79b1c5a00f418d853f1f9e033c8dc811313aa0ffc0bd89d313764ed471541818f3638b401e831b0a7e12d4646826104fa060400587a9819e1ea213ec03d063609f402d89330816216c0e58877a5a226c242dc2110486084a13ec41509b611a2130c1cf042609f4130910103da0b820c0c79b191a14fc71684b5007a0c6c42d800b11a6060242dc53f0f3638b418d803d0156033c0bd8111137602a471593a113ba0c147f147859d8a28c42dd816102251b1e18d8df0884325147978992803327b4210838310b6200c3c289e90032258436389e31dba25144bd83071c3a030c19c870319ba279242dc9bd0f0a27a436389e30d66216c00c89611e6225ea1bbc5ef06ed10864bd878513ce10844f4485b8d8e006474389e90f0b2ec41c1c38313c11b8e09f8c188573069c3c0829b05de0ae2210c6c713c600646b389608707436c00c89610d8e278c1c180c312f61b8c6ce4383870627a442e84208dc70e0c42e89e88d6f1e04979442193da1b1c4f189bd12f60da435b842117e2279a35bc9bd0d8e278c3c0801912c23f844c94421937a0e0c4f6897b01d21b1c4f189e9003225841548555217219e418f913b0f663fa42038385139e2c841be842113ca1bc42f38ec122c910861b48301034e192446243858aaa0aa473484ef153a40547da842b197a03642df8071075a29e21c1c0e90d8e278c38e89ed07e6279458686c713c627b4359887712f603a436389e313da0fcc4f280191d0e1c744b085551dd6385c3338c0507ae0f7c0768fc913cd03b62f38da91bf604c477940438dc620ba00cc921157e25ec56e89cf226e264c00c8807100222a44f640198032279489b8add139e27844f48043184226f2021c99310b603a402e88a713d900664f08add139e010c36389e315f227a455280e9100627b44de85890b162bdc1818175139e1e54073899317b252c41c183850a861e1435b80ed08420062552c9e1154a44dc191899310b626f257ccadd139e201c40089bd01d233d44c98af7863a2a9256ec0430b02152c8258d4b13da101c0548add13ca2bdc4f48807100226f48e68ab513252bde36389e30f0a1acc6734adda15e40144c982eb0646420c4de4043957e25ec0218807100227b44de8acb9a2603a2021c04313d924864a283271549010e363892112f62b2c4f2866900852b2e4f486c713c61acc4bd83f301d2200c7dc4aa58f3634ec6d2484589de152c8258e450b25210664783691379010e36389e313d21acc5ff8cb501d2010c4de46d387262102363cf0b0d8e26f4403880310e51b1e422897a88cb5364308846908ca2efc36944658c2211a423286c71c4d211642280e9159607c484688f915ba2a9247cc5e10cea017415386130c2206bc47c4aa5928a3c2c42280e9100227a44f08aa513d92b76565908d1e16211407481f1010652ac56cc5e1152e04c42798bab045a0a9c75e89290e0640d2565cf0b108a03a44f6880113d205cc52e85e10d4a26ba564c54b09de0da43c187db02e629742c085e10d4a143c6a58335121e106c5e4819901352a96a3f8960951744ec1ff4a158bca177c50a49378e3a2032468c793204921163f183c51e1620342b383c51e161f8c406866d151625844f2878f12f6234404780c3126e0aa455289e718020df442285e50c123e94560c8ef20f9) (ReplayFast.packedGroup 6 0x1fdc3b083b311da1c2433f92c6829f189c2ca80c3029e39e410186610cb60f649ce89f0829f189c061835d109616540028019030e053c4be88dd272221c49c2855f066e05cc1df8296830f001432185950cc219a432d89f712c63b9c13a8c031989053e002835d0b2a2da433689f517e23b9a09cc7fb0fee1bfc1d3411187521c42086c4311b2103ee0589401022100be05a810c803f30cc21785af1ed1006e18a82ad03a64692001c79b005e1504001807703ce381424c8e2a800701dc3cd8e2b005e150429f8e2d01f600ec4f881a70caa006c1f8877f1136007c3b680030bf2124c92b401f805e15043cd8e2b00ee006c29f8e2d01f600ec4f884f30816145405481a706122bd2001c76d053e0a8492b8003003d03ee00d84f3081614fc72280770f3638ac01785410da2379c4f889f50ffa4bea00dc0770f3638ac01785411c5a14fc07980fb25f604e400d86d11bce27c43fe89f48037212c25480490d4a16043bf8055016a050400d8cad1355006e0f382b1029e27c436a8fcb0035053e20c866f0a2a1dcc30a88ef06a904e63cd80f301f64bec35285811c561dfc3b587d681f71e6c715807706121dfc716853f054a00ee20c85232345006e045871d01ce069c32a83090efe0af4533813906d60da400d8839109a208c01d81ee81e71e6c71680f301621e6c71680b500ee38ac017854101f6478c11989f081f70c240f385e50bd6443c5c340f38f3638ac03b83090efe14fc28c8419054901de0c3853f0f3600bc2a0896301e638b403b814f082a016c05a8bed01ca20cc4f889f5080e043471589bf060a03ec2eb877f0a2604c42cf89f30c8e17dc82c92fa830f00bc2a0853f0f3638b44b180f3029e105403b805b106627c405a810d1c5626fc18280fb096a2784541877f030e0e5c4ca4187906627c418d81ed1c0e05c655689f2829f00bc2a0853f0f36258c079883313e201dc716803d1c56146405a805b027627dc0a7917d137d053e01785410a7e1e6c4b180f3106627c4716803d00ee146405a805b027627dc3288bc101ca27d471582dd25f621ac3568a4105e62654111803d087e24cc20e83a318fe34244f9413b8cfa137c23440e581ca4bea086c32111d503ee52089f681cb01dc01785410a7e1e6c4b180f3106627c4716803d1c56039428c80b500b61d3c086813b13e619ac23484d109be27dc359865101f63744109413b906627c401e813b09b611dc2558e630d4a132c56392488277186c00a803d087210fc731867d1da648bc4fb8ba10d664922086c83313e207340e589f3132a0bcc67840fb85d62e1a072c077005e150429f879b12c603cc41989f11c5638b420a805b016a061c117803d01ca0444086923d063605c409d89bf132a2f744d540e581ca05c40be80fb027626fc9c18305148227dc3f88d2a81cb1b1c6f891bd01ca0c840a7816914c20dca117c0b5045d08de18d92d105c9061e3cd8e2d00ee105402d80b50266101c01785410a7e258c079883313e238ac0c3822f8262144a0d6c1e527d21bdc34e41878a82212c3bf889b05ba061c0e681cb13e626542ea829b035a1afc35e880f09ce1dc2111cc8d044627820d6c1cd220a27ca03bc02f0a82258c97d8059046e14fc3cd80f3106627c4716803d1c561dfc03b89e1035a27d443585d7044608bc12889f71fb619446944251807a231405789bf06d22fd2117c83310d627d402a805913e200f4117828b106627c44f98647007a1dfc16e92bf05d60bcc1828d2b0f0a26544df81bd04fa07b484a83a328763e2a117c9f30c8e175c3bf8d291fb5088e4fa884b12c61dfc44d82dd0c8619f433589f713e62adc6b0921b21fe094413b87d710aa16142c38820835b00bc2a0853f0f3603cc4198e2b0efe38b40d686430cfa19ac4fb89f321c243fc95f89bf05d60bcc4ca87c103da0e945ea8b430a5a002c09892d122e2102c2f68e8c835b01dc02c879b1c5a00f429f81ad218e10fc6838466835b14fc3cd80f3106638b401e802f0a8208bc0988223035908be29f80f306ea14fc3cd8e2d007a00bc2a080f3045e06b40588260835b015402c81ad0bde4c2c5438de7048e3f6c24f8aa70c6e083a130c53f01e6144a117c833007a24cc2058e6d044701542f7822326162a1c4948de70e12438203bc05901e61e6c716803d0a7e13c4646826100ee3b1470640778a7e1e6c71680f300b23234130800509e24bec4198e2b005e150486184850802438414586c5045e02c40d68de91bf2353c03b8372845f20cc4f889f30c8e015401e877f045e31a44ca44018f3632342788541007a14fc28984f1015202c40d681cd0356083c4ca8289156a26fa130c4f104c2430c24485db07fa10fa130c03d12663b147b2857681e71e6c71680f3064209821cbcebf1cf220d2130c02f0a8226fc2c0879b1c560e5c97d40f38b021e6c716803d1c561dfc01785410a7e03cc130910100b6278497d841509422a0c23486770cfa27c465389f684c3098429f879b1c5a03cc715802f0a820a2420084e10a0a32344724505807a3fac03a827d089913861448059007a0b743358b5510b63f6c4ca81bd0a1a0a6c17987bc880309843cd8e2d007a14fc33e8401118a02ba200c02f0a8209843cd8e2d0cfa2b444f8803d0802067c39381bd1c561dfc16e89f30baa191c6d089f313e2228421f42618a7e)) (q (ReplayFast.packedGroup 6 0xac415f8cd115ae36f4573900886c326844fd80051946006219bc0351422287c0f5821713f600145728337072e43044ee943712a6150c2aa91371a5e00fc44c841d093e232c8b8837d075e0d821cbc217006a2b944e58a071422287c32281eb16060c744b7922304ea2c0c89d82eb0a9e13bc51f8fb510ca127c65e84270a6604847bd82e8866f281c01a8a11143e191410b800500321d8c27289dd1606153c51f913b093e0afe20e83c283d715548468a07006a284410b800500322a243dc809703d60c744c492a913420a6c15f84eb09da0cdc27289dc866f281c50f92471166146c3cb8645168a36c4257881710c10afe3cb8c4683d700d410b87b310062a2445c4035806a085c77c946f03d600142f387030c7618e42168429206a0af6132845a83d73bac40081eb24e900d677582bd085e200489c9047122e1fbc01a803e857b254c4ee82bd0b020cdc2f38703057d0cde002801913ba254c4fd905f1c2e3bac400821707aa44ec4d99274857f15544c48eeb1002085c52d863b037a36fc4d083d503da076493a813115250af64fd895313ba150c00290c11dd6200c73e85ca84e7001400c821713f61ecc2a7855b20a9085e333867f0cf228444b78a1f042e268413992db143109de4b789a113960bd450f8a11038209dc50342a592de26845088a07051717547f342738cfe25bc10b89a104e6272c17a86790cce28440e08673140e287c13bd223204d09ce10b89a113f6001400c88c913ba1554652832520b5085e33386790cfe085c4018319160209cc4928eb284e70e9440190188467062c0ef422f875e3b0210bc9cb0cfe25bc4c483010ce6281c91182170f5a19e450f8c851f12240a10bc6790cfe19cc10b8d4924e9085e33386790cfe085c4db83af05521d843fc90190b4e13343458695045a28c443e4217939619fc4b786732716281a101c801160d07ce44983e883d70afc20c8bb30e6e155411a803f020a510c28c418791c21ffa0b9c07107665202070c07d004216540708e7910063ffc06181ef02e600dc04341738042038473c88031e15038601080e116124222070c00501d213c40f7802101c2030c0c381eb23b221740b941eba3aa177c32d8896830f080c00280e10186085c0ff802103de13c40f980e9030e42342ca91f10dce07045d7837d03d64764a62822f22ca0ac42098f1d04660c943d88e5e8467001407481ef030e13c410180e1018600840f991f10dce085c0ff81c103d62ecc8ec422f8eea08ca0f5c5d903d5085e00280e909e200842ca831907323494154807f032e085c0ef826506ae0d3c096836f22024c9a10bc1ef004243ac2ef817323b107ce69b8d7f23aa0c641cc8d25162e0aa49d485e925a211fa070c07d0f06008404780e11a6d07be01085951d6639e407484f103e602cc44185e103de217c98480c31a6a11f46bf8adf04e507ce8ec8021042e21740f986b30186021c03e42178fc639e401085951cde13c4112821723e20fcc42e83d8842f179c7d48485125254f473d417383e60fcc8f887e31cf2061c09482031ace01f2070ceef1afd00862ca82171cf205cc1178021013a038459a409d8bc2196c3818789013a3c1466f8d79218e1a6c54386a3225243348af81dc8043085c00c87c3004239e440081f30c4e09dc773422f8042085c1178e7883e707cc4fb426188321554128c5df08c905ce03e862706d2094410982610f2a085c00c84e505163b9c15e86750f8605cc0ff829b157a1dc40cf85d9054a061a0b9c6270042085c73c8801003209842cb89f704a20a2c77386750f8636bc19b817286e704fc6c343378bc20a9c280861084c3085c00c87c30c4e33e413042bd8f0601f2152c5e1054e184a145c21700321f0c0108e791002189c438827794be01f2128c021042e39e402e822f900200643e1862710e205cc03e421780420014406822f0cf6085c6bf81ff04a2030c0748627124e23c40a79456845f09440618217000a35fc1394217800a09440618021101a165489b822f030e09dc33084750de2179c5cf807d211607640058f21042e4c0213bc0051a6e09ce8d9807c845f189c00280e904a2030c1c09201226e080c313800501d20944061838100422034330807d0f060c04a1b80010f2208bc4e84251800a189c07487bf04ee0a2c89b84f11a4a01f43c18187000a03a43df82730bbe0942145c6270042001440680e90f7e09dc27881ff051647c4330807d054a354409442a580fa0084406866101d2189c10182a51d8621d2152c7831fc24762145c00501d2189c0ff83870f7e09dc600818684ef13c42ca8f3b153e1604130cc9100f9094627880050b2a34dc8f8808f1802030c1be82a90ef25314119c5e3025a4a1a117cab91285088e30688dc842727cc0a789d48407258c0a7895e8043008456d418793ea275c0a7c59d0b2e03a400280188043053c0108679030d07be2788c3f16c5061e074859d10e6199c4564021829e165400280190f86165c2c180210cda2da470981e88043189c0a781870186001400c85830b2e16540f98b930d521acc4eb8ee7004219d4321895f11ee0efc7dd8ab2830f001400c85970b2a1d144ea87fb0fee1d841d986d9132223b437f870903e6275c35485d90c863f9c6dd895f0cea384a0a7c14f0cf2199c0c3887321c1061e4e8866713e61e5432185950ff6) (q (ReplayFast.packedGroup 6 0x1e3c4df814f0572030c85c82eb0f7e19e44c782ef12ba52eca348131152e00a432489c085df51bc4a08543131e053c3c787bf0fca02fc61e861d18190ae607487bf0f060ccc04791cd1b0107760ee869e80531e0c4e180e90f1e000406187bf12ba0e1438e82ef07e2270415c836b00510fc63368a9685df52b4074402985de00a21c2c9bf07e227340028019070a155420084319b5e2962200c401057e10643398607135e5364153944288030fc44e6841909de001400c87c3137e40c42878607108a23942548a91191e53149c143f18fc621cc83c4361845a36a47088f4e84d70e1c468408d811a0b1a0f1cc5b01d107860f081e304d609b47604025800a00643e180cb01060d8404b83f1131e4c3401243f199222dca1ecc86f13390f5640083cd9aae41c46de8aec878719a479b854f085e292429a87ef09210efe01b8dba876f2bfc6de43a98e1a1c3c7b58865001631848c184fb111a467429e439790ca3ecc21b84fb076e14f21c2c9c710de27021c1c8010e7a1d821b6c59920ed0d860028a2a85f726544f9879713ee258c32692c6817b153c05e4287900e3d520f5c33910060c643b0807f162e133473940eb93fe259caa48a0c817b0db4274409f9ae6284201ac12706a100c601a809f0062155442e8679079900d64fd8035144e027c05e8a110062254c0f580eb0a7e150c95391cd13ba0a1c95492ef05ae518a10fc2a91a1602ac2788d0d0b2244043708fb51bce0894096869f18320776241800a81d703ac4ee80bd142207ac503854b006a027c95391cd12de1924018803f1cfa4a2c33c81dd050e0b5c6c7821e85af0aa42a5867918ce4a9c8e6803f09de0e147f48d0d1a163ed428680d911290a1e0f58a070a9600d404f92a7239a02f4508896f0c9213bc9458595227232f420e8fb5043d03ae2aa8031013e4a9c01a91cd1cfa289c2ce85cf09a200c401f896f017a284404f81eb140e294c20392a92446163205ec09f0062254c0f58a07006a289c33089fb050e25bc01f855510ba231470b8eeb079a272c16b898913ba22442a189b7017a13c409883831f5e149463040bd80620a1c01f81eb140e25bc04f86610aaa21741e68eeb006a289c4a989fb139639f470b82eb05ae26248fa8891136e0aa41b080bd015227742a18dcd0a2502f638e89dd0a863eb44ee854301d602f44ee879104b60bec2e74287813e2c2489b828686c3423477190d885f712cc41684d8850f027c33080310eb1027e01a809f050e0bec3348eb085f70a1c04f803101750a1e04f828712de19a40c28031006a20348308e2e850f00d404f8b0d03ce00d48fa89dd013e00c44a981eb144e1e6c14386d900da179c1b084f1072e268417d80bf1e0e26dc0558fa9090a324c351822b14a90e5e65b8c5a86c3027c77889dd006a0e0c01888a4850f0a1c4d0803112a627ec2a18035144e1e4486a87e4850f287c4fd8035144e1e4404f828709e22d1c3f28a1924760a962f38d24850f37741c1409f806a2d9401a8555013e2afc33f8dea813f27ec01a81eb140e287c50886451ee225bc95492ef0516268404f927482ab065c0aa81de813f0aa4278803112a63cec6858d252202163c2f6822526ee20dc52189ca806351bc01a809f1dee00c44069467013d07760f592a9006a4bba018c09f286e199c04f8559254e07ac01a928b17a228442ac92a7143e50dc321831f006a289c03f8053037a277401891dd1ec227b204fc1dd013e07ac01a8a270cf22dd20eec667013f26844b78559006a40846da90e305d626240ee89dd09de027c508829b006a289c7bf908d2476179c40941dd934236d44c4829b05d600d481090e312de188c2ac8035144e26843c981eb25521ecc81082a5143e023c4db90e305b627b425a84f10a3647541438b9f1bce013c0ee42a5806a24da0f5c03503d63c4c2a78217101a00d40f5854f042e19cc152804d1cfa2c0c89d89fb09de106451a8c811eae160465e84d111150a960f58673006a153c10b83cd04ef13bc20c82738a42432a0f5c1eb006a159c43941eb83d62a142aa803503d619cc5458cfc83d700d451389dd0f2207aca37949329ed07ae01a81eb0aaa085e51b887283d738bc01ac005003227ec0f5827713420a9486089dd09ca00d404188e312a500d6002803503d60a9413b89a1042e09cc400880319964bf419bc0c50ab6001420c83ff057e2b6408288e50a2a510c53a42bf8aaa2352152c27703d6085c0028f131606153c40184ef0832432c51a88450a42081c194427783d6085c5d8827716060c74528427783d6013401a82170aaa44dc01f83fe83d72ec40f58217000a0a9436c827705862b9415f8b030a9e0c7489d8dc5136e0ebc154822f22be33fc76288cb04564024213886300d63844a4f84870d3d0afe10b803504ee50dc57282a50db207ac2aa9137007e37144db82a922be39a47628439119509de2aa82bf13420a9436c81eb042e00143d98803139639f413b898919960cdc5ee80c2866f001427c84ef147e2a541588f3b00160ec41158397201109de01a821704ed0afe01a8217057d0a9601a8217066e0a944a982bf8ab651bc13bc7b3100609da152c337140e00d45088a1f0c8a07ac07383610a9e232415289cb1cfa13e415f8988872f0d3c04c806b1c22164c6a542bf9342039c5088797140e287c3228bdd136e) (ReplayFast.packedGroup 6 0x166c3d142518f4e0b140ff4241a39e0f943d381ff05923abc6ae8d5f15a625da0dfc15f0cba10645d685df169216b4028872f1be506ee74f8d3e831f052402485fa8193041420c865d0bbe2d240649553097648ba0afc65d0bbe10645d68f1d031e177c08ec779020b106411a865d175a177c5a48fc309e206fc47790b5020a057c08e82410a3206eca2184a90b261c0c1284241823a17cc32e85df08322eb40cf8fc311de08d40df863d216a057c2778555239e22ec29f86d90eee497412081ff08460f0c1ac87a31446261c5698c271e8226d21e1d25d0f46288c7418986848313c486d82550fca090208ec15f020a3f0c20c82350cba2eb40df90b50db234f447784ef02621ddc2ef8b490da2159c5cc8b9724ba473c12885190a7e155c12a92b5078604741ab837d082d0f0e4da8975056f24fc41389aa84a313bc8e7925d0eee1a942c0804902824ad41aa89b917fe26da0afc1051f86106411a865d175a06fc85a8d3d11de13bc0988777033e177c5a483c304a229fc2b38b99172e1cb4397873124da057c15b851908d2012401f92b515560c5c4da83d7136d0ade936925d05d6155c95a833107d60f644db42518eee0f0c175865d1f86106411a8bad037e34f447784ef0262067c15b803f04a214fc2aa833107460ba406f91c124ba37541ecc445130e2b4c4da42518832197412842b78eee04147e18419046a19745d681bf216a1b6469e88ef09de177c5a485f3286e155c28c944300921c0c555926d2452095483b8240820b3f0c20c82350cba2eb40df90b51a7a1ddc2ef8b490a060f6408282b7016a4dec7c388652a250ade32e85df16923f0c20c8235175a06fc85a850307b234f401f82b708d10f6620c86d10e5e02d46f641058a063f0c32e841909de13c42ef8b4908ca00fc08280c5016a3e1c831925d11760f642228a1d13d612864fc8db9142d111600187a287b3288c4c4896f25f6241a1ebc00321910f0e32e85df19da106411a865d175a074c0df43bb8d421a7496484c71a350c9e2f28fbc85a704c42878513082a3f3402d41ff8aae14fc49e80ed133e2d844b941838bc221a2076c0ed134626840ff83d881db07fc0768999267a060c19385550cf2217468f41ff83060c9c0ff82619766155410b832883ff03b41938183007e19cc2aa841917620ffc7ab8fdb0942412a076c26103fe26741938183007e2564333891f1c2e3bac1ef83d7100625cc39b89a103c6265c07686531f92266a130c1ff1342060c193803f05a6196c13042d387b22c320ffc183064e21741948e1683070c9c49e83bb132a0b4c0ff89910a860f0c4ce8b09134225cc4c781750b96160c00c800509e2111405581830ace04a20c1c6690306179c2468fa907ea29521e1c3c31341111657589a287871c741e18103157e0c8c1ec880c8787231c1dd42d387760b4c1e189a285a70eec222899d0a96211c4d083bb153a0b4a222c7e3077619a438e8eb0877706141dd8581064e11142aa82bf12e626841ec8190888b13bc2a589a1064e040c33f8973032200141ec8a350832081c42243bb830a263c4d0802b296d0c9e4b983bb131e546c22283270f5a25cc1dd898f0112201c5d994d48777111419387ad17660c9c4cb89a1077619e44ce43278ab20c9c3dc44458ab23b743d9898f12e619e465c899d132e26841ddc02b14bd0c9e4d0875b07760c9c2c08325131e25cc1b4802b0fb50eee4b98325131e2684015899306d21d6c5748994864f15643d98325000a13c425a85130a1e26843ad880d064e0cd4368841b22d10c9e00283270b8611146f3898d286a2e7c15e83ba896719ec49343d9932a00144c9899717620f62257ca2313422d7c4a9403b8aae00ea24ccfa31a220ba2249c961000a25c2248ce0100150e1e17c83870b8a20d2244c70b1b7911fe4e189f3000a27944c08e77142111d60da8fa488b727fc8a5898088a328443bf8dbb13e5111605580b51bce1cd46fc86e100b635f4058443f84fa1e7c0054401a2de0aac27d43f187ca1d041f443858a92471a16bcacb00510ae6525851307e214520c8c0e90f7e47340c892630ee61ddc8b282550572030ca3491408323473493180e90052064407082b90186118c3df85130a1e102c1588b591495064633f87b3101a473493180e90502010407491cd0cfe1ecc406828109f20ac40c8837d0fc20ef41428b2929510a1600585bf0a6e439c57385130a2a38f49dc404189f20ac433f87b3101a47345de8f3b0322501c3f083bd00161b84142822b080219fc87e9149041e1d34222845122461452014c9c3070a01044dd802928de10fa014c555070a19e402089bb13860b5c1b589c1131e13bc5d8895d0c9200a221fc55505ae263c14d84ef176242e417580e90f7e0ca427c8281056206441be8f7e880320dc9dc8a6326e214da0c8c4ef1496144c28a819107e312942c9814115450dae27784190c0e413216bc4ef176203a43c790b90aaa26fc3c191cd063e44ec04780c305ae0dac1548bb101d21efc2aa86790f661e0c0f48bff08321a9452b8e45126653147d28f2502ba18149dc436b89de16048188de301590bbe2c486af17fd01061c28bb12172270c074878f0f7e15544df814f05720bbc18f89410a860b0c061814f13861e3c5a7825b0fd2328402089c5043e40c45f742ef8aaa0e145d889c301d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10dc159816d02ce0f5c162906f003207344f2897b13c227ac413891d12890b163f182b300e227b413e81cd13ca4d8416243d78fc616e421b82b302d627b40e689e50cb20cec20b84eb07ae258221bc9ed082e278c1598073003207344f2897b13c227ac32186551e22258405784b4856700640e689e512f627844f582b3086e278c26c865512c2068425ac827128910de25a85bf099a0acc0e689e5086e27bc4f6827d0b5a0b1225ac1cd13ca0acc6de870f0d6a07344f282b31b7a1c3c00c89ed12f627ac4f184d106c62f7c20b896103a212d2268c9e3039a279400c89ed04fa27ac4d48c7309a113b62f3822b009e3ea4a9e94cf002612749e942b380320aca275c53f085e47aa273c37d095f0ab468441cd839a27b224fc00314c910864f0801913d6000c2a08384839b127c4f781cd09de006413e89e113d62c7429f8547128a105c210864713c6106429041cd8032073224fc49f13d2006413e89eb008a094224fc01904fa127c4f54081810204c2022c805008a1bac6de4045900a40f402243338b02143a114c4fb045a40e20ccc86322be08ac6de418f803227ac2778332810312bc04085ef002a278400c89eb0a8e000c4a284ef147e21b43858229206902060c7837d010227942f789e1003227ac4f789ed21b60664210c27d003227ac58e88d70a7e190c32390cb13c506665908006831f00644f5808113ca063c4f186470efa06644f08bf9257e151c00184e7084110fe0018bf8831f066404089e509d610fc4d4897b003227ac3bf818f137a11744f689e904fa291221fc4eb010227942f78015003227ac1578ec1045a36a4837870b1fae1bcc09f91c113d23e1c21f864b0836185c4bd81af04663154174899289d702042f7801513c200644f589ef09d626a41578ec11b5241bc36c813f00223e1c21f80712592016420d8ea3107625ec0d782330c8631544c989ed06f6314c8c689ce89d700644f5897b0efe00644f582dd064e023a0ccc19909d336a4837816707d704fc00841998332020400c89eb07d613a4244833289d3133496485be87d71b642ca801913d60b743798ed113dd0ace4f681cd84fa0aca0ccc5ef002a14a40cc8229003227ac0e68dbd0665073648785b8810307340288080839b17bc00c89eb13de07344f6827d163a27b413e844707d62db2273c01913d60bcc4bd41cd839a111c257c33b13d9111e00c89eb1866000a1f5c643095d07364f785ef002a0fac2df84cd09924f142948c17039a0af21f5c59502ce05ac8378c61123626a2040c5ef003227ac4f1877d002a1c0c1f587890a52064c11493c50c8218ec6de91211dc2190c3c68161088e02021f5c7030bde00541f5852902da064c9e2912087d7139c4d483eb06eb0dd44de43eb803227ac4f1877d07a627b478883ea89cf1c0c2f7801500323b04563822d073e492c294869d1676540c39d881082e7059c0b9433380060cca270c01913d629ac3d181f512c10dd60c7897a8047008c8d742d382620dd416944db880e339a0d2c6770349136620b89ec89a329044f444c781620cc2199c33313d912ee1548aab06e70dcc1ab44b5803227ac32a864712c2215c4f244af803227ac46b89ec893f37fc4bd4499862e0aa47af443fa65a2f2204dc13100ae106c28b8bc51e4a026c1a8443984de10b60b684cd001501ee115822500f6002c23b90c50e490b1600c89eb11ae3c4435a82c488470e6c7994417803227ac3bd83eb84fa4afa1ecc9e30c8e27921ebc01913d6193c32a89e500a2278a1e1c6bd10410cee00c89eb066709f458e42c98006489213ec2eb003227ac4bd830506120bcc1858961128a00644c989bd13d6155c01782c9066627a40e786430cd619dc4f289e307e627bc1d28b430262512400180d3171a21b20e7c557005e0b24199803d039e09f43b984f309de127c00d84388667155c33e843e859305ec3d442c580320ace4f5825180062c72120c0030f4908d633b85e112b507e61b9834e83eb278400c89eb0006151c2008944831f0ccc0c789e0837701444f2418f831e00644f589a906b60c143bf83c50f46209c95f853f037625120dfc4190a4241320ddc4ef053a00644f5877f057602a408c89e316ba191c0d089e4831f00644f58ac3139d051e1d782a90dfe4044518816709310476509800513c904164f180051411032615793de80a319742ef8b4908321a945d68105219614fc2aa855702be0c9c028883f1f0e03240dd8fcd0bf604740a387031dca385479c4147a1b6063a08ec1bb019219742ef8b4902be01447c381052196155c2aa853f0d4a04740a341bb8cba177c5a480510d82041420c95530d1206fa0a3c83f21b60c9c7e6818f0bf5047632e85df1692014436081052196155441f815f064e2a4c3818ebd0ae234fc0df88cd189503260af81050bbe0ab43bc4051820a0144772811c80a3197420c815f028e2eb421480c903f2014208ec15f08320c9c32e85df169208d40a394430bf606ec08e41bf82be197420c8bad085203240fc863e83770ab48c7418fa4ba16043eb84ae828f19742ef8b4902be1b440c781052196155420c925d14fe0c9c2ab853f209a08d45d6877917ce06fc14c82ad037610b42148a331f9a0ac419d85fb028e07d437c82c483eb473c92e853f033e177c15981bd03ea07dc120837d16da09448c082c59d9e) (ReplayFast.packedGroup 6 0x2c415c8acd0dca25e403e88a311c624ea071c00100621f0c2e98131014e28fc43880e30ab23d4420382b913022a6c4bf421f8082000413180310f860ecc1d8800b043e04c47d485d320460ac4101837d001239743fb84bf050a0d54112868f06c216041ba80a701c615647a88fe50f66101c2e0864305aa2b121bac0b10a1231021b0c00100621f0c09882d701c61b9405385831f9a016c25584070a163fcc3d988710c860b566589265191e25fa142c2630766087c15882030262002419e869f293e01247e682d701c6029a131c20300121f840988fa90bce0ac4020837d0062098c16a854b077a0a1216ac00101d21f2437285830e420ae6648802884c70ac4098800901620b5c05388e502d20ae4591421f84060df400486d902aa0ef41d980e9006235fc6fa420384060e7c0748031084601040008e690bda12041a386a30d4224a437a86a5054e4464106c15721c1080e00480ed073e03a43c9804121b604c41be90231f52179c42e8a690fd107ae09881ab01c6156481582d68357152c63b41559fae402a020c4f11e76010407bc4f108465254241858f220215fc6b5822508720d543ba90ec808313c479d80ab000a00243f083c1201603dc557857d090a3ea416b85e709e202ac00280090b76152c02040f7800a03a427880310f7e16048808d7d20463bb488c8bd68083010419490b880130aa4004800509e202ac07480f71cd2342c0d58fb516c6440410f812d0062438479f8c190f7e0df40058b0f164222b207bc0f722760c7c18c8009055213c43bc85550e2601543c381550bca177c08c8673025a292c1ff83ab04c50556004803101ee0c7c2aa871300aa0554458908d22320aa42788779041a2fb20aac0f7063e155400484f10e2601543c3913b05521de405585f1025a199c79f83ab05aa005c0538fc70a1a24ca07bd13700120aa42788779000a155470b871300b242e41cc807f1ad60552010d4811b0e004602a813f10fd002689b80110262002401081eb11ca0ae41d782a910c62cfc0a08d8705d209940ef8a9304610046004802104060ebc0f588e501ee0dd415c8b3f04fe050400842b9829a0dea07bcda90bde08b4567400980420ebc0f5800901ee061e6d4906f027e527c1b040f780420aa40048e69075e07ac09882d70aaa0ae2004c021075e0aa41eb916507b2002406c83fb20950026098818726e200241fd80f6830f0d5c79f94811ae2061a1ecc0210552459409883af03d60b8c18f8a4b0572352c28b87af07f61d843fc912b20210f5e0108203075e0aa41ba83d705d2114c6e08e97027e09fc00843d78042080c1d781eb05520eec481831f14960f5c6a580de87af365c0b5915e8777064c1b98dc086eb0084101800100621f0c0f583af055231842f581d923aa243c481912514620c7c25d8761126206343d6835929de184c88c92688043008401842d7826215647364287a6ae03a2064c5ef01910086010831905ae0dd4143807f07760c6458b807f07320aa41eb91650bc64dc41f043d7832637041ab91c106e200421ddc2a9054e17848b2822d07750b5e010885d004244641ba800121c2160c18c8b17073203a43e482a903d239a43ed83591b524dc48d4402186ea000407483d7004229a483c90e1101a160c77b94dd02ea0b5c7f893dc85af0aa41ba83d701d2008453490e1101a3bdc16b8e6909de152c80a8f3b085632f415c83ad0b7d00861eb80e906ea00041ec80210a96473420b859905af03a416b878f13fe108450542d7800203a43e485830fca0b5c85844218f9e000220bc9f113ea27cc4b184158c92301a010c0211a6e00dc07480010f921f947c590b302ad0f661ec84152172155433c831f22763fa43d943d987b22eec3b982a90cf242e489b8555286e44ec15c83ad07561b8400584dd08ce1d34863845905210f661eb911901d200043e486a507050f5e43983750cda10645d9855522760ffc7ab84df10890dd6028800106ea0f5c589831900fe43ac0ec8131054a542c88c8dba87af000407487c906ea0e1e88c83839b761f644be8369137d0dd63528b6f006d080e1d78203070507d62f6868f00d60d520dfc50f1892145a0ddc0c3136906b60748a2482b711c42368814821306b4a038775069d02064d682b10162500408480a702b61e82000c00113d900664108866800325ec00090db01023a12000c001137a25ec4f68c91003227ac00089bd12f60c144f681f513ce06ec4f18369037e1dfc4f0838709c2264a0fac97b13da00044de8369003227ac0df89e10d064a7c1ba8581070e10844c989e317e607d4a26896086eb25ec4f68001108106ee4f6818f000200644f58375135206fc16e85e1037634945e98df4837706fc0c189e90dbe06ea048c5ef17390236048808c86eb00041ba41bf837e25ea19dc54902310b162ab811884fb17ac2cf41bf837e27b20e6c5e31d1506fe4f781bf13ce0206040801913d6278400089bd15860cec20b89cf0a7e190c763914d07b106fe00089bd06d200644f589e1039a278c561833b082e209c4e780070a7e190c0df8944839b00645fa89ea800300644f581cd13ca27b413e8001088e2c72159c39f0f11000600c89ed04fa27ac159800113de16dc1284001886e0acc0b68595003207344f289eb12f61dfc16e87e30b720b144d480011bae246a162c7e30b72)) (q (ReplayFast.packedGroup 6 0x2c0c0048b0b1afe03a401c908d0062038458488fa802f2ce401c8009030e005c7c880dd00a22b8427c877509ae04a48b5937103d654a46a58e392771005e334818715fa13bc0188039211a0014000811723aa005c88c8164830f3bac3348039030e001427880ab0252203476185df17ce32ac52a82b0830f2ce400480ed0062088c01c908d000201440b2c0370705005e2ef8669167200e44068ee51d8654c478190b7002e12a4a77809a822f198437c8f4b10023ca429382ff230a3e643a884c903fa18fa07ac39f10062cf2071c5e70456013c75e953c813b0af48c9835280831dd40fa4039808200e409884f109d2063c071800900621f0c0f781871d66080a01cc0e3013a1b6479d80f500723ea409681270bce3f5c074800923a639e4123403981ea010473485ed069a00e435083f7022e407c786411781ea39a41a685ed00721a841fb847b1e7605942c981be807303d4734834d00821a9408b901f09523e1c95480310b02164c5ff8038822f03d420585170a1e04f462440f59e7602740208009054e39a407a868b0d120d4c1268049022e103c209805b27a61b5c0dc814904f21bdc39687310e56144c0f287b508921eea08bc5170a1e052462440f5808202741538e69022e0a147ef840f01ea016a142cf3b0082027415381650002045c73485ed01c600245e28559006207bc14287c305aa0894115869700b6103c485850f1522160495482d70de61c0c04480cb057238c216bc4cb0db20b5c8108edd0e6618b438c42d781d203b43cc907485ab17b41a986a1159e0fdc287416582ca29c2142c0e312f200c404e800119f20a143e1870301120ae2142c0e901c639e40048d7f013a1b64123d0770061045e2aa8041013a0a1415340f1943603a2071c09d008213bc79d80e301e201ac15340f189de152c14240e381e213bc79d809d0082038c02d81ab022e091c153c2b118ba3ea2123c4ef1e7603c4071805b0356045c04e86d9001203b473485ed081e11ec485810d192a437c5e2800b000200c406887c3159a165424480e922061f9208bc0991cd217b423d91ee81c703c42778f3b0a96010411280e30a1e352c08b80f58eea0ac41fb8d9e81c70104078822500b2038c79f82b114e2164a071c04109de152c07880f5044a016479d834301c6164a07ac225069e0d4c3ba82b11b3e29c41fe848e81e313bc79d854b013a010434382630d161a248a491651f520d4c153805b1bce091c07880f5084e242a07ac54b09de0fd429a856b11c903c62a584ef0a1e352c1fa8f250a7214d407a80f109124da43db42a780aa407c495428588163912131c4a915dd027604e826305621dd40208ec1044a04c4142869b149a11ec02d85551c890a1613182b1054e0fd404e877500823b040b281310aaa0a12153c09d0d22098c47e82b0850b143c72484a909361a6a131c0411d82027411282630aaa0b4a131c04104c60d447608131013a08940a6805b094a3f7c04e80411d82059400080310f86098c1a8858106b245942f3813116c62c5419c885d191e425a131c09d00823b040988e69044a01ac04c805b04c612947ef426380823b048b28e69013229ea0b2c22b044a02ac7379101001613147e388c3069a343204ec0411d820274071877528d60ac2071ce69025a0d5a04ec0411d82027407181179cd202641ab40e381c602740208ec102621dd415886a307ee143c2ac8bc51e4a3512071c041203e045c2c9409d81c6027408bc4a909361a7a04ec04101c6407c04e40e380823b040988f44813b0104760813100b602747d4951f1926164c28b409d8b2629ea020c041069602741a48e6901324594004816501c6055453d806b025a045c2c9847721ea1a7a08bc0e3001201041a583491cd20274098812d013201ac0b28155022e00c48b285e716c603b400b80e924c629a493c41179bce1a7c08b821f890e3fbc24d8516822f1f842628aba81c701041a4809d22ca179c734812d000204c45b1806b01320df41cf80e310ba03a416d88ac81c7352c0d58592813b01041a48e6906963cec2f784f11a5a015c5e4809d0846038c1e88705054e533a071cf3b09de02741cf84f121b601040c784e3022e2b1c2358e790ac90276020834b1e7613c41a48e690bde34b402b8bc902ca00240aa90350a5202743f0404186fa0024020800101c63cec11684ef043e024481c86d9249603a46bf87c90fd9087e02080e31f9608b42f78f3b00021a94018821f08460e7c1b8911101d22a3c6f392a90e0a083210fc0e31f963cec277822d0bde00540208001293e087c92587090a5202765b494cf054e23e404e421f806207bc3e18009040703a46bf946881c70104004820301c639a42f68347043e0ef40aa86a307fa120489c80170b7d087e0718e69068e17b410180410002002401887c3043e1a8c36c8155076603a46bf85a4843f038c020800106fa120400b80091afe03a401887c303de1fa200bc3b30762005a071c20302620104000837d00120ac48118fa90bce087c34c8355050a00c41318e110766121c2628b6901c616042c182d70dc90a162a582b102623ea410f869906aa080c02082631c220ec46de90c70a69087e0988fa90bce408c1588203008200041be800904c60ecc1d8800b0062087c40087f301c616042c182d7147e1b92071c00100621f0c07680e31ce2) (ReplayFast.packedGroup 6 0xe3c4af40e181d203843c9913701d9038689b80e9001200c414080e0832300240188039176203a40e084b3033a44dc070854b03223eaa070c0090186038463a419d81d2498c8f3831d033907065d880e9001219e40e0878f24c64dbca1b91aa838319e45d880e9006200e400480c3011e4adc3c181c10b2a16640708255159a00042a58e1f209a0cec20c85910a4228a20e0c00928a906fe0028000837300c401c8583001239d20d5c7910012030c01c814f18e903d63e8835d0d52160c3ee40dd876e0ea41cb87fe807300c400480c3137e0d7401c80dd12c60c349c8897d11ba224415d8ad3059a27c206ec0dd01ea36520cec54b165d03d6018831d01ba00242a580f50cf62a2414080e881eb0024061897d01ea27c48c489f681eb03744df800901861e6c33a80310f8a13bc2a58b031b5e0bac0768297272225f47bf81ad000a2a2456489f681bb44dc00480c3137e00e407682f705460a5c7e0408581d21f2c1c092ba8107099c5784039928e26fc00480c3006215640418963007227cc4be88dd06020214076831f10563e5a042c9630ab20024061808513ee198454480c59caa03a2041c947006226fc00480c3010612cc4f8939d21dd00e64a380310c360024260831f286e002406187c5128e19e4062901321dd00961ad8f16802f001488980008013002442e80dd0062038400480170072423407a40098012009400b8187805200c2004c18710ba037401880e1004a005c01c908d0012270c0ce8005297603a20cec187000200944df8017138600e44e2800901ba474c8468bb11b5603a20c3c02512ee00c401c908d01ba005c07080f581ea0a1a08bc18d067d03d606e80170072200c1cf9018804b00943cd80f5176206b2012c0250072045c8448187000242340188781078a0e0a0c3c0250be600e49234117807200942f99247002e00941e58039012e045c6a0800901ba474c07692c7030e3f9c4b54187822e00946c1803107e621bc2494117802e00c406e800923a603b410989f3022e31ac07441178062005c01285f30072423400280010b06116a012c3c5002e1e6c07a81ad08fe1e6c07a81ad17621e6c07a81ad000a0f1406e80170072002404b8117004a27640c388aa804b0f143cd80f5035a001408b8025030f19d406e80170aaa0afc5d984191f86081c72440258f3603d40d68005000213941e2811701ba005c01c800901da0bec54c90ef030e009401f818f8aaa19cc1ff402584ea1934004879b01ea06b400280010062160c1e28117002e00e442187830049061e06e8017127219cc19b411781ba00e400480ed1402274c501819d12924b6c2aa891312c903d601883c5002e002406e8039211a03848a040dd802e00e400480dd01ea0f5407481872486061c06e8117002e00243008117007203d41ea80e9002e063c5cd81870012498c84680ed0dce07044e293cb05ea0b2c78c8ab0831f061c01c80f507aa03a408b818f0356271420a895c835703d4018801700120f5493180e9292e03b20c7c0f50062061c00b800907aa498c07493b71be9061e07a880718ce03d60188039012e045c06e8017211a002407680f5000a00040c781871402280c4b289ff1b72193440c418f802e00e400482fa830f00e406e80370f0203d40028dbb000103d601c80dd01ea005c00480ed01d2498c8ae948e81eb152c07a41298516280a07ac0dd025203a401c92470d9e00c40c38001031e03d4954909e831f02ac01c8009031e52a438985ab23d20dbc10e8423069d063e2778009056221246d3412989de00247e980890b6e04a41588849084a14e2094c3391fa636f41348089073e13bc1ab834f1e4a06ac6b54117822e25f406e92a9006204a406e803921120efc00041878072025c00b908d001203a49318cd321c104a608b8017007200c400480ed16120f548fb80e924c618c46fa41178062152c00b8117161212cc1ea8190822f00c43c1801701ba00e401b854b2112000408b8323194a0834074411781ba00e4844800100621e0c01b812881bb037400a85e30826045c04186c8822f152c06e84ef0826397a06ec4ef298a0372078d1f719a625f206ec0dd09de39c419d40dd81ba0ac42a584ef007200240538fcd01622ecc33980f1000a1c4c43982610d9a0692078ca3511ca164c103826308e9037627780dd01320cea06ec4ef2989005e01c801700a200dc018401780a2002406e81170cc2005c01c80f1000213c405591d510ba063c0c38b030b7606e4096912e8373002406e811701e200040558039002e198427891d510ba063c0c38b030b7600c46da92a9211a318c90e93ae830f002400b80dd10ba061c27881170cc200e43d781b911b6318c1ce850e8373002400b885d065202ac01c8661022e13c48ea818f00163a7c096912f1db216f20c7c07512321dd42f4812d2a51061e3a486aa822f31cc08b40f18072423495480310fae0374018858312fa00e48468a5d137e155469040dd802e00e484680312552155433380dd000a13c438985ff23aa016402a81e9007e3f6c3c385810c15037677580dd0062038401c8097211a00240c3880301e1061e0008031255200e4094d08d070503d627885592862408206ec0dd0002001405e40dd8072423406e80f5070e00c206ec00901da03a43c98039012e005c8468cd32a15005e00b86690646))) (q (q (ReplayFast.packedGroup 6 0x2b1c25886e1095201240598a1f00b64dd4503824b277e06f40339519013d02ee05f8005172a02ec096856f158d02ee2c880ba818729cc4a940bb800a2e5405d822d0bde33a205dc009000a2e5405f82b10ed21d5c51182dd1e4202ec4e580c309062c3c2bf89dd0b2a27ec539895301623df405340c3801202ec4e58005172a1d5c511800b1832118205fc005172a17b424280bf024a04ac3c58009000a2e5405f80c1117902fe05f8005172a02ac57985ed202232ea05fc4850bda00540028b95017e02ec57985af23d208ac60c8c950d4601240aa8352817f12142f68005172a049409580c10f1602fa060c12b024a13f424285ed217a538c64a805b08e6002a05fc009117902f60048005172a04b40928a230f56379c0599303289200240028b95025a2a7c51192fb0a66102c5da40bb800a2e5405d910101ee163c2d940bb80123c840028b950eae288c2be847d090a0ac45508d6b13964de44c4409780065122044cbf91421021611583ab077101760048a23009a254c4e5831119062772026c00924b900e601e802908021e7c01c805d039601347df81131dfe01cc0bc906909be093a026c0cf0099017601e821105ce351c0d7804d91fe363496840398f3e00f47e788ff1f7e137449982df08ce0fd410881af25a100c62ab83fe8053074c15685df19d9007632382c512fd005e0f983ec8013007401c804d0052005c42e80bd0aaa005c10b92a9212e00c407480090186023c5f0878f231227fa026c03901d2005c42e8009009a014470b832318b5013601c8555002e217400b8217115900e62aa80170012030c4018ca51b263c2c175803912f2257c4e98e1d006100e62aa801710061ecc3218eeb1e16364c57180ed10ba232404b80eb007204a44b540398aaa005c42e88031b263c2c77588c901d600e4491896512d21a9c26d8555002e200c6c98f0b12ca2b8c076885d01123bac46480eb0f2e025c27787b30c86391428a8b2d1bbd00e62aa801715c603b442e88031b263c2c77588c901d6477c04b87b30c863f9a00ec01d0a36005c004885d007201447758e1710060c8c0f140398aaa005c42e851b00720c8c192803f031e27dc4f9896313e225f40d38c45006100e600b8b67194a438200ec01d0a36005c2aa831916ce002406181031c2e2b8c69b92b6804b00144378000803b053c00b80250012030c07687990072022400e40398052005c42e803f01da1e6400480c30a3600c401c818f009a00140ce8000809b00c400480c301d241cc05f86fd1e0d00e600b80090186057c7758803256d00a60c28016803b330c0744017803a00e402689bb018a25042a1801701da02fc3cc86270012030c3cd8bc3035a001464e8000803b007401480e7019500a600e804d0012030c00b80ed06fe35ea00ec01701da0214176800901860384026879b017606b4002910b00020dfc01481e71a9a00943cc8c4d09ca0b1c060805d018a252c01884bd0d762b4c00e877080bb00a459c879b017606b4014805d0012030c00b80ed06fe02140028001189a00e4070804d2216253407a8030819701344a180c5a8de00a205dc01701da0024061837f01760134014800928de35ea05dc0170355009600480c30f361f443e58024810b01344bc8017005200e43cd8085035a0014a37907e810b005c076804d12f21e6403e80090d0900a600480c3005203a400b804d01da00e47e28009018600a407487cb009a005c076808500fa20d2042c029010a1e0c018402983ca00a4070804d0012030c00b8005221626044e1938f0792259a014c009002e0014000861b006230443c181b90051021600b80ed00120314061404d810a00240268005000200e428e8030810b0024061854f002e03b401c8085293219fc01892a9097a3e041b54085802e03840428b030652035495440858ce64aa2026c01701da038400480c301d21e4c026808f010a199c339889e810b038436d404d81c219fc7584025800200140d64017804a013406e80bb002e00e400480c31302270c1ad8085129605d4181913719dd013600b800901d201349b78085001246aa026c02501c2154c02640bb802e009407080cb141a013689b80ba802f005c3cd878f035a1d540028001006200e4004851c802f44dc30d804d25520024018938301c200e400b922c810b0094a1b81b7089631ba026c0e1004a152c2184025a26e07ac0128187010a001400080390062160c00480c316220134954408583d6061c0708009010a030a012c1eb004a061e0c38976804b009449d80e1130a255c13a80390012030c479835d0061009601c81ef029e00fc0f5800901860a740c88005000200943e884e5031e259c4b289230f2a311a0c8c0e10012030c0748d371ec5009601f81eb01c20024061818f0382064401c8009004a030a0f7c0e1007200240618979128626ec4af802513b107ae0f280090186057c0f58979224e26ea0f5c009018603a43e58039029e1e4404789350fd1079607080390012030c002800102be00c40cec5831c6506464488a0281c32ec40c88009018603840ce8051256d0676074879301da03840c88661006200e400480c3286e22640ce89771f3a24ea0cec19101c203a43c980ed0012030c01c80310cc250dc0ce81e50d723e140e0893883cb198457e84ef0bbe23a443a41c1912225220cec7911c86) (ReplayFast.packedGroup 6 0x27c0598a07012e288c86d84c509ea000c04440bb80120b8c17481df206614b40fe874d1021027e004800f00021f0c0598a07144607c486d915f134202ec2f387ff14220e7c323809e8177003c05d87ff21b502ee004800f012e1a6c0f8869d0456436c1d9800b00021f0c8af89a114460e7c4e582f909860df401580bb0183002400087c314461d5c97d87a281771dac3af84fb1f6e14f2059c00f0056025c2f0869b03e202cc1fb82b102622d8a059c009001e00043e180b31396288c86d81f10176457c4d080970bc21d5c3088643149d02ee00790db03e2025c2f0869d045636f400087c30166262400480010f86277451181f123f229f2059c00f03e2025c2f0869d0456436c0598dbd017502ce004800f00021f0c86d81f1012e178434d869d045600ac03d80b3134226241cf8a2305661174508947504f502ee004800f00021f0c51181f121b6025c2f0869d00561a6c03d8989045602cc4d082f30eae1112059c39f05860aa48af835f163633fc67b4097801e00043e1809700a21fd2055c757257d025e00781f121b602ac04b83af22be02fc004800f21b607c415480010f86281c511875f14fa26248f291e316ae40cc6de80b90165025e004800f00021f0c51180ab2606268404b80bb238a002400780010f86288c3ab82408177002405d827b001e00043e1802b144607c486d87571cba13ec54a800b102213b44c48cb31421025e055800f00021f0c4d080bb21b601d404b8dbd0ffd025e0558009001e00043e18a232606025a04fc757013d02fe00495008177002400780010f86288c98181f121b61d5c1cf809e8157002400780010f86281c51181f121b602ac16182a9075e457c05d8a11017a021467f843e817b00248f28a228177002400780010f86288c2f388b723c902ae004800f00021f0c51181f121b61d5c4d080ab18e6179c4e582f90f463e3c97d40ab801e00043e180ab140d02ce0048a2313ba01dc64e40ab8012003c00087c31446284432389a103e2436c3ab8cdb013f293c4e5402b8012003c00087c3144607c486d8757045a17bc11780911d8226841cf89cb00563f2c547809f140e533c8f2827d0471027e007801503e208b42f79035158e436c760839f00021f0c04889891396130c1be822f13421d7c3fa888917d100ae004800f00021f0c0f890db045e26845118ec1073e272c17c8ac7002a08b42f7903509860ec429480910eae00ac36087f504f631f45b8896e8057002400790db03e20e7c696814100021f0c51189cb002a1d5c50394cf00561cec75e82388057002400780010f86288c86d90711a0603cc044400f800a2e54015812b001e0ac4096822d0bde027c3518b5301222a3424184231f5e0f0204fc009000a2e54015812b0dc202cc0158005172a003c09682b10256049404f80ab217a2e842ba80ba815700ac04f8005172a04ac370827b0156003c09685ef056204942ae8767017e13c405d86a50d1215dc8cb84cd1dfa2e040cf8a6c817717bc58f8bdb00b6002c6e48ea0815700240d687bf1445003e0028b950056157406080bf001e06b462f80ab01765122055c009000a003c5ca802b024a15ac3d58de70e01003e3df8009000a2e5401580c11446049404f87ab1bce4c0c00a8a9f017a12142f6812b0eae489495f80ab05d608946be84cd0872003c68d953d05ce425c17994d4817f281c3df8104817700240028b95005604ac0558d7d0dc2121427e8577013e02ce3df8700815700145ca8e6f000a2e540158125025615ac2f6805b0f56129c202402b817e00145ca82b100560d547e582251e4230b2015c005172a031405587bf035a262c05d809101ce02cc0158a0918be315205dc005172a031405587bf0196384405d82b101c22a7ca4a80d51832002c0b6816b01dd0356a4a8a9f1e4200143df898b139a0ac43af802b01aa016c0a480a7017205ac005822b06ae0df4a5840d5800a1efc4c581ad044a093434e85e101a9038605587bf01760382065c005038d02ee00280ab0f7e06b40e3935c8157002451180bb139602ac1828988815702ac05dc0c5000a2e541b78d6b08fa2b1c06540ab818a00145ca82b1015630640738f210176029c0a48b15293e0cf41d681dc817700240028b95018a039c60c8a2325a200cc06c895300162774a4a85450175039e563906f09063eba055c9cb13120d640628005172a0ac43ab90e31342039c0748ac709064cfc0028b9520de0324055806681d300145ca82b10ebe3c8480680a681cf00247088989144605247258b15170e016ca4f8377067a190c122869d0bce501c10d8e7e818b00145ca82b1018a120c34986970d120d5c91b80ab0015038600281ad0216262c06aca0918be2e1a062c005172a03142bf857b1e4208b425880491f9503160028b950562031485f80cba202230a062c2251e7e0d54137824d0d421dcc216857e817f00145ca848509fa2bcc2be91011afa13342f682251b3e09341a98ffb04de003a04fc005172a04942b7809f025a17b406080bf1d32082a05fc009000a2e5404f812d018217b42b7812b144e1d5c51186e1260602fc007826f192a12a402493751aee0aa496e40bf801200145ca809f025a0304511812b0dc24c0c50385ed0ade04943b3875709962ed420384a500b6315c6cf409f8ade00145ca812b024a289c157822d0bde)) (q (ReplayFast.packedGroup 6 0xb8c17582e9004200ac0ef8dc106b2493c00492f7014500ae1d78c61026100861d782a900560ba40108dc110c62cfc1328de5022e025c0ef85df0ef2185c1fc80a4812f00ac15483af05d200846e0886304ca379408b852d1f4900ce25f874c80430aa41d7802b05d200840c98265068a5202010c09700661a941ac8021001e1f6204bc00924be0082019c0970056027c01982a9075e0b8c174862f06be0f7c05f4033801200ac04b82a9075e027c296835705c60ba4002827f0116077c03a8032813f0aa41d78357027e00ac04f809705520ebc1ab802b05d2028405580b304fe346c2dd915e81670aa41d7802b18c2177c560861281570ebc154800500e601d404581df0e1a177ca91915e81430aa41d7835705d20014055808b014201d46e381de81570aa413f85fd1529028600482a9075e0b8c019c03321ed025e15483af06ae04fc01582e90da2028405980bb015636f40c587430c32242404b40bb8056028409f86d105520ebc174845304da097c27d8ac10cde1d3430c8eb9087614e2059c2a9075e0ba405980ab04da02e6470915e81670aa41d7835705d200142f2818b0116059c3a186128157077c37c85ad0cb2457c2648fa3220d028609f86d1013f40cc0d2837a812f14dc21e853c80570ebc154800500560dcc1a7402b80560ebc154800500aa09a48af88e101b214c42f18d2480ab520411880551b0d00ae1d782a9000a0224113802a81134704045402b85521794487800905520ebc00283bb12060084015915f0ec2027c0448aa9012d027e00486f922ce20440b18b18812f0aa400283af0776240c17580b9163a0024002800113b622fc6634089801214fc716831701fe01441ff8733102100ae00482a9000a0ebc1dd890305d6003c0b58dbd01be0c5c1288ec91fe9008600483af055200140008a2305ba00ac044915f0042022c11381931b7a413c1744021875e0aa401082e907c20aa41d7802105d202248af802b1432001404b8265069e04fc00980a50012288c15485d112de0ebc17481db1422193c0de82dd11c2027c20e8b84813f002415483af05c60bac8c88a22812f0aa41d7802105c602241af915f0056002c26484bf012e0d3c09f83df017e16b436880ba812f02248af802b001612fc15483af00420d7c00282311bca015405d8013014a1352010c3af05520014010808922be00ac1d782a9000a01d425d8265043a240c04b8f5326e2361c02b81410916028404f90ba814314cc5c14097800a0ebc03a84bb04ca0874044835f055235b41bd8009055202241af8005075e01d425d82651ada272c481814d24ba025c968809f82020cd204bc0091446254c53989fa811300ac1d782a90112025c04f8ff92901027e0028d8700aa04fc6b88862812f002436c8a23075e0aa417481bd1a361bfc38684571421022601583af05520014045819301120ba2045c34f07d60d5a044c02b22ce2844134800b0dfe00245118a1f055200141d783bb12060bac92e8a4480570ebc154800500e601c4015816b02c612ec06780db22be45440ae8351022e066c1dd89031ada02246cb8fed011645ec32f820f29de110430c408b8012287c1758a2313ba254c2a2917912dd022639687330c2500ae1d782a905d200ac8af8fa302ce3442015c00905520ebc17481bd14460b7450c86d9005644ac0e58c6112de28443278d608057002415483af05c60ba40388073002a178c0b9915100561be431784130c2237941a7803387be2042015c073055200540b99151075e0b8c17480710e2a077c39688050e860c6c0fb805d0c320fd48b0400fa11a00243b3875f001e000486d81f10f86288c01586d91fae1c0c37983b3142209ec325808b0552227400780010f86436c0f8802b1fae0ecc0448a070066022c154816306a2103400780010f86436c0f8802b1fae1c0c1d9809f0112281c3fa8617001e00043e190db03e200ac7eb87030766027c0448a070fea00cc0458015049206d430881fb0412240a045c009001e00043e189a121b600ac3818a1114461bcc13d864b012d00ce00780010f86436c015870303e23f5c1d9809f0112281c3fa870b056202ac8378351006602844d0808b091213ec3fd816f014e0f8c58a40a185620ba417181df040207dc309408b8012003c00087c313ba07c486d802b1fae0ecc055906f01161c0c5088a230de609ec32581510db222cc3b3875f0c42187c6d881c5083d00ce00781f121b600ac7eb83b3015641bc04f909d214600cc05040ab801e07c415890db00563f5c0b181270012003c86d802b0e1207c400087c30e063f5c1d9809f0112281c3fa8ba11fde284451186f304f6192c30b818b05d2144204fc7730bde17b409382a6806b0ac401a409798aa2622044c0890012003c00087c321b600ac3818a1114461bcc13d864b01550226004800f00021f0c86d802b0e06284451186f304f6192c0f886d90ebe0bac04489a11cca240a044c009238a288a011c0090db2008c511402b801e07c404b802b0bda1a7411580888057003c86d81f100560ac480480898012027c00790db00021f0c5118dbd000607c40598a07012e1d5c9128bf9018241249818a1105d633ac90980d68057027c0078097005607c486d807b0ee617b404c80890b6a36f4115821f0d3d01ee34e807b0d35022604f81670b76002400780010f86) (q (ReplayFast.packedGroup 6 0x3a443318e93036210a475690c71c2200d202ec04109ea1bcc2f3869d000a075c5a58059218e3a4a020c033078a0014362804100ba020c39d8ebd173e2d2c13c405d800a000401080330d4a010402e800925ee01ac00180a080d7002497b808a80bb002402086c50d861a94019802125ee1bcc0028001011201ac052805d1445029600280a50a7e02ac069910d218e1a8c5a5842b084e219452340ab80124bdc002800100ba002497b8402814b002497b80050002028602e9396813f153405a8c7880d7002402086a50066008497b80050002027c03580c31445027e00492f700ba27ea04bc64727d902266f385ef0bda3f3437980890ff20df43fb8d4900660f1402087730bde17b436186a50042001404b94010a5e1ce404f8009078a4bdc2898e490b02101c05089f314e6252a050c0a1220a393a050c00925ee2fe4840409f801227e451189b51572254204bc5ed0bde1dd43b98de7014e050412940898de6379c3b987750bde17b404b868d0e7e02242da842b099d025e851811b1f9a029a044c0090d1e00cc01092f70de6002c0358a23140e28443238089149e2682044c00914460ed41dc91e480d7002402086a50066008497b8005000201766808dbb135501066f3803300421bcc0028097013e2a541e6805d0e761d0439f80410112028451f8ead00160294760822b0eea17b40358356814b14fc3798a95000a3ab400587ff045609c429486a303c20ff41fb845e8113179c04440418012027c1e6873b0de6379c02e8a95012e00cc01092f7000a281c4d0804105a2022450840418012027c1e687410de6379c02e809700660f1401087750bde17b42f3868f008201ac1ab90fd280e11548f2409f8012025c6f38033078a008497b8003013e1dd42f785ed0d1e01ac1ab83af0f4e1e8a050cc97132e2fe44cc409f8012027c3528033078a008497b80050002028404b800300424e5a050c00f0705027e0048097000600cc1e2802125ee1bcc00280011836027c31c841d01423ab43ff8595014a3aac98340a580060b746ec810e8143002437980051836027c31c841d012e000c3528033078a008497b800f000213248af80a10fae33e42c18995145e32a2050c9fb19b2277204fc6f30cca1cec1af87f70a4e1fe40b684c5158e37f204bc0090d4a008497b8005011700044fc8dbb144502260718b8b001501768af81990dc636f2019c00900424bdc00780050066288c02e86a500123b243eb405d801200cc4e480450de62014044805d11be00ac23584dd1d9a502434f823f00150226004803319d6272202ec0090066272402286f3100a00ac235940911c2455a02aced71ccd00ce004802125ee00cc022800300aa01744f98bf713e10176019800900aa0114001802125ee0014000939700ba3b9c2cb8bf713a9017602a804500061bcc4028021000a00042c194490c86443c14790a080ab011440286f307a63a748a985ba8067008401989c300aa008401989c30bce00144df86f30002190c31c841d153a33644dd40558042512454e8002806700244e589c125ee00cc32392bf0c8e186c175898f137e01544a085472109015616480d318de3cbc20084271b7a114c14640338012270432392f7257e002416187a680430154010822b0de61b0404885e10d3600cc1d9800b090223d2019c0330de61b042f0869b000a3fbc262917080ab178437986c10d360084002866f0c2628e441d40338cde20ea015c009000a00044ed84e5117e003c46c4023801e1f6a010c6c117c5004e61387da80233b243ed400780420ebc1548005000e01c400882e908a609940ed834f06ae302c09f801280230024003807500424bdc1d78005001e12ec1328269044e457c00880d901a613ec692852f07f6008c19981e90012008497b82a912a627ec53989cb179e4792011c0090042001497b8001144630e46dd89f88023001c0028075075e12ec13480b8800f0044003835f0ec205ac1e7400785520ebc015835106b2008402a8009055200141d7801100460eec481802b06a20f7c175808903361de4003818d00424bdc19880cf249a4494051402b80120aa400283af0022008c1dd890305d602240cd8779000e0634110802125ee058c6c38141249a3d9c09e91250056457c1af9029097e0c5c08088110a3227f420386430146002491f402b8012008497b800500021bfc16780a3013d001e0038033167d001e1d78b43063640a43b0915f05d60aa400283bb177202240cd818d00420d6401580db00aa001c02e8b1d08f215145f8894c80ab0024927402b801200aa019c009075e2d0c18d90290ec2457c154800507762ee4044819b031a058c015c5b12499008ea40805503f1004601083af05520014174802b03a6072ca40802304fe302c008801280470aa41d7802105c640cc17481cb011607f429680231f4636f40a380330b75022e7b38de529ad008e004903305520ebc17481d300424bdc0028001001e457c0b28a0700462842015c2a9075e0ba4010800500561b3c04b819301160d5c0b3915f0e5a1d8204bc02100561b3c7b382a9075e0ba40ef8de518e6535a015c00905520ebc17182eb05d2008497b8005000200ac3bc819703be18ac2f486332256457c8838dbd097e025c05f9155059e38b416c809f80124bdc00784a11445025e63994e90e9900ae00482a9075e) (ReplayFast.packedGroup 6 0x2444171423981022c744c44195810200e447082eb100a06542cd8127051e04442484195900a23841d282390b7628c40b082e705c60fb40ca828f160e077a11cc3a5100a1bfc3fc42378bd60764676423183a22eda0f5c0ed03d5078e33b81e283b73dcc0ed407b812201ea0acc6a902b1089e2ae8592844715742df421f8aba121a000c57d000108762bb8000843715e4000412d825a0002091c1230001085e2c7800084271644000411f823e0002092c125000104ae0958000842315b4000420f8b5e0002106c4830001082e2d5800084131214000420788fa0002101cf210001080627b800083fb13c400041fb801e297a0fcc783001e37820fbc00f192107d63298fc883e715241b541f1907638920f7c78f0dd907ae026834083cb1adc1b241e3840e20ca00fc01f1e3d07763ba860883b7068418741d78cc60c4a0eac4f30f0d072e18b8e28838f19c41274139900a04e20e2c05107fd070609082368373435c02e41b78cee24ba057c66b015d06ae1d09092833b146c1c2419b87461262086c5ed021900be2ab802e803719ac00d4199900a2e8a0cbc8050a75064e2a48b32832301247c6418f8cee2b420c6c65f0fd5061e2f28680830b179c82141798bce54f2072c31b01c905ce9f7808482e313bc19d416f89fe01720b5d2fb010905a6aa6808082cf4fcc0dd4165a7ea02020b1cf4d0081057e95881ac81e3412404240cf9c9e0102049ca3d0101009e01380ba80733b5c09482eb000a0c1418589410072270c04980ce81cb034c15584fb01c9033e01e866b02c5024e0948ed7000a0c1401c89c303a60c2c4a082dd05d63aac332815d23a21be474f862726ba421c5ac8d4680730014182830b12821dfc76b81290802000c6158ed702520014182830b12821004001877f287e3b5c0948005060a0c2c4a082eb0802000c5fc89c10aae00e2002ced702520bac4bb8311127603c4001897900fa033c049803d009a057c002849482bf0ab4335914f02c653246984005800a50f2078c977062224ec76b8401025103960e9914f05ce1dd40908435235a10e429e40cf9dae04a40e9849512ee0c4449d851b000600144c2804d14c9024e0948305062224ec06782eb233e0b9c18282dd02520eb4a2a406b8afe000202ad2a900a900162ab80f100224d744bb82dd00d625d40028001103e25f2035c0f100224d744bb814f001e3b5c01e867d03ce04a4175897d080203944bc87851db6314c59086d906fa0f1c0af85cb0bda01aca7e8000800b001409482dd28aa1654049807c82c7074c1568b5510b62ddc6c2415f82520bac760887681e3057c000814f001e0b74094816301e24d720b1c00100d6013400780072709057e4c18977062224ec24a8ed7025200149ae840112f24f8c4be415d8cca074c4738b4102ab1dd47034151807610642ab8fc31c8a1b420a7c989010a0c144e5414d8bc6179406c41498c96188204bd2bf012e1e8a004c0091add051e00484c6827b0024429412980121e9a093c0091175046e004832a822f002445f410f8012406a085c009253104160048c388207002484c41018012113a07fc009200103de0048c2681eb002492a40f380124b2a077c009147503b6004927681d7002496140e9801249b2073c0092329038e00492b481c3002497c40df8012497a06bc0091999035600491ce819700245544079801201e2062c0091039030e00488288183002471540bf801238b205dc00912d902e600489f8816f002445740b580122722059c009142d02ae004832e814b00244cf40a180122872045c00910110226004880a810b002451140838012276a040c009130d01be004895080bb0024507404180122812019c009145900865c6808e8027191ca244011801200140108033078a4bdc00780131446309c008401380120014000802100660174009804125ee000c02a406b9312160c4be40558f462fe4182897e8083003c4f98a110b0632444c0401380121bcc0208083012213ec035801300aa00cc1e2802125ee1e9c95f87a30c8614fc0428647010201ba042c00900424bdc01983c500ba1bcc02a8013010601ac3d387a30a7e4afc3218041012213ec4c0808121ad020e004801300aa017401983c500424bdc04187a7010a281c5568a10810b00241e287a7010a4bdc002851d0001021600492f702e227c2041c00925ee003c0418a0714224ed44c44083800a000404185831c9a27cc4be86471fb1020e8168a73078a3244200893a80d70154379915f010a36f2009c0090066288c01092f7000a3b240078009078a004a02ac0410de60014035807500e240dc98f805504561a7434f87750bda402404c821e80ab01740198021000a020c00483c50112261c4c4910f00a9022600483c525ee3e9c0048a23136e281c05b896e810700240028001004200cc02e80830b06288c4db8a0712de02dc4c44083801227e44fd896312fa443c592406b8012017401983c500424bdc3798dbd0ffe01ac2158ead10ca348c041864303aa002483640838de636f43ff806b0856002c0b4804100660f140028083218e016424b903e81071bcc3ff8ead00821a6c34f90cf0ee608ec5d4874c80d71bcc6de87ff008200cc1e2806b0122020ca228864810736f43ff904515ad01ae6de84fb0a9214d202ec04100ba013c379809109ea179c01983c5000a))))) (q (q (q (ReplayFast.packedGroup 6 0x5c433b89010bc639c429b91230856013420c8523015a02a448681bf074e36f41138ea5050612a40f1861907ca067c1ac82c0849f3f0c2a4832702e219dc48085e31ce214dc891842b0832148c3ba80ad121a020403781ad037e0e9c6de8227237e3a9414184a903c6029430c83e505360bc4123411d8cee24042e981710a92106429183270bc6448c20e81f7015a1dd42158fc31ce214dc2ca8099021e243408e8985129e288418581bf074e36f411391bf1d4a0a0c25481e3133a18641f2829b048f067c119c359228d04760fb9199023a260450586a908a107de026808502ef28444c4813992a6287c1858a44821f003c08740999f86152419381710cee24042f18e710a6e16540078099021f1f8c0bb40999f86152419381710cee24042f18e710a6e026420c85230eea02b4054890d009a19dc08781bf027236f411385d100b212a470887391ea618646a68e5a831b04b410d41758466185a0a3c5df0cb21c7a082c3931059026e178806e801b003412f402b8242051c9d3400d82ea026c0d68105001a011401541359a86020a082c09b035a05d40828045022d041604d81ad037e05d408284e5008a020a082c09b035a0414020808501661abc35886a5026a05d404d8045035904d60df80b9010a160c38e87cd016e31b40158563026a11bc00c803b017e17220bac09b035a06fc05987cd017202140df80b50b06324404041418cbe177c07480f3031a074c38f80db110904ce08b87e881371f8c082804101661a9404d808504721ac4357814103760144076800902ea04cc33880e282eb1f8c076805d02ea32846008a6f022e0df4052814d0e3505d63f180e282671f8c07680b90c22106c071805d0f8e02dc0e381331042300402584ac828304140208051010a08e404d8105008202e4059805d001205040ba86a503ee00ec20c866f23461c5c2a4803f12661dd42f2823d88462b020fbc05d0fc603b43528671035e0ac40d9812d03fa1f1c3f28c010b2a0df410d8351042e35aa0d9c5e51ab505060a0805c835f178c6d1417781da4a220bad3e30105056e07980e9062e31bc7978f751e5905067ad80b8813702140828041013602e43528239028216043e987d50b06056c04081fd02ea02a47cf4175a42a02d20adc041007601ba0a0c0b30f8e020407b8c8e81370414020809b047a06b405c824f0eca1d740598081011e0a6c0dd80a5028216040ad805d194216542cc825504a2086a0adc10500a201020a0c15b010a0204083c1f70169026e0828041010a08e4123815b047a079c0d680b5049e01bc14c80b30d4a020407b829b0606029438b81af036605d41bd805b14fe0174600837d06a2026c0a0810682eb1abc35886a9017201bc0ba80b70266209442c817684c704b40534261825a000211ec23d01020a7400381ba849f041402086a5049d097e11c8084849f021401d82388423080426a415d853606ec00380a482b705743b7876b017202cc05b8211048e020414d829f054202940298117010a1ac42c1815a8423091c0df81ad03fa08440ae8081053602940298399047d084614c810500821a9410882470102088414d80a48423091c2c0815d0ede1dac05980b701020a6c14f82a1014a014c08b80850d62056a0a0c141020a010405c8085000e089c11c81ad14fe08420aec15d047b029414d808084230024108415d810a08e40828041017202cc040829d0376001c0d6823d049e160c0fe825121ba086c53f859502b9025629f8095017d093e11e8081053a06ec00381ad010a08e43b28105008202e4059824f03fa094486e821b14fe1654129c00920ed09460fe8f250a2e104c09685e51a4908f6040829d0376001c082804101661604040829d03760a6405c86a5049e08861cc8217042635ac86e805b069e08f411081cd0259093e0d682a1053e0214358876f0ed602dc2cc815b82b602143ae876b07b5091e0dd829d010108463b2876b19a5041e0968211020d070e33181da8347083c105800a8313068c0e18188848b0c1c03741058be604120adc15b0ac10906600805c847f0aa405c80b301064f8c02e8d250bd617a4096948111c2086a0aecca100b903be04082eb01de03140ae80ba847302cc35480a084530014060808100720a5490c8005052a03040408039088a04e44bf8005052a0304040803912ee10bc04087a319c214fc0b280cd12ad04e602880058102260409c897f0c8e4aa495f80c1000a020209cc9810272013404080c100722624733864f0f46255c0a88164821b2934086419589f608a47568da88273024c04080c10072013495f40c18102013411c8139032a14fc0b280c1047e024c60f803d0482106433b852308c909064be8139130a06fc807897e847f0684028811b183d0656040804d027226145329225130201440b44139809a020409c897f032a1e8c95f8a6b02ca03043238957034226020cac139100a08e404082eb0b36049c147803d0cfa2e946a79091214a09241f34139809a02043378045000604e40ca87a2847308e44c2804d010208fc00192250f46190c0ca82390332261211fc239008a261211cc3a50e3a01340408239048205a4912823f257d08e6040800301021c7402692250472190c32b809302d20bac014c02912ad090604083a50e3a013417e898101264894522823f82ca0bac11dcc6f01a6) (ReplayFast.packedGroup 6 0x4dc412804719a6214440d86ef04320622030c127025201f4147801d0102012404d801300ee19f40b7872700c202e4080844d1a9e1d349f481c9280e20140af808502a243f4073800906da29bc0dd8353135a04b2073c4fb0d3e2d6c0dd8137041250044408ba881a305ec068407d8136049c2ab807d019708d4065407d803a01f407381ac80fb0074042809b024e1f8c03e806d01ea03ac0d0808318a602e207ac07d0196049a03ec12700921ca403e801d0fc6026c09380eb0342045a03ec01d014203d4007809b024e01f40d0813280fb007404280a10fc6013404d8127007a012409482eb0172155c018816301d61acc33588cf0f0a2ffc2c0858303fa01f410d8181001503369f493e08163083421140af84561c2c34e40a7810a02040dd8363037e026690280b8812307e4410404f809e179c048869b041a08241038423001600d66b5803480871b4c6cd80430fc901f62f38705029101de05780730239007600982f30452262c03b801d00fa4aa404c81571f25026603e81270136007495481a1059101f603b801305e608a44c5807d00a23e4a03ec159003b01dc36c812700260bcc024809b0c8601f40d781b3026202c400e8051130101f6321801305e6012404d81270252058c0b48647051e1d344c084dd015d01de03b800f00260bcc4be8643024e08a44c582dd0092026c53787e512ea165403e82550b32153404c81af03660ac4a00812d0162029a04cc79d0c86004c179809b024e058c0b48bf9019a260203bc12700260bcc114809b03ce0134912853f02b201dc0d09097046a02620acc04d02af48940938129051e026c0f3807709de19f4393802f038626b46a7844d031601c402fd40101624d22024c2eb0252049c04d804900be0a3c0ab40cd819a382429b4157807a19f4848824b0429026e009859b0136020209fc085023f003c3eb407590de028202fc0750092017c073c0b9037e02840b1886f0109017e079815f00ea01240098127025202e401e82eb001e1b3c075866b0342179c04181170aae1f945bc8b210db206ec1be8ec100be085414486d70946129c23440758092058c009812705e6110c11490970342000c82b40498092166c093807502a2032a03ac0490b36049c094802f1f0d019e368817d06e20fc2024c0670026049c09482eb01020bc40ac815f00921b44026808500de1a940bf817d051e1a9462883e480930564009808105e201bc03386a5024e04a4175808b009205ec0be800b1f0e0a0c042804d001e1f64073835908460f9a024c159011602e4042804d001e0284079815f0026020403386a5024e04a417580490506002c0c7819107d2047c1c681bb06e235ac7c3849d027a30740ab8595022e080403a411f8172401c3f480b30b2a045c2cc8f870402047c10d40498172003c1f783ed009209341be84230fd20de42ca81170b3204fc100821a831f1a940bfc423010e06ea068c0d10aa205fa0acc085009a06fc35281fe80cf1a94033801304520bcc042804d03fe06fa033c013024e019c04082f100de00f40e24133969a017203ac37d03220872033c19f00ce110c00982f30b36057c09381291f0e262409e81591302197c01e818f036e230402d406780261b4436586c1049e019c84780b880cf03cc0af813d001e049c3388129051e01d400981330b360bcc120806708990906094817d02be004c175897916422de41be89751ad60f92099c00f05d60204178806f02fa097c09980670481097e1be838d07ca35ac0dd424f809a1a940df822905e602140ffcdbb01710526106869a80cf177c5c54013802605244cc4013814a004c2cd8067024e00f40ff8163038b19dc2ab8277038907fe30d85f329a9052602880a50b36049c0d080030026110c0338148833f166c093802f0251052682b8162802702942cd812702a204a409380a50b3605bc175867d0e4e00f41478215031605240b18013212105be393867d051e09b422686fb015d004e01e867d2746137405780131331052601e80a50a7e000c4d680fa8027004c052411d8cfa0a3c03a84dd23c21132033c0a50b36049c09482eb023a0a3c33e8727100a04445d28d1b1ba6019c08a9064823b06fc0528995024e25cc22189a1023a21bc0b141198c9a192c05d410f8612009a065c6771f8607fc86580510132032c08781490232014404c80cb009a043c222814983ee06b208cc2eb064e178c7e181ff023239c43ba85d300a20264087804d001e00c4065859b05ca0b8c0de837d01260e547ca816f033e05220ffc10f009a014404c8031019614fc1b381f70f46024e9128093027206e20fbc0b30142045c60e410f80a20264018804d0452043c0fb81ff049e014404c803102de2c72127c1ff03ee014404c804d006229147ca87a283ff014404c8229009a06fc00780cb0166017404185d909ca039c0038c4f014907de028809904520134018810f03ee01bc178811d000e039a0fbc22906161d1c4a6894f000e1aa4043816682730c2c532894e806319dc028803d0061047633b8fc3083202940ff82730e8d043e04281391421026633b8419120205c419385e30a923f0c73885370b2a0264087852303ee093c16e811d1e6a067c054cfc30a920c9c0b886771202178c73885371b7a448c21584190a461dd41d380a9237e1d1a0cfcffd144102a67e18549064e)) (q (ReplayFast.packedGroup 6 0x6ec01a80b3010205540798105014905ae374882d07260362082c085016e058c35b81f9101e015e097806301be03642d08104806b190c2f386f1091a017c5c5817f2152108c02b80bb051e0614744803522fd054e01780810257021c042410b953a003201bc1ad0172020432480bb0a9200dc00680b30216021405b81630d6e07e4410804b194230042d1812b105e0e4c05240378102021401b810b1b76017a02ac05526be13740c940e7971e04dc1be935f014900de04280b7006e06ec02f8085016e1c740fc801880ab0aa481981ab297d006602a85990b061af435f878f0096063c00c882f02a6173201bc6bd0d7e1e3c01b805500960e4441e882f0dde0362023c02f01720104954804700ba039c00680b3005e01040408085255236ec61281a702d602ea085c10b0109039e01792a90082011c54e805c801f003c0734043801e010a09ac00f0269067e00781e88097003c0254191801e0e2a0c7c00f04b506360078c8e8317003c5d74189801e51a20c3c00f0a3d054e007815282c7003c204415f801e2972097c00f1b35049600785a8821b003c3b840fb801e2c82078c00f1069037e00787e481b3003c3f340d1801e1582067c00f0fd102f600787de808f06b405c8081010a02dc30d8047016600243c786ad0d6e07e44108ca10b42168c4178d0f04ae2ff2023c1ad09de02e404080850162017c6dd800f010a1a9405c85830d0606b43c7861b0fb60d6402380a507320aa402991a91b520d3c2ee822b253a077c174918d01b21b84086800a80bf13bc06680490846082c02f40b1801e1e3c2ea8081010a02dc0dd836303de04941c8882f0fb207e402ac6bf078500de00783630b16323a017d2a9003e00bc4ff8037148a280a01bc00f005e25fc5038055002200dc05e8a5d138100060fe8049019a02c40004055805e281c05e92651382007c4ff80cf00060152067ca091ede443c00789c113e2281c95487a3019e10044cb93671fa902f695480bd0889033605180491ad64f4c1a882250562016c1048213000102f6017801f25523dbc321910f017a033c3d140bd8a920a3c01e83210e4e073c4d680fa812f028c02490dc805f003c00f92a9005e06fc05e8a1113e6160c5208a0d002207a2017c01f25520334007801f255200bc05e8a1113e6260450989c3088a0da47b7910f012e10044cc93b7205e20d2017d2a9155a00ba051c2170d86037a02fc20d00d500be078801f2552284c222809711ae028c1908643051e34ac4d680d1005e353c0c5805e82570c541cc812b084e335207dc44d039203ea078c01f142202f63238f6e803f4aa400f80bd0e0603c40b18444817b003c00f81bf017a281c4f88583030d02f652080bc803f02f409780bd2552057c2f38f6f0c86007c222415f85ba29045008c1d0b2a30cc8ec40f1a552062495480f1031a111207ac6630d3a20c43a5825d052102f60af80bd255203d4222818f0f4503d607a816b8cca223c619842f15c2135c11881a282bf057c5038a03031a03d2027c6a5009e00da0afd2a9031202f40fe80f51d763dbc32a89630386151c49c40bd817a4aa40b587a3000606840af818d0005063e0d0815e831b003c28d92a9153a223c2a48ae103d245ac2c08dc282d702f49548a1f0cca1e8c0b5819102e502f605e818d031d064627781da831f281c954903a831b280c5038037153a03d205ed2a9031a02f47b786551b76258a078d2a901e24afa0c6d2a9257e4aa4078811b006e2a74222413d82ca1e8a04dc00f010a1acc8c487d903760d640428b13013602ec7e480b281370a941018da9045a026c7d7401b85d6004c087830b00360ab40e9813d0bd617a468481c106fa254c4aa894f1eee37da0c4c11b257d061e95481e882ab0c540aa41438286252a0aac1550035013e378804e82bb0a740ae4181873206ea092c00f25b101260928de7009105fe324888f00b905f66b380b282df05bc4c1417b8cd6073a0b7c30b129904ae2ca8599040214d2030c2010346018410d812b0015058e3358d1682bf253c2a389f6821307f408441598c06009a0abc9bf12c6395c4f94147840208440a38121041e036c582414996e2259a016c02d138e263c4e1887912b900b60a48a45133200b44b34149a4b2267209ec5e70cd6074c1568cec8267080c0c6412d85524704174412991622f14015406d890201b2084c20900d903d6954844481bf081c0008049809204ac37040cd80664afa04dcd1d125901ce03985c680fb15242778a35083205c433b80cb046a24340c38581001a240404286d10bc6037c7d281a51ce2016c29b84df027608143a9874d0fde2ffc0d640779e5e12dc3078c6e80db102c45a4061841a087202bc0151d362b1c02b821e8093049407a8e9b0259007636c80a100da1b7c027805c80270bac09481270026026c024801d00fa0a3c030808301aa04cc0df815f0172045c0a8803d00ee19f4393844d1a9e4244066805d0392092409b81bb02124f8c09e4137871a2e3a099c01d010a049c094807d051e0074024809b026606ec09b80770cfa05bc393844d00ba1d349f481c90bb2137c0598d6b021104de00e801301020a6c03080d50f061f0c09a4133803a020409b80b8823b160c05c40f5841217b434d40e787262cda023c00f010a02dc1ed85d50d6e011c35f81a90bf1011e14d85d50ee2) (ReplayFast.packedGroup 6 0x6fc02687a3257e14fc04a864302e2432c51f814b0eea178c2f2814d10ca089c17181e3005501ae01a866f083201aa022c009045200d40268045018e01440df80110166057402e85d90269011602280088147021400680a2817b047405e40c7809a0024022844481630214051c0b9013706ec2c18cae8013002416e8085010202e40518583020e0024076803505ba050405c80a3010a013404d40a3801203cc07480ed028e00d204ec58301c1026e039800d1b75025e02684448113014401a40738dba23bc7914009806a01440044049809a1e8a004c035009a012404081ad0172017403980bb011e06ec00480b516d6029402f8083010f060c023405f85520214277809d16c6166412940098092013401a808100e6023c0dd805d017206b40048083022e022402340098376017405c805f016600240dd80b9010a0db42778081016e00d40268c01010e0df404d80a480bf00d402f859901131b042f080df0112033a039c05d017206b403980b5011a025c0dd408d870203ec046407380ba02e40d68073012f01f4041805b80b6011a043c04b025e05ac0fc82ef012d01ce02e80b900e6020c9f180b30bc21b04672407383760214039800d010d01ce27786710bc21b0441d81b3035e106c07381c70b2a16641098123043501260268445009201340398157009201340398035257e1e8c3218547083201ac49c89411cae252a04ec2a909de3494a6285e3029a00ac1314073809a11140268049011e00d402680731d1d026e03281dd1a4901960298399055213bc6928c810442178c0a6813304a201946d981a2811306241be86d92a3e01ec0da81cd1d460ac41b8835080e713bc20c866f0a9205c403589011c8a53146ef8775085608f40f84049809a0124222405b8ce21b0403981af0561012601a8049011219c420c8549033a243436881a51f4a016c09d82050ea501260248035009a054409e407589de19c420c81cf0a9224340b880751bbe10ac1d14049809a1114024803513f61064338806b104e254a039c6710d822d8c0d9813080d713bc2a685231c8a52e2024c04d006a01240358445064e3f0c0a886710a9224040ce890d02e2178c3688a292246069429b807300b6108c10b88cd0445025e312880e80d711140a8854900c60d8c15b4049806a0134024806b088901d633885151c8a1b44514871b0c2101ae1548399062a19c4277805319aa3b2c5a18b63035e3794368837122b24a72024c04906c61e8c29f8063906616040c640498ce226ac0e790e4806b003c0df802f017201040428075005e02e4042800f037e160c9548011033d003e01780810082021400780b5006a07ec0504035801e00bc04280b5035a02040208035009203a4076806b00c501260178041035a003c04480350092021405a8081012e045c07880df014a1b6404d406b8c36190c2f38b9f02fe06f403c826b0149012602e8085016a02e404080b70092045c00e4049816a02e402e808501ee02040af851b011a06ec2778085016e00342fa801d0b2a16640518049043601ac1098209041a451c02d82b105363cfc08180a4806b003c0178085016a06b405c8081008202dc01a811701d2007402e8083011202d40d680b9010a314c07d86d901fe026e0af86a5001a179c75580f4806b00bc05c800f006a025e05a8081010a2a74031408d8322021414e8ccf07023ec425c8f791fc6030c04680c6806b00bc04280b5035a020402092a900ba03b4058803500c700340af4035810213bc05a81ad010a02dc00e85950b320124231821a803b064402583890033018c417400f805e06b401a811701d2003c00c80eb0236015c0dd81f701d603a408b81ad0172025c08482b1019e037c0c4837d0039025e04280918082028435992a90b0604fa00ec6d90bce2d4c098801d02121a44611826080c7058c35b809080af021409b8edf09ce029200cc02f006a020400c80e9035a045c06f92a9010a02e40418061037602040278001016610441be8041016e30246dd80630b0207f4092823f0149006604181ad01720104954805d008e015c0dd80e9022e06b405c8085016e0004067837d03f2006202bc0e9022e06b405c8085016e010e02581e5019d003e017803501020104954800f01d603a408b81ad0172021405086b31b76058c05b86b703f22084021809b0149003e0178035010603a408b81ad01720104954800f00c206ec04280410d6e02049548083009e000405986ad016e07e44078057014a05547e480ba809f0214352800d009e179c378858309ca1a6c23580d080c306b409b80e302aa0292007c081010a0174058800f0002011e9f180b280032ffc6dd85810001003e04286bd0d7e003405b81f9101e011c052800f00960494416404783f20e6400c403783fa025a00cc71d031204c400c80cc806b00bc0208035014203ac04092a9008e02ec0be8085035a028435980b9006e06ec27785e71b760184115817904123ea2023d2a9008203ac01b81bb014206b458980f3008e02cc4d28c1c808f021435981ad0172011c030cbff1b761604030404783a21c1c1cd822b1ca100de0429189014100d601780810082021495480470c8600dc02e810b02a606ec01a80bb034e05fc2f585e9234e2b8421780a521464dc45db829b0466027201ac02f0082011c954803700ba02e40d6810b02a6))) (q (q (ReplayFast.packedGroup 6 0x15347228f87031a0d64006400f801606fc0018085013a02e2005c00f00a2002a00fc0851fa20cb2005c003017200040d680a1010a017436f801b003e0134000800301da002c06b81ad0142017436f808b001e004405280ab03160df40018081010a00040b884191e4a02b42c0818d06b20d4c14983e6802313bc000800301421b7c05c808505520e64008836d00ca320487c94430a920b4a00fc04d0002000c076800b01ae028402e81ad0dbe003c0458053014a062c1be854d09de000c0408001010a01340b8841904b2148c2c0818d06b201a4149811f06a61a9411c807b0c2e090c56a400b800606b400080a100ba1b7c05c80850016006e62980828017000c03e800e8007002c0018013003d000e00183a50182002c00d84af021d006e04b800301ba002a001c00100362614015801305d6009c001800b009a489432181690cae00a200dc02b0002006c005402b812e009e16e802b01c6009c009810f1936056200fc051003d00ae00580270a56004a013c0890015004615484ef16c5002e000804d001600440bb40218a92032a00ccb7d000d00460088027001600442cd80188023002c00880c1005606e401081590232399a015c0110182002c000804d00320c2c4a5802b017e04e2015c3a5062a2d0c0058001009a4d7c27d87230125006601780110182013400c401180160004026801113020594a1e40118022002c0dc8159005500460008367001600cc185894f29ba252c0089482806700cc00581b9009a2912019c00b000227dc413894e801b1784057839f032a36f43ff84d31fad002e005800d004d00860008020804f049c02680270292049c015c001009a4422013c127000201348794023874a0c5c00380530552240c3e08bd503be3f5c760400d80160034060810f009a11141d2831704750086506896b0c9e2c92006c00b05ba000402680e3001a043c4c0898512ea014c24f400d80420134006402180020d9c005804d17c229140f540198f4602a4001400b8016004c0248001002600bc008c53f0195002e00580010066512448a8002801b014c222400b8cee073a004c603048a0202000c00b0c36002400980010072053c05a80ef01020c0418186f91d3e02ec03c806f035a351c072837d01d2045c76f40018012004c0268023010a020405c8001037e004400380208003008c004800b002600640138081060e01bc17580010cb200340dd82a90336455411b86fb25a210cc2d6400d80460204000802b001a04aa015c00b0012004c00c80728003008c0d680090016004c00c802701020c1c03780b9010a0b0c175804d0082030c0ad81a700c206ec029819b00fe455404186fb03b24b4402785e90866000431c80b30c863092011c00b0012004c00c810f0452002400580130032043c0ac82dd05d6038c4ba82a900fe45540ec92d10bd2075a00cc3dd02a9002e0048013001600440038229037e006401c814f01ee026200cc0090026002c0088007045206fc0268019021e028a00cc00900260bac40283a50022001c147918707da46d40a2811500323a943fd4021801a026a00cc28f100a065c0cc8111185216ea005c00b01da00840d680b90106045c00c806f0046017404180b9010e06b2011c08100120174009804d00820c0c05a80b7010a010c01140198016008408b8083017201740d6808101da002400c802b018a02d405d8fb100b606ea015c01900160084076800900260bac0268031011e06ec1cc8067007500765e681ba8033002c010805d01da010408b8083017206b404080b7010a006400e80b48033010405c81ad010202140048013009a006404780238376011c2ea80370b06139401182b502190086004800b00422604015898b087e25fc0ac867112f225f420c883b007900ae21f897f001200e400982eb009a19bc0a88419142a3c7453b884f00fd00860058009061600840158943128e25544a58009030600f69f1816e80570024087815100430024087830b0016000c01c80130286006633e81ce8017002c05c81ad0102002400980ed009a00640378307060602ec05a80210b3200f433e80450a92064c56b8cd109ba00aa01ed35f01ce0602010c081001201bc18180b5060e02ec00980450a9233440d181ab024207b410981d480330bac0698f2f0a9a31bc2648019044601c40b0816d022600f475440199e5e153406980ed05d6083c0d18019018a3efc01e80ba8033034c02980210375002e005803f00310116213842b07464d7a01fc00902b200e403a80128057036c1114019801600644bf897d1302221c49d40198016002401c80ed061625244aa8947129600240ac80130cfa00641cc805480330c2c43d895302ce2a0402583910031002e0048039002603b417580d31e5e014c03b8c6f09920e8c78d8121013e00ac0d181cb0016089c14791b519f500ae01c8013009a2e34010810f12e900260268009037e0044114802b05ba003401f80d5000e02c201fc03f006a18a4004403f80560b740268009045202140088101000e06ec1b1800d017a06fa015c009002200ac042804501ee00340c38228805701342228035001218a40268445009a01ac01581730f4500ae0358009037e00d4015803f0cde15240b88419033a052c23484df044d00ae0358045006a002401580350ce20024114854903e60da4031402b89de) (ReplayFast.packedGroup 4 0x45c00c800901762c4c02b81ba8033000c00880e90082002c009800d00020bac0508081010a01340bd80bb01ae07d403f8b17033602cc0ec813100da4b42008c00d09de004200ac00d0016004c001804d02b6039402980d68023002c00980030a563dcc007c009017500360088003001e02e404281bf0b060064006800b00260bac0408015001202ec013801c802b1f042f083a50062072c011870922e230d42628015190204848a182e08033000c04280b9001e06fc2c1800b00260044277801901c1004600180b9010a003c0df80010121003e001805d000203ac0768001000602840d686df0172021400d8003035a002c009804d002201f406b400b8112002a006c08500020134007400b801606fc00180850172160c000804d001a003e11c811e801b00d4001800b037e02e4007800d010610641cf85e1004e00a40378a99014a00643e08131045e08b46d48fd706e204b47c381748053000c00580b9001a06fc0428027073e020401180a503c20a6c01481311b52091c06440298aae178420c82591c8a089c7c380590936358c30b4027810606fc0188fc300de006454c80a4801b000c05c800b037e00040508085009a00346e580b2801b000c040800b09de06fc04280b90b06408c209800d02e21524056814b03a9003627790230826)) (q (ReplayFast.packedGroup 3 0xb2004c003007201342228003007200bc004800b000606740b8814b0251002e0018039005e00040104009800600e40268445000600e42a6802f009a106429192191201001e0018039012d000e00580130006003400883dd001e003400480190022002c009865d002a001c60d82a917aa06c200ac003014e0026008800b0026003400180b900020bac02681ad011600540748083003e02ec06b800907320aa403f8b1703364ea40ec92d1002e10cc07e80f90cba362a00ac0030022003400580130a0e02ec00a80088023000c05c80010142021402080250021006600580dd00250046001800b002600340d6801101d2) (q (ReplayFast.packedGroup 2 0x2e0fd8040801303b4000800306ce001c050805d0dbe002407f80d8801300041b3800701d603b416180010142017436f80b9010a000c05a808100120c0c0619076801302e402e8003016a0204000808d03760024010805e8013000405086df0172006c04240078012002c00340098002000c01c8009009a) (ReplayFast.packedGroup 1 0x1400080070142021400180b500160202003c003007200bc002c051001200140038085000602d40df8e770171))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313018 : (runProg 6 (evenMask 217) (s2313018,get4 s2313018 0) p2313018).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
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
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  intro h64 h90 h100 h106 h112 h122 h123 h125 h126 h181
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u210 := (R u181 Z3805 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u145 := (R Z3481 u209 209)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2313018 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3295,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z986,Z4148,Z986,Z986⟩,(R u65 Z1682 65),(R Z2567 u178 178)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3906,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1193,Z1890,Z2695⟩,⟨⟨Z563,(R Z3983 u90 90),Z563,Z563⟩,Z1386,(R u106 Z2145 106),Z2841⟩,⟨⟨(R Z789 u112 112),(R Z4057 u90 90),(R Z789 u112 112),(R Z789 u112 112)⟩,Z1538,Z2329,(R u57 Z2951 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3351,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1035,Z4164,Z1035,Z1035⟩,Z1763,(R Z2616 u179 179)⟩,⟨⟨(R u65 Z409 65),Z3926,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u57 Z1226 57),(R u70 Z1946 70),(R Z2751 u125 125)⟩,⟨⟨Z612,Z4003,Z612,Z612⟩,Z1418,(R Z2191 u171 171),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z847,(R Z4075 u126 126),Z847,Z847⟩,Z1565,Z2390,(R (R Z3074 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3446,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1093 70),(R u100 Z1829 100),(R Z2646 u123 123)⟩,⟨⟨Z490,Z3946,Z490,Z490⟩,(R Z1295 u154 154),(R u71 Z1994 71),Z2780⟩,⟨⟨(R u70 Z668 70),Z4019,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1459,Z2229,Z2900⟩,⟨⟨Z907,Z4095,Z907,Z907⟩,Z1585,(R Z2433 u112 112),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3644,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1144 71),(R u100 Z1847 100),Z2678⟩,⟨⟨Z524,Z3967,Z524,Z524⟩,(R Z1370 u123 123),(R Z2061 u112 112),Z2812⟩,⟨⟨(R u71 Z721 71),Z4039,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1487,(R Z2297 u173 173),(R u57 Z2920 57)⟩,⟨⟨Z948,(R Z4132 u112 112),Z948,Z948⟩,Z1628,(R u121 Z2519 121),(R (R Z3184 u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3311 u112 112) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z992,Z4152,Z992,Z992⟩,(R (R Z1715 u36 36) u42 42),Z2573⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3910,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1200,(R Z1901 u69 69),Z2729⟩,⟨⟨Z572,Z3987,Z572,Z572⟩,Z1390,(R u106 Z2156 106),Z2846⟩,⟨⟨(R Z814 u145 145),(R (R Z4061 u90 90) u126 126),(R Z814 u145 145),(R Z814 u145 145)⟩,Z1543,Z2343,(R u57 Z3001 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3375,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1043,(R u100 Z1775 100),Z2623⟩,⟨⟨Z421,Z3930,Z421,Z421⟩,(R u121 Z1255 121),(R u70 Z1951 70),Z2755⟩,⟨⟨Z619,Z4007,Z619,Z619⟩,(R Z1422 u90 90),(R Z2195 u171 171),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z863,Z4081,Z863,Z863⟩,Z1570,Z2401,(R (R Z3078 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3488,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1100 70),(R u100 Z1834 100),Z2651⟩,⟨⟨Z501,Z3950,Z501,Z501⟩,(R Z1346 u155 155),(R u71 Z2002 71),Z2786⟩,⟨⟨(R u70 Z676 70),Z4025,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1466,(R u106 (R u100 Z2251 100) 106),Z2906⟩,⟨⟨Z925,Z4099,Z925,Z925⟩,(R (R Z1609 u64 64) u160 160),(R (R Z2456 u64 64) u176 176),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3746,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1152 71),(R u100 Z1851 100),Z2682⟩,⟨⟨Z528,Z3971,Z528,Z528⟩,(R Z1374 u123 123),(R u57 Z2080 57),Z2820⟩,⟨⟨(R u71 Z729 71),Z4043,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1494,Z2304,(R u57 Z2924 57)⟩,⟨⟨(R Z972 u148 148),Z4136,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1636,(R u121 Z2528 121),(R (R Z3234 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3316 u112 112) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1001,(R Z4156 u126 126),Z1001,Z1001⟩,Z1725,(R Z2588 u122 122)⟩,⟨⟨(R u1 Z376 1),Z3914,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1210,(R u6 Z1921 6),Z2736⟩,⟨⟨Z577,Z3995,Z577,Z577⟩,Z1394,(R u106 Z2165 106),Z2853⟩,⟨⟨(R u65 Z828 65),Z4067,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1550,(R u106 Z2362 106),(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3384,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1053 u69 69),Z1783,Z2632⟩,⟨⟨(R u106 Z451 106),Z3934,(R u106 Z451 106),(R u106 Z451 106)⟩,(R u121 Z1261 121),(R u7 Z1967 7),Z2762⟩,⟨⟨(R Z628 u69 69),(R Z4011 u126 126),(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1427 u90 90),Z2209,Z2889⟩,⟨⟨Z878,Z4085,Z878,Z878⟩,Z1575,Z2422,Z3098⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3524,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1116 7),(R u100 Z1838 100),Z2658⟩,⟨⟨Z507,Z3959,Z507,Z507⟩,Z1350,Z2011,(R Z2801 u126 126)⟩,⟨⟨Z686,Z4029,Z686,Z686⟩,(R Z1477 u125 125),(R u100 Z2258 100),Z2910⟩,⟨⟨Z931,(R Z4124 u112 112),Z931,Z931⟩,Z1614,(R (R Z2461 u64 64) u176 176),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3866,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1158,Z1869,Z2686⟩,⟨⟨Z554,(R Z3975 u126 126),Z554,Z554⟩,Z1378,(R u121 (R u106 Z2096 106) 121),Z2833⟩,⟨⟨Z739,Z4047,Z739,Z739⟩,Z1510,Z2313,(R (R u57 Z2929 57) u185 185)⟩,⟨⟨(R Z976 u148 148),(R Z4140 u112 112),(R Z976 u148 148),(R Z976 u148 148)⟩,Z1640,Z2537,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3320,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z1028 u5 5),(R Z4160 u126 126),(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u106 (R u100 Z1733 100) 106),(R Z2593 u122 122)⟩,⟨⟨(R u65 Z399 65),Z3922,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1216,(R u70 Z1938 70),Z2745⟩,⟨⟨(R Z602 u5 5),(R Z3999 u112 112),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1408,(R (R u106 Z2169 106) u122 122),Z2857⟩,⟨⟨(R u65 Z835 65),Z4071,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1561,Z2385,(R u57 Z3015 57)⟩⟩,⟨⟨⟨Z141,Z3417,Z141,Z141⟩,(R u6 Z1077 6),Z1798,(R Z2641 u123 123)⟩,⟨⟨Z474,Z3942,Z474,Z474⟩,(R Z1291 u154 154),(R u7 Z1978 7),Z2767⟩,⟨⟨(R u6 Z650 6),Z4015,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1453 u157 157),(R Z2220 u123 123),Z2894⟩,⟨⟨(R Z896 u90 90),Z4089,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1581,(R Z2429 u112 112),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3550,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1129 7),(R u100 Z1842 100),Z2674⟩,⟨⟨Z516,(R Z3963 u112 112),Z516,Z516⟩,Z1359,(R Z2034 u36 36),Z2806⟩,⟨⟨(R u7 Z706 7),Z4033,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1481,(R u106 Z2265 106),(R u57 Z2916 57)⟩,⟨⟨Z939,Z4128,Z939,Z939⟩,Z1621,(R u57 Z2499 57),(R (R Z3180 u64 64) u190 190)⟩⟩,⟨⟨⟨Z315,Z3902,Z315,Z315⟩,Z1186,Z1883,(R u100 Z2690 100)⟩,⟨⟨Z558,Z3979,Z558,Z558⟩,Z1382,(R u121 Z2104 121),Z2837⟩,⟨⟨Z766,(R Z4053 u90 90),Z766,Z766⟩,(R (R Z1532 u90 90) u126 126),(R Z2325 u125 125),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z980,(R Z4144 u112 112),Z980,Z980⟩,(R u65 Z1675 65),(R Z2563 u178 178),(R (R Z3259 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3297,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z987,Z4149,Z987,Z987⟩,(R u65 Z1685 65),Z2568⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3907 u90 90),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1194,Z1892,Z2700⟩,⟨⟨Z565,(R Z3984 u90 90),Z565,Z565⟩,Z1387,(R u106 Z2147 106),Z2843⟩,⟨⟨(R Z790 u112 112),(R Z4058 u90 90),(R Z790 u112 112),(R Z790 u112 112)⟩,Z1539,Z2332,(R u57 Z2953 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3355,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1037,(R Z4165 u126 126),Z1037,Z1037⟩,(R Z1768 u36 36),(R Z2618 u179 179)⟩,⟨⟨(R u65 Z411 65),Z3927,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 Z1229 57),(R u70 Z1947 70),(R Z2752 u125 125)⟩,⟨⟨Z613,Z4004,Z613,Z613⟩,Z1419,(R Z2192 u171 171),(R Z2882 u184 184)⟩,⟨⟨Z854,Z4076,Z854,Z854⟩,Z1566,Z2392,(R (R Z3075 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3469,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1095 70),(R u100 Z1830 100),Z2647⟩,⟨⟨Z493,(R Z3947 u90 90),Z493,Z493⟩,Z1322,(R u71 Z1997 71),Z2782⟩,⟨⟨(R u70 Z670 70),Z4022,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1460,Z2230,Z2901⟩,⟨⟨Z913,Z4096,Z913,Z913⟩,Z1586,Z2436,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3651,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1146 71),(R u100 Z1848 100),(R u100 Z2679 100)⟩,⟨⟨Z525,Z3968,Z525,Z525⟩,(R Z1371 u123 123),Z2064,Z2814⟩,⟨⟨(R u71 Z723 71),(R Z4040 u112 112),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1488,(R Z2299 u173 173),(R u57 Z2921 57)⟩,⟨⟨Z949,Z4133,Z949,Z949⟩,Z1629,(R u121 Z2522 121),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3313 u112 112) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z998,Z4153,Z998,Z998⟩,(R u106 (R u100 Z1721 100) 106),Z2579⟩,⟨⟨Z368,Z3911,Z368,Z368⟩,Z1202,(R Z1902 u69 69),Z2730⟩,⟨⟨Z574,Z3988,Z574,Z574⟩,Z1391,(R u106 Z2158 106),Z2847⟩,⟨⟨(R u65 Z821 65),(R Z4062 u90 90),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1544,Z2345,(R u57 Z3002 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3376,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1045,(R u100 Z1777 100),Z2624⟩,⟨⟨Z433,Z3931,Z433,Z433⟩,(R u121 Z1257 121),Z1952,Z2758⟩,⟨⟨Z622,Z4008,Z622,Z622⟩,(R Z1423 u90 90),(R Z2196 u171 171),Z2886⟩,⟨⟨Z868,(R Z4082 u112 112),Z868,Z868⟩,Z1571,Z2419,Z3095⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3501,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1102 70),(R u100 Z1835 100),Z2652⟩,⟨⟨Z503,Z3952,Z503,Z503⟩,(R Z1347 u155 155),(R u71 Z2003 71),Z2791⟩,⟨⟨(R u70 Z677 70),Z4026,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1468,(R u106 Z2252 106),Z2907⟩,⟨⟨Z926,(R Z4100 u126 126),Z926,Z926⟩,(R (R Z1610 u64 64) u160 160),(R (R Z2458 u64 64) u176 176),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3756,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1153 71),Z1852,(R u100 Z2683 100)⟩,⟨⟨(R Z550 u140 140),Z3972,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1375,(R u57 Z2081 57),Z2821⟩,⟨⟨(R u71 Z730 71),Z4044,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1499,Z2306,(R u57 Z2925 57)⟩,⟨⟨(R Z973 u148 148),Z4137,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1637,(R u121 Z2529 121),(R (R Z3236 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3317,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1002,Z4157,Z1002,Z1002⟩,(R u106 Z1727 106),(R Z2589 u122 122)⟩,⟨⟨(R u1 Z377 1),Z3919,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1212,(R u6 Z1924 6),Z2738⟩,⟨⟨Z578,Z3996,Z578,Z578⟩,Z1395,(R (R u106 Z2166 106) u122 122),Z2854⟩,⟨⟨(R u65 Z830 65),Z4068,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1552,(R (R Z2379 u112 112) u126 126),(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3385,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1055 u69 69),Z1784,Z2633⟩,⟨⟨(R u106 Z454 106),(R Z3935 u126 126),(R u106 Z454 106),(R u106 Z454 106)⟩,(R Z1263 u90 90),(R u7 Z1968 7),Z2764⟩,⟨⟨Z633,(R Z4012 u126 126),Z633,Z633⟩,Z1428,Z2214,Z2890⟩,⟨⟨Z884,Z4086,Z884,Z884⟩,Z1576,Z2424,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3545,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1118 7),(R u100 Z1839 100),Z2660⟩,⟨⟨Z510,Z3960,Z510,Z510⟩,Z1353,Z2019,(R Z2803 u126 126)⟩,⟨⟨(R u7 Z694 7),(R Z4030 u126 126),(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1478 u125 125),Z2259,Z2911⟩,⟨⟨Z933,Z4125,Z933,Z933⟩,Z1617,Z2488,Z3175⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3868,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1163,Z1879,(R u100 Z2687 100)⟩,⟨⟨Z555,(R Z3976 u126 126),Z555,Z555⟩,Z1379,(R u121 (R u106 Z2098 106) 121),Z2834⟩,⟨⟨Z746,(R Z4048 u90 90),Z746,Z746⟩,(R (R Z1529 u90 90) u126 126),Z2317,(R u121 Z2942 121)⟩,⟨⟨(R Z977 u148 148),(R Z4141 u112 112),(R Z977 u148 148),(R Z977 u148 148)⟩,(R u1 Z1644 1),Z2541,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3321,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1031,Z4161,Z1031,Z1031⟩,(R u106 Z1736 106),Z2594⟩,⟨⟨(R u65 Z402 65),(R Z3923 u112 112),(R u65 Z402 65),(R u65 Z402 65)⟩,(R u57 Z1220 57),(R u70 Z1940 70),(R Z2747 u125 125)⟩,⟨⟨Z607,(R Z4000 u112 112),Z607,Z607⟩,Z1409,Z2170,Z2858⟩,⟨⟨(R u65 Z837 65),Z4072,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1562,Z2387,Z3052⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3424,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u70 Z1086 70),(R u100 Z1826 100),(R Z2642 u123 123)⟩,⟨⟨Z480,Z3943,Z480,Z480⟩,(R Z1292 u154 154),(R u71 Z1988 71),Z2768⟩,⟨⟨(R u70 Z661 70),(R Z4016 u90 90),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1455,(R Z2221 u123 123),Z2896⟩,⟨⟨(R Z897 u90 90),Z4092,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1582,(R Z2430 u112 112),(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3610,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1130 7),(R u100 Z1843 100),Z2675⟩,⟨⟨Z519,(R Z3964 u112 112),Z519,Z519⟩,Z1360,(R u100 Z2038 100),Z2807⟩,⟨⟨(R u71 Z714 71),Z4034,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1482,(R u100 Z2269 100),(R u57 Z2917 57)⟩,⟨⟨Z942,Z4129,Z942,Z942⟩,Z1622,(R u57 Z2502 57),(R (R Z3181 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3903,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1187,Z1884,Z2691⟩,⟨⟨Z559,Z3980,Z559,Z559⟩,Z1383,(R u121 Z2106 121),Z2838⟩,⟨⟨Z771,(R Z4054 u90 90),Z771,Z771⟩,(R (R Z1533 u90 90) u126 126),(R Z2326 u125 125),(R u57 Z2947 57)⟩,⟨⟨Z981,(R (R Z4145 u112 112) u126 126),Z981,Z981⟩,(R u65 Z1676 65),(R Z2564 u178 178),(R (R Z3260 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3299,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z989,Z4150,Z989,Z989⟩,Z1687,Z2570⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3908 u90 90),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1196,Z1895,Z2707⟩,⟨⟨Z567,Z3985,Z567,Z567⟩,Z1388,(R u106 Z2150 106),Z2844⟩,⟨⟨(R Z791 u112 112),(R Z4059 u90 90),(R Z791 u112 112),(R Z791 u112 112)⟩,Z1540,Z2337,(R u57 Z2955 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3372,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1039,Z4166,Z1039,Z1039⟩,(R u100 Z1773 100),(R Z2619 u179 179)⟩,⟨⟨(R u65 Z412 65),Z3928,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u57 Z1231 57),(R u70 Z1949 70),Z2753⟩,⟨⟨Z616,Z4005,Z616,Z616⟩,Z1420,(R Z2193 u171 171),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z856,Z4077,Z856,Z856⟩,Z1567,Z2394,(R Z3076 u188 188)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3470,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1097 70),(R u100 Z1832 100),Z2648⟩,⟨⟨Z495,(R Z3948 u90 90),Z495,Z495⟩,(R Z1344 u155 155),(R u71 Z1999 71),Z2783⟩,⟨⟨(R u70 Z673 70),Z4023,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1462,Z2233,Z2902⟩,⟨⟨Z916,Z4097,Z916,Z916⟩,Z1587,Z2439,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3689,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1148 71),(R u100 Z1849 100),Z2680⟩,⟨⟨Z526,Z3969,Z526,Z526⟩,(R Z1372 u123 123),(R u57 Z2076 57),Z2815⟩,⟨⟨(R u71 Z726 71),Z4041,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1490,(R Z2302 u173 173),(R u57 Z2922 57)⟩,⟨⟨Z950,Z4134,Z950,Z950⟩,Z1634,(R u121 Z2523 121),(R (R Z3232 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3314 u112 112) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z999,Z4154,Z999,Z999⟩,(R u100 Z1722 100),Z2583⟩,⟨⟨(R u1 Z370 1),Z3912,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1204,(R u6 Z1918 6),Z2732⟩,⟨⟨Z575,Z3989,Z575,Z575⟩,Z1392,(R u106 Z2161 106),Z2849⟩,⟨⟨(R u65 Z824 65),Z4063,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1547,(R Z2351 u42 42),(R u57 Z3003 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3378,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1048,(R u100 Z1778 100),Z2626⟩,⟨⟨(R Z443 u42 42),Z3932,(R Z443 u42 42),(R Z443 u42 42)⟩,(R u121 Z1258 121),Z1958,Z2760⟩,⟨⟨Z625,Z4009,Z625,Z625⟩,(R Z1424 u90 90),Z2201,Z2887⟩,⟨⟨Z872,Z4083,Z872,Z872⟩,Z1572,Z2420,Z3096⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3517,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1103 70),(R u100 Z1836 100),Z2654⟩,⟨⟨Z504,Z3953,Z504,Z504⟩,(R Z1348 u155 155),(R u71 Z2004 71),Z2792⟩,⟨⟨(R u70 Z679 70),Z4027,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1471,(R u106 Z2253 106),Z2908⟩,⟨⟨Z928,Z4101,Z928,Z928⟩,(R (R Z1612 u64 64) u160 160),(R (R Z2459 u64 64) u176 176),(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3823,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1155 71),Z1860,Z2684⟩,⟨⟨(R Z552 u140 140),Z3973,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1376,(R u57 Z2083 57),Z2823⟩,⟨⟨(R u71 Z732 71),Z4045,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1500,Z2309,(R u57 Z2927 57)⟩,⟨⟨(R Z974 u148 148),(R Z4138 u126 126),(R Z974 u148 148),(R Z974 u148 148)⟩,Z1638,(R u121 Z2531 121),(R Z3237 u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3318,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1003,Z4158,Z1003,Z1003⟩,(R u106 (R u100 Z1730 100) 106),(R Z2591 u122 122)⟩,⟨⟨(R u1 Z383 1),Z3920,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1213,(R u6 Z1925 6),Z2739⟩,⟨⟨Z579,Z3997,Z579,Z579⟩,Z1406,(R (R u106 Z2167 106) u122 122),Z2855⟩,⟨⟨(R u65 Z832 65),(R Z4069 u112 112),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1553,Z2382,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3386,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1056 u69 69),Z1786,Z2636⟩,⟨⟨(R u106 Z460 106),(R Z3936 u126 126),(R u106 Z460 106),(R u106 Z460 106)⟩,Z1270,(R u7 Z1976 7),Z2765⟩,⟨⟨(R u6 Z641 6),Z4013,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1450 u157 157),(R Z2217 u123 123),Z2892⟩,⟨⟨(R Z892 u90 90),Z4087,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1578,Z2425,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3546,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1126 7),(R u100 Z1840 100),Z2662⟩,⟨⟨Z512,Z3961,Z512,Z512⟩,Z1354,Z2025,(R Z2804 u126 126)⟩,⟨⟨(R u7 Z695 7),Z4031,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1479 u125 125),(R u106 (R u100 Z2263 100) 106),(R u57 Z2914 57)⟩,⟨⟨Z935,Z4126,Z935,Z935⟩,Z1618,(R u57 Z2490 57),Z3178⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3898,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1181,Z1880,Z2688⟩,⟨⟨Z556,Z3977,Z556,Z556⟩,Z1380,(R u121 (R u106 Z2100 106) 121),Z2835⟩,⟨⟨Z758,(R Z4049 u90 90),Z758,Z758⟩,(R (R Z1530 u90 90) u126 126),Z2320,(R u121 Z2943 121)⟩,⟨⟨Z978,(R Z4142 u112 112),Z978,Z978⟩,(R u65 Z1670 65),Z2554,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3327,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1032,Z4162,Z1032,Z1032⟩,Z1746,Z2613⟩,⟨⟨(R u65 Z405 65),(R Z3924 u112 112),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1223 57),(R u70 Z1941 70),(R Z2748 u125 125)⟩,⟨⟨Z609,Z4001,Z609,Z609⟩,Z1410,Z2175,Z2859⟩,⟨⟨Z840,Z4073,Z840,Z840⟩,Z1563,Z2388,Z3072⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3425,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u70 Z1089 70),(R u100 Z1827 100),(R Z2644 u123 123)⟩,⟨⟨Z481,Z3944,Z481,Z481⟩,(R Z1293 u154 154),(R u71 Z1991 71),Z2770⟩,⟨⟨(R u70 Z664 70),Z4017,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1456,(R Z2222 u123 123),Z2898⟩,⟨⟨Z898,Z4093,Z898,Z898⟩,Z1583,(R Z2431 u112 112),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3613,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1139 71),(R u100 Z1845 100),(R u100 Z2676 100)⟩,⟨⟨Z521,Z3965,Z521,Z521⟩,Z1362,(R u100 Z2043 100),Z2808⟩,⟨⟨(R u71 Z717 71),Z4035,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1485,Z2276,(R u57 Z2918 57)⟩,⟨⟨Z945,(R Z4130 u126 126),Z945,Z945⟩,Z1623,(R u57 Z2503 57),(R (R Z3182 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3904,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1190,Z1886,(R u100 Z2692 100)⟩,⟨⟨Z560,Z3981,Z560,Z560⟩,Z1384,(R u121 Z2107 121),Z2839⟩,⟨⟨Z777,(R (R Z4055 u90 90) u112 112),Z777,Z777⟩,Z1534,(R Z2327 u125 125),(R u57 Z2948 57)⟩,⟨⟨Z982,(R Z4146 u112 112),Z982,Z982⟩,(R u65 Z1679 65),(R Z2565 u178 178),(R Z3262 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3308,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z991,(R Z4151 u126 126),Z991,Z991⟩,Z1693,Z2571⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3909,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1198,(R Z1900 u69 69),Z2727⟩,⟨⟨Z569,Z3986,Z569,Z569⟩,Z1389,(R u106 Z2154 106),Z2845⟩,⟨⟨Z792,(R Z4060 u90 90),Z792,Z792⟩,Z1541,Z2339,(R u57 Z3000 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3373,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1041,(R Z4167 u126 126),Z1041,Z1041⟩,(R u100 Z1774 100),(R Z2620 u179 179)⟩,⟨⟨Z417,Z3929,Z417,Z417⟩,(R u57 Z1232 57),(R u70 Z1950 70),Z2754⟩,⟨⟨Z618,Z4006,Z618,Z618⟩,Z1421,(R Z2194 u171 171),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z860,Z4080,Z860,Z860⟩,Z1569,Z2396,(R (R Z3077 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3472,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1099 70),(R u100 Z1833 100),Z2649⟩,⟨⟨Z496,Z3949,Z496,Z496⟩,(R Z1345 u155 155),(R u71 Z2000 71),Z2785⟩,⟨⟨(R u70 Z674 70),(R Z4024 u112 112),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1465,Z2242,Z2903⟩,⟨⟨Z921,Z4098,Z921,Z921⟩,Z1593,Z2440,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3690,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1150 71),(R u100 Z1850 100),(R u100 Z2681 100)⟩,⟨⟨Z527,Z3970,Z527,Z527⟩,(R Z1373 u123 123),(R u57 Z2078 57),Z2817⟩,⟨⟨(R u71 Z727 71),Z4042,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1491,Z2303,(R u57 Z2923 57)⟩,⟨⟨Z951,Z4135,Z951,Z951⟩,Z1635,(R u121 Z2525 121),(R (R Z3233 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3315 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1000,Z4155,Z1000,Z1000⟩,(R u106 Z1724 106),Z2586⟩,⟨⟨(R u1 Z373 1),Z3913,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1207,(R u6 Z1920 6),Z2733⟩,⟨⟨Z576,Z3990,Z576,Z576⟩,Z1393,(R (R u106 Z2164 106) u122 122),Z2850⟩,⟨⟨(R u65 Z826 65),Z4064,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1549,(R u106 Z2360 106),(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3382,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1051 u69 69),(R u100 Z1780 100),Z2627⟩,⟨⟨Z448,Z3933,Z448,Z448⟩,(R u121 Z1260 121),(R u7 Z1965 7),Z2761⟩,⟨⟨(R Z627 u69 69),Z4010,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1425 u90 90),Z2203,Z2888⟩,⟨⟨Z875,Z4084,Z875,Z875⟩,Z1573,Z2421,Z3097⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3519,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1105,(R u100 Z1837 100),Z2656⟩,⟨⟨Z506,Z3954,Z506,Z506⟩,Z1349,Z2005,(R Z2800 u126 126)⟩,⟨⟨Z682,Z4028,Z682,Z682⟩,(R Z1476 u125 125),(R u100 Z2257 100),Z2909⟩,⟨⟨Z929,Z4123,Z929,Z929⟩,(R (R Z1613 u64 64) u160 160),(R (R Z2460 u64 64) u176 176),(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3854,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1156 71),Z1866,(R u100 Z2685 100)⟩,⟨⟨(R Z553 u140 140),Z3974,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1377,(R u121 (R u106 Z2093 106) 121),Z2824⟩,⟨⟨Z735,(R Z4046 u126 126),Z735,Z735⟩,Z1509,Z2311,(R u57 Z2928 57)⟩,⟨⟨(R Z975 u148 148),Z4139,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1639,(R u121 Z2532 121),Z3245⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3319,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1027 u5 5),Z4159,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u100 Z1731 100),(R Z2592 u122 122)⟩,⟨⟨(R u65 Z396 65),Z3921,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1214,(R u70 Z1935 70),Z2742⟩,⟨⟨Z580,Z3998,Z580,Z580⟩,Z1407,(R (R u106 Z2168 106) u122 122),Z2856⟩,⟨⟨(R u65 Z834 65),Z4070,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1555,Z2383,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3390,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1057,Z1789,Z2639⟩,⟨⟨(R Z468 u90 90),Z3938,(R Z468 u90 90),(R Z468 u90 90)⟩,(R Z1290 u154 154),(R u7 Z1977 7),Z2766⟩,⟨⟨(R u6 Z642 6),Z4014,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1451 u157 157),(R Z2219 u123 123),Z2893⟩,⟨⟨(R Z895 u90 90),(R Z4088 u126 126),(R Z895 u90 90),(R Z895 u90 90)⟩,Z1579,Z2427,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3548,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1127 7),(R u100 Z1841 100),Z2665⟩,⟨⟨Z513,Z3962,Z513,Z513⟩,Z1356,(R Z2033 u36 36),(R Z2805 u126 126)⟩,⟨⟨(R u7 Z704 7),(R Z4032 u90 90),(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1480 u125 125),(R u106 (R u100 Z2264 100) 106),(R u57 Z2915 57)⟩,⟨⟨Z937,Z4127,Z937,Z937⟩,Z1620,(R u57 Z2493 57),(R (R Z3179 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3900,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1184,Z1881,(R u100 Z2689 100)⟩,⟨⟨Z557,Z3978,Z557,Z557⟩,Z1381,(R u121 Z2102 121),Z2836⟩,⟨⟨Z760,(R Z4050 u90 90),Z760,Z760⟩,(R Z1531 u126 126),(R Z2323 u125 125),(R u121 Z2944 121)⟩,⟨⟨Z979,(R Z4143 u112 112),Z979,Z979⟩,(R u65 Z1673 65),(R Z2562 u178 178),(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3328,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1034,(R Z4163 u126 126),Z1034,Z1034⟩,Z1760,(R Z2615 u179 179)⟩,⟨⟨(R u65 Z408 65),Z3925,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u57 Z1225 57),(R u70 Z1944 70),(R Z2750 u125 125)⟩,⟨⟨Z610,Z4002,Z610,Z610⟩,Z1411,Z2179,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z845,Z4074,Z845,Z845⟩,Z1564,Z2389,(R (R Z3073 u64 64) u188 188)⟩⟩,⟨⟨⟨Z188,Z3443,Z188,Z188⟩,(R u70 Z1091 70),(R u100 Z1828 100),(R Z2645 u123 123)⟩,⟨⟨Z484,Z3945,Z484,Z484⟩,(R Z1294 u154 154),(R u71 Z1993 71),Z2771⟩,⟨⟨(R u70 Z667 70),Z4018,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1457,Z2223,Z2899⟩,⟨⟨Z905,(R Z4094 u112 112),Z905,Z905⟩,Z1584,(R Z2432 u112 112),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3641,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1142 71),(R u100 Z1846 100),Z2677⟩,⟨⟨Z522,Z3966,Z522,Z522⟩,Z1365,(R u100 Z2049 100),Z2811⟩,⟨⟨(R u71 Z720 71),Z4038,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1486,Z2280,(R u57 Z2919 57)⟩,⟨⟨Z947,Z4131,Z947,Z947⟩,Z1626,(R u121 Z2516 121),(R Z3183 u190 190)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3905,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1191,Z1889,(R u100 Z2693 100)⟩,⟨⟨Z561,Z3982,Z561,Z561⟩,Z1385,(R u121 Z2109 121),Z2840⟩,⟨⟨(R Z787 u112 112),(R Z4056 u90 90),(R Z787 u112 112),(R Z787 u112 112)⟩,Z1535,(R Z2328 u125 125),(R u57 Z2950 57)⟩,⟨⟨Z985,Z4147,Z985,Z985⟩,(R u65 Z1681 65),(R Z2566 u178 178),(R (R Z3263 u123 123) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313018 ok2313018)
