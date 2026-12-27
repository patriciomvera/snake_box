import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2465411 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 68726792364093) (lf 286725) (lf 286725)) (node (lf 99517413499043) (lf 15301910628) (lf 99517413499043) (lf 99517413499043)) (lf 8523341879) (lf 68725987057755)) (node (node (lf 1695919) (lf 3178765) (lf 1695919) (lf 1695919)) (node (lf 15906218155) (lf 14630920282) (lf 15906218155) (lf 15906218155)) (lf 125908377247941) (lf 7181459523)) (node (node (lf 819742003801809030) (lf 3277119) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 33538661720085) (lf 125356808634426) (lf 33538661720085) (lf 33538661720085)) (lf 7315497035) (lf 129207851638955)) (node (node (lf 8117414157133615939732) (lf 3309933) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136351858458776) (lf 136355146301546) (lf 136351858458776) (lf 136351858458776)) (lf 5704933445) (lf 110621361578709332567638062))) (node (node (node (lf 303109) (lf 2089087) (lf 303109) (lf 303109)) (node (lf 56628540203047) (lf 1187975) (lf 56628540203047) (lf 56628540203047)) (lf 140200551833759) (lf 139103053766813)) (node (node (lf 5570224147) (lf 3195157) (lf 5570224147) (lf 5570224147)) (node (lf 7449468967) (lf 17046839422) (lf 7449468967) (lf 7449468967)) (lf 113263121064070) (lf 128108474425509)) (node (node (lf 828750302635278472) (lf 3342663) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 846776247694688404) (lf 138551887888456) (lf 846776247694688404) (lf 846776247694688404)) (lf 15906611405) (lf 68727060930661)) (node (node (lf 10671579287) (lf 3252619) (lf 10671579287) (lf 10671579287)) (lf 103916399648923) (lf 6376054807) (lf 62129856946225))) (node (node (node (lf 4899151881) (lf 140204310257855) (lf 4899151881) (lf 4899151881)) (node (lf 1400875) (lf 14630838362) (lf 1400875) (lf 1400875)) (lf 4765294659) (lf 52232909938767)) (node (node (lf 46732801187861) (lf 3375401) (lf 46732801187861) (lf 46732801187861)) (node (lf 7583703087) (lf 100067638165556) (lf 7583703087) (lf 7583703087)) (lf 128106595131529) (lf 1612349146651181094)) (node (node (lf 120407194837147) (lf 3490135) (lf 120407194837147) (lf 120407194837147)) (node (lf 135802505322663) (lf 15704342614) (lf 135802505322663) (lf 135802505322663)) (lf 13893198023) (lf 130307900350637)) (node (node (lf 88521290514576) (lf 3539325) (lf 88521290514576) (lf 88521290514576)) (lf 33539064504365) (lf 6510256201) (lf 141303419314385))) (node (node (node (lf 1679533) (lf 3187075) (lf 1679533) (lf 1679533)) (node (lf 129205167022243) (lf 17046757502) (lf 129205167022243) (lf 129205167022243)) (lf 55530236715075) (lf 53332690051105)) (node (node (lf 1237015) (lf 3424565) (lf 1237015) (lf 1237015)) (node (lf 3959840803) (lf 116560447045686) (lf 3959840803) (lf 3959840803)) (lf 129206509478091) (lf 59930565173291)) (node (node (lf 6241361947) (lf 3391845) (lf 6241361947) (lf 6241361947)) (node (lf 8120639543) (lf 16107044960) (lf 8120639543) (lf 8120639543)) (lf 941365585509941392) (lf 1957999)) (node (node (lf 11476983971) (lf 12080685108) (lf 11476983971) (lf 11476983971)) (lf 139100906021037) (lf 12765570287955625000986) (lf 17114800375)))) (node (node (node (node (lf 548899) (lf 1711436585126035516) (lf 548899) (lf 548899)) (node (lf 810742502000967812) (lf 15704563818) (lf 810742502000967812) (lf 810742502000967812)) (lf 34638576148511) (lf 68725718605901)) (node (node (lf 270353) (lf 3293453) (lf 270353) (lf 270353)) (node (lf 15906218149) (lf 15302008932) (lf 15906218149) (lf 15906218149)) (lf 8412670172895966150788) (lf 15772442819)) (node (node (lf 1677910037) (lf 3440961) (lf 1677910037) (lf 1677910037)) (node (lf 11363464594523139899412) (lf 136351925076026) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6241755205) (lf 1062978719843958954)) (node (node (lf 4228128799) (lf 3375473) (lf 4228128799) (lf 4228128799)) (node (lf 33539064422427) (lf 138554572243056) (lf 33539064422427) (lf 33539064422427)) (lf 6241820693) (lf 132507192090799))) (node (node (node (lf 1351813) (lf 210015244501054) (lf 1351813) (lf 1351813)) (node (lf 100066766635142) (lf 12080701492) (lf 100066766635142) (lf 100066766635142)) (lf 1144019321196232862) (lf 995415378645057692)) (node (node (lf 10403094675) (lf 3277079) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 109961363914776) (lf 12819243183) (lf 12819243183)) (lf 40136939708425) (lf 130307766132901)) (node (node (lf 50029859676187) (lf 3244363) (lf 50029859676187) (lf 50029859676187)) (node (lf 34638307581975) (lf 14227865684) (lf 34638307581975) (lf 34638307581975)) (lf 5436465223) (lf 68727060930605)) (node (node (lf 14966579351) (lf 3449251) (lf 14966579351) (lf 14966579351)) (lf 105015911211163) (lf 47834326425623) (lf 13577312605488510795824))) (node (node (node (lf 237585) (lf 1153061708849987774) (lf 237585) (lf 237585)) (node (lf 58827831861283) (lf 15301927012) (lf 58827831861283) (lf 58827831861283)) (lf 5033746499) (lf 69825364451359)) (node (node (lf 99516071190675) (lf 3522857) (lf 99516071190675) (lf 99516071190675)) (node (lf 925745) (lf 12080300084) (lf 925745) (lf 925745)) (lf 1044945627757707400) (lf 136905372803301)) (node (node (lf 102815008776339) (lf 3473755) (lf 102815008776339) (lf 102815008776339)) (node (lf 9076626847213796245654) (lf 17046683734) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16040714439) (lf 132507057823949)) (node (node (lf 2885984291) (lf 3441023) (lf 2885984291) (lf 2885984291)) (lf 68723570860061) (lf 8120868889) (lf 8892402629997261095088))) (node (node (node (lf 647185) (lf 3260675) (lf 647185) (lf 647185)) (node (lf 1053944579064422562) (lf 12080783412) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55531042086981) (lf 6510321697)) (node (node (lf 30238650327059) (lf 3359031) (lf 30238650327059) (lf 30238650327059)) (node (lf 12550840499) (lf 125356540198966) (lf 12550840499) (lf 12550840499)) (lf 120410416439491) (lf 13355938164705535475754)) (node (node (lf 6241361941) (lf 3359079) (lf 6241361941) (lf 6241361941)) (node (lf 3825639449) (lf 15301656676) (lf 3825639449) (lf 3825639449)) (lf 5839167571) (lf 62129856929839)) (node (node (lf 15235113123) (lf 12483338298) (lf 15235113123) (lf 15235113123)) (lf 851282596235411612) (lf 122610379350219) (lf 2039929)))) (node (node (node (node (lf 1597575) (lf 141304224653501) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 16644087928) (lf 1368103) (lf 1368103)) (lf 69823216672799) (lf 68725987057693)) (node (node (lf 1319057) (lf 3244303) (lf 1319057) (lf 1319057)) (node (lf 3288719403) (lf 15704662122) (lf 3288719403) (lf 3288719403)) (lf 56629748359235) (lf 59930162274341)) (node (node (lf 84122774184073) (lf 3547567) (lf 84122774184073) (lf 84122774184073)) (node (lf 103915996995733) (lf 13422477384) (lf 103915996995733) (lf 103915996995733)) (lf 13758980293) (lf 68727060930667)) (node (node (lf 6375596059) (lf 3482023) (lf 6375596059) (lf 6375596059)) (node (lf 11584834534455804051482) (lf 139654889193596) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 14765695172) (lf 140203773485231))) (node (node (node (lf 188423) (lf 141304358953199) (lf 188423) (lf 188423)) (node (lf 3825606693) (lf 12483354682) (lf 3825606693) (lf 3825606693)) (lf 4228358193) (lf 1826911)) (node (node (lf 12013756563) (lf 3244315) (lf 12013756563) (lf 12013756563)) (node (lf 16040452267) (lf 10201333784) (lf 16040452267) (lf 16040452267)) (lf 12101424440460528091144) (lf 1062977070778040484)) (node (node (lf 32437673615379) (lf 3244369) (lf 32437673615379) (lf 32437673615379)) (node (lf 11437260579666835849238) (lf 131955623329876) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7449731147) (lf 110016824881924623630434348)) (node (node (lf 2214846493) (lf 3187075) (lf 2214846493) (lf 2214846493)) (lf 855787295844155546) (lf 8120885333) (lf 132507192107241))) (node (node (node (lf 630813) (lf 141304359002353) (lf 630813) (lf 630813)) (node (lf 102816082665643) (lf 15704580202) (lf 102816082665643) (lf 102816082665643)) (lf 13356277955) (lf 140202699612367)) (node (node (lf 117110136283283) (lf 3260715) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466419) (lf 12080431156) (lf 1466419) (lf 1466419)) (lf 50033081294923) (lf 1117024664621449416)) (node (node (lf 837756402579759250) (lf 3318163) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825655861) (lf 128657491050586) (lf 3825655861) (lf 3825655861)) (lf 62127843434569) (lf 139104127590605)) (node (node (lf 3422871587) (lf 1105925) (lf 3422871587) (lf 3422871587)) (lf 8389107757) (lf 8120770585) (lf 811091))) (node (node (node (lf 1302673) (lf 3416479) (lf 1302673) (lf 1302673)) (node (lf 3288703013) (lf 12483436602) (lf 3288703013) (lf 3288703013)) (lf 117111478853827) (lf 1859683)) (node (node (lf 84022336846697872777953286) (lf 3522871) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388643) (lf 136351656640566) (lf 12282388643) (lf 12282388643)) (lf 981897982156300482) (lf 131407546245323)) (node (node (lf 12684861595) (lf 3506535) (lf 12684861595) (lf 12684861595)) (node (lf 8120639513) (lf 138553766936676) (lf 8120639513) (lf 8120639513)) (lf 6107619411) (lf 69826572574767)) (node (node (lf 6778298403) (lf 14228168788) (lf 6778298403) (lf 6778298403)) (lf 1135011022027194524) (lf 122060556427466) (lf 136905775456441)))) (node (node (node (node (lf 873787397950718084) (lf 140754468831420) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6912598055) (lf 17046741118) (lf 6912598055) (lf 6912598055)) (lf 140200551866551) (lf 121510733455565)) (node (node (lf 1543675923) (lf 3358995) (lf 1543675923) (lf 1543675923)) (node (lf 3154468903) (lf 16644186232) (lf 3154468903) (lf 3154468903)) (lf 56630687948871) (lf 13134568224772871192612)) (node (node (lf 6789122479188201341064) (lf 3227973) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103915996881045) (lf 13422608456) (lf 103915996881045) (lf 103915996881045)) (lf 14832771277) (lf 59930565189709)) (node (node (lf 10805829787) (lf 3424627) (lf 10805829787) (lf 10805829787)) (lf 105016045559987) (lf 120960574849172) (lf 1144046262788145326))) (node (node (node (lf 1237127) (lf 141304358887615) (lf 1237127) (lf 1237127)) (node (lf 1333091880531165192) (lf 14228185172) (lf 1333091880531165192) (lf 1333091880531165192)) (lf 1441185969645944864) (lf 53332690034719)) (node (node (lf 29139004465171) (lf 3178785) (lf 29139004465171) (lf 29139004465171)) (node (lf 8781505959783715651750) (lf 131951596797976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 114912455614601) (lf 61029808365639)) (node (node (lf 10404224882845128286226) (lf 3359063) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 135802505339063) (lf 14630469718) (lf 135802505339063) (lf 135802505339063)) (lf 14027448523) (lf 132507057873101)) (node (node (lf 6509830173) (lf 3416479) (lf 6509830173) (lf 6509830173)) (lf 4094124085) (lf 6510272537) (lf 141303419363537))) (node (node (node (lf 1417361) (lf 141304291885296) (lf 1417361) (lf 1417361)) (node (lf 129205167038635) (lf 16644104312) (lf 129205167038635) (lf 129205167038635)) (lf 15235342531) (lf 139652943790238)) (node (node (lf 117110136348821) (lf 3195187) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557187603) (lf 138550545711156) (lf 3557187603) (lf 3557187603)) (lf 58829979607107) (lf 136355549880520)) (node (node (lf 1286173) (lf 3473761) (lf 1286173) (lf 1286173)) (node (lf 466999) (lf 139652607492186) (lf 466999) (lf 466999)) (lf 101553310987325458780586000) (lf 8855504637150434525356)) (node (node (lf 11208532131) (lf 1187973) (lf 11208532131) (lf 11208532131)) (lf 95509714816837451367415836) (lf 51133398278171) (lf 2023651))) (node (node (node (lf 1433735) (lf 3383707) (lf 1433735) (lf 1433735)) (node (lf 90673421238059478307651620) (lf 14228267092) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 125908377182403) (lf 6778806307)) (node (node (lf 100615985504407) (lf 3473723) (lf 100615985504407) (lf 100615985504407)) (node (lf 6863008549520194945170) (lf 116560715481146) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1679437) (lf 130307900137643)) (node (node (lf 14832378013) (lf 3441003) (lf 14832378013) (lf 14832378013)) (node (lf 136901614280857) (lf 16643981414) (lf 136901614280857) (lf 136901614280857)) (lf 6107586579) (lf 69826438324303)) (node (node (lf 6778363941) (lf 14630821978) (lf 6778363941) (lf 6778363941)) (lf 4228341791) (lf 122060489179290) (lf 140754200477880))))) (node (node (node (node (node (lf 548871) (lf 208915598770268) (lf 548871) (lf 548871)) (node (lf 125905692565667) (lf 835589) (lf 125905692565667) (lf 125905692565667)) (lf 8523341871) (lf 53332555816989)) (node (node (lf 927837191354318982) (lf 3195149) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686309) (lf 786449) (lf 11879686309) (lf 11879686309)) (lf 7822338331541218279556) (lf 15772459235)) (node (node (lf 819742003734659206) (lf 3350935) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11363464596172608782372) (lf 12483084346) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5436448837) (lf 1071986469458690250)) (node (node (lf 1302559) (lf 3342701) (lf 1302559) (lf 1302559)) (node (lf 1531963) (lf 138554169589866) (lf 1531963) (lf 1531963)) (lf 5704933397) (lf 110621361574202983892762670))) (node (node (node (lf 565253) (lf 69826438225983) (lf 565253) (lf 565253)) (node (lf 88859811120685952352403462) (lf 10200743943) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 860289795624386718) (lf 139103053717709)) (node (node (lf 3422773267) (lf 3227925) (lf 3422773267) (lf 3422773267)) (node (lf 7449600047) (lf 98966247473176) (lf 7449600047) (lf 7449600047)) (lf 113263053914246) (lf 130307497681093)) (node (node (lf 828750302635262088) (lf 3424585) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 846777897163456660) (lf 139651399532616) (lf 846777897163456660) (lf 846777897163456660)) (lf 8707854109071898132676) (lf 62129722662989)) (node (node (lf 12819095707) (lf 3375481) (lf 12819095707) (lf 12819095707)) (lf 103916399583387) (lf 5839052823) (lf 62129856716849))) (node (node (node (lf 79791760533807327459983364) (lf 140203773386943) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831877675) (lf 786439) (lf 58827831877675) (lf 58827831877675)) (lf 5033730115) (lf 69825364451415)) (node (node (lf 83417800140907063963435012) (lf 3408169) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 401453) (lf 102266661453876) (lf 401453) (lf 401453)) (lf 1044949476249747652) (lf 1612345298024710182)) (node (node (lf 102814874558611) (lf 3359067) (lf 102814874558611) (lf 102814874558611)) (node (lf 7010591510958326464662) (lf 16107044950) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14966972619) (lf 139104127639757)) (node (node (lf 88521290481808) (lf 3359103) (lf 88521290481808) (lf 88521290481808)) (lf 33539064504349) (lf 8120967253) (lf 141303419314353))) (node (node (node (lf 918828892453732484) (lf 3195139) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 837765199746654370) (lf 10200743953) (lf 837765199746654370) (lf 837765199746654370)) (lf 55531042021443) (lf 6510338081)) (node (node (lf 47830433718291) (lf 3473717) (lf 47830433718291) (lf 47830433718291)) (node (lf 3959840787) (lf 12214517814) (lf 3959840787) (lf 3959840787)) (lf 120410282221763) (lf 59930564976683)) (node (node (lf 4093911069) (lf 3424613) (lf 4093911069) (lf 4093911069)) (node (lf 466997) (lf 16643981408) (lf 466997) (lf 466997)) (lf 1080978823360118928) (lf 62129856929895)) (node (node (lf 12013854883) (lf 12214255621) (lf 12013854883) (lf 12013854883)) (lf 139100906021021) (lf 12765570287955624935450) (lf 16712130743)))) (node (node (node (node (lf 9518817198302440767492) (lf 1711436585126035516) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1026915284114751620) (lf 16107044869) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 69823216705591) (lf 68725718605853)) (node (node (lf 401425) (lf 3326221) (lf 401425) (lf 401425)) (node (lf 15906349229) (lf 835601) (lf 15906349229) (lf 15906349229)) (lf 8412670172896167501956) (lf 15772442787)) (node (node (lf 1677910025) (lf 3473729) (lf 1677910025) (lf 1677910025)) (node (lf 11363464596172608667668) (lf 138550948364346) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315497029) (lf 1071985919098699946)) (node (node (lf 6375612447) (lf 3408241) (lf 6375612447) (lf 6375612447)) (node (lf 34638576115739) (lf 139654083887216) (lf 34638576115739) (lf 34638576115739)) (lf 51132995510293) (lf 140203907735759))) (node (node (node (lf 1613957) (lf 1720444884026638398) (lf 1613957) (lf 1613957)) (node (lf 100067236438150) (lf 12214255623) (lf 100067236438150) (lf 100067236438150)) (lf 1144019320927797406) (lf 1135028616763703452)) (node (node (lf 12013707411) (lf 3424537) (lf 12013707411) (lf 12013707411)) (node (lf 16040468655) (lf 116558433779736) (lf 16040468655) (lf 16040468655)) (lf 5436416071) (lf 128108474179749)) (node (node (lf 32437539397651) (lf 3342667) (lf 32437539397651) (lf 32437539397651)) (node (lf 11437260579666835947558) (lf 125358553464916) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 6376005711) (lf 68726792429645)) (node (node (lf 14966841503) (lf 3473785) (lf 14966841503) (lf 14966841503)) (lf 102816351084699) (lf 12617996332616565440534) (lf 13577312605488510795824))) (node (node (node (lf 368657) (lf 1153061708313116862) (lf 368657) (lf 368657)) (node (lf 10994520702001000833058) (lf 835591) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5570617411) (lf 69825364418639)) (node (node (lf 117108257235091) (lf 3162411) (lf 117108257235091) (lf 117108257235091)) (node (lf 132503030849709) (lf 119858847760436) (lf 132503030849709) (lf 132503030849709)) (lf 1044949476249747592) (lf 132506789388489)) (node (node (lf 120407194820755) (lf 3490139) (lf 120407194820755) (lf 120407194820755)) (node (lf 9076653869361651826838) (lf 14630518874) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16040845519) (lf 132507057823917)) (node (node (lf 3422855203) (lf 3473791) (lf 3422855203) (lf 3422855203)) (lf 4094074925) (lf 8120967241) (lf 9445818464107209818288))) (node (node (node (lf 385055) (lf 3293443) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 12214255633) (lf 1417261) (lf 1417261)) (lf 97926090784102505085681668) (lf 53332555735073)) (node (node (lf 47830836371475) (lf 3408183) (lf 47830836371475) (lf 47830836371475)) (node (lf 12148170915) (lf 12214648886) (lf 12148170915) (lf 12148170915)) (lf 129206509461699) (lf 13355929156955920744490)) (node (node (lf 6241624093) (lf 3408231) (lf 6241624093) (lf 6241624093)) (node (lf 8120639541) (lf 128658162139236) (lf 8120639541) (lf 8120639541)) (lf 6107603027) (lf 69826572574823)) (node (node (lf 8338730055520019054755) (lf 13422362629) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1135011022429913260) (lf 122610379350171) (lf 25233924152)))) (node (node (node (node (lf 1335443) (lf 141304224522429) (lf 1335443) (lf 1335443)) (node (lf 3691307043) (lf 16912449541) (lf 3691307043) (lf 3691307043)) (lf 96114251522628260181950494) (lf 68725718556749)) (node (node (lf 1450129) (lf 3260687) (lf 1450129) (lf 1450129)) (node (lf 3288719399) (lf 16107044881) (lf 3288719399) (lf 3288719399)) (lf 56630151028807) (lf 1603340847750594628)) (node (node (lf 101715094462613) (lf 3424579) (lf 101715094462613) (lf 101715094462613)) (node (lf 99517816152213) (lf 119860189937736) (lf 99517816152213) (lf 99517816152213)) (lf 14832738507) (lf 62129722712141)) (node (node (lf 4228112407) (lf 3539313) (lf 4228112407) (lf 4228112407)) (lf 11584834534455803985946) (lf 120960574849172) (lf 1144046262788374734))) (node (node (node (lf 319495) (lf 141304358953183) (lf 319495) (lf 319495)) (node (lf 3288637449) (lf 13422362631) (lf 3288637449) (lf 3288637449)) (lf 4228259873) (lf 53332690034775)) (node (node (lf 801725406134829203) (lf 3277083) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 12819226791) (lf 125354526933016) (lf 12819226791) (lf 12819226791)) (lf 128106595147973) (lf 1044961022799544484)) (node (node (lf 50029859659795) (lf 3342673) (lf 50029859659795) (lf 50029859659795)) (node (lf 11437260579116744491030) (lf 136353669906516) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6375989319) (lf 110016824868412175078228012)) (node (node (lf 2214846489) (lf 3219847) (lf 2214846489) (lf 2214846489)) (lf 846779546229620890) (lf 5839167513) (lf 141303419363565))) (node (node (node (lf 630829) (lf 141304358969585) (lf 630829) (lf 630829)) (node (lf 129204361732267) (lf 16107044871) (lf 129204361732267) (lf 129204361732267)) (lf 13624713411) (lf 140202699612319)) (node (node (lf 99516339658901) (lf 3309867) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691421747) (lf 128654940913716) (lf 3691421747) (lf 3691421747)) (lf 50032947060803) (lf 136355549880548)) (node (node (lf 981871590655615122) (lf 3342687) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3825655861) (lf 131956025983066) (lf 3825655861) (lf 3825655861)) (lf 62128917192783) (lf 139104127590573)) (node (node (lf 6644097059) (lf 1089543) (lf 6644097059) (lf 6644097059)) (lf 8389107741) (lf 1794139) (lf 811059))) (node (node (node (lf 1433745) (lf 3449251) (lf 1433745) (lf 1433745)) (node (lf 7315267629) (lf 13422362641) (lf 7315267629) (lf 7315267629)) (lf 125907571876035) (lf 6913040483)) (node (node (lf 84023517438318590189256710) (lf 3359035) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282388627) (lf 138550679928886) (lf 12282388627) (lf 12282388627)) (lf 1053955576194228418) (lf 131407546245291)) (node (node (lf 14832345243) (lf 3539303) (lf 14832345243) (lf 14832345243)) (node (lf 101717107974297) (lf 139653278580836) (lf 101717107974297) (lf 101717107974297)) (lf 5839151171) (lf 69826438324327)) (node (node (lf 29140078338083) (lf 704517) (lf 29140078338083) (lf 29140078338083)) (lf 1564735) (lf 122060556427418) (lf 141303956185273)))) (node (node (node (node (lf 1089541) (lf 140754468700348) (lf 1089541) (lf 1089541)) (node (lf 6912663591) (lf 139271) (lf 6912663591) (lf 6912663591)) (lf 140200551866543) (lf 139103053766869)) (node (node (lf 1812111379) (lf 3391763) (lf 1812111379) (lf 1812111379)) (node (lf 4228243499) (lf 16912449553) (lf 4228243499) (lf 4228243499)) (lf 98530627489893313900199942) (lf 1603340847750348836)) (node (node (lf 720660063086346376) (lf 3342661) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 846777897163571364) (lf 128656283091016) (lf 846777897163571364) (lf 846777897163571364)) (lf 15906513101) (lf 59930565189677)) (node (node (lf 10805829783) (lf 3473779) (lf 10805829783) (lf 10805829783)) (lf 105016045559979) (lf 120960574849172) (lf 1144045712696787118))) (node (node (node (lf 1368199) (lf 141304358756543) (lf 1368199) (lf 1368199)) (node (lf 1333096278577676296) (lf 704519) (lf 1333096278577676296) (lf 1333096278577676296)) (lf 1441185969377509408) (lf 69825498701911)) (node (node (lf 46732801122323) (lf 3277089) (lf 46732801122323) (lf 46732801122323)) (node (lf 1450033) (lf 136349643374616) (lf 1450033) (lf 1450033)) (lf 128106595147913) (lf 61029808365607)) (node (node (lf 10404368998033204142098) (lf 3408215) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 101717107859607) (lf 786518) (lf 101717107859607) (lf 101717107859607)) (lf 14027448519) (lf 132507057873069)) (node (node (lf 6509830169) (lf 3441021) (lf 6509830169) (lf 6509830169)) (lf 4094124077) (lf 8120885321) (lf 141303419347177))) (node (node (node (lf 1679505) (lf 141304291852528) (lf 1679505) (lf 1679505)) (node (lf 102816082649251) (lf 16912449543) (lf 102816082649251) (lf 102816082649251)) (lf 15235375299) (lf 139652943691934)) (node (node (lf 6641530511650192507012) (lf 3277107) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3959873587) (lf 139650057355316) (lf 3959873587) (lf 3959873587)) (lf 12175256455500821782594) (lf 1925227)) (node (node (lf 2214830107) (lf 3490145) (lf 2214830107) (lf 2214830107)) (node (lf 3825655833) (lf 15301640288) (lf 3825655833) (lf 3825655833)) (lf 101553901283135817486237712) (lf 9298240007368015970476)) (node (node (lf 11476967587) (lf 10200743941) (lf 11476967587) (lf 11476967587)) (lf 103916399665325) (lf 51133398212635) (lf 2023603))) (node (node (node (lf 1695879) (lf 3178761) (lf 1695879) (lf 1695879)) (node (lf 11879686315) (lf 704529) (lf 11879686315) (lf 11879686315)) (lf 117111747322053) (lf 7181492323)) (node (node (lf 100615985488019) (lf 3522875) (lf 100615985488019) (lf 100615985488019)) (node (lf 1482805) (lf 12482953274) (lf 1482805) (lf 1482805)) (lf 5436448843) (lf 131407411962059)) (node (node (lf 12684861589) (lf 3457387) (lf 12684861589) (lf 12684861589)) (node (lf 101717040857240) (lf 16912449638) (lf 101717040857240) (lf 101717040857240)) (lf 102157552558725185994768402) (lf 69826438324271)) (node (node (lf 6778429477) (lf 786437) (lf 6778429477) (lf 6778429477)) (lf 8523341883) (lf 1810525) (lf 136905708339384))))) (node (node (node (node (node (lf 286739) (lf 208915598770236) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 1089638) (lf 125906229436579) (lf 125906229436579)) (lf 8523341855) (lf 51133398294605)) (node (node (lf 1187857) (lf 3244301) (lf 1187857) (lf 1187857)) (node (lf 12685025453) (lf 1187936) (lf 12685025453) (lf 12685025453)) (lf 8412634141899923931268) (lf 15369789635)) (node (node (lf 1253401) (lf 3375425) (lf 1253401) (lf 1253401)) (node (lf 11363464596172608782356) (lf 128655343566906) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6241787981) (lf 1071986469458690218)) (node (node (lf 2214846491) (lf 3285391) (lf 2214846491) (lf 2214846491)) (node (lf 34638710399027) (lf 139653681234026) (lf 34638710399027) (lf 34638710399027)) (lf 51132995625029) (lf 140203907735787))) (node (node (node (lf 1122437) (lf 210015244632158) (lf 1122437) (lf 1122437)) (node (lf 100617059360931) (lf 10201653272) (lf 100617059360931) (lf 100617059360931)) (lf 1144019321196298414) (lf 139103053717661)) (node (node (lf 82814444134824463330082835) (lf 3277077) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879702699) (lf 100065759117336) (lf 11879702699) (lf 11879702699)) (lf 1646665) (lf 125909316706469)) (node (node (lf 1269787) (lf 3162443) (lf 1269787) (lf 1269787)) (node (lf 1499191) (lf 14227783764) (lf 1499191) (lf 1499191)) (lf 1695823) (lf 62129722662957)) (node (node (lf 14966579355) (lf 3408249) (lf 14966579355) (lf 14966579355)) (lf 105015911276715) (lf 52232641470535) (lf 1657386792662171728))) (node (node (node (lf 684626317392527492) (lf 1153061708850118878) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 58827026554915) (lf 1106016) (lf 58827026554915) (lf 58827026554915)) (lf 5570601027) (lf 52232909938719)) (node (node (lf 83418980732527781374738436) (lf 3424553) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7583703085) (lf 109963242962996) (lf 7583703085) (lf 7583703085)) (lf 936859236700815496) (lf 1612349146650951718)) (node (node (lf 120407060603027) (lf 3391835) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653869361651925158) (lf 16643981398) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16040714443) (lf 139104127639725)) (node (node (lf 88521156264080) (lf 3383707) (lf 88521156264080) (lf 88521156264080)) (lf 68723570860085) (lf 6510256153) (lf 9445818464107210014928))) (node (node (node (lf 253969) (lf 3219847) (lf 253969) (lf 253969)) (node (lf 1053937981860438178) (lf 10201735192) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55530505183301) (lf 53332689952801)) (node (node (lf 30238650343447) (lf 3506485) (lf 30238650343447) (lf 30238650343447)) (node (lf 92484965266054652776169490) (lf 119858981978166) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 129206375243971) (lf 61030076801067)) (node (node (lf 6241394717) (lf 3457381) (lf 6241394717) (lf 6241394717)) (node (lf 3825639449) (lf 16912449632) (lf 3825639449) (lf 3825639449)) (lf 1080978823360086160) (lf 69826572574827)) (node (node (lf 15235080355) (lf 12214902838) (lf 15235080355) (lf 15235080355)) (lf 139100905971885) (lf 12765561280206010400794) (lf 17114783927)))) (node (node (node (node (lf 1204359) (lf 1711436585126035516) (lf 1204359) (lf 1204359)) (node (lf 1026919682161262724) (lf 16107217008) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 69823216705583) (lf 68725987057749)) (node (node (lf 663569) (lf 3162383) (lf 663569) (lf 663569)) (node (lf 8707709976289488486564) (lf 1187942) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1630279) (lf 1053967672365564066)) (node (node (lf 1677893641) (lf 3506497) (lf 1677893641) (lf 1677893641)) (node (lf 101716973740197) (lf 139650460008506) (lf 101716973740197) (lf 101716973740197)) (lf 7315628109) (lf 1941613)) (node (node (lf 2080595991) (lf 3441009) (lf 2080595991) (lf 2080595991)) (node (lf 32439015923739) (lf 138555109113976) (lf 32439015923739) (lf 32439015923739)) (lf 12544200348022960848916) (lf 140203907735727))) (node (node (node (lf 1105927) (lf 1720444884026638398) (lf 1105927) (lf 1105927)) (node (lf 3288653861) (lf 12214919222) (lf 3288653861) (lf 3288653861)) (lf 9371806279240076607646) (lf 1135028616763637916)) (node (node (lf 10403111059) (lf 3162395) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 10201251864) (lf 11745452199) (lf 11745452199)) (lf 4899528713) (lf 130307497435301)) (node (node (lf 50029725442067) (lf 3178833) (lf 50029725442067) (lf 50029725442067)) (node (lf 11437260579666835947542) (lf 14227914836) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7449747535) (lf 68726792429613)) (node (node (lf 8191210140627843104918) (lf 3506553) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844221098) (lf 6510272597) (lf 1657386792661942320))) (node (node (node (lf 630801) (lf 1148553160883421374) (lf 630801) (lf 630801)) (node (lf 10994736874783114616866) (lf 1106022) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 6644392003) (lf 69825364418591)) (node (node (lf 99516339626131) (lf 3195179) (lf 99516339626131) (lf 99516339626131)) (node (lf 97318457409680) (lf 12080382004) (lf 97318457409680) (lf 97318457409680)) (lf 1044949476249731208) (lf 136904835899593)) (node (node (lf 120409073901723) (lf 3539291) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076653868811560468630) (lf 125358956118106) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8781650092566125297862) (lf 139104396091597)) (node (node (lf 6644080675) (lf 3506559) (lf 6644080675) (lf 6644080675)) (lf 4094074909) (lf 6510157849) (lf 9445818464106941382832))) (node (node (node (lf 647215) (lf 3326211) (lf 647215) (lf 647215)) (node (lf 3288703019) (lf 12215001142) (lf 3288703019) (lf 3288703019)) (lf 97926681079912863791333380) (lf 6510223393)) (node (node (lf 47832446984211) (lf 3424567) (lf 47832446984211) (lf 47832446984211)) (node (lf 12148170899) (lf 128655075131446) (lf 12148170899) (lf 12148170899)) (lf 129207314800843) (lf 13355938164155175485482)) (node (node (lf 10805813403) (lf 3424615) (lf 10805813403) (lf 10805813403)) (node (lf 466969) (lf 131956697071716) (lf 466969) (lf 466969)) (lf 5704933443) (lf 62129856897103)) (node (node (lf 1351717) (lf 13422862408) (lf 1351717) (lf 1351717)) (lf 1135011022429913244) (lf 121510733373595) (lf 141303956300009)))) (node (node (node (node (lf 1597587) (lf 139104127525053) (lf 1597587) (lf 1597587)) (node (lf 6912532515) (lf 16912523388) (lf 6912532515) (lf 6912532515)) (lf 105015911309487) (lf 68725718556701)) (node (node (lf 1712273) (lf 3293455) (lf 1712273) (lf 1712273)) (node (lf 4228259887) (lf 16107315312) (lf 4228259887) (lf 4228259887)) (lf 56630687899719) (lf 1603340847750594596)) (node (node (lf 101715094462601) (lf 3178821) (lf 101715094462601) (lf 101715094462601)) (node (lf 103916265447573) (lf 13422559304) (lf 103916265447573) (lf 103916265447573)) (lf 15906480331) (lf 62129722712109)) (node (node (lf 6375858207) (lf 3359091) (lf 6375858207) (lf 6375858207)) (lf 11584825526706189451290) (lf 14765695124) (lf 1144046262788374702))) (node (node (node (lf 581639) (lf 141304358953151) (lf 581639) (lf 581639)) (node (lf 10920724719606016802824) (lf 13422878792) (lf 10920724719606016802824) (lf 10920724719606016802824)) (lf 1441185969646010416) (lf 53332690034767)) (node (node (lf 1220629) (lf 3490079) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 10201382936) (lf 16040452263) (lf 16040452263)) (lf 110514274869385) (lf 1062975421309026468)) (node (node (lf 50031738740763) (lf 3227987) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015777091763) (lf 138552693194836) (lf 105015777091763) (lf 105015777091763)) (lf 7449731143) (lf 132507057873125)) (node (node (lf 6509830175) (lf 3375485) (lf 6509830175) (lf 6509830175)) (lf 855786745484361882) (lf 6510272585) (lf 141303419363561))) (node (node (node (lf 9887797121271134814212) (lf 141304224751857) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102815948431523) (lf 16107233392) (lf 102815948431523) (lf 102815948431523)) (lf 15235326147) (lf 139652943790286)) (node (node (lf 117108525703317) (lf 3326251) (lf 117108525703317) (lf 117108525703317)) (node (lf 3959857203) (lf 131953475846196) (lf 3959857203) (lf 3959857203)) (lf 58829979623499) (lf 131957033566408)) (node (node (lf 981886983952629915) (lf 3375457) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 31339772813337) (lf 136354072559706) (lf 31339772813337) (lf 31339772813337)) (lf 62128917192781) (lf 9298240007368016167116)) (node (node (lf 3422904355) (lf 1187845) (lf 3422904355) (lf 3422904355)) (lf 68723570810925) (lf 52233044189259) (lf 679987))) (node (node (node (lf 1695889) (lf 3482023) (lf 1695889) (lf 1695889)) (node (lf 4094009381) (lf 13422960712) (lf 4094009381) (lf 4094009381)) (lf 117111747289283) (lf 7181475939)) (node (node (lf 87421443301523) (lf 3391803) (lf 87421443301523) (lf 87421443301523)) (node (lf 12550824099) (lf 139650191573046) (lf 12550824099) (lf 12550824099)) (lf 1053962173263995074) (lf 130307900334283)) (node (node (lf 10805813397) (lf 3359083) (lf 10805813397) (lf 10805813397)) (node (lf 136901614297269) (lf 15704342630) (lf 136901614297269) (lf 136901614297269)) (lf 5839151123) (lf 61030076833871)) (node (node (lf 55528894275619) (lf 1089622) (lf 55528894275619) (lf 55528894275619)) (lf 4228341815) (lf 999920078253801626) (lf 140754200477928)))) (node (node (node (node (lf 73733) (lf 139104060407996) (lf 73733) (lf 73733)) (node (lf 56628003266595) (lf 1187847) (lf 56628003266595) (lf 56628003266595)) (lf 140200551866527) (lf 121510733455517)) (node (node (lf 5570207763) (lf 3490067) (lf 5570207763) (lf 5570207763)) (node (lf 7449468971) (lf 16912621692) (lf 7449468971) (lf 7449468971)) (lf 113812943986883) (lf 130307766132963)) (node (node (lf 828750302635278484) (lf 3211591) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 846777897163571348) (lf 131954818023496) (lf 846777897163571348) (lf 846777897163571348)) (lf 14832738501) (lf 68726792478797)) (node (node (lf 12819112095) (lf 3506547) (lf 12819112095) (lf 12819112095)) (lf 105016045559963) (lf 5839151127) (lf 1974385))) (node (node (node (lf 1630343) (lf 140204310388959) (lf 1630343) (lf 1630343)) (node (lf 1333096279248781320) (lf 1106006) (lf 1333096279248781320) (lf 1333096279248781320)) (lf 1441184869865881632) (lf 69825498701903)) (node (node (lf 29139004497941) (lf 3195173) (lf 29139004497941) (lf 29139004497941)) (node (lf 401455) (lf 138548666662936) (lf 401455) (lf 401455)) (lf 128107132035269) (lf 56631493189671)) (node (node (lf 87421711769747) (lf 3424599) (lf 87421711769747) (lf 87421711769747)) (node (lf 135802102669479) (lf 15301640278) (lf 135802102669479) (lf 135802102669479)) (lf 14966989007) (lf 139104127639781)) (node (node (lf 87046200935750735069642768) (lf 3473789) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4094124061) (lf 5839069209) (lf 132507057856721))) (node (node (node (lf 1417373) (lf 141304157634800) (lf 1417373) (lf 1417373)) (node (lf 129204361715875) (lf 16912539772) (lf 129204361715875) (lf 129204361715875)) (lf 1017924579749298371) (lf 6510338141)) (node (node (lf 7822122132367603810436) (lf 3375413) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3691405347) (lf 102266795671606) (lf 3691405347) (lf 3691405347)) (lf 12175328513094859710530) (lf 61030211084363)) (node (node (lf 1946378261) (lf 3514795) (lf 1946378261) (lf 1946378261)) (node (lf 8120639543) (lf 835680) (lf 8120639543) (lf 8120639543)) (lf 132505178595529) (lf 9298226494919463764140)) (node (node (lf 12013838499) (lf 10201636888) (lf 12013838499) (lf 12013838499)) (lf 103916399665309) (lf 50033349713947) (lf 1859763))) (node (node (node (lf 1433759) (lf 3211529) (lf 1433759) (lf 1433759)) (node (lf 11611234469) (lf 1187926) (lf 11611234469) (lf 11611234469)) (lf 125907840344261) (lf 6913024067)) (node (node (lf 711652314142883974) (lf 3277117) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 31339638579237) (lf 119859250413626) (lf 31339638579237) (lf 31339638579237)) (lf 5167996997) (lf 131407411962027)) (node (node (lf 14832345237) (lf 3178861) (lf 14832345237) (lf 14832345237)) (node (lf 136351858475188) (lf 17046683750) (lf 136351858475188) (lf 136351858475188)) (lf 1744981) (lf 69826438291535)) (node (node (lf 55528894341157) (lf 1089632) (lf 55528894341157) (lf 55528894341157)) (lf 4228309039) (lf 53332555817045) (lf 140754200363192))))) (node (node (node (node (node (lf 548883) (lf 208915598639164) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 15704342533) (lf 125906229502117) (lf 125906229502117)) (lf 34638576148527) (lf 68725718605909)) (node (node (lf 139273) (lf 3260685) (lf 139273) (lf 139273)) (node (lf 12684992677) (lf 15301640209) (lf 12684992677) (lf 12684992677)) (lf 8412670170696942895236) (lf 15369789603)) (node (node (lf 18143619768341) (lf 3408193) (lf 18143619768341) (lf 18143619768341)) (node (lf 11363446580124630417428) (lf 131953878499386) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7315529805) (lf 1071986469458493610)) (node (node (lf 2214846487) (lf 3342703) (lf 2214846487) (lf 2214846487)) (node (lf 33539064487979) (lf 136355548954736) (lf 33539064487979) (lf 33539064487979)) (lf 6241820741) (lf 132507192090831))) (node (node (node (lf 1220741) (lf 210015244632126) (lf 1220741) (lf 1220741)) (node (lf 95668720124038) (lf 12080021511) (lf 95668720124038) (lf 95668720124038)) (lf 1144019321196298398) (lf 1135028616763703500)) (node (node (lf 10134659219) (lf 3227927) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 102264782405656) (lf 11879702695) (lf 11879702695)) (lf 44535120453701) (lf 130307766132933)) (node (node (lf 32437673631771) (lf 3195211) (lf 32437673631771) (lf 32437673631771)) (node (lf 30239992635415) (lf 119860995244116) (lf 30239992635415) (lf 30239992635415)) (lf 5436465227) (lf 68727060930637)) (node (node (lf 12819095703) (lf 3424633) (lf 12819095703) (lf 12819095703)) (lf 105015911276699) (lf 52232641470487) (lf 1657386792662171696))) (node (node (node (lf 900799099506311300) (lf 1153061708850118846) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 58827831894059) (lf 15301640199) (lf 58827831894059) (lf 58827831894059)) (lf 6644342851) (lf 69825364451407)) (node (node (lf 86321931657363) (lf 3457321) (lf 86321931657363) (lf 86321931657363)) (node (lf 7583703085) (lf 116560312827956) (lf 7583703085) (lf 7583703085)) (lf 8560226109437932765320) (lf 13208364209366475784230)) (node (node (lf 120409073885339) (lf 3440987) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076653869361651925142) (lf 16912449622) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14966972615) (lf 139104396091621)) (node (node (lf 2617548835) (lf 3408255) (lf 2617548835) (lf 2617548835)) (lf 68723570860077) (lf 8120868937) (lf 9445818464107210014896))) (node (node (node (lf 385041) (lf 3227907) (lf 385041) (lf 385041)) (node (lf 1053944579064430763) (lf 12080021521) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55531042054213) (lf 6510321745)) (node (node (lf 47832447000599) (lf 3522869) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282405043) (lf 12214599734) (lf 12282405043) (lf 12282405043)) (lf 129207314784459) (lf 13355938164705535475786)) (node (node (lf 4093878293) (lf 3539301) (lf 4093878293) (lf 4093878293)) (node (lf 8120639541) (lf 17046683744) (lf 8120639541) (lf 8120639541)) (lf 1080978823225868432) (lf 62129856929871)) (node (node (lf 12013887651) (lf 12482723845) (lf 12013887651) (lf 12013887651)) (lf 139100905971869) (lf 12765570287405265141786) (lf 139654621749430)))) (node (node (node (node (lf 1335431) (lf 141304224653533) (lf 1335431) (lf 1335431)) (node (lf 1026919682631049348) (lf 16643981317) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 69823216705567) (lf 68725987057741)) (node (node (lf 1187977) (lf 3211535) (lf 1187977) (lf 1187977)) (node (lf 1433647) (lf 15704342545) (lf 1433647) (lf 1433647)) (lf 43435608825923) (lf 1876069)) (node (node (lf 84626873552489231146975240) (lf 3522881) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 101716973740181) (lf 116561655005256) (lf 101716973740181) (lf 101716973740181)) (lf 14027432139) (lf 62129722712165)) (node (node (lf 4228112411) (lf 3457393) (lf 4228112411) (lf 4228112411)) (node (lf 11584834534455804051498) (lf 139654620758136) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 121510330671253) (lf 140203773485263))) (node (node (node (lf 73735) (lf 1720444884026638398) (lf 73735) (lf 73735)) (node (lf 3825524773) (lf 12482723847) (lf 3825524773) (lf 3825524773)) (lf 4228358201) (lf 1135028616360984732)) (node (node (lf 12013723795) (lf 3195163) (lf 12013723795) (lf 12013723795)) (node (lf 12819226795) (lf 119856968712216) (lf 12819226795) (lf 12819226795)) (lf 5436416069) (lf 1062977070778040516)) (node (node (lf 50031738724379) (lf 3211601) (lf 50031738724379) (lf 50031738724379)) (node (lf 11437233557518980268054) (lf 128657088397396) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 5302214727) (lf 110016382146554406048989228)) (node (node (lf 1318945) (lf 3539321) (lf 1318945) (lf 1318945)) (lf 855787295844221082) (lf 5839167561) (lf 1657386792527724592))) (node (node (node (lf 368669) (lf 141304359002361) (lf 368669) (lf 368669)) (node (lf 96218878664867) (lf 15704342535) (lf 96218878664867) (lf 96218878664867)) (lf 97322144410151951708749891) (lf 105784551419033653416149022)) (node (node (lf 117108525670547) (lf 3244331) (lf 117108525670547) (lf 117108525670547)) (node (lf 131953275027600) (lf 125356405981236) (lf 131953275027600) (lf 131953275027600)) (lf 1663051) (lf 136905372803273)) (node (node (lf 120409073868947) (lf 3277149) (lf 120409073868947) (lf 120409073868947)) (node (lf 1515577) (lf 14630568026) (lf 1515577) (lf 1515577)) (lf 1712209) (lf 139104396091565)) (node (node (lf 2886000675) (lf 3539327) (lf 2886000675) (lf 2886000675)) (lf 8389107765) (lf 8120967193) (lf 9445818463007429755056))) (node (node (node (lf 9961593105864873607174) (lf 3350935) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315234859) (lf 12482723857) (lf 7315234859) (lf 7315234859)) (lf 112713432342723) (lf 12986944728738600452128)) (node (node (lf 47832447049751) (lf 3473719) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550856883) (lf 131953610063926) (lf 12550856883) (lf 12550856883)) (lf 129207314768067) (lf 131407546245347)) (node (node (lf 10537361557) (lf 3457383) (lf 10537361557) (lf 10537361557)) (node (lf 991289) (lf 136354743648356) (lf 991289) (lf 991289)) (lf 5704933395) (lf 62129856897071)) (node (node (lf 3557072931) (lf 14227767301) (lf 3557072931) (lf 3557072931)) (lf 1135011022429847708) (lf 122610245001371) (lf 141303956299961)))) (node (node (node (node (lf 1597603) (lf 140754468831452) (lf 1597603) (lf 1597603)) (node (lf 3691372583) (lf 17046683653) (lf 3691372583) (lf 3691372583)) (lf 105015911309471) (lf 105180088500219139439820828)) (node (node (lf 1204243) (lf 3326223) (lf 1204243) (lf 1204243)) (node (lf 7449485359) (lf 16643981329) (lf 7449485359) (lf 7449485359)) (lf 56630687883331) (lf 1603336999258325028)) (node (node (lf 101715094446217) (lf 3195205) (lf 101715094446217) (lf 101715094446217)) (node (lf 101716973625493) (lf 125357748158536) (lf 101716973625493) (lf 101716973625493)) (lf 14027432133) (lf 68726792478821)) (node (node (lf 86441664369572614550798358) (lf 3391859) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11584834533905444192282) (lf 14295793812) (lf 1080995317913600174))) (node (node (node (lf 1122439) (lf 141304358887647) (lf 1122439) (lf 1122439)) (node (lf 1333096279248781348) (lf 14227767303) (lf 1333096279248781348) (lf 1333096279248781348)) (lf 1441185969646010400) (lf 69825498701915)) (node (node (lf 29138736029715) (lf 3522847) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040583343) (lf 128653061865496) (lf 16040583343) (lf 16040583343)) (lf 128107132035271) (lf 1062977070777794724)) (node (node (lf 50031738707987) (lf 3424597) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015777091735) (lf 139652204838996) (lf 105015777091735) (lf 105015777091735)) (lf 7449862223) (lf 139104396091627)) (node (node (lf 2214830105) (lf 3391869) (lf 2214830105) (lf 2214830105)) (lf 1548349) (lf 8120967255) (lf 132507192074417))) (node (node (node (lf 1286289) (lf 141304291885304) (lf 1286289) (lf 1286289)) (node (lf 129204227498147) (lf 16643981319) (lf 129204227498147) (lf 129204227498147)) (lf 13624729795) (lf 122610177917086)) (node (node (lf 117110136316053) (lf 3457325) (lf 117110136316053) (lf 117110136316053)) (node (lf 3557187619) (lf 136351522422836) (lf 3557187619) (lf 3557187619)) (lf 58829979639883) (lf 136355080077512)) (node (node (lf 981886983818403986) (lf 3408225) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 66524279136309) (lf 138553095848026) (lf 66524279136309) (lf 66524279136309)) (lf 62128917192777) (lf 9298240007368016167084)) (node (node (lf 6644129827) (lf 1089553) (lf 6644129827) (lf 6644129827)) (lf 68723570810909) (lf 52233044189211) (lf 203416228479026))) (node (node (node (lf 1302663) (lf 3547567) (lf 1302663) (lf 1302663)) (node (lf 7315365933) (lf 14227767313) (lf 7315365933) (lf 7315365933)) (lf 125907840311491) (lf 6778806339)) (node (node (lf 100615582834835) (lf 3440955) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550824083) (lf 109963645616186) (lf 12550824083) (lf 12550824083)) (lf 1053962173398212802) (lf 130307900334251)) (node (node (lf 12684894365) (lf 3391851) (lf 12684894365) (lf 12684894365)) (node (lf 136901614297241) (lf 16107044966) (lf 136901614297241) (lf 136901614297241)) (lf 6107586627) (lf 61030076833839)) (node (node (lf 3557138469) (lf 14630469637) (lf 3557138469) (lf 3557138469)) (lf 4228341807) (lf 120960977551514) (lf 1153058410315186360)))) (node (node (node (node (lf 172037) (lf 1153060608667254972) (lf 172037) (lf 172037)) (node (lf 56628540137507) (lf 1105937) (lf 56628540137507) (lf 56628540137507)) (lf 140200551833775) (lf 139103053766861)) (node (node (lf 1812127763) (lf 3178773) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 17046683665) (lf 4228243495) (lf 4228243495)) (lf 109964519030918) (lf 128108474425541)) (node (node (lf 828746454143238280) (lf 3227975) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 828761849185206420) (lf 136352864600136) (lf 828761849185206420) (lf 828761849185206420)) (lf 15906480325) (lf 68726792478765)) (node (node (lf 14966595743) (lf 3539315) (lf 14966595743) (lf 14966595743)) (lf 103916399648939) (lf 6376054855) (lf 62129856946257))) (node (node (node (lf 1122313) (lf 140204310388927) (lf 1122313) (lf 1122313)) (node (lf 1333096279248764936) (lf 14630469639) (lf 1333096279248764936) (lf 1333096279248764936)) (lf 1597507) (lf 69825498701855)) (node (node (lf 46732801155093) (lf 3211559) (lf 46732801155093) (lf 46732801155093)) (node (lf 7583703087) (lf 139648178307096) (lf 7583703087) (lf 7583703087)) (lf 114912455598217) (lf 1612349146651181126)) (node (node (lf 102815008792731) (lf 3473751) (lf 102815008792731) (lf 102815008792731)) (node (lf 135802102669463) (lf 835670) (lf 135802102669463) (lf 135802102669463)) (lf 16040730831) (lf 130307900350669)) (node (node (lf 88521357631641) (lf 3506557) (lf 88521357631641) (lf 88521357631641)) (lf 8389107771) (lf 8120885273) (lf 141303419347153))) (node (node (node (lf 1679517) (lf 3162371) (lf 1679517) (lf 1679517)) (node (lf 129205167055019) (lf 17046683655) (lf 129205167055019) (lf 129205167055019)) (lf 1613893) (lf 53332690051153)) (node (node (lf 7822230220957683957892) (lf 3391797) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3691405331) (lf 109963377180726) (lf 3691405331) (lf 3691405331)) (lf 120410416455883) (lf 61030211084331)) (node (node (lf 4093878299) (lf 3375461) (lf 4093878299) (lf 4093878299)) (node (lf 3825655833) (lf 15704342624) (lf 3825655833) (lf 3825655833)) (lf 132505178579145) (lf 9298240007367613317292)) (node (node (lf 15235063971) (lf 12080021509) (lf 15235063971) (lf 15235063971)) (lf 139100906021045) (lf 12765570287955625001034) (lf 16510632114))) (node (node (node (lf 1695903) (lf 3227913) (lf 1695903) (lf 1695903)) (node (lf 12684992683) (lf 14630469649) (lf 12684992683) (lf 12684992683)) (lf 125908377215173) (lf 6913024035)) (node (node (lf 819738705199775878) (lf 3309885) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 33538661834789) (lf 12483035194) (lf 33538661834789) (lf 33538661834789)) (lf 6241755211) (lf 131407411765419)) (node (node (lf 14832607389) (lf 3195245) (lf 14832607389) (lf 14832607389)) (node (lf 136351858475160) (lf 131957099724906) (lf 136351858475160) (lf 136351858475160)) (lf 6241820755) (lf 69826438291503)) (node (node (lf 88255274414894044026257412) (lf 15301640197) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 4228309023) (lf 53332555817037) (lf 2072701))))))
set_option maxRecDepth 524288 in
private def p2465411 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x209a665c871186f26943f5423986f21fe211ac23506c608e24b0c8030b43317c4da4239846a0d3c66589db13be08e461b8d1113e508e64ef8235141e27cc1a787fb1996276c07089d513a2008400e801b06b2278c6438c430422168450582c90472230c438896119e227ac023811f01ae16bc4f74cf18d9a33c22d0cccb13b603844ea89d100361b3c0238121023e05d40ce81c0846b283c11a85a113be008400f8d0d0fc63402689c785183d34363fc8ccb13b616844ef8021003e0ddc680c9e305a60c1c46f88711186008400e8d1299931c343d54235941e27cc11a89fa98ef26ec401432990f2270c6664235865216d44f5823513c61f8c3fd86cf0d9a282c4ff8a0319ba33246864c419372230a11ac5a113be008400f82d3060e237446f887910e2270c46189071a3608d450b43298b42277c66589db0042007c1bb89e305a60c1c46f88711186241c11a8a170802310463b4235804200744298a0b059208d4194884f1a0210d268dc63b1a293466632830a9a2f27144af4d15880220a265cc9a9127924e64e289388b4327cc66589db06f203842d08a170fc227ec3fd85b513d632e450182110436310c4f145a193e6332c4ed837901c216844f187e318861fec10889fb197216d44f545a193e61684010801d080220a44e188791182344e620823a9a2327bc2d689fa9a1b008400e8d0c986f1f6c4ea801b01ae30dc18e8d0f850e0c7a686c2c9047d33b661c895e99731b3465c8a0319da27fa685c893130a2402684c67b1a0f125435f4d058d061f7a681c0d1029e02ca680c3cf142532ee2958cba99ff163c1904cfd92a6225e037886f112d33ee3f187f899f30f141c84cf78ae218cc2f04cf58fba1c12679c14f0bf133c65018cdd13fd33be1ba87fa9997332c4f94ced99923372675c14f076933a63a48062919321dc4644ce78efa2092672c9a91189338e62f895e99c333644034cdf92be1a5a66ec0230042315266dc47f0d5d32c63a68cb099b32eb44704cd78ed6335633986be99a719cc3614cd18ce61dac3604ccf85de10641d74ccd8c7620a2665c5b913f5332665988c292ab209462f8954998f0acc0414cc5920e10da661c6c90fe933061ba87f8997f32dc4834cbd8b1a27ba65dc52d104932e6010801d047531a663487ea996f26e446f4cb5993e2092659c9b912c132c63a78062995f2f2c4604cad9896209a655c76b104d32a664f8828994f1dcc3634ca588f61642651c8e9138a2412650c873134d22b64d888ac993f270c43c89a30fd5327643989a70fd5326e4148537104d223e037813b111e22be4d988ae99331c846194c979926237264acc611051324e43c89c3105132461ef83ae991f0c6435a4c8d938621e44c487a6991726ac4b786c0991312040314c878fc60b9c1ba8346918f0efc403487590ea231a642c7d711ba27144ca4c8389da17e2640c75300c531fe4d28c7d937226da63dc60118f321c44db880698ef008400f82d3060e0cac63acbcb11b931ce4b086c118e321c44b54c6f8c6e20a2636c8791386209a635c30711cf21dc4734c69934a26e446f830698cf1a5c632c96511c5318e4138c619346317e4e289c298bb30e44d14c5b934e26a44c64c598fba0c6a62bc601100d3156339869698a70e3c479c87911e53146010801f060d313e23f84cc989b1cf440c4c4b9352272248fc9a1123d312633d87d6988f123435f4c458bf6177a602cc0511bd310e17387e306ea0d22620c21b140530fe45988d1930a234261ec2d5078a0c0a61dc2d306a6086c18386c311ba30e64e28968986f1f6c2ca8597063a05fc61ac51d00c530ce3398694986305fc31685130a421c22609c5131825041e16989c3139221e443988dd120a23b41828437020e0cb2617c291049530b649289b1122930ae35986b10a3e1d2c0314c218a923082614c2610e15309e33a870f0dd1309633a87170dcd308e4da8975938a25d2610c2b70105307e3f088531089307633a86ec983714541408062981f1a146074c198a2a17da60bc23712d230564e288c09827145440b4c11874217ca607c6870031303634387de98171e2c604c8511089301e4b08c0593722692601c0ef01da2ed2600c32b0d822ffe477896f932225ba5fec1ed0d692fee0bf83ae97f30ebc5fbc1ab0be52fd60a785f292cb21d44b24bf381ce0cb25f8c21b06552fbe37b87de97db0ebc3ed884697d71f643814be984121ad25e3c879178d2f4600581fd17a12f9e30f806297cb0f8c5e24be385ea0bdc00c4be18e0a1c2c145851500c52f7e3f0884f1091220e447886580aa21944414bdd8ec62d725edc7630d812f6643080bb10bf217c0054bd78d1213bc3844bd58d121a2c00c4bd380162f4602a885f136222025e7c32b179b268c5e5c9c511d12f2644689b112592f1e4b486be978b1d143a18062978713b45e0c6510be12efe2058826977b1c845ddc3cf10092ee62338b14976f1274274845c976b087c1108bb3801601bc43189b3111d2ec6447806e975f200c5d6c87313752eae22a84530e052ea623c8596974f035c2cb4ba59732164423f8ba397462cec2e58b10974716dc2dd8b1497432b7c2dd8ae2973f0d3c18d8b9d86ba0d9c5604b9b967a16dc5ad4b99972a2e5c59285b716512e5e2e185b116752e565998b450b5a2d8a5c9c027015205bc0a8807100c5) (ReplayFast.packedGroup 6 0x15c02d87471bbe1a0c7288a99150a18a42e58a751ca71b2c66d4e518e8e025404988550d921f3a6efc747012a024c03980750f3621443e78a850d921b2c6ef8a989c9f1a0c3cb4e4d87f6209a725c49519a939263878d909c8f1cf43cb4d3d8fa60caa662c32d18060caa448c89100dd303e3a38d8c92b725744ad487180b6015c438862c90e71c444014871953a34f420c8a6d106a30542fd8a2100b6015c4ec862f10e21f7c1688be305d20e9c53485f9079e0d442298e47100d21c669e841914da20e41f98c1510e2307c72148718fba015c02d862f150a2a7460a85fb144201644ec8a9510ba21cc5ea8683029e2a242fc87210e020ecc1db83f1101a38dc4db8a6510e20d6c0dd8cc490e730542fd807500b621cc43cc015029e363a439c671144227645468873181e2a22439ca910ec61c4404a808f100626d44db89bb10f221c443989691316258c35f87a50d2612342ab845f1c8b131453a4d3d982a01d4039805b00ae34f4721884f10a61f84426862d0c5e1e5c54e8c150bf6288402d805913b239141d682d105de2f8c1748a6d1c6629a41a8870d0ebe0f3c23c880d1c8f26ec43988e11c720c12722ca2113b21bf437987df1c662f8a721ce21153139062db8a7c9c7f186c5cc4e3d98461ba271cc0b50b2d38ce2778bd7075617e269ec05900ae204c69e82e907e134f6409805900ae34f41f84df78e421a4a69ec813182a01d402d80570c5a34f442987e1109a1f7c6fb8015029e17e41da86ff09e537de03a8073144227645ea87969a7b34f45368813153a0edc54c835d0bf6386a69ec813150a2a741db8c150bf61f9442687df0ec238cc54c8807136a21e44b48d3d06e637da69eca8d0ce234f41a24e3380ea01cc51089d910a6321c3cb86fd17aa02b41da4c159b4229f47108a99182a38dc7198a64982b38e45368e1d182a016c02c805714d20fc471e8a71199e17ac3164e3d982a2a741e78e3914da388454c8a7d0bf6231c16a89bb10e623845428091011e16e45328377024602d471dc363060938e66d08e211532305454e8a7d0bf62a142dc85b514ca29d471b8a69079e0b4c1a88807137621cc4708303060a02d42cb847f03f62a2271bc091011e0de47034e3594fa38ce2dc8a849c6317ec4034e2f878a201a710ce2114f938b61b387ea9c5720f43814e298b6e2a62713c871136e34da627c095011e313a712c96910f226d44014e2395221e143e54e218b6e2a1270fc785151a19ec5484c159b4201d4038861b0cad26563eb823b182a265270ec07500e2196a4d3c7eb0e42269a70dcc9d100d38663398d5e9c2f0f3c7024e15987226d2709c80703f638464e088e70605383e3d28e0d9386382e4e289889c130ba41d74e0781ae048a702c5a1100d380e4018e018b4220926ffc9a70fd5327664e89ba9bfb1b3c2e68a7492af31f44ab4dfb8b1e13126fcc7630cf61afa6fbc5cf14c930a63458c289beb12142cb4df385a60c0a6ccc48d1b3137c605a8de49bdb0fcc6f687a691d323a44b4832b0d8237be1f98ded8ec2211a6f5c0d1064137a61be80d706fd379e0dd8a649bcb117c2cb4de39b5a1f7a6f0c1fb1865345e68b88e89bbf172c53a4ddd8dfa0ed26edc5c114e937665388a6d05de0eba6ebc79b0f9137563b088249ba71dac4124dd192da21cc6e7c9c9104937366d988249b971e643814dc98e1a1a4a6e3c0bf060d37163668a890ce6370e10d86c09b83086c3eb86c118e331c44cb4dbf880234546dec32b1b772724476c9a911d936e63608db7939236d64d4896c9b671dac5464db187720e426aacd550656265c4dc88ea9b5f21e44ca87d69b5b004c00a868c9b570edc4034da983f60c2a6d3c45f1b4b07ec62a4da3859208f26d0ca7d14f2367e2d68a8499831f8c6604d9d80e601c41ef8cc10845366e16487a69b331d8435f4d978eca20926cac9c511b9364e60386949b2319d434a4d8f89e617e2637c3fb18dd363642888189b17214440b4d898d1a1f7a6c3c9cf121f10dc43bc877121d36164e188791b07257c34a4d81892a35fe3b986be9afb1d946bc4d7b937621cc4b186949af318ec4124d77975a35626bac22d0f4d2eb65d689629ae70dd4173831a9ae3155c3d24d6f8aae1eba6b6c4950d8535ae3b986c09ad311943494d678ae6217a6b2c0e71ac70fd41964d618c1a200a6afc21b0d85357617582ed0031356e33a871908d21a4a6acc7171009355e3f087de9aab0b6c3eb4d53876e0c6a6a8c6751a9f1c3c34948639366218a6a6c1bb0879220e441806e90df235426d886f12552f1e24a85570f4a2f1c4c44d4b85a60cb26a4c6ed0dd2140426d4d478e2e2eea6a2c7731a01350e0da83ff0875350605e83049a7f0ee421b4d3d84221b0269dc367175f0b541dc83029103220402a49a7975e269a430c7731519217e430885e9a731c5c4014d37879e201a69ac0bf060934ce2338d318d262ebc4b14243848609242f085df025e04dc26c84d517a534be632869490570fec4154925936224921f6c4530a2212221f5c3ed00ba0faa19dc1d906760c7a696c81b103218946584d2b8ce62de2694c51b0a2e1aba693cc1309e1349628e8482988314742444be78c422f9a46fcc4111bd348e4d587ea9a43163c2664d1f8512018a665cccb11bd34762058ccc9a23281c38b89fe9a1b0a1c0314d018802)) (q (ReplayFast.packedGroup 6 0x19fc3604ed98ee620925e4cbc900dd3b5e12c83b09dab09841d64ed385d20eb2768c45f0d2d3b3e3888b2e9d9712347654ecd964a16fc5554ecb8a9e1312764c7211d81382e3d289699c1625a2763cb0f0b6a2ca2762c5b916513b0e2b88b269d831e9c75fc8051d7b31f44c54ebb88fa1aba674c3b5075a05c45f047578e9633a23aac75500c21d5a75cc6950d3619dc2354eb79c2a1b024b6c9a912da1b0275ac2db08160e42759c05f00ba1d62213c61b103610962f985f1051605c460980628697109c03e842486870d2c3ed83429d6319344144eaf8d8a32b6656896c9d5b2d845b38aff1d570b241fd84349d530ac41324c05980a0c0a753c6250c46018a752c05f00c20fa2751c1ab08513a862ab87630e221e9262ec7eb18ba1b0a74fc31f063605ec06e4e9d877e2c1274dc51b0ac13a661ac82db1d2f0fd41954e95932e1f5a600c21b18013a4e1ac8be384362f8c35f4cc78076331a748c78d0836211a747c0270056165a746c6c90d6d3a2e16a82d315b93a060fd8e811bc13a2652c80829d0f1f845a24e838ce619d45ba4c71892a1f5c63886be911b26c44464e8198ca0c0a73fc45309e539f635f8ced0d2539a6013817b1961399e013802b0b3139660bd85949c9f217442240f180de03c444989851151368616a83029b2b10641a64be397fe0caa438c84f1cf9043608688710c3636825eac7e110a61fd2438c871152a29f47408a851c9e258e3678d9490e304347408a85153a29f45468c1500e601c402c89d91442016c3ce8e830ec21d8c3b58e7f15222a843f08871109a29c41f98423077e39a44dd89bd136e26a44c889b912c625b44c789071cce3a1c544875f0ce62f8c72c87dd17aa165c05383491c8a08443614e8780e601644ec8a21189e1a0c53a8be30aae1c34742c2c90f5d3a0e53e8a851c9e17ec53e8a8d153a3a046278a890ce61c847418e4508be34c2741ca9d0e422a3433985fb1c4b389435f4e45812a023c24684951c89396622f8e59151237de3398df69cd317ec53e8a9d1d022a1473488030e4239645444e699cd2200c3908a890d9a393a734c80310e61c343908e6915213a0602b805b0c5d39fe3b0876b154239f63f088449abb27645108d5c926f26a449b4e7b9af6200a73cc9a912c522ae4d488aa9cef0dec3fd4e758e0217e2735c2d31a6e0d447354e7383be1a32738c6c90ff539be3908e2519ad248e4d489229cdb19ec3b98dc29cd726ec476832c91e324444784e6995121a0c3574be38fbe1c0c38284ef03ce2f8a732c6710d7d395e00a80ad1b1d390638083b49c3f02c40a84dfd85ce1f7a6fac7211005377e17787de9b3b0fcc413410d80ae016c3148a85021a390454c4d95812a023c51080750996133423884a298970be43ef493d812a024c3b087730f961cdc54848e987be108a086ce651bbe2a2460a805900ae24f40868aa10fc221243fc87f5108a0d3c6258e1f0f622a3440c83b71b3a0fa4534841903f629b4169821b060636544744c4b80e601d43f0884510921fe43fa8797151a2a543b0834f07e6016402b89d900b6312c38688191cae0edc6ce868907d229a47338419121229b44d482d311c225b41828dc5016a37d2625ca8d152a1f843fa8a890daa312c4d4898d1b35312e4b1896d1bc229a46608dc514d92fbe731890a821b39945428a810c6e24f46ef8a89021a2a545f78a8d0ce620944e489a912da370c53687e30ff21f8c1bb87f51bfa29925f7c09501261d843e58737151a1dcc54849c38fae20946258998821b2a0431b8a8917de0edc0868a6d080234544e489c3135227144b689051cce1ff453e8a8d0b6a1dac6e28a749ccf0d3c462c2c9086904363f18cc10ff229a41a7837714ca06ec16481fb087a24244d488c511c208fc086830a97df1e74540863700b2016c40c870d0eb2399c1f9840107f629b453887e305de2fbc1d64e67951a1dac4148de7939637664c8898f1b3524f649e8a7c9a43335c6db8828927b399c7328a851502213c550863710aa2a5440980950122023c2fd85711cd227244e389c3135226e44e2893d128a24142f081251bb216d453a8de7091a16ac07085b914ca048408d87f31a41379e04a8091011e1314265858f059210ec3f981231bcd39a654086371b99399e7328a851502213c550863710aa2a546ef8a7d1cce393c1a780950122023c262858f02460db45324e6795121234546876b1ba2335a732c05700b618b271bca651c6e29a2730c48d19ae2a3264ecc9d118d39761748d049bbf015c02d8ddf0c59313e3668c4e9ca31dac54a4e478d421f7a6ecc3f308020fec6ec4ddf9c86377c5408c151ca22a547238a911cba39843668a75151a1d8c54285571cce211454a86cd14ea155c7324e67909e39965508637104a0b244e587ad1cc726444c74e6180ae016c54286291cc2396453e4e61950a025404784cd14ea397e2da8a7c9cbb377c7238a911ca22a5454087e10fc62a845468a6d14fa1d9433d86431b2e272472dc9a912da370a72cc47f1c9f16d453a4e4780e601644ec807500b61cf434187050e0613c400b845304c61abc5f482e907be1f7c3f688189bbf305403980751bbe393c7108a991c8e395c3cc4be397c6098a72bc05900ae213c3f08819109236741f483990fbd391e03980751c8d393e03980751c9d395617687de9bbf) (ReplayFast.packedGroup 6 0x17345914f5396e62df470c8af49ea301f43cc4f4f8a961e6403e865a9e9b1a2c32cc2eb0fbd195632c807f0ca93d2e03d80770cb53d263da87bb0e053d1e34487de9e8b06a407e4f439e8217467a185cb0ba22ac27a1cb150b9e2aa27a0cb631576173458f4f3f88f6131279ec471098929667848a589e7706a40814bdd97ba2d7a79cc2eb0fbe077c18d4f37863a0c8c175820a9e6b023c0234f3386da0d645524f318e221c845b54f2f96b6173c5594f2d95d228a45604f099e122cec2df8ab09e531a243458018936326c479488029e5730543168590982b165c0be8590942b305430c8a149e5320141e28acd0c022b2a784c5b70b9e2ab274dc0d702393a564c885b7133d39f648186011321298622984751469284600982ed1421297671788030e422b3a52ccb63168a16e455d4a55959a2b242db8ad694a30f143908a29149b33644024a4985f200e401d8342948b017c0a84a418ce628f610d8a3992221b0c2d4c5a9065d28d638189d30ebd28c635a89c583b62712516caa306ee2b02514c1fb1879289638189d30ebe288628f85210b35287e5748377156528562f4861d13a6018a508c0d1141b0c7c18e82870415282627784e70bd228062428590936326c440149ed85aa0d8c4f4c1fb060527961fa83590869278656f82f105e625424eec68308f22766277845c93af1b343fd49d38e060a0438549d183760db421e49c584fa08224dcc2db07ea0d6410d832b1367328c21a49b195fe180457e49a986b2086c11e85b9003926860fc8c3292b319bc4ac87ae8033283400c499f93ea26c24cec9f11351266e4f289a0933328544cf499193fa26724c2ca11133525fe50c899892bb28244c8495193da26124a5c9e112fd25164ee895c928728144a849419402252a49ac9e91289240e4fc8942810727644a0403793ae24d2012c025006d00b64e9802c8037006c4814047804a011a022c02500890076043802f003900460088082801f003c041400d801a020a00cca55003126c651e8018935328e400c49a1945a00624cfca5d0031267652280189337296400c499994c200624c8ca510031261651a801892ff28a400c495d944a00624a8ca4d0031252e5248018928b28c400c4943948200624a0ca21003124d650f801880f301e400c407780ee006201ec03d003100ee01d8018806f00dc00c402d805a0062481c9d1003101ee03d8018807300e400c405592060152005c9030015235648188d480df2544037486b92a221aa443c985110d21b64c2886c90d32614434457b934215ea433c9a110cd229e4d088a691472684451487f934221fa44cc9b31131249e4d9897e922726cc49348cd9366233245ec9b3117922864d988a0919726c4465489d93522272227c9a9089d24464dc8e94814b26e405248fb9372251247ac9b911e9222e4e2888a91b727144a141979222065a46cc91111f522564ae88949127257444948d792ba252a45bc95d128109e64c882788faf267c3eb48b5933a1f5a44ec9990fad226e4cd87d68af724d42bd444f9226113a172c8db05c9226646c82e484f3235c13c4197916e065a44ac8b5032d029644d80a491272274052488b91320292037c89500dd221e449806e80ab222c02a4885910a0152436c88700a9002e436800a90d721ac005486990d2002a433c8670015041e1aa81069cf71c8473d4de38ce639f2601c03118052ed60198bb49a4b02c46f14ba58fd22e9262ec67318b9329e3418f0886770bc419d4c918ec63422620c67b194d15661748c9081e700c407941bd811206f2062c01f018907fe01081fe844700cc111449b806a126a236c02308d911ae011846a808702342ac401d803a010a2adc08d0ab5030e00f80c2985f025474d402b805634922b3c02b1881159604a8564894700f4251449f807a127a250c03d0941121e0158486808f00dc0234563812a159a2b0c0950ac1036e04a8562804f009c06d40dd804e037206fc02701bd0b3604982cc859f024c16741c38122070a022c0370089071604881c4984309b46174483807a308207ec03901f9040601c810081ff00e407f422b807608aa081c0390205083e0158482805300a410741c181220702114c03b0451089e01d8226891300ac244448580561212245c02b0915082e014820a841b00a410642098052082273fc5111cfd0fb601583ec9e4f1a0c39f86b09e4b06ec1b284369e4705fc3178f2180c20fc278fc4ed0be13c7627687089e3716d45874c499c1a209a4cbc9b9132e312278cc4ed0e053c5e3e3853f0f9d129e25387a49e2b33345924f1389da1532788c35517e525ee4c8897a9e1f1be42fb4f0d860623864d488e092ef26e44bb4f0b8fc2211a784c73f0e0614443574f07834a0eba782c7390e76018a781cbc510313c0612c83ac911b22340374eff8502099277ec6111df70f5c4034ef985460a841954411882218fc414488980aa25444444ef78e1a1ad277ac71110093bce58785cb16513bc63008b26931f155c7078d7892b3263c4c889589d7f3afc3d24eef9b2e3bb62d088729a17342c037486390c6002a775c60110e533d667a83ac92330154235888513422462774c76b1af1245e4d989169dcf1c3c5974ee58a9e123426541e383c607841d64ee38c02200a770c5a1100926de4dc89b710093b7e13e83ac9dbb0ab41da4edb843e))) (q (q (ReplayFast.packedGroup 6 0xfec1dc906aa0e707ec6658da0a0e307ec34d506f93922384832c305016a1652804c26d0ba640245c890650c762d1a832c3631ede401e4e78877138e23d44e488e105aa0fec1dc9006a0130e0c8048aa1084e2cda804d065201218ec592506d853a223a835c305072210d479284370136056c15e80c511462242212c81b084a205a804c2d50ba60fec1dc8363201220a2834c09b200941961c19065084d419e2a18e7ea0cb186c40d881705160e0c02b83e8a0bb41741c844278c36206c40b828b1cce109c831817b00c6304c2fb80a91ec9418e30d8594a0c3086c6df505f8cfa19fc5d94c9f86d6327a82ec8d9139d416e364905996ba1dac5b050578b8a2afa1e0c2d5078141562e28aae98eb31d44f650538ada15bc42f50518af2219a827c3fb19530dbc654504d8e6201544c1504b86de1faa824c24d11a22292823ca8b1496220a822c1fb2079410e2e68abea0831fac81e89a4a07f27444f28abf06ee2bd281eccb3196e1a5c6f88306a0771a0481cc577122140de10c8215176540d635986af051208221e0c3c1206707dc181503185922742815c73d20563a9c40b502f8af215dc09a8bb2a05b2dfc2ab8b1aa0571d4c3418819050e09fc35a87050e1211e42a28d2699f7249444049f98d9240442ab8b7684db33ec1368fc1173227e4814cb67204f2d24812c5ad166d408e47b89472017090c1c749f99f3227e45928b3915922cec2b582d52046407c8058b40a0471b347efc5c1162127e67ef89f9158e40862d68acc93f3407c7cc82d5204215a42d689f8a0432c9c5968b2f0ae2270a80fc6830e7a205c40c86af0a3a40760bf86289fbf1b3468fcd1f165216bc58a4d1f8b5a3c6a136ccfb1f323f7c1368b6515b22d1c5c885b516421b348068af31a3e2dea80dcccd1e4a405e43b89ce9a3f3d6420583530436405a136c26d14322d9c5508b490b6a347c59150198d061cf4358881710320a1c753426d9f320e0c1368acd159216d42dc8ac515461b343fe8ad1069e0ddc516821b1ebe0fec80bcdbb1f2d404e15e888284db3e641c182d504da2d2c59d857107f60ee41b188291392273c470889d10ee36843388ead03da403e3a38a818d921ac24fccb5f13862d72136c2d51f3209b47b789c9139e2384476887707f60ee41b184351b420b24116900e84db16d42dc826d13f22a045898d1f88fe1b343fa87d90d661abc60a87511a3d09b616a857d0ae20fec1dc8ccd1392271c4e788e111da227447a8877071e0e440eb812f026e404c80b87fd069e10d4182829104da031445288d10cf6093280bc6c90d9a2c7480ac2c906c610d2809c3b905aa40443fe87f5069e1f8c21a8da115d608b419550118d9a2c62807cb4306561b24571900d8fc61fd2805c9c3167d40264e489c7139e238447a8877200f0c141c88f25086e056c04d8185200b04ec06288a31161400e205832c938719ec3b989c29fbf29547ef9001971e3ffe5b38ffd8b6e2d227fdc47f16453fe65918ff3859235ba7f1c67b16f93f7e7cc8fdf168a0dac64f8f6e9fbf3e647f98f6f139232847fb8fe31fbd3fde7168b629fc716dc4e788771fc623d465b82d50afa283c52b83fb06c60ee4792830507220e3c6d08435025e04dc0e481f7057a031444f88cb10be1a041264ff588f211727f9c2d51fc624442b88b4b1fbf16dc5aa4cfb9f323f7c5ad8acf16e60b545cd8b6f1ede27244e788e111da21dc1fd836307723c946d08435045a0cac5748a1f19f53fc65b5867b16d13f865b5877316d13f7e7f08fde9fdf2d945c68fe98b6e2d1a7efcf991fbe3fa27f6c69517621c644324fdf9fbe2952206c40f081a220a7f5c77316f13f7e7ef8f99192e16dc5c74fdf9f323f7a7f0cf991fc23fa65a48c9715913f867f08b59192e2b2a7f3c0c510d222927f0c5711fc22b342dc8aa315a219cc7ee8adb15823f967b782db1f4d3f862b88fe09fc7271c7b74fe185aa325c4f688dd1b5e19cc5be4fdf992e2d9a7eec7e306ee1fe27edc77315a13f6609b8bd29faf228c4424fd596b62cf43198b4c9fa72a04008800d001e240a7e8cfad16553f3e6d788dd13d93f3616489b89f9719cc5684fc985aa24427e3c5ad16953f162d68b5a9f871f844244fc1966a3efe5b28fbd8b5a2d1a7ddc8db12ea090c3744fb995fe2be47dbc5ad15f53ed67cf81389f670ddc3fb4fb1958e3ebe56685ad15913eb65ad85ad16793eae45388909f530bc41134fa79222271a7d2c67316b93e8e2d68b389253219c4944fa1959618cc5644c9787f6325c4f64f9f915e2ec27cecb9d0fd527b61dc89ec9f333e647cd8b4b0c862cea7cdc6370c762ce27cccb67169218cc5ac4f9785b60caa7cac2530e0d3e4e5b1860116a93e4629e854709953e3e1308ce89f1b15542a988829f170d841b88aa49f132bb438b8ae89f0f2d9c3008b589f0b0ac415a81ea9f07098478287049f033c143814f7f8102150c7bec70b13a6098a7bdc5470a8611727bcc07700f6195a7bbc1a902013dd60dd866e9ee7151c2514d6b8cf635aa7b8cb5f0c022d427afcf5f1edf0fec4144f639ec63db65c2871716e53dae7ac8aef1b2e2bb27b4cb8517162df47b3c7630dcd3d960d281509ec72e147ad8b729ec33a0c38b86929ebf345456e4f5d92ba25047adc6750d253cc67988b7f0e2e2db27acc40b10513d5e55f8b671eab) (ReplayFast.packedGroup 6 0x41b67ee90a4929f2cdc1e28e2f129e238c4b285fb20da2cda629cabf0bf6314c7aa506d98a63fee5918da58b6a2d22629c59108be435c5b98da516f9253e2fd894e8b972cdc16a83c520e62dcc62989bb11c20c1405a85cb1ff6165a629c3c520e62dcc59b8e2f0bf6172c86b8b22929f0b548324003a18e174c136800307f60d8c447ca8313f6290c16a83c511a226ec4da88e111e6317c1828391104e20a464d815d0136434c0c8888e91a30b541e28e2f100a1434629861702c205a41c8830511c223da30bc61710da253a372cccb0609000e863826d07f60d8c001457b801e2612001d0e70ba60b541e2908520de26ec4da88e111e6317c6288da107820c141c8838f199a209c41481ef01360a7431f813b116222cc45188d1018a09343b986e5113a15ec0018a8b20d941be16a83c51c5e17ec874906f1051421616a83c5210943a632e8e2ea1cf0d8c87350859dfa26ec4da88e111e64212873c5d31e2b401c78a506d8c7a18fc16a83c521ce26ec4da88e111e6317c1828391071e209c05b906ca1cf18f431f82d5078a38bc402860f18a621944448bb11302439c41389c9138e238447a90cb0721439e16a83c50ef60a743b8838f0e5e23dc4708a2898a70b546294fd79fae0312872c6db1ec1438e5d68804a1c31a0c35a4feb9fd62e0286fc63b16891b86370824ca1bb139c2b050db88fe1ada86cc10514b117462e890d788fe164286acda1078243460f78bd2a19b11e42c850cb85aa0f04182886d013622cc09d50c7a18e429e8538b66a18f0b5413683c507f6431c4fd8a83219601ac59d85690c9a434441450cb8ba643341b18a8313f60b541e290d32196209a869c77f16b943362e990cca1a327244e3889d18fa23d47178805071e184c30a86e103ae09bc44488d30499433652189fb15060d8c86650cf85aa26ec4da88e1113a23cc1c8838f03ae1b94126804f03ee04ec05d8308a19b0b541e290c91936432e4e489c711c231f447a908b078238bc1c88613218622b444050c985aa0f14443888d1166432471788050c2618544408c53878209bc62988dca1930b544dd89b511c223cc8618390a18f0b541e2860d1c5e26d44798c5f07220e3c41388290c7e26ec2e983c506c60a7447082d51b420f0418290c303de160c459889d11a21b9412650c581820c22861c2d521160c1405d813a881f25bc44d426d870609b42078a6915b23ebc2138ac6a18318ec56450bf8b8a2a8a85ecad521771dac56850b9903620643a98be6a01f170c5664baf8cf219dc431440f84da0e0c2078b65150a2ebc2138b28975f2d9c5418a4305aa174c1c183fb07720d8c5d7895313da36845ad81ed167615a485c88271392273c44e88770ce2403c75650b9a0b642dc358873d0e8e2f745b050b78d062d7485ac77316bd3ece3f18fb292a70d8c1dc83fb05aa237465b88f318be241c1c8838f104e20a421b8191053a14dc0ad888d112e22e44a981bd0b66193a804cb610eca2d7a207d009081e3ef22b6c56d0ade218a859c6830d6142c60f08262a15f33345a350ad918608da207d009081e09b2855cc4d0e7a1a0c36688170d620a1c5f3440f881e429a84ac3b9212942a62b48b48a14f16b45a450a587ea2bd26c1cdaf1b05428e17882f312fd4286043808b047d426e1c89099824a17ca84bc297054208da207c40f175d3eae1968ef91f5603ca5d7c57d1731281645888b310ce2344340824c881f0d8c84c840f0706425c84d86310c76208c8508baf1212281440d83b7211f198c21b4a05a11e1c3416a862107723a048518a05196142861c1876105aa206440b83b71d4a18846d083e911ba32dc14288f3120e0e4409290a1214710d41648b42a1431f1c3e586cf0ac214e42fc509b881e2ebc4e48f6e9f3f119c34d440f881e07ec7b7863b0c7e423c7cf509780ae016408683e91035423e59e873d0e8e2d0c3b28b409f3f0e0c40c88170c420fa440c8285076e208c31d81fb0ec2423c65b8907086a2cf41648f9f1685423e40c8285076e07dc0f781fb0ec20b542e9908b060a02ec59e8f9f16860b243b28771086a241c47a8391071e30fe09d8c3f04993e7e36487c6881f3e7c207908e9f3f174c84b863d1f3d426684c909b1c99427e33a8b40a13b1b343fa509b93922ebe4708baea133393484c863d0c7e3e7e1fd89c911c2422c0fd85d32136273c43b83b9086e10d404482c91f3e291c3a38a52a1372724470908b138e23d40fb81ef05aa174c40c83b7060a0e441c780bb027622cc45788d1139e21dc4e48db5086e10d404482bd045a2ec41268d6b1495426641289cf10ee4264207908ca133174c41290979392271c47a89cf10ee238484582d518a223b41fd83b9192e3c9421a8da1060a0e441c782c9057a0b0c11681ef017604ec7cb88b111662344126868110ce28ac5118a4714a61f8c1bb86c90fed1a062b686811139425605f8f25197e0c12849cbc521231a2c12b8704a11f273c43b908d877206d421b508b85aa0f0c844c0c106093e7e4e78877138e23d44e488e105aa0fec1dc8391071e0c1421a809b02760a447cf50878022003401d5085860a05741c85083808208f2840c5cf157941fe37485010dd941f645788cd049a0e5404d813aa0f71a0c3a086b4a0f31dcc5bd50778e4615543d250758cea1c643744fed8cea1dec7f6506b85aa)) (q (ReplayFast.packedGroup 6 0x1b3c3fd4d3586d234d2837c60d164941a666c8304a00f0f0c1e282d50afa401c31b863f07f644c41b1908520de26ec4da88e111e60c148348390a2630da48378369138221dc4a750078afa0fec6299007105144be23f8596a25b0b1439487a6a257007c0108308a253022c3d651278b6a2c4a892ccb90b55448e58990fd8b6a2ce2875c08d1f19430e3f18aeaa15f16d458c50479406411a83ec5b5163940ee05a90e69eab0d947aa47718ae224421e1c06d00060f0c3b88a059f7a2cd23b8c2d510aa281481d83fb07720d8c16484351212241c48288e111ea317c1828da107820e444148827193605740f781910c6e1dc43b28a3f14fe41f45d8503b85aa2cc45a98a5314162a4c85786370ad617f41fd83b9138e325c48888f511f62db4338838f0486177c1208b7f099e1cf43844a058ba640ec4e489c7139e23d443b91211409423648e849a940b238416a8b3114a6282c1fd83b906c6423421a83051b420e441c783c1057a026c0f78a05218540ee2e982d520763dbc31f83fb07720d8c1648827086a1dc43b28909120e238447a83c1060a36841c8838f013605740f78c3ea0770fec6668b429727155c3d643c385aa15f45c983c314b6284c5ab863707f60ee41b188291392271c4e788e111ea21dc6d0830507820e3c1c8911b086a07bc0978137057a40ea1e1c57d00da000c42a83c321d627244e389cf11c221dc87e912187f640561dc9014a1fb23d416a8b5314a6282c1fd83b906c610dc21a83051b420e441c783c103720af404d81ef2077031444f88cb10be40ec12650eb87f643aa857cc6f16a50f0e001806d0786273c43b911aa12719c462343c386d221541fd82d51052209c64d86370c7e28fc53f8b530772446c87e87711212221c47088b307860c1405b813a972715f42e983fb1726401c8574e67964216d45a34b9387f6174c2be8b93200e209a5c9c5d30afa0e0c3b090070c36399c41486310be217cc2ca85910a22114c88080d501962e4c0a8805900fe01dc8498e7ea2133d942fb50f793ae02d479a8122a1eb44242f84ff78e6a1aba036c00300da1ffc42b406da1ea2724650806d1fed436635a906b938a1c22824c9c50d6101b60368b98993f0bcc3ef406da1ea43dc64f8b5521b22de41b18a9714ae15f44e78877138e23d44e48db511c20b541e083fb077242348358391071e10d46d0830500da04bc09b81ef045a03146b59048a23f15c45a2510d8c06443288ecb810cea2dba88dc3fb22330ee47924c9f993e43d287bd0f50afa174c803c363200d43d65cc90f716c63dbc87a8b64a22f0bc488ac68b0fbd444e8808594a223086c5ae510f85e23032886c12f0bc1442e2f084ff0bcd43de87b8f6ea21306942fb5107910e22ea882c5b7167d440e1128344a20305bc0548026a1ef43dc86f50ff82de166287ec2d507723c941c888f5120d43ee3b58b4ea1ef18ec5cc90f5168d2f3610d87eb179a3e5a87ac36b0fd618c416a8383134a32dc7cc861b1cce16442ca85f30be202d40b780a902a2114c288830500fe01c41db84f3178a2072879c73d103943be2868864a12b23341264d418e7a1ad21e1c2d5078635027aac2d5212909b61208704800709b40018adb159a3d54565860121de43cc4e350ef959a31bc5654f55800609b456d8acd0ba63d5487789c9138e273c4768db518fa23d487990f515820b6c20590f921ee2b2287cc3c7100a09bc1c750f788160b6c308860f14ce289c4ef8865110222b44658ad104360ccc6b580ef21d20e5c2d190f70efe1b1287bcbb1049a1df476d50f590ee1f8c7ee8aa30ff20d3c7fe50f398fa231a878c5b9159143be0018adb159a43047b7506d8e5a2682801c2db20053ff61fd894e9eab000c52a4bcf84362f3c3f54cc38a1e15824a7c3bf09a706ec21b410994d20034008800f1295000e13680031eaa253c1e28f871c5e26d447982d51ffa2d641c8812f026e429c4e0887711b626ec65088ed11c22d9c6d083c1060a28a40f78b730fd62e3c7cc84d319862bd4084832c89a72a7c52f8a17018a227c4528b4910be21b42b884d30bbd3ff65b38ffd171e41b455f90ed8b722d22661c7e313a20b246618b8a9eab0d8c7aa4ef18c1a3bc27aac00305aa09b41e28f5516960fec87688dd11ce23cc62f89c1072220a42eb8e2ea1db0fec1e28da1078207bc87689b196962a0c4fd8a4305aa0f141c189b11c5e143430588851f322cec41485711392271c44e88f5072204dc433867d16b943b64da8c5f21d73e6441450c7a16e1ac27aac00304da0fec7aa8c5320de26d462f8ccd16713d5616a83c507f6314c4fb8a3f14fe2c9c3068e2f136a23cc62f838f104e20a464d829d0c7e4322629c6010c6e38bc50dc5a11051172e26e892b00aa286c00540038006172c4a7c35306d60da457a8b8f1fba2afa2e5d0c700062cdc54f8a1716ce174c16a826d078a253c84285cb171e3d5447188dd11ce25945e588f313820e441c78e2f100a09bc307886d116643a41968af51fba314a874c18d013e04ea7aacb370b962e3c84282d5078a0c145148b7321d226ec4da88ed11e60e447aa809b157e03147ee889f15ea22b4196818d027543a61e282d5060a02d471790e78bf616524a7d0c700062d9c16a826d078a172c5c7894f137623841828a2916e641b455f8f55816a2cdc2cb847f1ea9) (ReplayFast.packedGroup 6 0x11048b2891d0b3e126a8b2c509122e161c235516386ea0d1214ac76b01d6209429984a7006a209c14a81950ce61c8489487a5111a225c496892122c61a4c4b289bd1006141432f8042a2c714cc2208503093618ec02140eb8ed627244e58e791b6a398c07544a78ed619cc3909163104a27244e58e791cc6129c3495163892a29ec3b5872122c612ac3d25163806a1dac3398721131a262c4c48e7918fa317c619869319ba200c402882704ea11940b5829510ca457a14ac76b0e420a7c14a8cd122c325a43d3515f8a6606545d8515d865a0a7c197515b816e0b6418240bd879e0d944708e7906160c0c05e80b70fa60b5c34a86970e561cb42308bd2991316542cb817f191145665c28b7d17b719ec5ed4f7d8fba3df28abc00f002200e2323c64719cd41ce1b59072a2ab117c2c851538ad617828a8c761196944ee89d89bc98db31b44da514f8176219a8a6c7210f4916262c48304a29726d446d85dea29323644e05147858210d28a2c9ed1679450e2598451090933f647189651c91193e67e864e9aeb0d8c6ba4e4983f639228a0c8251b2e1dac5ba513f9aa2338c6cb513d92ca226a89dce630f4944e60fd823aa253023489451379636171c5974c818ea2320289ad0a103f62a1a895c6751b5d441e446887b0039440e0218055126518162f385df026e04bc3028bd297b32f6444050d588d21c8c83850c186d630da6bac3fb0462405c414423187722312023c9ed1699000e0238adb159a000c86083fb159a20a41188d751589434e1b68ffc8463271c63e88c70c1a2b1c30785fb077e20147c689cf10ee27246da8e7907f6299c4ef90d7159e1644396845f10ca08c4568867318aa1b0411690bb845e10d2118c3fb14ce289c568877d0efe31545d881b5086e08c421c413182623e34440860f20a71c9c4014f8d8c220f244034eb985e2440a6bac5b5159104c61e3812b8e522012075ccd10e4235d46194003808e2b6c566800315b23ae442a8ad521820b241fd8acd1052272c73190d321760d6456087e3069e2b341fd82c91052273c43b89cb1cc6271c47a89c91b6a39e44e68a67144e277c56289d715a22b3c3b590c71a4219cc83b8cd11b361eb411782190e4a154c62a844101d62b1c09581b508720ef4440905310be0b8c44e412b8aa608647c69037077a04ac171839081d7299c51389df159a15f42358ac9122a223442f81b5026203ac44a50d387f620a44e58e630592434c85dc55721761eb2869c3fb1052273c43b82c9087606d421a83bb077a433c4e58e63139233945338a2713be42ec3d685551f1a219443e801d047a086456850cf86da06ec21d50cb84363e5a863c67f042a1b02824d0490e0940fe2298fff8a22121275cc04714a9369648b886503f23ae2269c3fb09a5011e036804706c636927fdc5c116cd255e4ab866e9b4b2d9c6d28b7303f628a447188e712ca270471785fb0c1a2cdc2c8845f18aa2df26d2cb671b4a239c4e08e2f0bf6183459b90d71ff536965b39027078a0b5418280b5225e19b65918da516cd184e43281b5057a2ec2023c06d00062e443098b67008e21545c582c906c60ee43368cb7120e198c21e466d96ce011c1b183b905aa0c1405a902720c63e62023c85517160b241b183b9153e285c0238b7303f627b44718cb71cc621d4483823f13a210f40dc8b490cda16d43d7801d0e461c9443f8884921b186c2c84047a04e21545c582c90772011c65b890713ca40fc57a87e313ae3fea023c85517160b241b183b9153e297c50b82d5060a368405a81ef20c62d647ff85fb008e241c482890d11ea23ec4ad90c7037204bc05c910d0cde0e442bb855307ee0fe45d950c786c60ee46d081ef05aa0c142be8a9f14be285c86390ca808f2a844f289d1087a40fc57a8abf035e1f8c09189d7008d432e1b183b91b4207bc16a83050592236c6d785e10bbe04dc22690d510d2155428088a512b243260dd80c4a18f02d42be8a5f142e15e42bb859710d211fc4528b230b9a03127ffc59b169211fc756c5b5164526c62aa850b0f49234605a8598911f0264079461380da184c5c746e18c36435a309c06d1ffd0f0e06a859480db0b54001806d0786290c4fd8a831d5a2d941e290c907f60d8c4478b290c2620a464d882721a61b8446889bb136a270447088f310ee422c1c884370322254e88381bc91a30fec4fd8a830c26209c1b183c5148638bc40286070e1a254c4f68c3d16b607b436490c68c270d8c1e282d51392271c4e788e118fa23d443b908b1c5e0e4421b86070c260614865488f86c60fec2be888f0afa0d8c1fd8a8313f620a44e489c711c231f461e83c111a207bc2e989b0a1930f0c001806d1d5a2162370c3c505aa0da469a88dd11ce23cc4e083911c5e064430390c883af075c370488f911e174c7cc50c591c20c1284acd1f1675401e58a85bd16753ab65418a4305aa0e0c42a8b6107f60ee41b18ead1212241c48288e111ea317c1e08da107220e3c4148c9b104e07bc0c8829d17621d9484a4f1598fa23aa629c1830cb50f0e1e183c505aa401c1fd8c531e2a183471789b511e6317c1c88829199a326c413819121893c5662983631e29431651d8a7b05aa26d4479838f053a0e444dd88e1225601bc4438bb111a622cc867856f0ada04ec0f790c4a2671ac435a86cd041d44c666c8e2ea10b)))) (q (q (q (ReplayFast.packedGroup 6 0x48be14984349a831a0c6a0456f85be15bc488522d81322f4a915c211066148a61ef8320a44f181c403522591da488e4e48d1aa4430b245c95033879640ca90fc41b075948761e5830304e309c421a521b8b6e261290cc60d1c5d485e12f83b49c4f389c4835215856e10aa909c25f08360ed2908c3cf08020b4c1a889c9139e483e47088ed10ee0c0c195822d241b0f3c21a520b84ca0eca904c2d306a20ffc077832ca1130f348445207835e046a69fc35107ea34fa902c19b0205480e3398942a40316fc4cf51ff879e02fc30691faa3fb0dec3fc51fb860a23848fcc9bb1a6d47de2d6899ea3eb1f643fa51f38ef222328f8ccbb008547be48a887b003a02fc23551ed8a12200a1eac09b027104ae1ea812aa3d718dc41485e107e604941d748fd90da23f28f4c5cf1289479e29891e58886136a8f1cdab075d4786478832ea3bf2f2c19751dd8ca617c28edc5b9128947664b78d229917086c1b08c8b0fd5475e3b1867b1b8147561f986311099474e21d8163086947464d18c5f1a29473e3b0882ca39b266c1fd82ef1269472e12f8704a3933a544c251c788020caa8e2c1fb1b27364c3f551c3835606941d851c18b62267a8dfc6770cf2217a8dec2c90436458436051bb859208da8dcc21b046d46de1e791b585921dac7604e8f9d1e00628d9ce631add2936526830493cb0b244f24e8f81d6250a4fec1fb059245cc484843493eb048c08f819b038127c64fa8e8f13fa16b44f851b18e4200628d7c98b18fa20328d6cdaf136946ae0e08199234617ca8d4c5430bed469e1748934a34b213c3fc51a3833e07028cfc7db0ff1466631d8f5e9b2307f46c851598e821cfc031513d843619f419780ed10cd42ae1bc901f81ae0c7280cc6cf099931ce24b8499176530d61f283e700c5286640c881707ca0f9c61a40c796fa1f8c57a8b490fe21fbc3ec834f154228641698c7308be031c10d9019166e15a489e8b73234e2c8c23e901f170a19ec68687471716103c8ac4d0d9032205c358817f1a19407e855901ea0332df457a821b08be0b4c5508a19204a2d642b8913d16e6406423f8b85164619ec24a891112d61b0a824c3e107c63a9c031851f102d4096213861b1036205c1f083e30a3e018a793cb670b8a2cda063c7d9233e2dcc3f880c70e1a1ac40f68b910fc62bd416982fb16fa1f6c1a789c504360f3c18188dd17960cac1f983f5161a0ed41d682872049031e8cf8b7317221f8c57a82d316fa2d243f887db0fb20d3c5508a9f14be286450b90491716468c46188eb120e25ac4c5919904360f3c164832f065645644dc82370f4e08f421e80e101da03bc1f983fd161a07b40f787610eda00fc0d78ce90d623c9c7c78bb102360a044318063087e031c4bf5199a33e2dcc6398b49157e4694591847f2331468e63e8bbb172146560a385f6a093467c5b98b910fc62bd416982fb16fa2d243f887d9069e468c5918495043641244b59195234f16bc59b50498d8a1b0c3b0867b170a1cd48245195879e31f465b919520c946962de8abea34731cc8cf8b7308fe40a28d0c9bb1009467e639845f0fc62d241a7913ca33b1144251519b937639e434951978ae222728cac5fb1019464648888eaa27b2df4339868f15ea0b4c54f8a5f043607ec62a895f12ce30e45e588c91ea61b04197823b092a126477c80ef01ce441a639c7e315ea0b4c17d8b7d0fe21fbc3ed87d9069e31cc5c8821b232a0f3c18188e311ba21d44b78bcb06560fcc1fa8b0d227a2dcc3398e810e1a1c8411b86c117160aec3b087c6a27b1acc81a8203138a0eb41da902582e20fc2639c7e315ea0b4c5be8b490fe21fbc3ec834f043646546398b0d204a1c3489e881b23222dcc1dc8e80a3232a8450c8753189a42e43a38ea7170a2d645c58b370cf615ac488876312d61b0289ec21b05a60edc18188dd17963a5a812d19516fa2bd410d82d310321abc1db830311c621d44b7823b23223d4a639cb490fde2a8450c8c731032205c1f08ea7204a2d9a639c7e315ea0b4c5be834f154228643868c73076e0f8c7408c8116e531ce3ec87f105f62df45a487ef0fc61f6c5508a19103644f48cd8b3716e6305469691971e062e2c6398b84a27b1c342b48af505a60bec5be8aa11432466c5b98673227a37828cdc6b3190227140b983b2a32b07b40fd9194a33316cc59b51978b2e3a9c8808281076546563598b72a3271f6c1d783b504fe0fc28c8c48d092a00fc2648b22a31f0ebc13f83b4a31b26ec5de518b85a646261e78e80a30f0efc7e64c5b8f4a316c3f54c738ec619d41bc837715b62bd4724821b18e50a6614c81cf04953bfe70483b3055e3bfa8c2c3cf06c607ec8b951838ce246068aa8692a2ff19d43b2869322fb366c8bdccb3131545e633a913d1c9136960218da5125d45de1e981b7087945d6196915d07fe2232881c80510060f4c1e88505220545ce73c88e122e31a548b7c7d3060520ae6f3882aa2db0dd41b98a58a2d710641d6516989fa11aa8b3d13d0d254596542800f001a2642737c67905ae22725e8c1f517a124ce21080fc894f0f5414ac72d100903ae39086730ed603ac41282950d7e378c737896b1b6a008c2848cb318fa2634619880522521e940b5827500aa32ec32f8933095e010a14ac76b01d620943398721094e14cc14a898d131639e463e86931006) (ReplayFast.packedGroup 6 0x4b7605787de85cb21a417252db824604840538102a5b318ec54252d781ae165296ac6970fa60c1a969c4cb233a1332968c2e905ce4b3e1df8adc9a5f07ec69789eca59b0f7c76952cb8e1e1b9a2d4c7d50b513ffe5d58ffea5932b745868e6d160949969328348a58f05f4015801501b94b161308708a57b0c7c18d817b25794b0e174831b25830f6c1ee8062a57f0bac343831f06361ac4359817b0a3e4af61458062a577225c4c352b985ea0bdc4cd52b78836097c3c8884d0fb21c1295ac25f075a0adc38243c99006201c39383c911014ace3ed83af076a05fc13f8062a5630de402252af91ae2732956c6870d694aae290817f00c541462bb9050a5530ba480f52a787c22062952c5e70bbe063c0b08fb4a547206c40b83e319614a865e283e710354a7e2cc86ad06414a7673c88e122de1a5a6b4c72b1ad14a6e536800f001a00444cd508f8d0a1a1c4cd465da11e1974403508f938221dc8474297904e326c0c5829717613a5e5858e9715e54a6601180210d354a5e4ed8a6311114a562b782dd10cd260e02a89830e5d4a4e3f58c071aa146a68d485f2a52329940078011001a2512947c2d306a20caa946c17b004d4a2e3b18ad2a5132d0c80a8afaa50321247a2834ca39b4564195832d0436039c55a51a795a22b0456a8fcd1585456659f90cb15f52866163888293e327c450c502593e24092824c9f1209130d64f88c34a2af27c48ab4c8193e2320285cc9f122b13c0e4f88f029a1b27c46864c8993e23222212c9f10849421e4f890b8a05727c48434f8f93e240aa7c1c9f11f053e064f88f8e80f327c403c4f7993e23e0250ac9f1142901de4f88076807327c401c4a4993e2292203dc9f100f500ee4f8803a807b27c401e4ea793e23a9a3abc9f10ead33a64f88ce89e0b27c47824e9f93e23a7a696c9f11a5932c64f88cb097cf27c45f34c1b93e2306a615c9f118552fa64f88be880c727c40314be193e22f825e2c9f117892f964f88be49bf705fc0b983b092330d4c8c5444598fa24444018efd088a183c30689189207147c242481593e24a0440a8dfb0e1a00f401280830b2a164428f84851ef232c45e280191206206c94484cb239227c44cf80770072009442787f3038225fc4c88121248e18ec41591a7004d3de64f88dfb102a164428f9281090a117c4cf859512821c3401e802501aa05ec4a2881b2512132c3dd80191ef2259c43b85bf130a213c4bf899105924734867528993e237ec03d87bf01b54a064f888151bf6020c640899f0b2a03544a285b91321480e32188249ef3480c3494903851632943ac4815a39227c44c88dfb101e020c40a8d2d0032186c7bc8903133e18cc3128f0312ba1c3403c807b12861e5c3b1887112fe379c8a051db9322402e2da899e9bf7267c4f892810c4a01dc31181c1132201ec80580db0c3600e401e8025250a25446fd811b23b54a162da8990a503205c40e9281109e26444cf9285250f16d44a8528593e225fc04185950b2205ec188847b00c6252c1f0806d12694a0640e928113094a0e28884f0a50316541889281129632dc8605281876e0b4405a831112960d9c1824f4b93e23d2a805d00b2502205a927c17102a1473620091cca01727c4041928313e201ec311861b09e2240c0418ea70bf6264416887dd005a00dc00d83b707c209fc49a870912ba493c4bf863707f6267c2b88ccd138e23d447d900aa49f27c403d86230c3613c43ee80831d4e09fc384895d07c224d41db85fb13e2240c4c887db05a200b401b801b133e3de42b88633249e0fcc4a190230cf62272941cd2d250321548e44dfb82fa37ec314527f84fa098a93ec74f103149ee0b98152a4f30d5c1698c05980a1faa919c9f108be153c01e8025095e48ca93bc2c9219e25128d9d1b3239147068e0899ca36727c40418bc507ce1cf44a08745007600e403c807b1886266c8d9884f103618945f3817d133a240c693856b24ea0b441748f7d0ec2250c3398dc0a4eb082c19051b393e200e401d8c431336020c5e283e70e6e1d0c3a2873d0e1a25fc20092752366082c18d51b393e20f9c00c803d004a01ec1bc894504160b2419080d90912264406d84c5219e25448d9890aa4eb27c4386873700321d140418bc512fe0f9c03c807b05d249d449a830f24ee206c5f389911206349c31b8f7d0ec220aa93bc80f132216544cf85ad133949d64f8874501062f141f3873d13223cdc06980d9128a17144ce527392a2267c2de89448c9b1934202882ca4e30f3c4064bd188d2118c5e8526f8ce649b4935909724dd49ae61989a124d549be81b8bb1046e09cc43250978432425c360526d83f249ae0f88bd2a4d327c401d803905a20b4c16a899b126a1f946ca526783ea0b5c1835265a4860d1a918d231130944c68988c3ca4c7190c82752618592366c74289d10a5a010a92fc1a101f949761e581fd0615342e6858412a4b717ec69b5259858607e411b525787720b54740464b8c96339a92ac0eb0031494e3b98826898f153c26352518c8620a2927c851109149362f8924b8a961c0a924c78f0ca221320c5c189031620a2923c76b1285491642687b51091490e1598226a48325a43d6523f856a089a91ec2c9079e3b0291dc4352473201491bcc7d120d48d616c8910a46713144a85231a4022512917c29f245d07460e881c70605)) (q (ReplayFast.packedGroup 6 0x272498d408588022874048808f010a27544768db5238e0cc436182dd05be0384248812110ce2994072889090c34ba4546405b953a29b42008073104201c42158e1114d2016c548867510c2209c4e38c7d12ee201437483b7077e09047698a7094031d94041405b94da100402d8a951b66020e6248d9a80b701c40398075150a29b454e931f1fa63844534805908022084085809501264c8c3e487cb0e06215c27787ed1aba1f7a02cca9d14da0d642008a850d1e2874042805913aa016c386875f0eba020c54c87eb134a268c4d78c7d18be21dc40188050822345464d816b0c1e19841e890130875020e536870d1c2229a45428401264601c40398075263e3f4c410842b0d1e0254049805b021a020c3e686cf151a29d43398e2314f238745004e1186b207ec16983cf1c222eea041c07100e601d4542870d263e3f4c410808305d64c94402931d13694c961db83bf1daa29c2991c761104e2a344e486731cb5020e0858e1d1aba020c990c7ef0fbd387608684ef1c3a17c2041ca850106284498ad31514f14c7e300896126314c7662f931b9a3629f202bc07100ae4c6c009826102a14c6e03980590106053c13153198c6e345298bc737102d4c562d68a7ca6271c345fe53118baa1b9a987c3cf261b0b4c1824a6188f2298230ac3d30c2a201a985c45f0b194c269088d14a60f0ddc3fd4a1985822862982c2c70f4d3ea61a38fa906854c0e0708c86a603310c21552ff877e201297ec52b0a6e1e9297dc40117e54be627785f09bdb37b421a52f7859210f297ac7990e094bce3868d9aa5e30c7c0538e9ea5df116425152ed84e610d296cc7630e1e378a96acc070d2d38a6335843c821729f4542810b1c5149860a783b29ec31c5c34a4e618e56200a6f3c5df0dba20926edc92f0ab534c63908d309baf26ec6da86be9b9b18ec6e84ced876e0c2a085c10d19da29e42c884551bb62a246eb8a950b2a02d422f810b0ce201cc03880751bce1a2c04180cb01a229940848e6115424b646e689c91cf223841b281fb25a939864278a9d0e421a4c4b289bd1779379e6ed8a891bae2a54546810d19da29e42c8845f02162a4438787631bce2a844278a9d22fa3d82722c98b1b35379e6eb8a950ec6376c544870f25b2379c6cb4ddb821a33b453c859108aa165434390d7010629d40658a650b7a29f26ebc10d19da29e42c8810b012a024c039807510a6376c54486830d3e1a8c6eb4ddb80b604346768a790b22115434789630909354e91b843699db0254047805b0afa354c9758ced152a40646ed8a8499db354c544810b1c8a33b453a8e611519399630688729cc32a143388e2325da2a743b5884f154133b6722805b0afa354c9758a8902161f7404a808f00b2129426684c50fe6123422c8a8d1cc22a844278a9d150a1834977890712d6262c7328e850ec61554548868b0106082c9308965137a20349388ceca4c3025c54487dd0ce2287404289d50d2a1a4c6f081f108c629a4433926b141a24c41e980c924c22992977c7dd0ce232cc63e86951bc220340f68cec9cc34b64730896f13963732975c4550911398604a808f1cc2131296cd2d914f939166a98a890afa042c086807300e201d402d87210e1e2a74548884f0d161a245428aa1151a020c2448db31c8a335c4b789cb1c9a29c441286310c6e2fd47e94e459c8a29f26a9c68315222a340858095012601cc03a8d53152a215442986c9153a2a843cd87c9150a1dcc386860d100626d462f8d7914f9354e6a98a84a127053c2fb4d538d062a449758a9d1aa62a343b18095011e1834474887314ea26ec2658db521254bae0858d530d0a02540478075109e2a1455092eb14ea128c26552eb8aae2a343418a910ec61a1c3428083012e19c450e808513aa0b243d6898d131236d462f8d7f0d82365c24884930c7e40da6a9ca8d0d062a443b186cd14ea2a1416485570f5a26346da8c9114f933b66a98a68821704343ec87f5150a042c34186c90d3a1b3434f8a8d15222a5440b8a750b222a7453c88e99d421834377c98b18fa21ca085c10b15421f643fc834f0fea0434039807100ea2a243778a951b664bac54e881b102e0edc38688e9021233b453c8595230602d44b388e71b5133b6544807500e601c43ec87f50ff21bbc54a810d25d62a7440b870d02162a846d9805900b61d644748109151a1a245428671012a023c2be848925da29d4262848d1bc233b466b52ed8aae119c3d2917b0d254bae0858aa10dde2a5454480eb15191bbe54287d90fea043402d86eea5d332b46e1410b950a1f643fa810d00b6042c54a86c90ddf1b3c53a92e70ddd388e3068d329b8b0254049870d0e2e388a085ca850fb21fd4086810b0d9a1a7c53a86ef8b22170453c410b8dde2a7454287d90ff20d3c3fa8a890e423714534837906ea299453682c9151a23a410d8761108e0fcc8678909120a2f2c6728331021608f26e2ca890dde371454e52e788aa12126e2c7210ce207ec34a89fd92ca26f45dd48e9951a1e741ba86d514da366c4b48dc48ddf1e743ec87f90fea0434039807100b2016c40d88170d3a1d64377884713fa0dd447449fd821a206c3ec87f9102e01643ce805b0fea1a743ac86ef108e0fcc544870d076e0d3c039807100ea27f408452e586a63a02971c45512054b8648888eb17e54b7e2b88fa724a1) (ReplayFast.packedGroup 6 0x22129e5c6731a8610d48e98f97077623bc731896f0d861b0429a876f21d62ec43d7872310c94f264168db701294f1e3b5896319a14f1630c85f6a787100441653c18e121c0c1588262a77f015c007800d002224d29dac703276a1c1a9dec7d9107e1c0a9ddc7d9108d4ee61ae8cc4a76f015c3c28f790e0e211c9dac68b27670abc13153b180ae187c3108c351e054a8602b92a1102d4ebe0be831ca75b015c23f90d70d5e1acc60a85210512018a9d5c96f13963ba29d4c54108ae13c29d3c01709d609929d2c2f705ea252a9d1c01501f94d360d0934ca74307b4146539f8e222b4a9cec14707654e6e1248928a733108420f810891970a64465888087ab17942ef819107a94e5e3c58844a72b069c05953938a72330a9c8c40b05b60cca9c7c0f500ed4e3640185a11a294e2e0758ad4a71309ec16653878ad22b229c2c1b521d54e0e12086e8a70339349bfc5a125fd4df648889c7105d4dee7008d38a6f30a1c1d6537783aa09329bac8811196092a9b9cfdb15b54dc63b98de29fb73f6c569536fa5fe4db62d08f6ea6d71dcc02c5369892a1c5c6f15367892a378a9b2cac305b62b029b1c51309e54d861a88d62a6bf15a49aed1ad10054d6e5838b011606384456e535983f62c029abcac3077e469a9aac1a708454d4e2fc85f102e605429a8c05d0c5d4d3e583872116014d360568150a6970d6c1fa894ea6931c849a3cd37159d4d1666a8ad0a687015c0069156a68319cc349533f965a2cc499ec6731a614a2e56a928b15a13bc67788b290c0e2d2a25ac4b50972148a99dc25b07594ce699b85f90be205cc28c862ea66f14e428780daa66b0fb42fc85f102e614743175333881e37e2998c17b07e14cbe1da81e1044d08c64f68cbf04614cae20f932aa65b10741dc8b0aa6571e444235329856e1e5a993c057001e00440068998a64b21dc79253238e1a1c0c798531d83da326298dcb3d16860f3c39083631d014bee15a8a98a5c747fc5564a9980ae2a62965c2fb000545fe387917e80db0bec0364d9186b64bea3cac71b1b211e4e02b816f00c518ae3c980810f29189e313805f0c5536960468da48c0b15ac30252958fa64a52699c6731a6549b64108002804300849364bd180422f42639c03518e501b6410806ca06f00cc81b51c586d64712530c45514c14b1633a92caa4af0d8c92b51ff86ca47fa819c36320653dfe2a58f7e9aff19ec6bf515f806a457a8b5c68b258945a6221916884df0bbc8b540c78fc2031a0ebc26f03ad3fd63428ff4a1630ab485846a38d464b8a93fc1db24fd4c56264853b0999497e02b800f001a00444a1502b86c62942710c0ad24bd331e06580b2989f015c6634a99801e40aa542c2c9196e2a12544c7e50fbd2a1648389d094f31f8c53ac37713ad015e53c8a7500ae2a245428e211532313c98a52f1879e37ce1a88df2a5d3180446352bb8802086c947501385ea1f7a206cf8d08193a7e16c80c49c87213c3fa4e3580820db411f4e0b8aae1d8c7058c909c471f94177841906893716009802695430b9c74f92f10026499254ec6c917a91ae635c8d78952b0f145264a91877e2792546c63d19cd29c61e2880494db10049474a6585de3412188d1e112e504364c580e598fa2eea047c6731c4501c68c289ba80af390c02b8aa100e21f8407240739cc63a12038ce43021a015c550807100e60c44047870d103a2a743908dc510a62a52047ca9100e20ba45388a6d00ae2a8472187e11c6a299411c884f10a62a7454a8075877e4bfc91b89e480e738d45328e4300e20de40474071a026390c08680571542213c40d83b7102e1c3403a807300e204245488a6d05a20d4454650139c86015c5508a9d2576214c54a872120254aee54e8dc5202701d4039807102122a4453682d106a20f3c546ce8115192a467218e3514ca01cc038807505ce042454888e113763f7472180571542213c4298a9d177a2a52788c1db0415397e1ef881c91fb23f41ec4e5181ae166271bc2610e09387606b83209a470f3c8c291a081232594691408f8122023c0914dc580ae2a843908dc51529384639089189b671f8452c4d9f88e216426aec2d3065d31261e888048f074aec3c14a9180e601c403a82e705de04244f68a70878f1dfc413829f01290a561e3829494fb117c3494a799cbe2a12534c2d31e21287600a802692c736dc41648bf9c0a209a02bc05712c6390a111c8bf0445258e5428a7d0b6a16b453a8a79151a258c72849d584e609dc21e493d8c7e2186202882880af015c72140958ce61b0202bc09507f6015c538410b8c6e209202bc05705de1f8c072c10b0fbd02565428a8d0ce6388454c8a7d0c7620b44e489cf1cf236d443b85b50d7e123453a8a7d151a19cc5428095011e367c53c8963152a131422f8697059207ec8678e3681270b9c8b140858e2e19d46ac8695076e07b418d405794da015c02c8a8c80b71c944404059880219cc974405780b229b41ac8057139232843f58a99151a1dac54a88551279015e546807100e601d45428a6d26323f4c02c876106b21004410842b02161dac3b9821b152a2a4449e873710aa1c0c3828a9909de1fac02b89a317964a3c7cb8a690ab229c202cca6d06b210045428821012a024c54e805900b61c8454a93230f921f2c42b87f30d9e2a3453a8673043621843be877f010a))) (q (q (ReplayFast.packedGroup 6 0x405ca1f54fd97222d1c5c18b6516f653ee9d58c90a9f32e2c5bb8dd116fd53de5908b470b7a2af2a7acb77092a2c72a79c7e329e308ac0f554eba98643bc1f694eaa9df2dac6e88b68a2ff45fc5ba54ed97122e445a38b8316e22d94387869319c635f27f8ce831fe153ae2fb839d103a53a6762808100fe10ac42c8fdca9cf07ac11583410fbd53968a09028a9c7534459854b5a1de005c10794b50a2245ac31554e1968a18ec5b154df8cea4712a6ecb9b16dd536e6718692a9b3216c40b54d78c762d6aa6ac7e70fbd534e3068b5aa9a32d0ca67c5ad16c1531659e8b431aa22d02877c2f529861f846068651298a530c3f082f5002646a41d4839d028e17c43ef84df0a8a077c8778844a9970fb42f84ec5a996533c7628aaaa99f16b4a66c5b31561532e59d8b252993171455654c7a87e21dc4b354c5a98a137ca1454c58bea0e7440e54c38da653065cc94bf88fe1b62a5ecadf15de2bb45758ea115cd52ee1b394b985a62f3aa5bc2d323ad52d600b820f0a22145c24f854ca9670f8c03154b1828e05ec1d9520182f205f4008800d004a4d0c08d9201252152be5da832aa95b4c9c92ad255128152ae2908702a953018c2738f78a94f0ba438287391e0a4e76960939ca94b069c0d083b4a94706840568102a9432dec3038b4e847707ec1b1823aa3b3476404a549f84321ddc3605465801e5192999c67b266549f61f2927ca4530ba4914549da35239fc2fb549b8c36421c40b873d190205c40bd9389a35217dc73f8598854b1f2c1529388a93316c4571549780fa01fc3cb549588be51c2a49c7dd063d4e169c2843a9fb304bc7ec549186de2312a47c8512875523607b8380a9171c4491e54899c921c3c8be5487834a0bbc1da8f0704fe0992a42c03b0699520e1e28a71290345241c8547f85e201daa3ec3cd087951ee44088ad027151e622a8590a8ef0f1477a5475883e108400854738b2e305401354718bf61642a37c42101f20d0aa36c4ef0e05519e1e78436a8c7518ca33546b85521f2aa34c4cf0bbd519e0d5854b056e5196006801112fd518e2a581ab056e003aa30c7570f91517e27793c0a7074e0c1d6545d877e1c44a2dc2c91d815166008800d001e267aa2bc85d1091426646383910bf6426263dc3bf129e31ec48354558f1e2132a29cc7d1dc55146102831ea89f081c95e86b4a89b1064426495592aa19ba8f9c77b23e5512e74888470f164d0aa24c0d30639511e2d88b3c8bcb181c2f250ef810201fc031815309da1aec167875505191aee3e187bb05190a5e2f985f1028e139c031422d879e10d4116830283a3100435d867d03a109ce1e78909137627249068437177634dc139829702ca43baa22c435197e0c0aa21c37700893c061f08f00a87734b4a1d922ca8831b3c5ea522d9032205c3118c3483a30f3c1a882d3104e27244e389cf11c223b463e887706560cb469b8bbb243a0c140e881690a1a48b2133c27f04cd37463b98dd11ad550fe16490cea87b206c40b943b8e9a30d2642c9ed0ce632128acd15915c550e602284c484bb0974007543780da2b22a1ac0d714b150ce1b38ccb1a7550c64e4942f9942412aa16c3b30346054aa15c3ad076610740a95429903a509e1f1942587c2018aa11c81b102e0f8c640542189aa220aa0fc07f1ea1507642894151a5a506e1f08ea6a83307b434d941788be166aa0ac8512545504e18d94119bd20c82a07cb430ec62cfa976c27725d909c613a8270a81b0d6416e8213238d502e2c8847b0b2a1e4c9558471129603540ab81511eca109403f807d0be239fc3458bc504ae1c14a058ad710aa213c3cc540b8fd22952a04c15300c6068c1f0940784aa0eb29d9c3a9276550161a7831f1739500e3c3878900194aae065859480af015c95552b180ae4ac2959c05725654af602b92bca587015c96152a380ae4a8a95fc057257d27c602b89f0a04b015c812504980ae412261ac0571869455e02b91569903015c64050b980ae42e2781c0571e05343602b8d0c9913015c644442580ae1092843c057210d109e02b84269f1f015c7c74f8380ae3e0a7c0c0571f013de602b8f78801f015c007400d80ae0032008c05700213a9e02b8ea68eaf015c3ab4ce980ae33a2782c0571e0939a602b8e689a5b015c6964cb180ae32c25f3c05717cd306e02b8c1a9857015c615404580ae0112241c0570905018e02b806297c3015c5f04bc580ae2f125f2c05717c949ee1d983ad034649eaa00c1fd186609dc18153ff8e6e1c1a9fec0570c3a186403153fb81ae4fe60bc8594a7ef0dcc9fac0d727b93d8633a8f60a7e70d948ad53f18d0a1a1c4c253ef80ae30d440c93ed85120c822bdc057002215ea744c0570ca2194c74453eb8c6218cc74388489a671c5c69953e9908e4bec1a653e78b622d229f2c35d0fd54f8e2008b8aa7c330e45e58d5f0fa60cba888d11115cd4f7e3ec93aca583015c96053dda03e0c7c9edc28727b305fc1f753d785160a2419153d59ffa48dc97f53d38c1a34e29e8c057178a1c129e7c17326994f3657385c315e13c1e0d58f06a7970d4c10d867303f61a5c4af896717962324473832b046e10c418152958592433c55e8379086a0edc8e98a9b14b6284c339821b27962c2c17492a906362cd40f68237118623046598c39179630cc34b86c306561c8c3928441252a) (ReplayFast.packedGroup 6 0x1b5423d806304020a3279cc6cf0f96145c2424c958fe61fb479c4ba1aab25484a4e839d103a360473f85f10c62051cad4800f082a106c15482af07e6117ca918c9525ae2e8422f847b00c64e84a8f4ba188be548c318959d105227245d095ad99424f9264ad5ad192a2e42ad6cf8b2b1a55cc4d18c931ec5325664a958caab33604ad49559001d56ae56e8aed2a9f0efcaa755a98356569e0d185f2ab4b0cdcad1c8590ff14a4e1ab9292ab432d9c2e78abeab3f405c86955359fe2567441495351391567659185bb16915646798959116e15566aac956b8d1655f2aacc07d2a42004caac949caa43360400b956b2a421a1c35595972b36003c0a681ab0bea39fc2738261041e1c143658798ab370bd4159959984b607aaacbc41b083a003aa90d56b1b02005c1f9845f07da121c8b585f10356003c20d84152a421b3cac595958c62564e7f895832b1220a44e48e790d263cc4ac8cb830e1e2e22a90c1ab001e105420d958b2a41563e5a285b3157556367c587eaab0b56145c7558b903a0e742fb558596e62e145c58af506ba4a4aa90c3f322d6548c31882f52aea07b42fb839d2a4220a44e48ca11f3a1fac1a7831aaa432e44a90904aaa273fc4ac486972b0a257c5c1951316f556265b48b6b15d2494cac3cdb71cd9561634b895f18be45fc075925316fd45fe8bf8b76ab072e445be8b8517162bd47b1821b12be30e45ed556f965e2b845958b31165a1d9402c556baade55ac3668b98ab03000c7ce8b08aaff20a441395050ed65422abec2b7055e1c12abdcb8f15b60dac5be8b8f179e2bd2ab5c01709120fb402f956aaaf32e445b98b7d161a2e145c582c90ec60efc7645523aa462e3aabbc71126dd55d67f886312aea1a5c4af896518be26ac414904b171d55d65958b3d16e616c4a91557392be259462f89ab10521fac5c755718d26459c4b382db10ee2b9ca1f8aa4aadf005c107805f0a2255aeab5956d8356068c2fa556b802605442fb55698842107c007552980da2c2c58095291609559eaaf956580062c345808b0301d62c1aab1c16f02a153ee364800315ee2c3457d8b03160a2bfca7d8b06aac32b445648acd15b62b549d59552aabf000c585555d9746556e58f8b450b6a2d8aa89cc5f24a535b65a48b7d1ada2c8a6c0d5131b0201fc00991a92ab305440b785949aa32dc46a88b8899f30b5467c4d519aa22e0aaabcc912aab25a4750555395a22b245698c91158954de3ef81eb0fca08aaa89c0172a261a1c355953709be5462aa8cb03202a2b42aa7c2c90ec61c44760554d8cf61b02aa5cb310ad22d0aaa4cb2f0cf62cb2aa3cb8d17122e0c5798b7b2a8b1d8caa1c67b191555063f28e4eaa6f3604040807f2a6e10a2a9fc0032a7b2bdc57d953b8b7a2a9aa9ccafb0ad22be2a9bd5130d561a1c6c0807f002e004c877815100be54668998b98a10342045b255139b02020403f8017002612241f6805f02a243bc21454e78d26200ca69d4d3165543be32885f49b03020417a91a90752360434386ab29cd3606a8991a9073a207487782f5002e0fcc22f95190d9e121403085110a2e45ac5e085f10c6236040f681df00521f7c85587e32a674f84a998ff12a6b39e46da86972a554f865918b8517222dcc5a48b7d15ea2afc24a90e50436039c1af93e112bd36062f8854b0c6245ac8d4839d103a0bd46c05533939220a2a98ce791b6a54bca954d819fe21b3c04083f3059a1f2c3f9831b0cda20a44e48e791b6a54aca978b21168e2e0c6c08b7aaa5f3fc4a93552b96d62cf45b48b17092a35faa93c69721ca07ec5695519aa2646a41ce952b0a865464a93552d97022dbc8728b8caa4f45aca93552baa2646a41ce95190be213b4a93551f9fe252d4a91836f1fe2547aa94c7172389549e22f881d07e616548008ff12a4650d41b78a5517361fac4d28cb32a4b07ec34b552397022dbc5bc8b8d24a6338c8725521980e3d8aa8fc7eb134a268c6598c5f0d2e54767f08826aa3346a40a3807f002e2f0426f84850982106403181c10b2a37a496d910104024b0aa89d0ef002e2e6436786c9090d54465c793e7a7ce2cdaa5ad4b5172153ce16694eb90ae1f2a1a0c7df03d60d043f354b5971e2dcc7b691c515b543be17a8081298646a41d490ef0d0e1aaca7987dea1df0bd4a6194b523520e7440e8147075243bc1f9845f2a2618c42a1916b2a3211ec03194eb03da077c10087df0fc65454a888f312a0e45044e48e790d362dac5b48ae92a37086c6e85519aa2e53f659094fd1711545e7f88f3126e2545c8a089c91cf236d43498b6b167a2da46488b16aa2f2d9c5918b8516fa3d8c8bd8ea0a6e33cc45c58b7716fe2db45a194f526e1544e17a94c323520e7440e8147075243bc1f9845f0be2133c26f84ed00c653ac0f681df04021f7c3f195152a1a544ca88551596e22dec5798ad927970b4c9e555139fe23cc4a8391411392271c73c89770d362dac3b286e6aa232e2c5bb8b7f16da2bbc3b9821b27915436a82950d2a1f2e445a3863b16c95436a83950baa1203aca6bd4d7167954265ae863b167d541e5b98b7d15b6384457a550597162d0c31d8b60a9d70204a74c2cf051952d6a6190ef002e004ca7586cd041e52d479a805f29d2397c40b91a301be1fcca81c1231d8954063628b1b092a2d02a7fcb7d16ba2cfc5ba8ab51afa)) (q (ReplayFast.packedGroup 6 0x589e5fa95fd0be155de04082af055239fc84985f700f20e740a384772aed58960068543212558768e08984a8ef2c245c08b8d170e51dc56b4deb85da37aaae3d5c72c39588e5c18af31cda2deab10c8070c1a2cbc77a8b30ac3f2e145c88b3716462e2c5be88e916cd58765868b85166e2e2c56d8b7d16922bd416a95c4ab8f5874ae38ac8ac3b3a2c0368b052a722b7458191d7160d571e56a8ac315822b4c56395c715a1520e16a9482a5934b24581561b8ac61532b0cd4590b622672936cb0924da2e3a779d6030b8e3bcab0ac6cb2ab93fee7fd8b36ac271444229820eac1f2c0c3b58b068aff2d845ae8b5f2baa2b9a08cd60d1eba1aac34f83f302320d2c21480811cfe583c318857f102e20742fb83b702e20494ae7815105e61f7cadd83392bf2418ca8888291392271c65088f52096582e5848ad705aa0e422bfd60d023210a45d082a9055e3d74355857f08f2120403c85952c13034406783eb2aef0a34031457fac1a046421480811cfe0d2c7ae86ab07e615fc3f183390bee0494ae795f92a22582c1b796088aff583c318960d023210a4159834b1eba1aac1f996130d921b342bf955f2aee58547fd8829286e27242d785a31b6a2c646bf8b1aac2b3fec41489c9139e32e443b94370ad216bcb0a8af7202a2b12a1bd43715f515fe621837505ce038418d83b70afe2cd45a385af164115feabb8ffb105227244e38cb918fa201c402857f2c2a1c4458d96178b5e2d02b0acb4329ea16aa7fdcffb164555de5978af9166e55dc5985613ac1e18c408c83f32c2654446549608ac2704647ae869f1bfa0d2ab08c0cd0165583eb0681190852020473f85f0ac072e3c5c08b1f168a2de492984952a6b36dc6bf5533960a1c4458348f9970a1c445c54119ac1a3d7434f8ba107e623e423c949d024a573ca99883b0ca22104a4d87df05a202c40a880791332009401c8935132205b421183bf1bfa0cd41c89399023223d494889071e4954cea99960291f358347ae86ab0d3e2e841f995351076194442088171cfe2e6436486cd0fbe17dc16880b1024a573c7b2805f02e244cca3a82f906460d3c1bc94f72a7a0efc1c888f711f223b473191cd297947de4ce91f71321583603f8e7f2ad9582ea8896090fd626944d18ca111ea317c4138fdb1b62279c5178a6f04e62c2a6d8c2d51b6158265998b0917022d145bc8ad705aa15a433d8fa724a5581e08d8337024558160018b0caa6b54d4b01c5f30be2068cb00ce7f2b27020421155359eba1a7c5d095338fca1f7c2f985f1016257f27aecf5d2b262e84a4e814f2bfa17c4318839d103a0e9c0a383a92b520fcc22f96012c0610ac154807908e211d4031828d2a6a07b410690ab2a6554d60f686312a6a548ab01c5f108362f0442080111b11580620c96010fc61f7c22a8f4aac033d2caffc4712ab957f673f845300f557ee5a48b230b762e3aafcc2e7063d57de9ac8ac2abeb39e46da86932a5557ce7f89523200255fc4e48e791a9e3cc43498b9aabe3165462192d701a203f2af7c0d100f157b62ca95cf293957ae58d8b5f0b9a2adaaf4cb0116e62d6c559959fab3e3dbaaf3c0ad01f9579683c8b82abb32c5c59e85bd1565572e25e85170ac1564e7ae949d0346562eae78594aae71f0c877c20d07d60a327aed0ef07da562c7ae54cb8bee053c7a54f5daae643bc5d083f308be3d74aec94cb0c62572cac955e3801a0062ae5cb9905de1f8cae595deabc3170459d55df8d1a57763f18ddeabb700e49324e8f933225fc7478940abb343bcab98b9907da55b4a8f86cf090e122c008845500c217dc2f8854b074e56ec16687caabaf26142d894589ebb0fb4ab6845f08322f0494d8011001a4c9c243899d12ba250438b94591eba257c61c85b10af61b3c00c925f2bab086c5ed5573a1de0fb45d083f3056e106c15782a9082a17dc2f8814f073a051c1d38079103a55caabac36706a22bc2ab9c4552a3e117cab9846f00c60a340f695950d9e55d2ab9d5730da9574e5c28b8b2ab22d245be8b2312be30e464855738c621f2cadd952d2a46171c1ae8ae08b8f16c42e38b10aa5b55ccaac8829139232843f5952cab771fb43ef50ef974256ec1f6956d08520fb45e08a4521de0044006899d133e16b48b255d18b862bfa522c011001a291424455c396e22e0c33a94ecab7701f41f695bb0be256d441d8816ab770fb45d085f12b76570aae7c0a92ac557367ce8b6eab870fb42fb85f12b8601f404083ed0cb617c2ae5c4550fbd570e20f88412b85572646c87d6ab87570c5858b83166a2dec5c48af3168e571e16d95c58ad2475aae1cff108be3cc469295c108aa01e2ae0c7df05a256f47e855bf96b616b459555bd8d26459c4b29539137a4bfaaddc07d05520adc040951f0f9620ec32d4d4f96e22e0c6a78b88ab733cc440255b780fa56d6040865aab672e447b69559175a4bfaad8caf915fe171455355af81d62e1aab5cb350b622d1aaaccf631721548658589ed15b1547e25e85170915511ea238b2a9b03017c03083ee97433604ad4800f2ab24e84ab58ba0a7431a1c355959a974355646c095212b52003c20d949d073a207473f85f10c62051c20a82a9055e0adc1f9845f17424e84a8f559d879e2b3aa8fd515123220a4ac489c91cf254ba48ccb7315b62bd45be8f6d12314e8600b8c951e72) (q (ReplayFast.packedGroup 6 0x348b2857b2c0e47a25cdcfff03562e6cab855f38852215ca35c2b728d53ffe5cd81191ffe186c2fd83f308be57ccb2b86cf2caa596e1a5965990b23302b2bc1192b83147481f95c1090959560018b0516022c2c38b9276abe73ffcaae84c117360464af9858f0852069cb29c19d2ca3046c52c55f38232020473f95c12be5593e93b94fcabe704647ff80812b9614745cd93fd0c36117c24295f30d9e0d2c7f882a9055e0fcc42c9579198255fc1f5956513920a345b88e7903da1a5ab24d2db14b157ce15482b707e6215c3e595f29b6702042164b9b82323ffc30d93fd0b1e187428e85fb08be36cc0d5883b1086210432895cb1fe22e6cb248011001a4c9c007848512821b3cb26cd31003159263fc8ff1055e0aa420f87cb03825924b25c4710da9592622f84850982590c34681df051a0edcb22964796162bcc5bd8fcd17115916ac88803174226ec4838e790d262c045748a9116d9590e3ef96451caa02bcb21564580f2040c175964382360dea5cdc651108620ec0d58b9b2c833a24b1ec0112c1b003cb064b9b85521f2c5cd4db3823236ccb0ec01508a6569a6d9cfff2c5604649fe861b0b1e187428e8485098236ccb1b961d0fc21b3cb1e563f9a4a0542b1ec42303820b3cb0396390fbe1a346d681e503d2077c07e828d18860faab1cc2f105e601eaa8fcff117375644a8f8b9b0d2625944de88031fd33fa45b24ba1ab222e82b0ed61d084558deb158e7f001a569ab15c07f034639fc2fc561d884258260e0960714b136ce08c8fff0982163c30e808100fa39fc0e085f902a202b408d8db31a49547e5b78b8d1a622e1a7ffc1190a3a0fb42b392eb002a20fc7ff85f92a3e06acab8d6090851547e00b80151076210432894751032312e61a8c4a9fff046428e848b09824bac2b3951f07da17ec1f9845f1ffe2e6436795712b8545fe8bf8b68ac1302040d5865aabaf0fb42b395c1802a569e41f85f8aae3564493b551d965e16c45a052779fe2200c4dd89b51cf2317caac86932a393ffe00a883f07e617e40d5883b10862104328801128ea18bc154810302fa05e47f887cb02365644ae08b0b16e22e2459a8b470ad255c25d0ccb318fa200c6a7483f82e6068c0a84119974204647ff92770d3e1aacabe95a708f256a441f95d72be35894b1c55d7907e55f45fa82970be601ec12c839d0e0a0a343db8798907f20fc42188410e0a0e943ef483f852e17cc12c83a70e0a20fc68255a7823249dc34f957d1ffe2e84ad381ab2c4a575c36684732c39575ead381ab1ffe046493b869f2afa5894b158ba12c2658dc2a5801112a25824af855a7823249dc34f957d0d563ffc5d092f917ea17c4ad395d6ac5749dc34f8fff023258ac42188410e0a0e94682562b9ffe107408c92770d3e55f43558ba125f22fd42f895d7933a01ec27391332bad518e9608320a4ef49dcb1595a91ffe58f4b1f962502322e84a3184712c7301ec32d5463ab52589431883f3207e58dc2fb87610a96518c1d480110e122544338925f105e27246da8d0728b149deb1595a91ffe58f4b1f962502322e8422f84191076210c328929b175658dc81f925f102e2504339916507e64c9cb1c89850d9e00643908e110d2604244b392d710ee49dab1fd63d2b523ffc040841b0cb5541ea838b8a8b7f16fc55f563dac5656a47ff811917424be45fa85f30be201e44a0807b073a40fc40e93272c7a25fc92f80eb00321b3cb1c857aac7b2e8408c8fff17ea4be403c807b2b5217cc1ce881d264e0e9c14b825900ba00942f883f308be106494d925f0ce658f43ec86fb108a58fc4b3896510ee26ac9f289851a261fcc794916503824b6c93b563fa3061a5c39081ed0d760062b1ec705107e1f7ab15cfff02322e841f6956d212617c4b1596371086152c008848700f65874b1dc6cf0f3158de38383a90bed58ae15b8bab00f157c600696369fff57c4ad481191ffe1a7cabe8ba108f211fcb198f7f001a25444cf85b522c958263648798abe304647ff869f2afa2e84b0481ab1efe0044af886cd03560034008961cac1304647ff869f2afa2e8497c95f10d9a569cb0e8f1f9e3e0032af8d6132aee083a7ffc119174258acad496091ffe205cb19883b08513ffeb048ba1023258acad496331ffe0034ac591a89fff2e8408c962b2b523ffcaf884711e9557c681f85f702a2017c02e92e727813ffeb0481192b522f0c9938ba1023258acad49609178600440068941189e4efcb198843108220ec7ff9639130a1b3c3fc8019069e294408495f1084558e6008960d801a3a527ffcfff2c1a1212b19d58b0be558265d081192c5656a404082b71eba2eac27380790b2a573c2f996090cb556be5b78b8f171a56bc5bc560981a20aa4157883b102e0834b04562b87da55b47ae8a450be23dfc2a592eb2c1b01849da4a4587da29142fb557780c24f027aec2b71f2a4ed208cc1191eba20741ce83e107c6018c28885f69ebb2e847ae86ab023255dcb06869f07e658ac23c847f293a589c0a783a712a21f7c42096370d921f8cb19563780f626142dd9458ac572e847ae86ab023255dcb06869f17321b2436696132c5657742155635823e3b12b19c99b12fe257400c89432c635754b17cdb724a558b63f187deac57424c20c8bc125360044993925f12ba0064b14d5d522c30b243b1871122c1) (ReplayFast.packedGroup 6 0x3622655cff12b220fcc6554e7388361f8416796ad2d3239cc3ef569985d25a62b56c42d0fbe1a3412a9597051a19441ce85f8ad571b243678484ad530abc154828ca4171054177920aad4f17e40b9862e9fff115422987092afa2eac1d485f903563ffa655d27717422dec5c48b91138e32aab52c69312ca32cc4de898b0f4e2e2469c8b7ead47106c3288010ad4317e41d387dead3f2ba41ab8acea97f2e64aff94bead3b0964384569b8a9a0042b49c41b083a0044328878b0a9957ce5a0863b16bd52feaf98b99297e5a4ab4bc42b2c5706acb1553a1810201f49d0865b10f201e2b49d5f30da5427e84f8b3ca9732dd4a5c8aecaaf72bd456d82d32af557ce5cc96532be5582604095cb28d557ce08c851d090a12f426095f317324ff430d858f0c3a0d0442b946b2d2658243f3842b034e05340d5962b2cae1f7cb4b969985ea0832b2bc7dd0d16595ab4bc2590fbe1c143db842cac13105cb0456958e121c142768761104e5192b49d3fd05d24b0418e946304fa0ecc0a6916d085557ce5cc96532be55a465a38ad915e629a455e55f382322e641a0861d083a070420c93fd0b1e147424284c12d220a1c13e95f305d20c741d9837f2946046ab48d4632d213c4e328878f1e255a4620c95f2a437516490d9164abe70df4af9546385d2518ab47d57d04b21c1438484ed0f3159b6b368b8cad1b34dc5a3568b80f61e62b44c3a90bf158c65c78b8116f22e1cb188af0ad0f2bb43888aeeacff2f9c1f09086acdb2e045bc8b8715ae55c6388932d8ec648f2216c3a507320a321a0c1190a3a0d0434f86ab085a55f4996967f2cda44cc2c793fd2ae20d2ab42c0032d072bfcb40caf70b6a2beaab8c6c92afa1f8cab88dfd0fbe3c74851963905e624d40368108acff005c6d98f7f03560042b3ec5b12cf750dc5a456778bd21c0c2a58798aceb35e457d56618fce5972996c42d06821a7cabe86ab023214742fd96711b6659b436486cd22661f8479a858f0c364ff43ef82d12cea59dc1f9842326aa0fac167819d051a046c12096792cf659849969646acf72bfc56e8b07154e0d4c8e68ca3287d59e69ab8ad8acef1f84b2e8422aceb0fcc2108dfd2c720bc417993bf264e0efc4a58019202a59ce91b8806ace317a44218702acdf2c247178ad6acdb0d04b34d653173159763ef8f4d05da01daa8cc7e51bf936ce00a84ef2b4d10b61a0869f085a5464239965d2cd206ac32d8db30fc637f4a7d566b96ce415c59b566986825464239955cacbb0d04a8c8479002e005421681190d561a7c28e883b108219443ef947505f227c4317817d02fe0c8c5cc964386f23b12474cb1116762d0459f88e91685546621681ab02320d04355951908fe163cb21965d0cb653ec6d983752bf15976b2e9518ac870464a8c858f0c3a0d0423f842d0d3e20ec420955d0ff23cd43ef83350356468cb218422aa6759a4a998802ac3b01e4211442d8232587421656699c5e598e56a887315a5597e190831b06e60372b2dcb33168a16bc58f564d8b5e2d1ab00c17d02fe0c82216c341023217eca8c861b085a5804b29847f2cb6000c5828b0b15fe2c0c5838af72c9a21ca6d9c07f1b655806a8c83410d92594a216c1192a3218741a0869f2c5610b4b2e87e10fbe387cb0085f8acbb0d04b29c47f2ab9593675e8ea0ac6f2bec0738aa6aaa7554c56a560797062c845a38b7b19222e22aebc2b7108910b620f87e5085954661a086ab0d3e546408c55c183d601e2ad2caf9166e01b456345c98b9216c4556558f85ce0c82a8cc51d2a31432eac78b3297370dccafc442dac6e58e43ef434182322e6c1a081ab0bd23d742168bab1fff152c008442d973604641a085e91eba06ac86593fd1e3a163c30e85eb0a3a117c24284c1085a10a430d81ab0bf6210c3288a15001a4c9c338964d128110b60d58f1d0d9e3ffc32d842d1e9658e405980f714b13ffe0d586511ffe108a865c51d0ace4bac00b8f7f00210d065cd81192b82130425e95d70b1e186c9fe847121960d041a595710da6569415b8428ab4b424421487e32afa3d7403c95a52cb955c603f807d2ae21e648484f1d84ae003c3458f1c86834ff430d86cf06820d2aaf9c12314b10d06af9819d2ae2581c12b82f10d160d04100800315fe2a9c2e78b08aae3069c0d1807705e602ca865c11917365704aeb84710b1e12f4260851d2286117c86593fd0c36594cab887e12cbe0adc41c842326aa1fe40ce81a302360dec2fc8f4d0df6395403b565f8fc24ff430d861d0bf60fcc84888450fe6597c0d381a300ee02cc50887dd05a21c1412096632ccf2c2c56c96658772591ab31d35726b659861e28e2f22920e3ab2fc1c10846048cabe8f5d00f20404b2ec7dd0bda02caab8d3fd0c362174b2e82b72ae1597684888450fb21f6c9de957d0bda108c9aa9657816601dab29c5fb0842107cb2b878f2ad2594ab2bcf132122594e993800d24be006499e8940a19704645cd95c1097a130428e91430bf6117c3c28bab091218742c7861b27fa3c4c3c28c1f1ffe432cab8c42326aa594a865c78507e60abc154957d0f9619c43ee868b00f255cc508834f219626ecab88bcd96162bcc5bd8bcd171955c640383b7064207b48f4869712ca26ac3f588c7161147a64638b00a19723b465087eb16122de48658af09fff108420f95690382)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59260318263019e01e2b1fc0d901a2018c848897f126a413c4c250b18be24f742fb4a4589120fb402f80610be217dc0d28f651c3e4d34009940327821c1c3ec90b106990e0621683810a3a450c24284bd1e2604643c2856727fa42442c78a45179a58fc3298a150bd21f743838f9504fa09fc19095a0ac7f10b428e9143090a12f478981190f0a159c9fe90910b1e491442587d90fb63d2438285ed04a609f413f83212b4201dc05980f514b1568600693bf0af632ae0848941077e41ca522c7850fca291492286530bd23e546554d639d162e747ce89a5134632cc65b8bcb1ac62c04afb8c551605358e6b18f2c8703557425e842d0f0a0e043ec87030e0a139c1f685952b0220cc15255818be658cc3c980a926cb424403b4381870204642168785108e56043ee82d11e921c141f681e70b2a02ac4a18935130a266c1ae9364ab03046421692450ca655741c084c10fbe1a2ca0291a32b020df4b245581ad4255ce24483ed00c236042fb820b2a5b573c190540580be12242ca80d501b2033c7998e8b128624d44c2899b26cb0fd45e74381948a0e028abc00d22ae0d32522c2e705e20bcc4a58999128224d41df907313090e0608c842d0fca49143298785108e55745e187df0d160e04522847b0b2a018cae785f726ca1c04ab95365a5ae03447a29484948b0fb452287070bee0ab49a6834c8703017c244859501aa0364067838128093a2e7459364aa472d045af964f199950161a38345007208949a153f788162b82216c42d19e65ac46798b99293a418c9eec1a52b9d16a62d486c2995700348ab8a99069910b6a028631085a046422f955d098212f47f88cab2b424fdca91963f2d6e56043f592d701ae0d3c9ee8a11023e0bac01c5523aab217ecb6253f788be18c4ad08ff10ace12241f696c500be17dcb1f96b71eca4d343f580a9069e047a655cff10c62117cb6390012a465b0c655952927ee4b5aa91d52d2a455b0e8008cab2a5228447a58f450686076418f858f01b23d94a4e552d869e54b43f589a5134632cc62f88251fc25b0cb2756c78ace12241f685f700c2069432d80810a9653cab62cb8f296a4b5c9f355a1ad8a56845c756c5ac7e5adcac656c38ee643945bd56c186ba55d456056b7934a268c6598c5f2d725adc41456bf88162bc2b5ecb0b08162bcab5bd6b508165adab5dc34503b22832902c1231422481408f555996e62e145c89559175a34e2b5ccb0b16f62e0c5798773177d5adeb5b8b00ad6b5ad457456b7a1ca2c12b5acaed1f123d6aa94ca55000654a458456b18be252fc1f656ad91ea32dc79683bf1d6958ee1fd8b00a80b10b422f93351fe25ab45e690010fce548ca9496b114aa4b5c06b85fb280a1f74b1d56ad9fe24cd4216845f200232aca91952914aa5ab4a5f56b3a07e121428e85f0ad633e2cac689ab134625bc62f8bcb25923d7c1fd950922b233349298b5ead5b4fdc52c56a387f62c2ab50d2d714b1548e58483fb2a45593e1fd8b04ac7f2c24578840b2a4558260fd8ad8885b10b46c58cf38c36159a216ccf3023210b2ae6c6510ca65902acac00d02a110b6b0486530ca256543e1842cab2b2f3422f87db17325654af6442d979a117c21695ed0bf60d043ef89bb1cf23284b1d952f2b9958ee72a82eb239158265e6845f266a49143ed94bf2b2b17ec2c79404979b2c2c5c68af306c20fd45e654059fe20d044dd8e79194253748728697170207b4a0287eaa97f17c4b19927780fe39fa679c1190fca491432986510f8633ca78ed60d1d111f0e34681e9001e07943c688470f860ae2679c7e50fbe32aeb1c82f105e6261403c80772c7910b62b3848907da47742fb805f2c7d0d068f488071a723a7208cc1190a3a0d04a5f8cab08a611547ff962b085a1aac23984790d9257746798f1d24ee10aaa83cb1d1686531e2de8ab8a95b52b43b5876516e952b65bb877316fd4e86aa98e152cc549deb5492c107c23c8a78ec5fb07e62f9c031814702fa17e4a31961f0c6220a44e489c71b6a31f4b118e739a6e598a216c34119563ffcb15845508a652fc08c85fb07e6117c739861b08e210b4ac88cf32c9d10b61a094bf1956115408c8e732bba4ff47ff962b08a2114c78e842b05525824add969908593c7620d96932d46307c29f80109ce70d046558fff2c56115422994bf0232147422f848b0d9e005c6798e730bf60fccaee8f1d2b0656447f89277174225acb114f1dabba0f8421588192d525a64add4e7387e62f9c031814702fe17e4905959499e75a8c3f096a0995752fc1a081190a3a5aac6558cf30d3e1aac89993fd1ce65a3a679ccab02321474a5f96ab068217ec1f9845f22861224242861d0b1e186c9fe84c1097a096478e968f0fba1a2c67984ed0bda0ecc1db92c12742105c20a946524be0034a5653a1aa2a541c702957e99e71c1c15b963b0a9633cc03d4f1d87e6106c20e8f1303823c7492f800d22ca4d0c99380191282046c39086730d26531c9484cab82321474a5f96ab068232ac34f86ab22664ff4b158e732bba10ac1a094bf02321474b558cab0d3e1aac89993fd274239ce20d87e1059e10b43ef4cab82321474a5f96ab068217ec22f84890b1e186c9fe95912d5a32ac20c8e732a2a133c40196af9fe226ec4de8e7912f61a4c5b58b6d1ece2da2b56c2e92582518c18e82010fe2) (ReplayFast.packedGroup 6 0x17a442696ad0f221bfca7449e581f61f8499f869f0d921f7cbb286cd13c95dd6a9e97752eef0fd4575577587ea56aa4f2c5952d0602ac4f28ad913320bc4b3249e5815602d416883bf13ca2ddc00c8ad506c60bc41828aef2edf23745e58e9893cb0efc05580b505a25dbc4a18ad106c60bc41828aeb196e241c4f2576f877e5d9cbb79773aee63f3457157739f9a5dc62da8adeaedf02ac19282f12017402c4f0576796ba2d84bac82f105e62642bb2d5191caa0bacb76c9350032266c4a1918713314cfe07d845f2ebe159c244848707da1b3cb7697651f7b3ee47de8b2b267e2cd27ded7671f7a16b459e8b3f267a2d0abb3d76716c15bb6b9197652dda2cac59a8b2d16625db6563976b8e42495ab76d6ed2eaa5d9c3068b712ed32b64633c67303f6319c4f6576796ca2d6c8158accaecb360402f974f00c2355c858832103be49d2bb0cff12b225bb4baa97610c1a2e0c6a782c90ec632ccbb1c98b0f4d5d865b28b5b17ba0efc1648ec8aebf03ecbaec6cd2bc3347c58895e116495d6eb768b2ca0df41bc5a3575996ca5d5e8c38ae6aeab2e243068b60addb5bb45bd575386ee0d1aba8c32106360de406e574f8bee43d470f574d9d322b829b6d36d118d5d2e46385a11c995d263b58e4cae8f0dac65a55d1aba22be274cc21b1d315d1617882f313315d0e4039741877e0f3c561573f900e200c74e87112e7b231c583573ba02e3932b9cc9a3135e317c43b8e4d160e2b742009490ad73588c6db96b8ae6f2c145c18b5f21a62adab9ac34502260d32b97c8292c9f5cbcb27573395324d0c1a1573186e60a6ab97c7732e415cb65388ad0ae331c443d34f6b9ed65c6458256bf96125afcb18572b97162e3c5c28b7d2a8a2bd2b94cb0700da2b52b93cb0500da2b4ab92c0ad00714e7e9cf8ad4a14b4294586572396162bfc3068af8ae430fec5815713960a2bdc5819713160d5c6e0d4971aae3f53845c7571d9af22bfab8dc1a10be942a68548b36add35ba441257199b2e2c1ab3ac2a50e095706726967515fd4936276924c948b0b6c1b08a4484bb0974ae0524b89da492a1b3c36715b55606ac095ceacfb59f4ad24ecd96122de47668b86ae2f1c0c7a785f0a147428cb8ac2f105e624d4036894aab831c1497d95c10f315c4e6488afaae2317cc2fb86511cfd432e5ae8d0716293b367e68af08b9340c4555429ba1961724766424d872a0e4414d824cae1f0504031570d95f641bc71751dd8ca601fc8ee85f30a2239fc3c29572ae1700340a29709adb2018ab34cc5113bd03eeb3480faae0f12546af570595f62b8cb81c3f522b13b1e7638b24ae032d7c5ed8b5c84c701740a2807904c55bfe5848b79170e461c578506fa0de2cea715ce2b0be15bf647688f6adf70fd457756f987ea2b82b7bc2db15e15bd616d8910ade703b463956f1814e00e2b77cae915da44fc57756ed8c1a2d72b75c70305621c22b74d6e70ed62bbc7ac8b06adcf2c0c7ac8aeaa4ab0034993925f001e4954a3256e58ace12241f6805f00c217dc87a8f6500263d3c32d87070102098ab71c00f1d295b863c88f94adbf2ba4567835706095b76006932724be003c4a08df70031560603e87992ae53d462f884ed0b2a58cc7a89580adb72c1c7178ad4adb31e441298704adaf052c03b547f85e651fab6ac72114e15b4e34996d1975a29c2b67c84d2d5a17c2b65cae901d62bbab64ca7115995b1ea4c8ae0a97f52fcb61d49d27ba1652b56c5451cfd10b613f832081f703ec3694381a97e52742ca86532b9d03ee21686d701f633cc6c59317103a1ed41c0847b20c630d4ac0817b07d242447a580cb14b159862008adc870333cc24483ed00c217c487a83809ac70f141ca4a4588162f3a32ec68b04ba1c121c0c7030e0e1a2cada826281f70e04216845f148a14742b3858f27fa121425e865d00fa358c3b096610bda1bec37f96c72cba0cf43ed80770166283407d80f506fd0cf6175820103d60c7c19e822aacc3592403b814b0bf218c40d496cf05da02cab24c68b04ae1c226b1c65d10ae55cc84887cb00ee09ec14182850e0a1f74b2b832101c203ec0018bcd1ac62c2232ec8572c921e24a018787001e25fc4cc8935130a2644b6183bf06de0fec32e5649a1221f2c13d828305960a1438287070fba13b419096b6ac7f42c42ca5365a1ea139c03e95730be606a4059936529e555ce0a0814b26ca018aa46c059253550161a68345291a00e2522c381085a1b5c2608a45280a55cc3b090f507da1bec2ca8de92c7e18c4b3096ceac7f17cc0b780a9269a066409087e72cba009aab9d405085a1b5c25e83812ae611ecb648594aae701f4244806129e55016522842d280a1d843c494030f0e003c92f857b253625041b7821b23b1501621686d7070229145e684c1023255cc23d85952c6642c431884ed2c7e59243458701280a5684114806305960ae2ab9cbcd09120fb402f85f10bee42c43818631024a387c9a686710d1655cca88837d1d163d7c08f89c9138e3ccc44e96ad2a7129161c0842d0dae0464522847b0b2a5b243b096caad9f000c5848b0d2d9b0dbc65a56cbad42000c5848afb15fe2c341b7863b19695b2622f95810c6258fcb63c00316122c04afb8b0306de1facb62cc0718a95b0e3c4940328ca4efc827857aac931c14b1f825d2c92094cb5bd5a1264d)) (q (ReplayFast.packedGroup 6 0x397c22f97a30912121c02f8b990d9e47dc8b597b7076e5eee7f895912ec61a4c4b28cb3137a262cadc8b7b17122e0cbdcc7631b355ede17483ad03b65d42bdac60d165d5d8e7f8959116d22dc45b68b6b29a61d8c1648ba12ec535de6bb90e4af672e345bd87732d995ec65b78fe12d995ebe00795991f0a0a9c3e557ad801e0894acc57ab90661f7abd4d04b17015e9e59f8b4126d62b8abd2cb2d165e4dac57057a3aeba2e62bd0cdb517b5581e4e489c71b6a31f4b038d6b1dea2dda757cb1b16ea2d0457684951d5d5e765c88b7d17162e1447c978b8ec6516abbfc76515dd5666acc800e8b772c642dd8b3eae9f1e14a54571ba2d601ecb76c7032dd61e62aa2c6ab05d211f49609463075a38240a387932cbe096412a898512ba3d464a180192a8a266a259c2e90a220fb496086ab075a3824a31814f0f26096412a95fc81f7117c07d8075214612cc6798817103a1fb43f98855076e5bb4752848920c652fc858817b1ea2150c031971b234e000c5808b0327962b72b8dcf4f0cb64244a3f81a924c95bb625990a319e603ec40e83e7186a1444ba788170fe656ec858977f29255b96b1d9588ad7316b459f564580065c9cb948b0115861d94a445513ae3603f2259c0fb2a26428c25986cf2d56147481f963eaa2f5ae4ae095231ebe1dcca8444b3aa26428cb2284b2aa17574ca7e93712a16545aa6dd4db2bb1591603a90a32ace01d442c80fb2a26428c22f8cc12da65b942fd858f27fa5cf4bc396ed1fe25912b76c85919825b4cbc3845f2dd95e1e5bd8b7117122bccbafc76b00b15bb6b69975f2dd95cf63ed87f12f2a0a1c18e56edada63d7c4e38c7d10b208e4b7686712bd234c4b9e575faa125414bc3973781d62c02b72d5130b2a5b94bc756b9ad7227244e78e791b6a21dc964973721ca5602b72d51308f6165406c806301a201d47a88f4b1e9e4242b69d78b172157b6b789264aa27428c03a80fb090e1b3cab380fb2146121c367848900be0fb42b380752a261f642f885f72dca34947b2551388be0fb4a89558195d2102cac4551380c2017c6c0885919825b4c0f6820b03b61c247f895792d72544cb2283fb2e45428e03a80fb0d3e1b243668f3521465d7c30d949b103a1204add87f3076e30d416885952f1e05ec055924d00c646ac40a80272b02048417890910be603848d395ed0ec218c4bce8b0315ba086c9e184012f3f36ec947579d87f639344e489cf11da21dc9b0979ba02a2bbabccd4f5168557b65868b7d17163f3457a50a381f61b3436486ab0d3e01d4baf95ed0b1e5e64851967bac0a59ec0018af715fe2c0c5838add092a4eac10d876b0d895e66bca85fb10b23304b7697969d5f10047575797a9fa5e2ca5695c1138e31f4b9f57958fb61fc418f55ed81f61b3403a95ed2d095e4e6dd8332af23370c560578fa162527473f978980fe573a851c7e321461f7aaf6d75f01f61b2434f80752f125c5caf6578d95da3f345ba55eda1ea57b2bc4c0fb00ea1a7c35586c92ebe5de424097891cfe01fcaf6578b961a2df45c5918715e95e2627696ed0fb61fc42ca831b01b256041f785f304fe3d3c38256ed9caa3d34b7657798fc637f2bb4c6cd29f55b4eba790b1064101d603a80fb109e109c40b88190a3a159c5f382870d3e44ca99fcb65267b2d1c68cc5b91579319e9ad8ac294932ddc5b48a5115a1279637d87de896740fc242851d2c7d01d64f2811901f64cfc259807508be29245858b712ed22dea524c0fb02324cfc4f284b300ea0fac3f0845f149217ec9fe8c671a322c04afb8b03160e4d3c5618c99175a49c268cc3eb2e8626ec73c88e1205634645b689ed15a940ae5b489ed15a1346699e8d192b2254bc5b5932d159d3466b709649059e089c106828d1a320bcc4a089ed129534663f087df068a1bf43f9884698cf17a4bbc884d041a5ab437d81dd0fbd2926259807508be52fc2ca80b52162292458095f716062c1c5618c99079e0d8c68c4a4994922ddc5b4902b15a129265248b6d18ce2b52524ca492cf25e0c33987212da52926bc480ab05e22504524894b069e2942bc4c7e10fbe1bec34588472de21fcc93244b38fc21b3cb558853248a40fc02f93c5108e194c328878d2b2901d636a87e100ea2c2c5b88b6516f62e24259858f2f022bcc74c977d87ea0d644768909252912cea5f85951e9a03444cc40758fc2117cbbe84b30bf6163cbc0978716ee2da4575872100e95e1e99e8aef2f0b3a6478acf15118d4cf699e9783a30e2ba2bc0c2e706ea57e43ef977f83be2832bbec7e116022c0c583934f0ce61a4c659898b1b361d843b18847160a1fcc7a68a11126912ce25e84b30fc252fc2ca8f131e9a0344b78807900ee250c00c8c87230e4a6abbdcb15167616f45585775963a2d842da8b42aecf16d459f57658b6a5d162e68aacadb7575458d5289958a2b242de8aa2a0171e4400749e581f64cfc3f0869f0fbe1b3436486ab02325d941f589e50bf618742c793fd2ef25a0c8058ad92e8a5992805d00b16ee5b6c4dd88ed1d322bbc17882f30031402ebb383eb201659e471789bb138223b443b92892eee5542944cf352eea0be405880af0bf2194c32891a3001a046cb6c92892b555dd679a801303ce592414695ab059e01f408181c102364a26bba92890b6a29a4554500b864a0bc4179900aaef3) (ReplayFast.packedGroup 6 0x5aac27690e30d160972871c5112d5613b403c87990e0a1a7c7474dcf804e1edc07d81192f86373c1f183e1102e018c42785112995373e08c80fb2f86373c01383b70f6e117c8c98f851322250c4cf801913324a1c4a086730e42438c3495193823203ecbe191ab2dba46ac08c80fb2f8600ac2a185ef1c820fb42ca97c102f6464c3ef51ab823203ecbe187b700561a7c366924d2986584cbe085ef076a341412c919302f632226e7c0270f6e03ec36486cf207e121c2fb83a30e0e1e143da90251b9d009e3db80fb0056046476a9309103a4d945fa85f3052e252c03c8077004a01ec4cc814704b20eb467a82d10fb60bbc3cc8849132246ac3f992db004e25142ca91ff13394d96984811901f63b543db802b26ca1f847c289911286267c00c894b007600e44cc9287128253042fb96c50fba0d34bdfce11133553064a085ef075e333c70892b8a50f1b349435365a612046407d8ed526ca5304b6ed0931d1d5b1638483ab0fbd53062f783af05ee3a3a9b2d309023203ec76a869f249a5c5c2f783af05ee01dc32d5309823203ec76a87b7103a373c3f08dd590a61e144234dcf8f6e1b2407d86cf207e424c4a0894308be00ac4a581fb18aa257c62f807b00f200e401d96b30c6243d4b55806100be04646ea87d90fba0d3498447b79b9e03ec015811908be1edca6097c326ca5b14be78e41212617dc87a8985129601e403d83a32f7e1fac38389a50f3232cc41b88172db95f3ea6185112f8647747c291c8af9b0bdc8e45365ad8a046407d8dcf0f6e5f0ca60802b0dae12f49b257c3a2d617bc2595365876e4d943ec87dd1c82424c4c2894b007600e44a0834d03f649e44cd4e418fba17bc720536588be530c28894272f9a530c2f7863122a20ed412c825f0dfe018c0bd94b526ca5892b62cdcf01f6046476a96c49bab5d3ca548dd528c93b5617a8ed4ad8b530436b8dcf01f60464b6287dd075a0ebc12c81472f855b16a6087b71b9e03ec015811908be5b14be6cf8529695b1631896c50bde0ebc923c2f71e954776a6185ef0966493431897c1076a096412f806302f6491c8ee9624a48f2614923894aaf830bdc1cf807925e95ec631896ed0bde0ebc17b93a5130a491e00c897f2f7e491ab62d0930e0626144a5897f0ec25d1ab4ac17b0165454617b82ef073e26144bf8b9d22a21c12a88ce5900c5530e2fb83a30e1112ce17a84b2a3bb06a40594f858ca60bdc0a792132c491ede8ee802b1b9e03ec14b82590be605342f884ed0232117c3698f85075a33d4b4c87b705193e165fa8c11050e52d43458f811f0a003aa5ac985129625044a1904b03f65b128eec0fb1b9e0a5c12c8bf5023247741d682f5174a26128eecdcf01f617c427685f3029a0a5c12c869f0e0a4bec35597b704d62fd46089589130a266482589a5134631f462f91dd08fe47028eec94300f200dc016802b12961a7c38287610d1e1b6c36c879d0f0a25fcb4a84031a6e2eec41281950a1a1cbc4be888d0c96267a6e7d4b501f6530c83385f7028e4774a60802b0dae2074318845f076e0f84031847b2a225ec456b8b8116de373c5bc57b1a09626946598ff12d9a5ec4a928fdaad9f2dcc5c28d77172152d68ee94c1005603eca6190670bee051cbe082f502321b5cb678ff1296a18c422f83b72f625f2c5c094eb9aee2e32a61d4c323ba03ecbe082f529820464b5985f12f8e12f4b568255075a0f8414294eaaf97412c4d28cb31fe25ec4a9397c9ac121a5abd5cb7b2a5e2da2b67c3ad04aa5f0a7b1c9bb136a39e462f8f632b9b52b441251dda98603ecbe094c10056046436b84bd23ba362cb88814705ea57343c6825b075a0fc416582b90f960794bd551dd81f60bd408c96cf2f8e1f6412a937923b95f0e031847b17315ebe5c08b8d1aee2dbaae5d6af2b715306b0a94c0a3bb03ec17a87df23ba5f0c32888332b965ebabe1c2f50be25f1cbe18e7eaf8f17c42f98511028e018abe2c40115d95f0e04082552a6d5f0607d962720ce424c8e457bf807200ec1a783570686266abdec14d07695ede07d82972f470f8440e53098c620424a32929b26124c9a923d24719695d565c08b6b15a62bb40fd9278991b365c3b28c8cab1309540f554ffa9fe2df2700d4ad1c0153fe5bb951329fd38f63888e3d1de9373e0fd83630ee64a746e75545a7c62bbaa89c40115d549cebaa8b30a46325dc3744f3996ee3b7e1e78ef48f874bdc5bf44b384c20ed2015c0fb02320ba401584b30a3a163c9fe92c11dbe518a259c02b0b2a034407d84b32462397c08c9545207e5acc3e18f4b0966117c07d802b1cbe48c496b81190b2a5514b598631207e1f0c8b59273090a018487a80d105d2544c32d8c870102152c9f08f3903d20eb41db94db2bd635dc5bd951b15e5536e57484012b113ce617495bb059a3ce2939cff12ba65644a5694db10491f0e87a859501a24b5c17487e10ca21f7c93987e11cbe0ba48b581e90f860eb4a7b9591076e57648c18965137a56e2aa2c0d101b248c4174847b2a8a4b0403187e1075a1f7c12a82590d195516174847b0d9e4b0403194071d1d48c6174869f0d5612043ef87f1258512ce07d802b02324b5c2ca80d901a212cc23d8f4289670ba49608063075a0954918402b81f60464259851d0ace00ac96086cd0d9638240a79544896703ec08c84b32126))) (q (q (ReplayFast.packedGroup 6 0x1fccadd828d0626540a923d6e52ade16b4bd351abac8a581206fc3e1231e1564177881901be3cec3f99634a0f3009c049861b2eba2462049c9631232009c318851d023241e4adb91ab09124bac317801700ba59dc1328dfb012546ae01393fd1e9611c483c89630c6217ec22f8f4f248e3fc4a7e95d3235652b49bd933ba6762da27a5c0270bd604647a55247804e17a45d5870704b203ea83cc9631232009c2f486310a3a046434f86cd1e9e56dc3819079041e5ad40495079804e17ac08c847927fa3d2e07d8381248e463a4b1c919004e147408c96ab12c6214c7a54963804e2464364851d0d9e122c30d93fd0b1e1874b5580151e6a4b9c2f586310232117ca9f958f12c65cf4bc08f3b2346046c83c558f8c6217ecaee918f05d23044aac553f804e2464364851d0d9e122c30d93fd0b1e3cd497396ab0c6217ec5d58bd724961d8412c827f04fa196c0d4819f023654fcbca978106460d3c33694e5ab82272447697051eca16d46354f6595ee2c6474c8ade98d72d949b68afe854f0ab41534919973257fc013811901f62e642f593fd07025f348c7438185ea09541da4027804e0054229845518d624641c085f09233207440b85f721ea56ec1d0924e87032464013845308aa121c00b801508be5b3ca7297110ca642c47b2924f00ba05b4ae18381098211c410595f52b1e3fc4ac897630d26259c4738fbd2e465d848159257158d57d6a51972e87035c447b2805f0702122aae1c47308f25782ab2d62116be5cfc77a9272a9cb5b3c48c802708a611542438c6b023256dca7254e79fe257d2a72c63129ca024e22f97352b86005ca7387e3044e024cab25735802e089c23994e729f65b763f18092ad9f009c22985f7028e43d448c8455090e04648d196cf0ca20044b6e9734af330ba43ef5735ac76005422f86d5098211bc03197bb04a20edc1d6826f05d2528c06f972f82363b12b6ec4792c955b3e0138453123211542438c6b0c625394b5ac4552bba539ab0fcae70c1a2b82ac1d7b516bd539e22f94e72c3e1b34ac154e788be57344e489c71cf236d463e96232c7656447f894e6ac7711ccaf054e588be11e4238950aa2132cc45a185b315713d2e3f091089233009c229891918d600547a551098ca2194c423878d002141e6ad99517190e258ead989632a622724a724f4b8d9e1b24b1f848b00be442248ccc6b1232215440b491998d61b3caf0802708a617dc0a3847500c6115463595dd21ea41e424386cf0d92046422f8f4b123141e63288dcf002124665c893e125ae24627a5c8210d9e1b24318865b18220ba496095bb075a09ec61d4c11a9b65454a9889c9104a304483c8f4a92c72e0c5908b7b168e5a8c3b989631a11581e4128773182154b6927952cab9758ec87296a298d7009c635955cab6b0fd458055b3ab662c32a76c60d26d95396b978824a99707ec5635425903a11d4a1254c18fd6268c62f8cb510521dcca8942a7854e0a32a03d2c107594da64148c111b2e55129b2c40115e147fe68a8ae8a0f33f6c3b983cf16f53d2e6bb907898d711c45cc4c3b8a7a152c3e54c119a2a2bb23dbc5b1166d121e87a924d2dd6004212ec5ad1661009e3db80fb0056046422f802718760edc12e8bf50be217ccb1397c71822133c2888e7f07460f8414396ab0102121c1f695910b2a31ac94687d903ca5cd4ae59514890f1a7c635425d9876009c3db80fb005604643189067212617dc87a81470742097440b884f0fda1fcc42a95bb21c619c47a581e5068a0f84031810323fe121c06f84c12c6947fe22f847b235647fc984533b967a2db45b9952b27562d6a984cb5d25b342bc59f51ffa3fe2c8c5a48b731716125496c51ffa95a20944e48e791b6a54ac6bf8f5b0e1e5e628d5cb75170a2c6c5a08b5f16fe52b46a7d3ab1a0d097607d8c3b004e419c2fb83a30742051c87a90930f6e00ac08c825d1a9e1f84328800f21c6355c0f28dcf23563c8424451ab9fe21f841db845f0daa11ec2ca8063251a0a14b9a82b92a2a1d84adc9193937639e46da97ab1b865ad2871c69f0fbd373e3f088531d21353e07d87b71876009c83385f70742046401583b704ba0e8c87a863108be373c8718ff12d9e52b441289c9138e39e463e95b91a9d438e34f86ab2b6a31aa7b1d4f92f3a52b48a096071d5d373e01380fb00561edc61d90670bee051c79096aa98d75774a78425da0ce424c22f895d1296266463590670c62373c12e4c3b804e1edc07d802b0232207461d96272f8e0bd4a034c3b88be419c84990f5187619447b182f52676003a7b1c95d12962664635c99f18d6257400c8711265a250a635c6c90d9e214c4a0895112863c2c38b84950ec2378a61dd0670bee051c318845f1876097417a83ad04aa018c63595912a163fc423d94ed1ec6200ca6992732a4e257c62f94e498d7018c36684812bc1097683390930c622574747909312fe1a7c12e4c3ba0ce18c422f86c90d9e121c6e782f5075a07a4aee95150b2a02d461d8ad116d25eac57581fb12ce0b4c1a98c6a987730ec5678adb158a2b4c5648fdb26d130ee3368ff12a6227244128fe10ee607ec58d8aed1682125461d4dcf8d92424c346895d12fe09764a195dd2a36266a013c7b701f604640138dcf17ea17c42f982972f6e30440a683a3050e09743f08849109a1becadd425d8a22) (ReplayFast.packedGroup 6 0x412c4d18ca118be495295bc5f90a264b04943ce0907660abc1325285ac060dbc3f589a31942317c7fd9255904e3f6c92a92531516292c501827316f549565478a4f140e09cc5c1524783c60a9a8a8cb7b171a2bcca5d8ad8a2872de45c08ad715e248449294fbd850e0fc2757c94b1336250ca5d898497bf0a1c1d841198d0a1a1c01c40fb96f235fc5c0407595222fbc742402b802205342fc402780ea04648a18eaf17be450c75780750056009c28e80fb09123ef41f685f90c422f9c00b801525d6046422f9151269a054403f807d2dda0b3c13491ab13e230d464395bb051a0b440f691931fe21a5c4af8c391b5e15fc92390a8a3275b945b9515180ea00ac013851d01f6122c757914307da17e43108be709824bac1f0814d2bba20640e094a30fe604847625143805603ec03a9334a1470f3c56b40fb805603ecb1d90a2854f0a9c11350e387f642926a2cb05161a2c0c6a28adc9ec72cfc5a08ae30436553207dc02b00ea009c28e811901f63abc3668fc32c26213cb534f139652155c5874eaf80562e6207dc02b2eba03ea733cb2916be57145734ba1a5820ba4ba840fb81f6009c5d08d4f97ce0f84608c85b210d2e860158075004e147408c8ba100c6051c0bf8dfb075e0bd417b85f92bfa13bc276825f00ee15ec0079618974300ac013851d26a103ee355802b00ea009c28e86cb2c26083c22885f902e6053403180fb07c2421c3e087b5296a1aea368c21b15c10e5669b8ad281f700ac365961301f50c4eaa686c5092a2c6a07dc02b004e147403a96a6805701d408c802b072a1f8492280fb06264a1a25ece6716c90e862da8b20862700ac03a80270a3a03ec8a1839502321f8442687611f861fcc922861b27fa163c30e85fb08be3d2436884c1097a11c4189814f0bda05340e081231742579cac883a12b761a3412a83ad076e0d1c7f89515232620321d0d69905ea0e841d5807929d12e860a6814f256e3c4cb6296492e664c9c92f81091e525efc4a043138702463c9d282ef05ee4ae4a8a894106260062368c45f207e4b9c2fc96c50fbe57741d083ab2b221b4415d828d03da2e845a38b2116f64d9c5b84ba1a74256447f88ba11006262c4dd94bd11c24bc2368d5911fe25a9458b8b3d16b62db45b48d0712d235ba07dc39500561f84366847921c603ec17a82f7133e4a144a8439580ea009c36883950c3618742fd845f182203ec00a845308aa11c42fc815100fe5bb47f894fd26e234c499d4c1180ea009c28e86d122860e5430d93fd0b1e17ec08c845f1e9230443158ff12a16540caac8ba1097a11c40a785ed029a271c747854d2b9a0bd412a92552a1a0eb41128285057130469fe958f04b22f5a368c02b004e0e5430d93fd0b1e187403a851d0bf6046434f86ab0d9a11e479a856301f654fcaee862b2a06053c2f6814d093e53f4a5186d10a9a01e412882f52b3207041d6821102360edca7f979d1ec6201ca56950513765e8475746d18c56127c2a69465001e497c8b29459295a00644a8895d0cf6353a1cac02b00ea009c28e86c92d5600543678f3525ce40fc30d93fd0b1e18742fd811908be17e41ca8c11269a05440cc811b2b66545c64396552c9e1b42608cf352bba0534a5181c102363d2460893e09e93518c174827d280d3046a6d97a72a2a54c460889bb0c7634e45af439580561b24367903f00ea17e409280270a3a3cd497396ab0c364ff42c7861d0bf62eac5eb96eb2d3a3d243b08787048209fc13e8011269a066408d86d119820c84191834f072a2d945a38b910c7653921cac2d10da20e5496891511392271c4768db52e0a3d94a8f8c7d1c9647a2a8fcb7d2a2647328a8d5c122a10e5640389b518be23ccae0839516191b46aaf96052e861684ae0402b804e186c03a851d0bf6046422f802b2ca6574c368847101f6547c9fe95c30fba1a2c8c7814f2391574eaff802b023201d492287e5004e1474b29858f0c3a03ec24292b309820534a5181c12ca1570e30d93fd2d3a17b49599456ab1f186c9fe953f0fba1a2c8c7814f1d1d54feb4e82590bda13b41c0918f2f820ec2a5ac2512d3500aeaff802aa2a30efc586402b804e186cb2993fd00ea17ec08c845f01f600ac8a88ff12ab2540c0a794b505ea09541d683b72f5e5f2c82594d7134a32cca9797c8aa0717e41c0918f05ee57f28a8d3fd04b245443ee868b231e053ca5a5151a7fa1c242f68381231e0ec417b9151133e264431d897e9f7b1b24367848a989709fc384491996fa2e1457a8b0d2baa2ffc74c40df97122db45838ad5157207ec1b491308127271cae640759232009c28e80930fc2037c5f3861b109e20641f08075002a005c22a8c4b1e973f747624963965e2caca448ac681bf024c3298651023224644b180270bd617a428e85fb08be037c317805d02fa05fc7a592eb09120044b7595031f7a590c79b5503aec656447f8869312ca26f41d782e905de5eeca8a83cf2cc53d2e48c975d01bf258c04980df004e4ff408c85eb1e964a1eb258074a0f316d45ad4f4ba31e0ba4177838105ee1b5423893a5133600644cc8941062738444a140df804e4ff408c89190fc217ac871847901f60e0417b8991250e267a049c9631232009c2f5851d0232024c5f386210c363d2cadb8015002e115483c848b098259dc06f826923460b3c8d589f1186a)) (q (ReplayFast.packedGroup 6 0x2b02296cbfd060d141636585052bf506de0db88828a0b1b2ca038b7917022c7c3b98b451a1225bc4e594e110490d9e3538026867312dc38686a90b760ce439f90b9028e14b41b382ef2a7e14141db875b16f22e1c5c791b517191d6e82589a518fa1d6c4028b908eb726ac73189a518fa20145bd8b8905921dac3d3452d828e0ba496096010a0b3c3c1d94367896e0ce485c87410b761c341b38b79170e2e3c5c68ad70ed61d6a1b3c1590e1a3e744d289ab134631f465b8e6318be316c1b38c6d153e285c52f8b912af62b6c57a8b8b05920f3c6f98e8507fe0ff43d381f70a5a14144414c6d8cbe18c414b4c5b8bf618747ce89a518fa200cab5436786ce200c579840122a11d6e5c7936518da2eea32fc829104a55143b5951286cf2e449388ada867316ec25b86a90d4e1a741b3865f067214845cc94350b310ce6174875b25824b0c14083ad067237f232fc3670b7612dc353869d0cbe4d94b18465f8cbe1d6c29085911731197e1748061289e0f6c140834f075a0fccb9587eb18c213fea56882686cf16ec25b870d07060d9ca56966d06de1fac65a89a518fa5414a878c5b1ce62eec32f8acc86cf2e3c5c8836709fe1faa2ddc4b70d521a9c34e87350d961d2c3a48757028e563c2dd92c128c6382406c83f31de516ee31881470e1a450c17785bb075e3c1c90583f32f5a4a149fe91a88b77015c0bd85990b763fea8a1d14326ca0dbc3f5850f134a2e440728adaa6cb4d945c755b3a7fa17ca8a1d57b22a249548a1558f828e17cca9fc61d1731540ea818b208af7107420c841b001a15eaa86c14707e1540e587860d16295306b128bf4a9770b4cb838ac48af70fcc20d841d0af54dc69b88bc08af74a6c92f857b297604229cbc651272d52e62de9290a56b1a0c143968f2a7e43ca6a7d67f102d12deb0a84b71a9e5362930d4d917ce0a1c608520187e6463a287c36f29825f1428751dd843639b41698bff238d324e62f8c932a12494caf94f6985ea0ed415c814d001d3bb617b926092ff397c1038be68a1f52e456944b7804e585425b86830a1e480477688cb12fe0bdc0a78f6924965bb427391dd2afa06aca325201a402492cb7684e70bde13bc4c282f7256a47768ee94b5a5820eba95ad57d03565392287c68305ea45ac130850f09ce13b4382820300c61e640a3957d096548064658f6913093bb625b86832c2a009c77682e90d6a081c10288cb2402492cb7684e70bd24b0495a8f072be1480634188cb1ed20a5cb8d807b00ee01e49fe84e7240218ba776c4b70d065854776924b2dda17a427791dd2afa06ac92f9625001e00643b59502a3bb492cb7684ef0bde17a427384b323ba5ec2870c7052afa1e62776c0272c2a12dc870868311963da4b8d8eed09ce13b413082030e0a0a5c03187992afa37ea7b4c2f7029e547c5fa85f92d1e55f427384ed00c652d40064eed804e232c03d80790f3238f64e28704919713bc22e87030a925bb2287d16b04c207ac2768705056a1e6225bc4b7200113fe5c28b7d17161d8c33d88f9142e2a7c4d289ab18fa25dc731896f10e63bd47b486e9225a1b040b584ff119512deb0a85d3295a38f425b86710a1e18c4ae689c9138e272c6da89771cc63bb45078a5716f22e1c5c68b8127e203ec6e88711012e1b9c37487a50a4e13ec22484db039e24a2776c6312b9a272465086a105d252b465a834f063e1a1434396f1069e1f64932835d2b1a0324847450f85d252b42878eeca3832584413450f85d20dbca5687eb1346317c41383f32a3e543225bce3d2c2a52b41c185d32b1e18c4ae689c9138e272c6da8c7d12ee398c25b8b79170e2e345c080fb218e1c4433d8c8d0dce1ba43d28c210a4e13ec224886e896f585401386b50db2081410382e90fbe009cad98591096e053c9438319053702cc3f380f7053512de1748027096e4a1c2fb850f258112de01381470bde018c29184b708ba4702ad9c2e90bf617ac9fe92871b5655aaac7ce3d004e1ad4b0a86d9040a081c95b958eab334ff42cc52b785d2053c95b8bf4ab1f563c2f985f1028e018c287c4e30a1e00f401284c4ab1f4ff45cc555996be16dc5a04eed970e2e345c093f12a3e2fd41f985fb1dda209aa98c5f30be2051c2718062aa172e0c6fc8b88a74317ec26785f09c7b5854a56950b274219c43ec87dd0d0e54340a7951f076a463c1d78631048209941db95cd055a27246509531170e2e3471e8b80aa6332d47ce834f06895436a8693f0aa3f053c5fa918f075e17e49fe817f0a2618baa86c6870d0a1f743ec86710232250c01d834d1916423a9c1c3b727054e86b0a950b004e4e840a686b5138a2f7c17a83b4aa17542cb3653a1aa1a009cb0a86d927422e64a8bd3fd0b214e864e2862b05060a1c101966d2a160eb417b82ef04523e7415c89ab12de2edc008925f27424a6a5dbcbb700f5543601386b4aa170fcc92a4bdf938a2f7c10455038c625d1c08454b5834e52d2a72c00d0af552d60be80b2a80f1b2c5d152b985de4ae28e5c789239544de9bc82088b8f13b43c387028b77596c2e389a3226e16ea2e3c7eb0b8e0dac563513798be20943b99136a7c30ba4009814f17ea034495b8619040e518a9d2d18f27f94e86736895ca6e313a403d536789d200429a8c06126a14cee5af8e6d15cd4bae31d8990a5a35804b2f525586de) (q (ReplayFast.packedGroup 6 0x425c1b587eb135625bc86386bf0d82268c62f89a5196a209c299819522be40dc2b69234853f04c40e38ff1053e2b445b491c503f60dac386871b0fd6009c4d28cb711f22cb4568836b16d207ec2c548f98c36166440e80b519d9162e3f589a318be269465b8cb31406292c54588f90ef2162c41484051fda030606085b1879a0c2a2c5c7790ef6174c48b85b10b15245e31f8b5c91f3542465a458b94962a2c2c5429f8ee6071c09896cd0c620a7c30d842511331eec1cac0270b210a7e82589ab12de35ac4d18c5f24a60a7c3b996cd1afe14cc0198875134a25dc659836f1fe2174ca238cdd072a299c563915f1cda431c1fd8d5b119a244c2b68911000f226400384db0dce1bb438d8298872b1e5414f8533226a4b2c8e281fb072921be48d846a8b871fac4d18c5f135625bc65a86bf104e457c220891708d5111638b8cb318fa1e54a938f611a723564284816b05fe111430b458b8b86193a2c2c1fb1ec112de6e18ae8838f04c47f885d324aa412c4d289ab196625dc4b781c715362dec5b88b832d465eccaf28ad91ad635fcb04838308061e548e28533072b457c34b8719119a244c220829909b630720e3c1312096269465b8c7d19660dbc7f881c7096e2dac56983952a4e0f3c0fd85fb08be143e468830a896f04c482589a518fa0cfc3b996cd0c62535c1e3c97718fa34e49d08c24838f04c482589a318be269465b8c7d19660dbc1e3833f0ee63934098904b134a31f41b78cb3196e0f1c19f85d3038e495425b8c7d19660b4417789970682572c2c28af8896f04c41b7904b134a32cc63e8cb7078e0cfc3b996cd12ee49541f98ff12a52535c6ac871727050f1e7f88b6b15a62cbc1ca9527079e07ec2c5830a867f2b446a38b68838f412c4d18c5f135625bc4d2897718fa32cc92a8ff129b6143c1fd97c52a26588ca9383c71ec2208c38b8d6b1afe34e46ac84410a1209d40e38c250dd214cc437824a85370dac14d87ea84c70184a27413184c62e3c0988367067e1a0c39e84b70d6a2c340f6840928662b6a2ddc0d10b310cfe1318b8f02620d9c2dd88f919021d4c19f45bb84c658545c582c9171e2df45c2876315b638b44d58e630f4e1c3425b960488131024602426386ce04c4131873d0d061ad4b0a85ba980b081c5f390f28b771cf49304409850e1cf43418205186a139c9e042638b7610245849615170e098ca5683fb1c9a272c4e78e6310ee405456b8b8702620d9c16487a70f5a1c342a78c11076e30d421a84390c3e148c1a7836d035e138c6368abb040a0c6408e80f713092f3e5f3881c91f3585447c45bb84c616ec173813106ce2f3c64087510d521d4c739973125792f3eb0a85bb11f304c46088c350c3e53622dfcb7f16be40b43d245bbac2a102409886d90dc259f2131d61508125afc2dd9615081204c41b3826319021aa43a983e71ce623e4a568c050fd631842df48f9869e316c7c545bfa95a2efc9e68ae084c752b447c881d076e5ce413185bf07f6273c43b93e529222bba47cc61f186a30422ddd615081216ea3dbcb07177e2bba2dfce4d1a8916eea568f9d180a268c62f85ba8813585409884b719020f8c6084339899e1b9a15fc97b1395098e9648db71a8904c609882bf0672098c5c784092c0a2d243db83730b7d1ede3418b4905ce0d9c6318c6d040e08149e084e700c639cc3db440997222c345c58b7d170a23e4203c76307910a6e14d89a482630ce415f8b0d15ea0b6c1318b8f17222e2c5be8a5f142e2a7c1b087eb179e2694204840718fa4a143b6888d02622d9a942cb7d04360d8458682db0fd6268c5e5832f135625bc5e784070812285c54f8edb0d8a5bcc5a44eab8d0613bc46592f9148b17e40b990b8857f0ce45228b09171a098c5c39313139e21dc15f834f077e3aaa15fd313139e21dc15f8a4504c60ce4584806d15ae0b9c9428683170e0d9c63188cb18da081c10293c1130a139c03180cd028a0c7405983b701ee2aec16483fb06da10d2989ca4504c62de45c3876b2e3e2092942c263148a2e3419c8b09170e2e043888b790ed60f261df945a857f29145788b7904c62e1c3b5833916122efc4e48db51db6272c73189c718fa23b45c68a9714ae283c36c84a5043644b49c886c10d8a19f45a2849901de03b4639886310be0afc497813107921e9c3d6850d00852916522836722a146d607b8038a2a32e648a1cba714b131b617386b5063e1f6434286872bd9318e354873f2579316e0698322987b19f435f4c0596062c14aa18adc948b0ce413180032e522c0c3b58ac306d61fac4d18c5f2e3a50da282c1730bf10a6e65b8c7d14e24c4c61e426386720d9c28286830e6a098c5c7829b0d6a081c10293c109ce018c19fce7327cd0a6e5c88b0d0e6a1a0c1b38adb05aa0f1435a8b8f15b60dac0f68c0484c7141439a868306720d9c62d86b5040e08149e084e709de018c7398263130a0bb40a280cd05361f7a131c36718b6141439a86830d6a081c19c82052782139c0318e73148a57441b7868305ce081c39a82052782139c03184ef0fd6268c62f83fb18c620a43b086310e0a49fc13180790be637f4066817f01660cfc18e4a45a78213bc63687e71de6291489ece5512853bce72a899a9ce70364acc4c6d926a0bb4a6a4c5b8672501c9364bfd878a0b541c7475b8cfe44f22ddcbbf2596) (ReplayFast.packedGroup 6 0xbbc74f95b71f02196c0d5814d1e0e463c9fe83f102f616627c0c85709da1e1c2ae8c3b0e0e09eca794e9f85de3a7c62d8edd0f0e1e24a72814d1e5f463cad94edd99ba2614344946c9d3f105c20a94e509da1e1cb44870699bb1a2c17a8f8083172ec42ad818b0cdd32a676e822698b70bdca8f4c1d952e295c5078af126ca37cc4708272972b009c8a18b94980f1df424c86be972b001c5ca4195a0da1cb40ca4bad9762156c4eac1b50cdd249e8b5814f1309143e395829f032b2eb46b04169a0da2eb462440078262001c5cc8169032a1c3439b873b1e0a2dc44118acf06d61fac07289a4832b05a409886d7000e2e642e181950c3639848269036832b04c40b48b69148e2a1c5cc857d000e1b6c3ce8b7116b60654567836b0fd626944d189af18fa32dc62f88771dfa143c65a8ce710521dfc2028bb117760f3c69b88a1124e183c39781f7058640cc18589d11d3d19869fe82968a1f04c40b48195159e0dac3f589af10ee268c62f89a518fa32840038b9900062c045ad8b71148e2a1c4ff86d70b86316c5dd8d370806198430789d51a8906560b481311732009c5d38f2e82d3001c5cc81690c361cdc1ca416982621b5c0038b990b861e740ca850f0e1a1cec782882302d22dec6918ad082d304c436b867302d2412c603897c980b47145614823a7fa173e06c85948a1f06540038b99004e30145bd85cf00062b4458181fb06d61fac65a89a513461d8463e8cb718be20a41f98823079e143a2e7cb5d004e2e9c2e78ab4980b04c43ce86d7000e2e642e18195004e05a248bc01d047d1cc6013915082d319cc2be84a51f16000c825836f2d9a26944d589a3135a26bc3be877f196621d44b78c5f12b621dc66e8c05182220a41f98cb7196619cc36d8d15080a2ec444688a1124e24b40b48b6516162b64b048af3238a315481682ef0a160b646548731076e013c161925d13a203120b4ccb718fa32cc60e906d10ca245c1e98acd100e07ec0b4830a9f172e9c82589a318be20a41f98d5b209e0dc457f48238bf64ff44038259076e33d20cac1310dae001c5cc85c3032a54222e1c73909ce157c23d86190a4506560038b990c62065439d93fd2b66112e3c98594832b009c0ca89c919421fac1b5915114a906560ca904a86e3173c5534195804e001c5cc819506e2208cae0437186de19cc4d5896f182226946598cdd135e21dc650882706e21d8448f844b0006557c1398ac2889718c45d385c30bf6112a48fc089011610ea2e1c5f325f216ec2cc95732ac5112e4d5896f19f619cc60889a5196633748408c7d183a231c6a28afe832b0dbc4d78877135621d40038131032a02240458c0508764b0417483f3195106561b789ab12de33ec3398c11134a32cc66e8c7d1942268c09886d7000e2e642be84a518b60fcc41181950d7e14cc448891f089636bc1688ca92582543c8368c1d0b86351462a81fb1599316e0038b990c62209c3b08c5b1f164be45fa82972122252c13989989f1717ec9fe82590e0a1f747c583b7100e543a62dc63125820ba47c592f917ea0a5c84892eb18b53e2e9fe82591f161c1a826d4270e6e207281bc003160140b633991c506de412c4d28cb3196e0c0c8198c55079a142c8264fed8a521afa7c5c5ed07653c462af85229cdb32a478094b29cc330d440e4dc9925a156a6add2c105d232a61d783ad028e32a2624c72d1891276634489d89a8b18f431f8bb110ca18441e9880699f708643bf809486e326bc43b89a519660dc2676c50d0d2532a612c806298b709648488bd7133d307663e8cb30e5647b49a04c11806a00cc3614c0594ce0dac89a41c789ce148a003c1311fe2071c0038b6b2a3a5ea44d28cb312fa2e9c55b85cf16bd26863078e6092fb117c6e48026922f21942ad8611037219ba47fc27d1e210dc697689a0853f11a43958692800f071c098800716d254242b6837116f60a7c654456d934a412a1b8ca0314962a2c6598c7d1ec2439469c8d5903f2117c284816b0ada272465087eb0b0e0dc4596858b974e2ad22b6c881104a20a420291f2853f0fcca89972105ce0f7c9668559029e051c6588e5f17ce186c13e92d0800f071c09886d7000e0a7a1ecc825138e25dc63e89c91cf24dec7b090e51ab23094284827502d614bc67d91e4800f3fc4252836f000d014e6598c7d0109001e3b982fb0ba61fac8ec8cb5134a26ac4d189af043621d44b78c5f10ee35fc02987ff000e012c0248089009a022c53590a1087a0b9c72681ed076e0f6418d88ff06e62a0c2e79296800f494c0ca853312ee085410d821900661dcc8af8891119a247c726844b000e2442029c7eb1346317c92989ab12de35fc4d2877323b2085410d8219196a0bec31885d300a60f1c54d4053832a14cc4bb8c7d0066457c44888cd123e112c488856d000f001c029824b20e9112e29985a50896126a2b6c383070a3564b51400792262334003429f82621dcc1b794d71969071e0988ff10f3a071c3ff829f151e293c5038b6b16ea2b4c8e281fb06d61c343f58027134a32dc47c8b2f03f60dac3f589a519661a5c23191c50a1626ac4b78875212e26bc43b89a318be32dc2b6877d122e10142c5491786d622344be8731009e500416c926e8b174bb4398897d13022234444818b079a10da2b6c1fb06d61fac4d28cb30d2e118c4d5896f10ea))))) (q (q (q (ReplayFast.packedGroup 6 0x31f41b7921918fa34e4520cb7b15b22d1c57982d3148157ee5c18ad3289b0f3cbaa53478fca513290cd34716e1111690c84452beb47cc5cc55c598161f94ae255cb965a2c947258b0eab8b01fc040878b0846212a6c7d5950022363aaccd36709e511162228b989b43107c42344459fd2412c2be85930ba6269463e8341088a17ec96b8f088d231f9492244459fe25574252904b06de2694a6e8cb71966549c22292ff077e1c5c3488da115a51116659952700462b0c53784451609560e1a0972329a6560c38b92feab132da4aafce9915d148663989218aa7f029c07e47318f761cc290cc00710a21eec01385932096269463e953f0b2255ac1a0972329a64bfc38b8ad316be4864597553f996e31f42fd9521868254845b853b78c3a4eda2c9c5931731301690987db1d21164e2c98f05180a051c00387850e761cdc38695990c3a19845e185f70ca63e14277904f264e04240078d231281413e20d8cdd00f130165cc904f0b263c1400387bb0e6e1c34acc8bc3276e194c82589a518fa301497f8bcd264e4ef63f2932a980b2c04581867318094ede2f981412c65413e2c9953f1e0932ae0068cab277d38aeae585f28b272e64aaf91f32b12001cacc8b992abe413c9de84870ca63e0432880272d6e3e04106848700f238ac2c993b69c570fac3c28e2b2d52211a9dec6531f021e1430d95f2a09f001caaf95d30f0a2e64acc904f108a212c3ec87e52afa4ef438296c109de547c3f585fb2b43269463e95a0aabf557400388512b3257141f58b99004e1e14aaf86510ca63e0410695f3090e5adc35dc5c300f21aec0318593819e164a35dc2530d7557ce329865127fa17a450a96e10d125adaaafcb990b86571401380070f0a557c97c95f18be655ccae5d5cf0b31557eacc904b134a31f4ae2800710a217ecaaf95cb2489557e5cc93fd000e2144acc95c507d61e14848820d0d76094c2fd904b134a31f46d9955f2bda003421095a0abdb009c27685f92bcf02a42cb55c5800e2144ac4cb992b32001c825836f2b8a26949fe8297196e3e1424386531f02252c4a08999079e562286ed0dd0ca21582ae9c05f00c24eda86ec785108a212c3ec93bd0b8e4372243c68909de121a73ac14f1cea3bb2ae5c7e52b435d0c5e65589a4d227a2715c785212201843ec87e51c56171c38296d9179a13bca8f95892b4157160038785212209645eb87050e0e13b4ae183f30836106420e800d1d5d570e3ec8e41248956665cc95991e0a18742e74e7380ba39ca411c82300c556665cc8027174e3c22aafd55f1331540e3ed831c992f2c84a818c96ab1f1f9442393972ad14edeba793b700c55626329884aaaf72d1c8379563918e2beaaafc8c71269547e42087e52a3e17caaa1c41d2b2e0044a9ac00d13394ede3ec84e7276d54a64638afea76720ec9d985f8aa3f55cc1d48422aa3b186c1ca429392de398c3b7809505261e9a494c92909b553ce30d881b102e0f7c61a851f0a2a42c685885989b0f361c9294bd18ce62f42a70cbc50c4253565f2881a97a330cc5e88692a96716542c89101293951b699b80db0a7e1c0aa2fc2591dd9516e30f94271031513e0a7807aa88f187c40b54378c764f0aa1ac4e7284d403e8078ac6a86739346808adc82632f1440e40078262001c3694f0f828e3c3c07d540781b613129d8d3b1254150064e98660a79b4f5c9fe52eba5ae035c5d392eb27f94e860758b60a73b09840f55105a20a2d729cacb892e922c2a9c1c17502ee0c729bdcb3101d62cd29bacb4301d62d1a661c7cb19861c1a989d49d0b75001e0039000a5d74f5c01352d18e72307231ec20b03be076c31e52c984aa080435d529785ea5622942c1c926e949be7828f80a4c30bd41d94c658d2e31946f9525d855e0eba92ac2d51b5d48d612883aca3e7186c6969317102e32c4734817127110ce64ba8338a3db00448b2515f9e0a1e247ca51439b5a0bdc3ef5081913a15a45a2507587c20964b4e87dd0765413e39b80270c3617cc2f8881d25f2205c2cc84e70f6a1e4cab983e12b9d413657d82d5159140de57f82d5159940b6588863b16290f664f58a7316361dcc41283d92a69103666e8edd130a1cec78284ef27fa465214ac2950819249e49385f89f031a2c2e38f81001d3e2e00b868928bd3e063c4865c9b331a24277845d1b323de274fc68909de274a673c8c71605325e4638af6983b139c8b54b95933a18344c849fd85ee547c9ca800c8c7b03ec2738708832b1a2427785c7239600aa0c5d3af00c503ee174939d00c5001e098800716f22dbc5ca870d0f7603ec39b874f0e9a2e045f38773031620944e48e791bc22b5c61a881a8317001cb8f40fb800e03ec5848b8d172a1c34b8f936e81f7001c5c6813116de03ec0038b8d172a1c340988b6f16f21e7439d8f050316208c56b89fd1bc1062e09886d716f22dbc5c6863d02b21c343398a9714ae283c2528b3316c63584306850f032a26ec4da89bf10ca36d462f895b125e33ec673818a8c7b051c0ac870d0ce62a5c52b8a0f0c6256cc5998b630c7a18fc6b0850f032a26ec4328db519f62ec25cac027172a24345cc4bad925e2eb25cac00702622dbc5c68b9501f7174ca708b7917021dcc54b8a0f07b220946db80fa972b04c436b8007172a2dbc56b81fb17325c7c5c6802721460d8c64b8c1d1612) (ReplayFast.packedGroup 6 0x1b629d2c70d21721bc440181410bf617d2522c4ef25f229147c55219830e001caa092192a8e30141b381870db24e9490c956aa74b1a0c9d25219a4322e620e3c683038d486600381872a8230141b3885d1096211419f87d90bf64dc4b9f89bb194248627b3c67b1ecd4b262fd92c927f94e9686b93718c3a4ff485c907b04fa1c12964c8030e1a1ad41039532a50b13b44e94269a0f61ad4134828ca48f385404a52198fd656341a792eb2d81479e9f296c6a3632f8413f83eea1bb06740d381209f0b200c40383bf269d3b76006800f236225026ebd54b2dea2bba6ccc4e7295533163f591512d8130163698187ac2a061a51eca3d16f12ed642891f2924b12543aece9917fe357a36bc41d18b601da35dc74b0eae051cad945a98d06171a2c9c6830f0a1cd4ae990dd2ce906660cc816d2b290d8633d83608a0b144c2fc444595f21b447cb8ae0867f17cc2cc81a32b9d09a63438268838f1c1493f86b4830f001c0e3833f030d09d65f3874f254d065628f8590830f09d400381c7032a3a24282841b168a194c328859305d22e649238445030e009c28f875d258248d22c9cb8d16de2e0438b8d2315ad141628287bb1e0a051c602450584be1e3420d91cb2b861c1a206ce890f1a106c2068f8509bf0bdc8ab419584ea001c0e38593171a2de45b78195248a3a1c62d86d70f761ed40138edd1732061e13a8af1030e0b4c35d416b996631f44bb816a830f09d45c08b8d038e2dbc2c88b790ce617ec0c38d3909321dd46eb41878e2e2bc45bc8673152e283c2fd8187198a34e49ae83ff15ae26ec2b98575176a55d44768db50b51065613a8007038e164c5c68b6f07e6106c20e94e50f1606549cb8b450fb21f6c26f8b330a0a2e044928af116f219cc69c89bb11da36d41ac821b0d86168c19849258c1a2d8a282c4ed148214145e144df968a001c20d841d29ca2bc45c68b6f0f822e0449282d315ae33145fa85f30be24dc40a3839d09be018c1009412998b2de433985fb1a7226ec73c897d22a124965c0800708361074a72852507e62e345b78b79030e2fd42f985f126e2051c1d484df00c62494493c2012a6d24965c68b6f17021c5c56b90a32aea5ebc526883588be23423e0c4ed280106565cc87bb004e001c41a87c104ea071c20d841d29ca164c5788b8d16de2de40ca8b45124a0b441698ad71ce61f7c493868d198a4ff403184df0be133161ed92c8924f116c22c9692924b106c20e94e50f7606545c087170a4a0fcc2c9818717ea17cc2f89371028e0e7426f806325922b5c85195751d01061e38b8af10ce62a5c52b8a0f0bf6186469c935d137627042b98e7911c223b443b8cc5030e3d841a781ed2585061e5788a97141e2b5c85195751cd64a3c21b83050132061c5da419589da065449341c7838e001c42895f48daf19cc42586d70f0a24944b54d4785b60f149724a419e0a171a492c9251701071e0e38b988daf212c92287610fca1b0410d8af0838f071c13a8b8d16de2c241df8d59137623846bb845f13da1aee8a88ad6838f09d45c68b0916f2001c5c08785038e1aec36b88470fb21f9457883f505b6236644c826d877e31f447a92ff071e1c3413646d784ea001c7448b79083e2bc436b889991d63a6236bc275171a2de45b78673196631f44be9471118d1aee3c28b09171a0efc4258845276e0fcc3ec87e51e0a1c14381957d15e2574c12084ef2a3e0b6c1c785fb11b2270440341c7800e09d45c08b7916de19cc3dd8027113225ac0e386531d123e0436b85c30d7639cc4118d992dc201e42f485ba8d771eec3298f81004e1e141f5820d2be6121c35d41c7800e09d444c88eb16122de40e392450fca28f674c8af0838f09d45c087bb000e226447580270f821e145848b79038e4ff46d99091130a57b474c8af10842107ca7241c7890e071caf8489996122e3463e88c70bf6226251cc2ef08890d864d18bcb135625bc4d2836104360b6c51c4925878e1d84425427584ea2e62375cb2516764f4c5a3444588321f94a2593e884eb111437582748e6303bc63946eb9e12454496b80d7004e147c9fe828928c51a4600780111281164e20c869084eb09d45cc433fa82a2f9c3a783e11b1909d6003833f0ca6194482589a3179626ac4b789a504ea47cc22285930dd62dc49938a410fca3a42375c59320962694aac8c7d0dd6412c90c89a4867f412c4d5896f000e09d48f984450706164c7f88d470ec21e2c2bd92450fca57ec19f84b716d11bae5678d3717760e562fd870d072909d62228731147a491c5cc416b9a7243946ac87171ec2008c28483b702d609d41d688810482249437491e70dd5491e174800710761eec013859122af17ac9d24a3d800e1cc4419883b10a21eec01387c1088a164c7f8904b134a26ac4d18cb318fa25bc5e5836f2ab2455c51e8a41aab20dbc520921999663d840fd8a54a2af53747f482ef0ca619446ac8f611a720edc0f685fb075e09bc2f781470a46018c923825122ad1cc63988007088a1ed442885931a8f4d1cafd904b13462f2c4d5896f134a0dbc1c18ff1067e28f65b48b3d159e2ba41698a3c867f486482589a3179626ac4b789a506de29042fd85f1099e412c4d2897718fa32cc7f89527067e356438b8f61078e351c011850902d61bac13a877714ce4a1290cd04b13462f2c4d5896f134a)) (q (ReplayFast.packedGroup 6 0xc6b6846715e534761ec80a51a261b3c79a86c92116347458094d7000657a46b692049a3b1b2436796831e6a000c6b692052a72347458a902d2b3e2aa2a9ccb3b15c62ab4869952399463a6268ec4950ce616f468e520581ae0de490254999b760cc2a40c5b515fd511e81e896aa0875d1459d4d6d8fc6119268ec75d1549308e0ec803a8b1716b458840b196762ca457384950ad202c2233cd1d1b6e357a232c3751e9a0b9cbc087df24ca1a24b7843d9814a1b243678ff118460f643dd802708ca2c0c5b48b5d16fa2dd458c8b7b0e2e0efc69792ff1aee2b444e0846710ee2cb4869858a88cb029461186c91fe21b3c2328b0b17222c84af28e4d139236d46838b4688cb0f643dd8027014a308c36486cf211616442fd846516462c345b98f6d16ce495c56d8ba7208511961a089b518be548c3b995c087b302943679309014a1b3c25e8c23014a1b247f886cf29020f645c28f6d16922d9c5868b232c0a11943f18fdd06ea0b9c55f8053120e25ac6b6836d2932253a232c495153e297c50b8af51ea6511c16d896b12de1194230889b196631f42ba8f8d24d50f6605286cf0d92308ca4085d307b254e45a085b516bd54e62e980a50d9e1b2461194811fe20f6438b8773270254e21ecd02d07b154e657d8d0712de272cb8e551f8fc61dcc17383c712d6271c6b59253293308441f99162a9032dcc58095811982000aa23c71721ca378c4af877318723d4a9fbd3f715f14fc65a4877316814f3e58d877316453f867f08b72a35f2cbc3b98b369847029436486cf10a61f847e19397108a1d843c687b1004e422c19f85fb0c3218746c78421034617e42678c23279e2bec5a391af1ec5308e5818b6916ea2dec38b8c2518464bfa9e7cff1259213a44dd834089d323b46da84e8a5932c2c590892515e546be4b5897312ee23c45d28c252abd422e0528c058d9e5782274cd071ec91096587892515c1103e30d842484d31d44a2340b185b6103c6af40a5830e0294a9c80b1180a0d9c134949709d11c4e2f893cf0bf113a65c38b81171a1c445bc876316122e6471585fb07830efc8d78d9a84d302940c39539016230141b3800717022de45848b87168a09a4aa08af10436575416d896b12e631f44789477174e2aec073835f065d09a65c38b8d0e2219ec5998b8d16c65504a4040b1814a301400381872a720d9c36c8269292e02c45998b0917022de433d8b872a8e1f94274879726524bec14783c115ae37f417393f110460d321e0cb450ad22de43b1867b152e295c50782d506c6556499990811b5e0fe424c898d11ba22346cd908b07821c4c44044e996662d142b48b09010215242a2853f0be217e4a1c8621269a054470f8013044e49941a6837307e6556456b4269814a061c36c8c05000e54e45848b8116f219ec1b38b872a3e2d14aa387e5259209a4a4c8e2b0be617c427496391666573c29c85410fbe15a4a1c86a12ab22e6c56b555985aa405443b87d6aa8f2de45788a3d17fe5752a9ccc0506ce02945848187170e2de400386832a721cf472b86b508122b5c1dc89c51f9a2f5c3828af10f221f94aa394e4aa73001c0c380a5180a0d9c5c695390f1e1e44a728683148a5bfc3f29547a8fe1f7aa9cc0a5171a061c00395412dfd549e97c96d70be5547e1f983f5109a1f945785499a5924e94a72548195e20b6c9afc60d26bd512e16d83bf25fe0fd4a4052c585821dbc764524f8ea6080c35a51b996062c1c5828763201f366c5834e478a8a13ca676cb77187f3a645774ba596ea3a6457640a599da2e940524bd196be06ec55b426997ce1d4c310861f0fca4b249d288451b1e0b3c409921904d258e472340b18c3638aa052c18701620294a4b8ced2c662e62052c0b1014a33b4b58915086032cf45a1940f25890a6e59591b9165902960c380b10536001c67696b10be604942c8924f2d8230fc1db881d0e1a02941dc900e814b1fac4d28cb719663a2c7f88b0115862b7457d953917a2364c18080ed014930feb6095d10fd6269447a8e8b187d2f465808a2f16062c1c5378af9160a2b0c3878bd0a49f1f949648d25249e0544759881ca76f01fcac953a58fca107c4264bd1a1122f42964c7e50842213290cc07f002a13a40a885f8a3731d8c9624e3f96062c1c16491b88163001c90c829b19da10942f992f90be220c409286fb09ce1bc43ef8027103a398416880b1076e493ca3f96c10fd6269447a85912ba230fe9648390852310d421b8291030a30fa676ce3f053514262848cec9f973f2c56752c9aba25be41fa9498a4330a6c5cc861b0be658cc97c85f10282139c5e295729d3b3a74bc64f198a92151422e807a9e1317e4b2496d69caf1e3c78c4cc58cf6495214dc29b1731208e0568e570bf2144c2f9429ba432061c14d93a50f2e0ad403e93290db230141b38e2b0c32036c41184f30d0a115c7f492c91376328466287eb1e120d3c2cb84c502220d0a9d2d219180a01fc2a28b9910470d9c2fc95cf0b2d0a6e5cc8fe9000e30141b3868324321e3c3c893b70536512c3f28cc5134a31f49d286b524fe1c24273951f040e208aa8fd743295717ec86b544b8f1e1e4414d8a450d061f7ca3f8cc5134a31f49d286b503ba01dc0558596a37346e456e4a45948a1d0483d940184fa2f5a14dc6831c564efc9fe907b0536081c08453b7830e) (ReplayFast.packedGroup 6 0x2cfa0e3c6a106ce41ec73983d9038d1a861318b7d16061a84aa9c06d15a11a861318b7b16d20f645bb872116fa41ec58186a1295a0f22aa3c2c9288951be2d68b5ca8db170458c507b84c638ae5968395ad722d72131c0a5072a1b3425e82631c5602941ca83d90d9a41ec9ab8e932ae2561a9abcad5159a2b14aa9955515a541ee052839526ae38ac131836728da1f8434187df0b22165c9fe80ab20f6080c17c4e2b814a0e5436684bd014a0e541b3946d07b24d5c3f082631c5651bcaa38b072ae22c12aa3d46f28ff0f1416a83630b22165c2fd80b520d25d0aa37cad5251651ba715c683148a1f7c17882f328fe24d44a58e2b06c617ec9fe913103da41eaa7dcf6317fe4562767cecf079151be561945d15a526ce4d9928ea6571f847e1884526561084aa3546d814a5d741ca5357814a0e54366836704c60f64a7d967b2c0a1a0c52287e32e2a1f7a1cac0a504c60f64ab3839516162dc456c960929260b545b28b7117121f844f6836324ae0b241dc944511c632dcac883f310ea241c9248849109a08dc4e887f30f22084455e946f264d0e561ec8263014a57c4a36839516da2b3c5ad940716020f1416a83252bea26ec4e083630592238443b8305087a274405a81af1566287c2cb84c102450e561ec826328da19cc1ca87212bda3a2c633935725fe0efc4dd8e7912fa165c05a8363149957b61ec826328da559c1ca87212bda2b0cafdd185231957b605287210ce61f8497f89bb137a39e4731897d0b2e37846cd87612516213421095ed27310e565838ad503f60d8c92b8395226157d658091e9072a29c2af8c3d90da957b6ae78c82ab4716d45625579962e41e683c8b3ca92759945854d4795f22b1c6a38ae0a8e3533c598546d84c60f648b14fcf8ce62c1caa58ad505aa3f3a9ebc00d1281458e7e08fd11eba458c39093d72e462b0c8c289bb24e14f5e39092ff1376477c98dcac905aa4c6a8efc6730ad222742d69036a2c72c1c9398ad503f60d8c8984f5d96625db457c4eab86a6294270acb890ed62e4264ac5210ebd20fe1538f5d0699098e755883f06ce164470a883f06ce098c75580a507b24ff4103907b192a1fcc4cd4c959d564ff441f8367014a081c83d86190d9a38543f086591ce6098c1ec8c9501a22f8c34292190d6a12843868ff5099e3a4c8b195871705458e33d8f670ec625e4274cdb509d23d8a749cb0716862dfca7a8aef0cf61d7270ac0a51d5620fc1b38e730d9a098c1ec81c728e25e5a32cc6870cb13256103949327ae1ad20e3c3672172071caf64be380ee01ec03c8d8e93371f8470a483f84c63aac2be80a507b2174c36a84a522c61f844cd8755004e39cc5d385910b2e01142fd861901a22f8c1db883f2326325470acfc3108a4edc994483fa432036c26292ef08ae1f7c2fc883f1c3e525c4264be3ab223fc4b238809137626f44768db51cc625ec2bf91b9174a30fca038d311bf23d9c3b19077088614bc8b48c2d09b5266e3f08f4d17c6117c013847b08e21304386875f05160a249028deb133e25044a28935133619cc349835f01ce0b6c10d91df12bd2f8e3f08f4d174e16442cb80450bf6186406891931e8e36cc4ec82d1109a12343b08e931c2a2c2c5b88abd15e619cc1af83f517c5385670a9407af062c0270accd51c2a3e12749cb0716da2bbcb7d86731d25464e01e807b280d458e75583d904c61a84abc9193295a5e1c0758ffa98db52b43b18b848d430f6436a80a50d42009c23d84710ebe0a2c1448deb1d1e0bac7a687f125791a861ec80a50daa2e9c2c88597008a18649fe80d10d421f643ed87f118da0c6c95e827f28da232c38484c509da128a636c2890402232c74746a18b2e03447a68e8f1e8e0c3cad142639d5602941ba82e722c60d9c34e82632a2d1a76350869d18d9458e17380a506ea1f8c75583d92cb21f7c6b687551b5a009c73995f10d1a07940ef8c4322c657e421080d701f957c617387e30fbe486422d94750e26321aaabcb2f2aae2c3a920c5570592490436255e3801e578aaabcb292aae2c92ac3ce9d16093fee5bf8aef2b0e1eda755d5f11ff5071e05295d10d061b3479a83670fb61fc4755826318c61ad410293c109da139c0e3806300fa01e49c180cd028a4b6caf9c101016557c6bae80a4abdb1a0c35a88cb040e08149e084ed038e395403c41c78f32071aaf4cb292ba716d459255d18d065de2ae1c03918855706b788a0cab2b0a0c1428320a27744ec4014d1d9a3a2c327fdcfc11ff63ee2ac0c08f2b024d7a7fdc3d91ff65644ac9d4e3080e564c2d68b41281e0f22ac9cbdd0791101e2038b2e8d230034348558185b62b7a7fdcffb1f7155662d68afeaa8f1e3c9df4ffb9fa20f643398ffb23c2226439092ff137623b4aa3970506b22b8aaa3c6730ad2227416d95398b5a2b9a44ccaef1bae22628f0cb31230e2b827fdcd6d01493476b9b8b0688cf3f449ba937b01d6533a1ecc0a50d9e1b2479a83d91a26119c5818b7d1a3a54240018d6d15d64814b73840b05b62ad44e4835f11da473268ec0a508ce1b3c58c8b2d0b5e2cfa233c3d9014a344c3678f350d92119c5918b0d1a3a2d2424a9605169235b457a92051ea60b6c10d8abf12e60d7c07391e09a3b02941ec8d1308ce1b3c7fd446787b2029468986c90d9e34745858b21168e12545b28b710ce6))) (q (q (ReplayFast.packedGroup 6 0xde44eb40bf9f7216243f080bf13ae0ddc762458993361f8405f807523c2275c1a793392a464ac4b3c8e8b077e551c4758c7d196e1624ba15547987e5c142d69756aa47132c266919d0a924edc42654cd8d0a1aba233c7e108cd0c364298fc30fc201d43fb8c1f0f16344c0d1962b0be617e428984f30d0a1f7c18686b2a75f253c9d0cca314914d7e3f187fa9f930de43fd41d791da0b6c75a889d071e43a40eb8221272135963f183750fed292616d835b1ac90fb61f684c308ae1504251446780ea1fd205fcfc914922c2c5bd8b3516ca2e2423380bf15b20dd41bc8af3157a0fd4a91943e817f2e245b28b0b077202fc55e83772c8d02fe1dc82d5069e06ec05f8305196e241c97b531b938221dc9a551dfaeae2d82524ca492c86119a7e7c5f926a2144c9ec93af0c5d29267e484671f9e0d3c5248b029f9f3d747e793a116b53f3e7ae8fcf16da2cf42d98ab306ee501a7e7cf5d0ce6477c1bb8fcf1d16319c390935f2635477e339860d299a2b545618ac914ba477c4dd54cd8c1a171455382d525c53d767ae8b2aa7432d8481b8b3b159a19cc2b4937ba35a2ef2233c07508ce1f843fd4fc988ce266e03a8bd48c9f0d3c1ba83791336551a233c64f08ce3d565b28b5b16ba4e845b3446788ce2816b5c8b2c88cf281432784672051339e9bd8b2a933718344cd978515e9266e30688c71376270447688771ffa3a64552464f93360d3c3278f5519ce2d944fd8a4315062d6c5948aff16ce2cec33983fb0ad23f245669037229322741394fc986ea0de457391491561339e6738b0b166a2dc45c88b472a1e19cc2b48f6f1392271c44e8fc905b62b641ba8af299cf590c673860d00065892862c365017e426e86282729337193c4cd8aff16ce2d945ae8b5b0ce60efc5948b3b0ad2426c3f185f315ce049416d95c91d69452616d891111d6364284dc0750ff53d56bad8f54a0bb3f244e34ce799ce2be45928ac705aa0efc1fd8ccd138e23d484d4ce7961a2cdc5b990a915b60b543068d370ce646b24cdc99b16f62df4bad972119ce26d462f8ccd167d3ede143806293372814327807513365c8c83787fb0fc617cc0928c6a9337193c03a87fb2bda1f8c2f981251f6e266c5864fb79f6e53341df88c722923ad2635c60d2c3e2cdcb7c82db1a360efc82e479b815205bc06e464f8bf601d42e996310f362d945218a8316b62ca457f8b6718d654a433983bf07f65d2c29b89bb136a1dfc479864f206e0b6c57396338fc633ba327c391113a06442b4864eac6317ec7aa56259f6e57b23cdcec50bf657b43cd8fb6ac331f8c983479b8f360de4001479b80ea1fec00187db0fb24d449ec80752a060c6c0be862f0a42144c28c85f92b9e01fc03e927f0e121e6c16687c8a34f2b248d38ad8abdb4dac57c52e3ae8626ec44e856925c5551e59a8b372df22aac2228ca321a5266e4cd8b90a99b16b4571536b966a2cdc59291a78c764db2845cb5b16ce2d7c9b58ae69eab2c0c5bd8b7d2a124db24cdcb7315ea42a4463867305b646b2180caf916562c9433984248163533459d40a596b62bfc58a8673016101d603a80a50c3616542f9859102de009c5e2978e814b0294bae8075014a0c04845884f1eaa266c7e18871056e108c0d191a7109e21c440b86f10be9469e05280750602213c3f087f9069e57b48458f552b4e3f0c4cd8e8b07e6188478183b7234e5864afb9546ac33469cad38e8b2c065546aa89615997e40aab01cfcd05922ba4affc1fb2889569e5838b7716da2b5463a8c3e9eab0c0403a80a510e2213c84595ed1f861f847ee8f55265215142f8861f22ca569aafacb011586522458255f1967a2b24a448b40a6572b3c3878ad2a2cb34947234f559f86108415b83f326561e3c9cc94752ad2459400692911eaa2672723c0151c8e17e2af6c075014a0c0442781c7276221c47e193290a8a17c4ae587e10472266c1ba8aa0ab97187c5f38c3505122062180c0a52eba0c022e4c8770b915696843826918691a761b387e30d39559e58a85af167555665928b292756572a180c30120f544f60018b02a0f7569400186a1aab22bea180ce2b014a01d40e3907b06021a845c58ffba95a3fea180d07b014a01d489e829b838e31b4a3f8ec52052071c3f182390daa0b9c1ba8ff11c9a27244e389cb1b6a25dc73186bf0d8212341088c432aaa0b246cd87ad0e1a153c01384c502220c744098c350a46133c387829b1f8a0c02aaacb2f2aa72d042d68b5ea8ff2bec5868b0115fe2c1431d82c90e1e3232500c70f140144f60528075038e538a83dc0a500ea071ca718d6d0d431a845868b012ebe2b72350c6a120232d6c5b3975f15cd1a8652286a116925d7c5714a4596e6535c57489f985b6086c4c7c3591b7d1a86131821b1d3223bc4b78cd12051098e2d68ae0838f215493e8be7287901d61318b0316f641ec350836700ea51fc56840758d420294131836716ba27e45bd83d916ee071c3f08b03131e2dd4388869d00ea2baa34ec3750d3a37f24c7c659148a1a0c89e46a184c62dec1ec8b7716062da439086a115a229c44dd88e120551a861318b7b07b2029483d8b5d038e2c0c5bb8b690e421f841e492ff0ec22704422884d10ee1fcc1f9943f25d62ad20e3c26316062df4aa986a1014a098c5ae901107b22dec5be8b77038e2dd4a568711131e) (ReplayFast.packedGroup 6 0x44007895d1a8e2502b2fc8530fc219c45de8ff10f0a4c5c39b9671108d58e632986510fc219cc3388af92a922cacade87911d8a597c59a884f0e7a58e2b2fd5bd2cbe3d763f08f5d2a9504ee09d8e2aac73211cb388816ac0747b42d69458ab7b003400895bca2c72cec59285c1162229e48b1554b90a61e34423413b82763ee282ed76f13d904ee17d813b0005160682e8f6e8277596c2c0954b027619443298ec52c062d0c5a3884f2c723f74571563987723f32b01d6392c055a2653c95e0ac731f84b36884f2c7159fe7e68adeac070becb0191632cf7213c7ee5675801a00440078950ac070ee43f0966d109e59d47e683b905aa4a6c574960324ae0fcc38788470f225e32b3ac2fb2b4d59b62d68b64accb4a449de8ab6aa9718c4598954b1aea2cdaaa5c13b166a1f84427954b2c734274af0554b9d8a213caa555bd801e26727f3c3511be60c140fa8fe6aa970b547ee96f92c054b8e3b18b2e8b0316047dc4f5d8e6a55f264bc2850f9516062c092ca977b215436496388b035104af0413b9f720bec001813b0fc23d749718581177a5c3459d89bb11da17045888a7913ae2b8c1a79702977b0b543ff856926be36bc5b089b50b5e325c53c97568b030b545de954b0ad22cf439085812b792ef616a935f1b5e2d845ad89b517793d7609d82fb1d8a3d74b2fc3012bc157b628d80daaa6b0bc43ef430194f2478209dcfb90c620b54180813b18a615a444e935f13923dbc5b34c538ffe41bc9b68b4882770b5431885d3166e29dc5928b2913de4db47b7936f07f617ec28686111392271c44e8c7d11ea15d467c90f9024a22042fb88ad0a86314c09d4301acbe194432982fb0602214c3f08d472a6a15a4b868b3d137623844f6553585aa36bc9af88dd13da2d6a971c2d50ffe0beca9a856920de4b8c59d5535877e0b546d7935f11ba57b2180c8530fc21e14423953508460aa41808d47a13a164a180cb2b1a8e1b3c1804d478f8e1c346a355358f0a4ef4ac794752a69597e17d8003153a0b543ff95831376238444e965f0ad24512b2fc9ed16551eaeb2f88668a6f22c446790e9049914ae29b852b0f55598e440885f2cbf02ec71d43f987f236c2b2dc0bf1731595e39281fd1865075e20581d6a52b0d6494a50c5879e4312b01c3b92c0555fe410957ea813052ca0456558fc65e020abc01302ad521e0d59486a0eb1d1483a564f8d12595a2f2c56b0bc931b63ce8c6c9f1f526c7c754af865a03bc07694aeac070d8cb01526ba53249aa6d2d2991b4926a62da89a8a20702348815643a97e1642787cf0f00c54da6410936893fb053c4fe55c79e625aba19ec7d90679074601981d0a5031f949404f0997ae3c224d9c3511365464e0129192a9771f4ca5d54099cae5c2a0abd40902ad502e96b940aaa5f1a3ca9753e98fca4fa2943c2e9250d521e03e9486a7df01849f74eff85d23bfa10ec67f04393b760088edca6e31a0c9b855c590a257127a4c0611e9155be2c7978ea93f19eca4f4a9585aa2a529b0c2d326c146661c19198aa3718741e1515f80ba457a827c791209d358e16a8d629b6736cc97c4f838d163e0a871c38321c5493e343924ea8a30baca2853a781024e9a8f2c4fd23c94b1e2c792c6a507114c94140578516015aa3fc86511022ec410e885ea6bf0b5430691ad1c5d4ce6332843aa27b0224045843ca1671cf4859421d8ede0874360507b8ede48bc360500d8eda2ec253ac4030efe20b2522c777044255323dbc63b1db116a639a85a887db46b4ba140bfabc21edcb279643017e01d452293b108123b141bc83ed0ff62f9c409880f0fb21f6ca81831b019209f41008bd70e0a01e4b454a45ac8641ea204c6830e7a102435847b79d8a01d4b0c8e2b2c9e01d405f96431d8a44f481494ad148a1edc53a95e1201a2bfc57d8add160a18eca8d500d9c9a27244e388ed12ee0de44eb87d90be2133c5d28f670e1a3aec7304c5991da5d3253ac0752c9e2914af083ed8be24cdc1f647b7960e2dfc3db867b1bae271a263c45f007e12342634a45817e4034b27964300ea2f9c409880f14ea3b141bc9339148a081c62c86b0948b2914a3f533986f24d7a522d029295a3fc472689c92ade291459f8aeb0ad20b6c44e4a45a05255bc52297a7235716b48454a75a27a1f8c8d58a751d8946aeb279643235544f6b2196052e4e000c89e8ac315ba47761b191dca01b01d4806964f2c8601d476293392b8d3fee5c58ffb16ed51fea3f8b06aca755bc59b564fac8602fc0e3907a9e2f1f3c78b8560ac7347d4b1c564b838e000ab23c5b915455916182925511b9590e05f80750fc2390ab1cc2690e8e34327fec8c7246e3ff2b1ad635160e2b741e7821b059226cab1ad2ff137627044768877065a5e6ab18ce9915e5589674c8ae6abdb34d45584a7594ea57826b3c5751acd37f63418dfca57f081495f46bd8d7a0ccaae4d46f1659551e10d83591a7b34f46e1533986f21ff27e7c6830e6a1abc358961320d5266e1a8835b154502fe7e08e2b017e5782350d6eb24fe1c2205fc075017e266c99c86a100ea02fc4cd93391d8a0de43fd87db0fc63f3c092954716ce2b9c1df8eb52dfa3a62aa3c60d077e231c4da88f30b5a40a475a8ae29f9f3f3c2f9533995f22ca45928b3707f633344e488ed1d8a0de43fd87e32e99266e05f907a8b13)) (q (ReplayFast.packedGroup 6 0x2c9459d8d37136a317c2e28d15155a2b8c3f182ef2ea516864c78fc528de15a433985a1096616b44fd8a431506339c4ce8ae6931f2cb45958673131e12cc083899d8fc60bbc3d5c2270699041e1e78b29146e29dc4f78ae10f560b4c68d840119ce041c30889c90ae615d44708fe683af3ec47e083ed205226746dc89f314f628ec83780a1967e2cec59e8d370ce626ec4da88ed18be171455680a115c61f8c0eb40a185a610041a88ce708220cb44138c9b01423eaa6dcc99d07da40a4699cfc528de15a433985ad13f6290c5418ce71a662b9a6a3c829104a0fcc3b08cdc9a671f8c2d98ab103af0ddc0eb4ce785a610041a89148933b0fb481480a5164a2cb45948b2b13f2339c3f182ef1e8e26744e38c7d177634dc38685fb17ea2e547c08261082e5ef24cecccd1af20fcc3b08c5b19ba2672673cb25165218ec57087ab080217ec5508bf525f21c345ca8f8105ea18ba62cc37718a71f8c84243ed814a1f846e78853272e0fb432995bd28b216bca20967487db214c6e78fc3083a04241f693269543286c5dd498f931e27e42d0c3cf0b5a2d7c2d08ed893f32ca48d78b2f079e35e42d0c5a11ab1263ea6b94d316d6385c76c4925ac0656f2317c07d029a17cc2fc85131e464d4431783b302fa27f446c84f3002e099246cc4ef04c201da3d5cb2516522cd45708b371c2e346a1f6c8531b9e3f0c6899597083a3fc400695bd00225164934894112ba2e542b4871726b90cee36687fc86034dd459e41cfad962bca09dcce7166d02960528b98817f1a0c7fb40a59c563ee4052867b0ce604ec19d8301000602fc7e8975d0812554caa440bf817e3d3c339863110b2073c4c788d907da5d746b243ed8cf61f4c33890e30b5a2d9c5af8b651ede09b44e3430186763ec4180884f276256947f843018ce20c045a18b472a3234ca180c67107da0c04a8c85ad23be2d92180c30116690fb633995be867719cc05f8631067656dc75183ed038e073c46c86c9131e1eac492498f98a62d1a492c5ad16ce27e457348d996e22dcca768b5a87db2b1c1f68bbd1f950cee33d80bf0ca2194cb2f833b18b2226654e86730fa619c47f88b7115d256d43c288d8880f09b4475433b8ce23f2c5698f5d0211029671580a51f710a6e3288653174a4efa052c0bf0c6204ec20380a5113256dc751892505362b245a48b432dba3dbc3b582111b710a6e3f180bf113256dc75180a51e9e533c00183752dba321c113801303ca078419d8f4501a633043fd88590d3a4f4414d49258276101c0528899017e18c44928b4915c6197c4e488ed1d31249609d8407113202fc318892516ce2b9c88882db131d24962d684069133029444c884f124a351c42787e115422b226a3c7e1109e24948108aa1ab4a4ec4173837504722a84ae587df2caa206c6d6817b01b924964928ac916862b8c9d895a516822cf43b1870f237924962d68acd15ce2d849d882db1ccd22667df80a5113224945648b3b168655ec1df89c110ee17041648b1113a22ab453c8b3d1ada1c84ac94925817e194c32887e1204216b48f68b61083e5b741088925137636d43f097011a7f37f46b64925877e4bfc46395650e4237f4a6948999f7e22644928d33a30e2b8a492c5ad23bd029605f80a52c960fb449287e306ea075a492c631124a2e444fc8af2924b438c4928c530ad222744e48829205131ae1d08b64924b0b6c57a961f26d90fb656d8acd15b218348d340a5814a071c7d740a5817e194c32883ed18b20294a208bd50d922cf45748925162d31665d293431532310a5d2c7e1083e552a052c8530fc2510405285c9a5922d1a052c68f014a18342e48785108e108c15482af19861c340479581162117263479583137623b45d28d331ec90fb63f08acd270e042456c954b0c1a4e6474583ec880f02fc318813b158e101cadb8b371ede27240e781c71d461724595975d18b21eae1ba96dd257e089a2e4d5b71d462cc459b83fb0c624f1c2e4864f84225b722e4cb3707f62cc431884258da24f1a0e7cb37017e18c47b789c9039e216467395e9161e1b346b28c58839f02fc0e78b2b0d9258cc59b86311ede31644e441cf966a0efc59b80bf0c622c947b789c711ea31f44e489ef165229dc2e98c490c9e20149b58f8d0a1a222444088d3039e1f8c0ebcc050ff5073e45683bf11da2cdc1fd8a3713de2ca45708c6b05b6075c874838f1ace073c9c84407817e1f8432886532b7a101c59a81c7109e2cc49d895a5165e2cac3b1870f084a107cb6e82b5108d10968de8ae0880f02fc32986512b7a10942038b2b06030c04341951923c10c0659883bf1652555cb1083010b922702203cb310d1e1c842038d6d23c110963f08b252a96107ca208424827704ec5cc453796e61cf45c24271828a06020e8c1d1238d04eeb2d813b1c563ee496586530ca21f8433d86730ce258e4138884f0f562cf45a0853728b11eae42787e10cf619cc33896710b5a2d6c5af85378e7a1e44abe884684e3351cb1c8fb90cfe19f433d87d305f6174c762968b13e628ec59d957b077226ec4da89c122c6238447688f310ee2b8c6f993611a7e0fd41a8827103721eac29b568b9d8a59b433985ad16b65a248ef56718b5a47b26a3d6390ca6194442987e10cf619cc6a3878d2a960aa47d686c9213a30be3e68c2f0f8d351e42987e1001a) (q (ReplayFast.packedGroup 6 0x9d405088d995c60c4e7d795e084eb09d4189946e8cd716849248db924bd18be2fd843508760edc3358cc910390c4e13a80a1014a0c4c3b0853719ce2b343178b670fc223645b08dcf10a6307c9cb865323d923665b283cf1506290c4fd87611f561dbc3b68bdd17761a0c4dd89b511c223b446c8ae705de106464f8f4719ba264246cc56905a60d449048daf060a224433e867f229d18be3b0876b20b61dcc85b8b6116be1cd42d486b123961c0c38291ed04fa053446c94a905ee18bc78381a92d29193654c801126864a6c95c8d948a6f1d845de8b950a6e2e2ca5686830e7a193229bcb95177a1d8434787630ed631b429b86830c9b193438187052c2609641308be8979f30a49d9870a8c9b1cf43418b950d9a42cc357847308fa4ad4a138bce86270c4c4e489bb131a09d40508ce7159a02943268b670fc22e545b28bbb1f563c4a326ca83148627ec052864d104e192c200840315ce2ec43f182ef1fee2d9469b8bbb0c2a1434432871f1a0a2d7a7fbc64d0c96290c5418827080622344968bbd16c2366c16487ad0a0e16bc8f84fe7a31e09927e8c3cf20610b061fe82c108753f3e3f182ef06893efe3ce85c51c510c4e13a831320413e365918a7915e90c4e13a831311da02846738b671f1a16bc7df4f8d86c62b9c8888f8c9f7f3ebc58a4c3d892e30f2189c275204202940508b9504ea59b418980a5014209d42d68b95247a3eae386871116be1a0c2d08e57133a47b2223c497088e1afa789cb611b9e214c9cb8d1f23d938a63f08ab91b9e214c9cb8d1f252135263f08d48862709d481083131b6a23b413a85690142339c4fd8a4315062d9c5b086c9177a2d940e88ae71d8a29e47e78b151a122d7a673c5ad04e902fe36480be862702846da82751d8a16b45b086c910a651047d98fcf22220c4a0e8c2d306a207446734d4995aa373c42993970212347e329841d109116c6169889c84eb02840528b2d158e16c468f8909131a26ec4e48d490ed62cdc5ca8275166a49c459483cf06c60b247148e849a932ca42d882c91b361eb47898ec514f22b8413a9437166d09d65ca82749a3f02940508b2d0b622b1c67288ed1a922cb43b6876f0592347c762810506c628dc53b84a514f22b843689209220e08f26a4c0a1014a2cb46a48b372bd22c3c4768ac71f563ebe53c8ec49f570d8c57086d11f1b0b4c8e34d498b6235245634e6d8f4e2fbc21e4d49972a09d491e8b3484eb2cd43868711165e1a0c2d08e5704ea36e4ade4c1d8e523b025cac84f04d3421c13494268f531c9c2aa860f0f4a1cbe75e92708b632b1c5948b31177a2cd41ca8b370c7616c44dd89c91a6e2eec68d8d790bf61c3457091af090e1f8c3418d47193e2e522d8cb31072a2ef459a83cf0d9223842d891af0d061cd435881ed1be6577457045b196522cc41ca8b37177a2cd41e783830ba635e44e389cf18fa25dc43b8d3717763bf4307921115c236d431d8a7713de1a3c2da85b1161e0b0c53c89d1155516c6444805511a62604495872f0cf637446bf8c070532125c6a443958fc2373c429939704ea56f43298fc281433ec47c680a11f59030644488811302217c39982d9138502867c685b11676170405085b116862cfc3d48b490ed62cec7c68395014a0304484898d139257c41b182c900b2385c3d68ae30e1a1f8c1778f47183a0fcc99c882c983b3c047368be71793139c60e9093133d03065a18b3f16921dac51d8a7b13e639e467288e11b6a595c1b181fb059243548638c55047e118c0608865110221f442f801d05b2371a2d8cf8d28de3eac7c6856901421ea47d789fb14862a0c5b3876b0b5e0b2470b87230e4a16c44c689c90f5a1934abf864b0086100c5e445b183f60d8c3398e7919ca238444e8e6f18aa08fc16c846310be22048f785b09f5f16b47c64fab8142533c7c6c0a10f522c9459689ef14ee28dc5948b2b166e2cc431d876b2ab21294a6583630592385c3928f5d121226344e487ad0c9a29d487581b928f93d763b58e170e4a1c8c16483630ce639e46728db50d2e425c66b8c07218e110423589151236223442f8055080a0b641e694449c2f45f46f047a99fa23ec41ca80a5109e399ca70870d0142174c3d449299b5a327a3d4ce171eba2d7459d89fb14862d845ee8b5f0ad20b24724917912be32cc16b82d9187225d44c58df91ece1ea424c849709f624a27aecf5d16862d04a0795f09ebb16b470b4f2385821e9a70bcb2d1c2e2cc2733d45b102d385e597876312c50e567d883951f81267620e8db8872b02844ce83951f59326e64d8db90d2216862d082f7029e484a6dcc14d096634ca64dc41b2b2e107400893d6872b02844ce839529a21c8464d89bb177534ce03e865313f21b5a64dc721178339e46f049f989de00aa4cecb2b020e2cc22d0c79104be413c34483ed89de1c2a194c651249213b43c78bc10bf24d4464a83a90e0d09d620d9542820f1c84afd40a1814a028442a8275254502867d88fc107da40a408389f314f628ec83780a11649041e1f690291a66041a0ebc4ed0f0e3d1c614807a820f0fb481481d7014a2cb45948b2b0ce627e408384ed0f0e1f8c1778c291e8e01ec849814f0bf63c8c69b83af136a0fcc19441d79f6202941f681d72b6e196c0d281a9035618c42d08fc0931f1f8c177932f0699168681485a120de) (ReplayFast.packedGroup 6 0x59c22c3cc2b014203ec0e380cd1b7233a48d58b6916fa2dd42c38aea99d32e44af28ce89b73028407d81c7019a30ac05282e928de0dd47e285ad16ce2d7c5b2951f00a618c44e38ed88b0f5d6ca848717271903ee61580cd1fe2029405082e90ba603ec0eb95910b0e2cb453b8b2b16622cbc59a8763237a366c570898b083205aa2c3c587299d36665c18af31b0b1d8c8de4d4fa46e2742673cbd10f85329e5b48b712f162daa2c3c587019a30ac05280a101f6075cac88ff128de16b45ee91bd15cd161e05280a101f61f8417483750832388c2c38eb903c207640f295368b0f028405280fb0832321c1ba8e23019a30ac0eb87552b220ba4ae095dd044e116c22a82b5055a4d1c13783b50bd60edc96085230a9e5eeca7185ad0b0e2f7489d8b6497432fd4a98895c8c430b7c43341d785d20f7c427881910363acc5f395cb05023bb4ba840fb985603ec0eb8c2b019a3fc405280a105d20f7c67386211cbe2e843868b7d17162bd463691bc8c43004c3108be704025d425d0cc2b03ae028405283df19ce329c0668c9500263fc41748e5f0e1a3accba881ed03b64b341f98d851741339e0eb80a1014a0f7c0668c2b05d20dd418d81db1a9d075e61580fb019a30ac05280a105d20f7c6738dad03ae051cba888ff1a9f4b341f98d4f1b312e8631d8ba09b332cac5988b3714022cba6cacc5f09fd353e2d6902916b62d845008b5e99cf02940668c2b2bba594c2d68ca796ba40445b04c95a9b62dca5d0d4ad1059075e17492870766018402e88ff1741033605280a1019a18f40eb87e10b420e544298d13272e194cb38463d85d21a2c1308799294e1e1c007814d07664b4496041d78142033405282e90c7a1f640eb8c192b6e033405280a105d230ac31e87d908ca075c64a94031832053c215800d2982463c1d7853d00ae0b3460287c8992b053c1748ce69833053c73a8c190bf118f605080cd014a0ba4653863d05d21e6464a463d814a0284066879905d2329c0e38c2b23ee13bc31e90f526a2082cb0094a90ec2353c5968b2b166e01645704d4f8b5a40a45ae8b5b00b22b9a674cb7b16e22e4402c8af2992b053c64a8ce791963b1264ac14f08560034a6083af00ae171a0c5c14f05d201fc46589fd06323bb4783818a93fb053c0598f7713f9232e06480f501651e663c4825f294d18f6008842b1482017c6ad41d79e8e075c03c80771249033661580a5014203343f085a103d60ca42fa8d3323da16b4ade45f58b42003cacb8db883d7213c9d840cd9856029405080cd0d121a2c01d80fb9eaa16b409d403b85d20f7c07d945f1e0200ec03c807700724c0207dcbe71cbe1d0c78740cd9856029405082e9019a098407d81eb1ada08ac15982b519d104ee09d8b2c81f702940508c2b019a0a5c7aa826103da08046b6863d01f61c3464a851518521d847a785f5029a485476a83b70f3220144dd89b51cf2317c6bc8b7d18662dca3ccd78717210a5e130801305d20f7c96683b3028e2f14ba8968f0c79033605280a105d2329c6648ce7052e0c6c19083790f360ecc704825904be10ac465807f00ee56a43cc80cd1b32018a14bd2c107b6139c4658e8f029e0a5c2fc924b2dd9339e05282e9041623fc14482872d1e0eb260cc4e725810a5e3af8c951831062e0a782e9052e316c2fc839b09ce062a465c4ef11961d7c64a851f25f243d47bd865a919713bcb8b88cb2dd659dc99a4cc985d20f7c9d88cc926420c6a664c2e904160a24b478f00994f1f8c64f8f470076570a615c33b153a2f2236bc6530dad2f2619d80a5014230ac1898ca72eba2f225cac76317292f263438685014a02842b787e112861fec1bc8bc900c24d448498bf50a8613ca4a1c6870d0a423c00c895d133258a44a14ca7814a028419d87e12f3130ae3f08e5c97ef1a0c174820527392f3e34195dc86770cec7624bc985d24adc0a78f77250e0c54059474980ba081c615433b8676029405088d90e921b241bc8bc90fb21fea5e4c6af08fa578219dc0a5014215bc19d4bbd859232325cad5d5132325a46cd433b9d8a21641bc833b2bc125fe651833091b30de434ec2e925824b0c18e820701a6018a2b7c2e92b4a0f7c5ca82750ade1a74407861f0c422f9c4bf97512586053c77687f30ab20944b4b86b68d3b0f7c72f8c810ea21d4c0a380fb0ab23bfc12d8bf7085515be13a83df05d20dd434e92bf063625fc64081471dfd09d6341873d12fe083e35a80270d61028605280a104ea2c94564820f0fc22e548378b47079e15bc5718681100e26ec6da88d911d3373c42993971a3e516246ccb41167e57545a146818d06168429b841d28b2194472b84ed0f1e21143a08bce8adf2e545a38b3b0fc2106429b856f0d92214c7d98fbe8adf2cec4748a79299114de2d092491b725162107c275164a2b2459d8b3f01422d2429b906f168e34dc1e789bb11c21714556856f0ec24fc43b5868316861b2405f8735194e1ac45d5820f03da29e46f98ae28adf2d1c8378d37136a317c413840111b114de13a8b4901422c945648b3f147629ec4f980a507062ef429b899108020b4c1a88bc9168219ec92989c9138e273c47088ed0d0225dc2b7887721124a3c90e8221043e219c4678885049641fa5e4c6830e7a2f246a7881317ce0964b4e968f0bda0ec25e4c73d21e6121c5e494269323))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b522b2c7f520c6165c9e393b285570ac403e82b70ec21f849e793d70aca1f7c155909d0fea1fe43aa802728e60c3c2cb42ab8fc215943ef807d0ec20adc97d82ab05624f3c9eb88491e8a12848bd82ef2a6a321c1a1807907d60d3c9c5928d2b221d548f0820d25fe4d5c1df828d13762a5465393fd1cf202d4a0b952ea51b11e4a39517b8fc21f7c9eb884925020ba417a917b00f23fd423c85ef0bd2166494683b0a50353dca9e8e9328ba3a722b2c07d0ec20adc97d82b1279e4f5c3f088490fba4a04977804512861d542b28d3526eb009c26293750b2115962b293d2a7af186ca79881b204a4a342cc53d38fba19c48ef94f71286455c1d683b50eaa45ecaec83b7258217bc291845f1aee57aa9e7c7e119d64f3c72a8c9f23f94d5e9ab8ad0a79f1f846d6909d0fba19c421391df27d2029c9e3c7f506ce165a8efd53d29ee3a4c1df8f331cd93a4e7498b769cdb3a7438891df156a2d7416481bb1cd9477e74e91df09d22634750967ea7671d540134c838ca2320a9c8c5bd2ce945eea7b95071fe25764ac8939126ae4ecc6f0917b29794e469c88b18a767370c9ab896b196637829c8cb7516ba2b442ab8e4922f61e92188c49504360d7c07383111abd4e2e5838b051616522c561538789de4d4a90cc5f90be205cc90c53758a32036a9b5c8ed08ed4d8e03e807705ee3f9a702ce0510494d8647f83b2a6a310045794fe79fce0ed299dcb4915b62bd45348abe921f243c5b85339abe22d0a99ac2590e761c12282c14f0a0a2fd2790c05f1e414cbe33a8765057d21e612a83b28a0b141443c532baefe0cca15fc6e7057e209a980cacf05a62ba2968d48916e540268048b66a5931d1440e52bb883a106cacb864d00221a44006925f264e00643398721237935eeac88ff1101a35ec65352b98bf2053c1d391ab0fbd3c662a28e570bf2053c8d58f18a3ef107420d83f30212565c3268011001a497c99391f700314ade9e78b18a56b15042614f6985ea3da41d683b5050a543292ed06f1579492e33d86e89a032dec5c88b8915e62e0c6808db72ba9484e5be8b8b15ea2b6c8fbc3cf0592086c4d94e1596f62e445798ad91c2a0d6416991f1843607aa8f7cdd91dda0bd403c51e196f62dc45c48e1715b13e9e1698fa6a35f1a1434380789e732b4479c8b74a3571a14343807a99d70bdc67551a7843645f63b581eaa2c70edc770cee11051453e1a68e21076945261e3896aa22b10047c45107859a09ec14283aca1e70a0419483b2818f031c56d50e997ea096c128953100f1408617787e32bba0464342814f2042424a862d459297259d285bc6d50fe9425e46e8df2a04313cc8c79020a11f1acc357851500c541fe5718adf0b7a2a92180c301167d41be55a8ab901d62aca08cce5705de5774342811929091ace35982890d5d3406a568d00a0b70b4c1a891faa09f27e40a68c5b096601da4fcc07d00fe27e2810c05f07e1404e6cc8b88994f56446538b6c9fff1fcc2664ff795a22b6c56c938b159d380670088029f8b46bc5964fbf940e293c54788829f6727fc5238a871105371e1aa8dc69f5f2e447878f4f9b763d7a789d62515fd3c3eb188b0a9ceb0f3c6bb4e67965e2d7c2e28ab69caf1a1c8094dd9a4ba0eca6decb7b15b24aec57947c58f9e1f1415582cc9b2b365458b4db9a6762d726cacb19279e016456f4d7f8e2e2b4a6adc2f52229352eb039513105134f616990c49a6b132c264851701b533b680787a50aae5d62674cced160d10969fb842516553326580805915b9314e57f8b2915622b341dc8d348b07160c1824c2b95560d6c5704bc988ee2b1a4fed22115ed267e5b08b6516be3b7c56649638bf24d8c2f9490f97062b64a448b888b0f52b457484010b0d23a6a5693691392272c6da8e6319aa1e662b78b748dd7258c598461583ca0d322d4d62f1afd161e5b48b6b195a35fa2b7cb770a1f1c3c6cd433395822bb4a448aee83ab1e9c3d282c70a4e136c49588d5053230840ea833289174cac56a447786a2352a208cae915da1c3c577439592d2575219dc28700510ca614583f0852f147c2454275a9c2399a0f5cdbd104d075e47f83ac81f70fcc9e440cda96e2bca050c0a50142033407d81c716862f2459e81eb1682075cac8940f0dd637644de41eb838e1f842d081eb065217d46999458838f1f84474418b8b123b1207dc0cd16762cfc59280a1169203ec5a093f103162d1c19d8b3d26ea4f4c38b89b5011e317c588882708022b8c1ba8c528317033459f80fb16824fc45a480a50142071c2b78b43167a5e9c38783df0cf60ba41ba831b03da1a544af89751b2a309c1f98241259903ee0668b4916762cfc5928a3b14f627cc05080a501f641bc5a3818b167a19cc0758d6d15c605a402c83590a1e1df43bf8275138e273463e895b0c2a351443285c1175909d620084111a2a2ec46a28865138206e41e9890e831703345a480a5014203ec17486832ba22b8c1ac840104ea1b242d480bf0e6a18f43cc87490d6251640a68297133e062c465831713f90a5e23b8fff1ab509d659f821b168655fc3b589c911da36d469e40fb838e09d407d8cc90d1200ea07dc275038e1a2c14b40cd814a02841748c2b019a03ec0e38587165a2ca45958b2f166a0e5459b97a50f6e0dd402989c68b0f03ec05285870fc2373c42993971a3e) (ReplayFast.packedGroup 6 0xfd4203440f881e006c429884f106e0cd413a8683142a435c2c9853726960d6c48488ed14925c122e4ca7d0b2d09d613a933e862f16e45a3427584da0c5c2e4840f0b920efc13a8ab51f9a2a9213ac2750cd716e4571431784da4d3c3908b5b15662cf418b8ae88b932cec5738aff156229241df89b711d5164e55685658b6a2aa229bcadf09d316f4571442384da0aa4a0387212a7a4bfc1df9757137a59fc7318ff2866b194400d8853109e0cd42114483a1ae11fc9d6861925de036c26144238036213c429829a881f2bec2dc8aa6866b011419a953d29ee3a4c9408e9d0ec60aa219ac6cd21ae4b4c30c80da862f4e849a5429bab220a6c187d5911fe2404c5bd429b9fe209b4ac3829b05510c36bab8afe85532ad459f8b0315d64e84548429b8ec646f4ad54275a6364bfa136cab915de2d845838ce919464d2a05ed291015751642dc91ec803702ac3f080bd064a4ef400d8d1f08324924326401b8fc202ac05e8d3f277a3f7400d842704da212442392490ca61d84993800d002204249489459001e006491e8edd213a4e42136c7e11a7e4ef4210826d108a01d43c787f7001a0cd44f2935284db10841f9865110864efc993800d23da004408495692522446400c836d05aa241c528826d0d061a4205ec01b01561f8405e8d1f04ea16846ad829b05524924335864d264e00348f68011021214dc00c8e11193642742da967485530a6c05580bd04ea1f8400d82a9108a1e3c8fb42a98ca247da14dc7e1015602f46ad85a104ea347c00d82e90fbe3d1c682867104720a6c42392490cd61d843269327001a3b748de80188537168468f82a905362112154c7610f1e4aea14dc3f30ca21934948945924be00348f68f330376039c00c82c9043625fc21d40bd884e006c05587e10fea01d432980bd0ca2211c805829a817b1f8405e87f500ea006c213967929263a2c055857d0ba60fcc42182a9213a1fe49ad95a7069e0decaa88105280e1c84a418a952c6a057404d818d20090aa63fa86d506ce4dc42c840bd884e006c05587e11e9a0a6c05e92b10ff10a6e42488472492194c3c8932724be003400893bf2536461c00c40bd81561f847a6842700364edc05e87f500ea194c4218423055e0a6c2c8859514c257ba14dd3fd0c3217a450a80db0e0e1f7497784c500ae0a2467f40bda76e02ac3f08f4d094202f434189dd1caa071eb2e961c817b006c3f090b680371f840558d130ca651049cb801b1b9e071c01bd675005b16d48f6401b8fc202ac3c2884707e6344c3299441272e47cc36d85930552107c2328fdd2b1e0a6ca3a9665264e59d400691ed0d224e641b2894f003600b401b81fb017a2422154c0ab2882164c3f08785108e4e5c18b82af0552330c39d93fd0b2240fc351870a81571f84055807f010219449cb8fc3108a120c3b0853f0a8a17c42fc85fb27fa0c3420c92b9074e0e741d487df081e1d54167828d03da077c106868d0472011479e830f0aca2dea187d5911fe2404c7f8830f09d115967f88b771cf62da2187c30f1a0e119c4b58b5b078e2d7a274cf63167a45245a04467978e531a187cb1d237a2b7a186c0ab0ca2119a15bc969244102ae3f080ab056e1e5c42288470ca60044006800f23da51644ae8019061a0c3c11c917b23ed0c3e3f0925f0022003400780190ec64a449eb85bd12a2427495d430da686313c1f9842708464efc9938fdd18860efc388929127323c9491b8a70856f02ac3f0879d23e60c3411c8bd50ff21b241a782b71a3e35248a1925f0022003c993869124d20f3c4ae87171d010ade1868bd50d923fc43f082391fba51048f980ab062e0f64b21830f0ec2194c2fd82b723f20422186d44101560c343f084e91092194c86244e988424312186d4410f3a02ac3f0830d1a3e071c9c88e28867f2fcc651894e861b02ac18b944123e61f8419f86c90fee0dec18688490ca6497c9df88990ac90c36211884306190cfe05583170ec247cca2087e11fe20c3c2b286531f8601d41f9962b0fee0cfc1a785fb29f613a41a04565a4be4a44b3a945925364efc16d8310862f1f8460f88470ca6108a055c7e1015647cca208e910f1a2e94aa582a9185e1b247f8830f062e08e43fc9643069e17ec30c856128d61c342b28b0316d234bc5684565ae8626ec47685652e090c5e05594410fc23a445d2878d2a960aa461786c91e66590c8f98ff1061e17ec1a089bb138223b443b97050aca2ad418b8b5c8acb3d942da8f1289d326ec4e08db509d221dc8658ab5062f2c0c9a58aea861f17245bd42b79fe2238427482aba0562c0a0eec6a3004d02ae3f081dd108e106c20f842701561fe411c8565069e3a2cb3c80b52ade524c2c885fb079e47ea055c41f0fc202ac3ef87f90aca0c3c1bd40ab87e6106c20f80ab084e1f848d787550ff21594b21837b062a0c5cb5493fc8157109c3f082ab0fbe02ac2b242ab8ce236b484e94f72a7a477c7498bdd1d3a1d8ca078ab515d63ccc9d741dd8fc21d8415b82b110920aac0ee917ba04a24320eec56501961fe408b80b5069e3f7411c87f522f61f7c16881dd213a56443aa91e1004e16442fd86190bd6036c262848d1ee6005c17c83b1076e329c40689bb11c236d4182934483bb128436a83670b2217a47fa807905ea0774b3c86b52716524c3868a94a2f74bbc8d7875526ea)) (q (ReplayFast.packedGroup 6 0x4b9c3488597001a02d4053883f0e1a01c49444945954617345624071952a49c40388b00926b006c427803706ea1f8488b820d10a60d3c34081c7081e24cc22f96b3207e00547a38a6125f217e49c382d10ec217ec09280df126a250e7e58d31159d24d61e78807137626d447088f3060657dc6b182411e121c3491e4933881e1f8400d884f006e071c1f588530b2e51cc8808c9f0bf21bec37a8701109a0a3420f82ce86671f8400d885306651a4600c8941128a252c49a836d14a11a063f0801b006e214c34041c7864a10642d08d5b24921a4208cc0370036213c3f081c70232443c49982e706ea546434295db01a257e418e82070d4a39cc1f749338fc2071c00d81190dae214c9ab83cf12a20d3c499956f0b2a17eca9989bd1382398c43b894319cd25461e787fb06ce0d8c4994943aeea1c449968b5d16320b0e2ab82c2926716442cb85fb016a54cc8fd89bb05aa36d4b894119806e006c427841905de04640a78c5b199e19448ab931320411b5e01b801b0fc20ddc3fd83670b22165c065811900ea1944329883b0bd21284b998ff51d7201e208cc7e1083204620e3c01b10a600dc3f081c70d030ddc199c6d50ff5071e00d8853109e04349ab95911a4630ba086c0370fc20b9c1ba87df1b5a04340f281c6861f19443298010838f089c15a924324ca3d14426410d86ea0b9c3f08c4312660d1201bc01b109e071c01b868110a60ccc086830e8d031f842d08d5b12fe1f0499343338036213c01b84bc861b0f3c82d41d5879e49c4169835120d100de0e3801b10a6075401b810d8d9a11fc9d684830ca246ac0a785f9266e4ad201bc7e1038e075472b801b109e04342d0868112fe1f0401b410d821a4c22161ce8516ed0a462dc8aa8821b006c42981d505224d5c18681c7109e0b0c0868fab0e222d042da8b1a821b0b249968b5f163604346b742c385a60d441e78a9314a6282c5b08b4329ea2dfc33d8d5f12d631f465b8997100e3bf481983030aea15cc30790d085231f840e38e570036214c42782e90a6e1f7c34286d71286040468141d5838e006c429884f0fc207542d08d5b12fe0a444a883cf0f82326c326925f1dba0b4c97242918036213c0e387e110a607546ad897f0b420ba429b87df1e8e0a4405e41d5ab22075429b8c2f06660b0c56843339fe20ccc60189dc985f56746534c039b0a384456949dd86b22db48c58ad486672bbc57483330ec62bb20ead1430706174c4ee81d5133f2ad45ae84318b722cfa0ead59128e6117c53e8c2f03aa2d6c55985b9167907569a08965137a267c5f993411966262c4b289bd12be2f2c4ba8c390ec63b7c6bb8df917b63d9c3d39077184e44a456489df0862125c24c8c0303a930be5608ae91cea2bb253ecab916c227962dc8b4293bb564417487df1e66279453e8a0314962ad45ae8b7515d62da40dd82c913ba241c4c592f70582350c8bb87af07a243aa53eca7d1fe230ba627ce79193130be8de8bdd18331d8c5f9cab7178f16e45a04a7d95d22bb43b189dd1c89279679995911fe22ddc5498a0b15722bbc5a18b6d16fe039c10d89dd11d625ac1978331293e1b0c16f83ff05ba31ca4eeccb318fa460c2fd8d388f8319443c784ed0f8217e4344944e92a325fc2d0895102121a24328878f0f8126de0068011004926ce0e0817527f125fe03f8d3292d319cc1698d5f03f6511a4aed06924e125462d086d7129604240a78c828d2334cc32646598ec63afa211c1f51acd0cd655485b916210c365738adf066a2b8a161c0711e710a463288c1900f509d655a8b3f0b7a2c620e3c1c704ea1f8400d8853109e14dcb3c94930d22108c18683cf05222bec5818b0715ba2bdc24a82c9043626cc1f9884d0ec24902148c1c704ea01d43f087fb0036214c42785372cf2524c186869108460d3c74585d305224b641e7977285230f3c5bb8aef1d265bec67486db137223ac47682c3196e23d4484830305220c1214dc68327590a461e7946717fa33e40dc81c901360a420e3c01b109e4cfc0e3829b084709d403a801b10a61f8486b847f09064eb430c859700fe4edc34191ab2b9e391c426440fab664ff4889429b84ea01d400d8853109e1f84022829b2a464cdc2f8861901b64edc92442a98b7a2c520e3c40f038e09d403a87e11ced071e00d885304da1f8432c82a908461a0c72a81c7249212844ee8ef3230e24d20e3c6831caa19649db84a113ba071a211c26d05523cccac3867b0ec654f41df8e6c881f006c429842285f3005400b82f91e8d09d600d8853109e1f843288653106e09d420785372ccd103e29b830d081e59e434886cd09051a46ad38c67077e1a441fa8fcd2aa11a46575976b15d10c365ae830d16c1103e29b8691081e1a0c3ef8a150b2a032c06a82f921721972207c40f2d01253e2da8af6881f282420785371d160efc35189512896253c0928ac90bee4f141a88a4d142a4b9c71c49518e1a3b7439093230cba3e54344894127fa4aaa4a7ca09289604942fb93c5142a16d4345868925ce254444cc0cb0b2d1a8e83e8b428d2314dc9ab840f1d260d44ac38edf137623b42c9d7050b6a3d9229bd2d701ae0de49e68379174e009c3fd440f95be101e2da8ae2866b2bbcb438e0b15d909d600d884f267e1f8400d884f10a620dc19a82750d061f7c168840f16762b9c57f8ab11492) (ReplayFast.packedGroup 6 0x2dec579836116150a9e00d82a717022e1c5b78675088e117c2b98e47084520f67308eb30eb2387c73d44479d26108e00d82a717022dbc5c386750846117c22385738bf6186c6988b8c888f108c8338cc308f611c422f801b054e2dbc56b8b81170e1c3c33a8b4516c6295c50785d3088e2c2416a8b790d26459c3b18de312be32cc2ba8573093225d44c58f67249641dc9cd84da888f2dbc32986512126261465183b7284e53aa211c01b054e2dbc56b8b810cea2d8c66184a50afa16442fd861b171a34e44dd89bd136a39e46da8e63088e108c58444478bd2006c744841b12a2455c1c087610fba11746238b7888470f145b78b870e1e19d45a28a57141e2de46bb86950ec626c4223846b08462452153c6530ca20a9c736456da2d230b48f242a78036330c61b88371c22210c41e86530ca20a9c675845f08e211ec8338d250bee17ec2b68eab134a1fac1a78a5927ea0bb41758e949a4b349403c82eb0fbe077ca968d51a582328a675ce93054d15b61749156854f006c61b8ff10562330c41b8e112b22210c3b0856d0bf633ac22f82a6870317ac9fe838109bd33ae2fd8ff11c22564467594dd14aa38b44d28cb318fa1a54a99960899d717a42f593fd0bf633ac8ab833307020ec43ee8b9d00f20edc3f5845d134a26ac2468c7d12de203435f8b7a8adb006c73a8c371fe2330c41b8e110ca619442c8845f08e2419c03c963f19460edc2b69591196631f43498d511c722dac76f8b6c9c23186c40b881b1c520a2c3ac4c378ca619447368e810036384430d85eb0bf6254474e82ed01a202cc75f8f77174e4fd422f834f186e3aaeac88eaa9d7f1f9420f8eb990ba211a74ece110c362544740959127fa17ec6618e9d08be11c4ab7807905d6080418f834f0fd62694755ccb318fa200c6a84e9d9d023a4e00d91509d230c3cb714e819c22186c00d8e80854f53741538d3119053a06ac88ff129ba471452a4e77a9ba56445ce82a7134e39dc64149518bd6186400d841b12a24acc42344238cea108c92a4e7b9cc230d49f641e983d21f7a73bcb830cea2dc26c2cd8516f539d69558a5893bb31f44ee4e11ac86194c3288e111cdb0c3cb064e119c22391e00d96a09c732b4c56a8ef515b1384600d8e112b22106c42e88470fca2e743f589a519663fc42c8845f0d265372708ce11198638be40e942707c211eca8b4e118eaa194c3288cc31c2238a427994272126328c03c4e2988f62432708c471121937f699a86609b0b2ddc5688b032daa2da2216d091010213b490c807b0e0e3df4068927f0859359e97c85f10be6139c0a08f052ae5358e0a585f898531a0c35947c18f1e13b461487c09a932cec7258b5a9a6729c4717870d0bf61c0c97c85f309ce55ca697c61b0e8a5e8a68fc70704f61f223a4c373068d193620c864c868318649fe861d0bf60d044038749040e1a1c34283b71bd62f8a681c14f0a0a391c2fc85390f9209ec1428eec8c9b0c943f282ef268e463c3c6878b029a193267fc68704061ac267ecc8100c6207414386b098370e8c60d881c99f31f948874cc380365572653cb7516825c1c58d4ca385ea003c12d95970759326e824881a99072dc48e28ad89807052c4b149e1996e31f4a9049dda5fe2c046918ac292ff2dbc5c68b0915e23aac56b497dad922bfa4aec0d101bd252e4a58d3915a5137e20d84df00f1205617a881492a3186c42e494b9a72513249acb8116de1c5c5c6493396e25674b6f46f595e22e3456b835921462932153cb8716da2dfca6f8ad484db33f44f642319e5a2b720e3c71309e6258c02f934c82331fcc01390250ea904360dc843681bf0ba4a3183db04fa0eca053c26d171101c616983cf12b900de4d992da803700dc00d8853109e1f8403882a7021a071c23280a7069e0ddc3f994430232117c3488bc3249213b42fd83f301be08c432885f9024a1bd2118cb71161608c456c46f592860f3c40389b5138223cc43b8cf9086e2bfc0dd8aa68d23467469a4119806e029ca21801b0fe60ddc3f0885300e20a9c0868465222e0834a398933099200547b940a78036213c3f08853006e01c4153810d08ca445c0e387fb02321944329883b106e26ccb998691014e11c401380790e1a327c33886f52c7e17ec06f893508be250c013870d079e49c44dd89c11cf221dc4be86d796b60b244e88ab2814f165ca3982f3014e0d1a348c48308e2130403c80cb0245120e2c885970c322854065868923250a9e4eb86cd08fe510c98a8482821b00dc038801b10a6213cac882a706ee0dd4086845f08e21a44ab785950bf6037c36b893596f62dc4585883fa4ae2b6236bcff11a6230ba348c7e108325774177868d0d0307a40f2914e854f006c429884f0eaa564401b87e10ff6009c2c881190ca2194c41d85e92e660ccc0868537054e2dec5c48b830ec64782086c7e1006e24a40869472854f56443fd8755004e16442fd8341137a398c8dc89bb1b6a238473c8eb927fa165c7f88537019630bc10683eb205601e415383450fba117424686bf1bc24a2a199c2ef22ad046603a93472bba388c0f2923e80e3006c42784bd006e0c943f08119222e01c46fe86830dae1f7c64f928d23b62782038c7e1006e046488b801b109e071c429868106660d3c1ba820d07d624d43288653106e2824b1f85fb27fa186450a87dd0d12))) (q (q (ReplayFast.packedGroup 6 0x3c3c88a1494bb006c11782a708be330c23f847114ba2e84329865108f6546c2ca8063016a306c34880250d16003c2b9883d2db23e745ce870d134a32cc63e8d8526822b3c5808a9516e1306e66182a7003611fc3694bb795ae2c245b78b8d16f25b449a04ba18ca216842fa8e951d11297600d82a714b2186c661822f08e2194c328951b178a205c01388370d221974012498580ae4fb2153ce93054d25fe39086731c4925e63f28c9e854f006c153895191322962421c7c1133a0032153c2a728e515ce3f291168a832db45808a5d16e10a9e15385910a8208bc30d861927fa330c00d85970ae601d414d8843125301fc2769352908701d406d92d30986044408b848d09464bbc00b84ef1b66089c4e983430ec220f47ce89ab220a53744b78cd4907b25fc5c3475596022dc41e296de8ae708bc66187c10bea26745db4541845e186466180810b42036c03a8573002a15022b9c22f010201f42d0947300ea330c2cb84c301964e1c25145418946130a153c591054e120e00d8a58867355d45ce8ad6854f18641178cc30b2e032c2b98791142a1a2c241422f9986006c11782a70a82210c5c08b870eaa117c23f847b16de3fc441e8b790e1e2e343b18d3121ca17ec4af83390be1210e2a082a7045e1d54421801b19861d5423f822f054e150423d883d08be1f6cb5085fb1d5626943f58a59069e4fd2421ccc308fe11ec41e88432d5a525c8b29352907b55bc30d85f30be249dc41e48438036393a40acb8317123d9c5bd47559d2615061538cc30036150422f847f102a2e045c38b6f0cea1c3c3aa919b28ed2056661854108fe117c153822f00361d5440a85fb1fe2210c3f295411252525cb56935290873aac4d287eb2b222544b4f919b2a65205615387551986150423f959108be08bc00d85f1099e5ab4aa089512b8e56e44be8a550b6e0f1457d47558a820a9c32cd56f20c515061178cc30a82164430c93fd054e01d435986870c3a1a145f195e70bf2115c99b84c28a830a9c66184a5003615f42e985910bf6186cac8854117022e1c5b78ad7171a2c24a3b83c5137a25ec5bc87631ece196429389848a831644153822f198601d43aa93370bda130c22bc54108ae258a3aac22f0bf2579c153822f0036164430d85fb26a6525caa08e768847525c0d1884c854f08bc661801b054e1d5423f93e11ce6205442189790be22e842678b81170e2de45c68af10e22108a4bcccc308fe0ba49fe861907b612ec61b897919462eda5d0c22f0eaa0a9c661847f1ce6205442193e105d217c42f98599029a2e8403083db186e25e4acc4ba18f2614545d0820525592e86a988f511741205630d8c811cbd1d56153822f00363fc462d8b8716de306c22f8c470eaa2e3440a85fb1a61316e153822f1986306c238847b18b61d5440a93fd0b1e037ca31814f04023a5240accc308f64b0417496272f8e205412a820129d1316e1538c478036186cb504c37883648d260dc01b22a20a9a40ad0e9243d0a9e1178cc300360a9c23f85910bf6186c421881517022e1c5c68b7915e221cc1b0c3611375210e661847f00361f94aa082ef08321f7c78c879718b646ba40ac22f054e330c23f859127fa165c40a8979029e032c2fc93370a8250e240accc3054e11fc2cb80b5045e164440a86190a0a210c3869687273e0d5c1698c1b0d0e1a148c94c1b8d6a07b46344bb78022464a421c22f054e330c23f8591102a17ec42149798102330c23f91ab176e080c12a82f52a6d205630d8b8317122dec33d876319162bcc3f282ef083233e43ef8c5b0d0a2662153c22f1986129400d857d0ba60a9c5c08b8716c62dbc33a870f102a2e345bc8763078e262c3d28553130a17ec2f884cf184a25e44d8ce792301261633a88731a6226f44bd856d1849205600d8b6f15ae2e045c3870f0cea2a5c5078cc30c3617cc48685f117ea32940a3845f08e239fcb568c1b284e20542929347075a2d14578957507e62de416986930ec6257c6f18bcb092e52ba25dc41d029a463a153c2a70c3608bc00d84bb0fca1064a2b495197062e245b88ad925262bca015c5ed029a00acb7144bb854e17ec30d95910976210e63b8ca11f3912ee7f895911905111e56c927915e50a9e11785f10036164422f96272f8e39fcb56825501024d1c1538e4f0fb2564417a8ff119063e74a9b89a503da32cc34c8c2e854f17c466185912d5a589c73f82f51fe24d1c29297c704aa117c6529427173a0eb440e87eb07e61c344d289ab134632cc4b78bcb0d2653145b58b6d13fe2a1c523930115d22da49dc8763187908be661801b054e11fc8a8822e88473d9c4bc83619b6a5752117c01b06c22e042118b09170e0a9c6618ad705aa111c2fd861b171a51dc1e289bb11c236d423f859716f202d43b191fb061208bcaa64447a1ae330a211c01b19860a9c23f915100360d84744841b19860a9c23f84230666455c17b844728e50d8666182a708fe006c8a8801b14b212ec00d84230c3617a430c85fb19860a9c23f8597019615cc1b087eb06d629521b0c9a5135631f44b7953317062deca858361091a33e47fa80788ae7194c328830f001e464a25dc01b14b2108c19982a70ca61944223963c866710641994447998611fc2cb80cb0bd2194c00d841b235e0e049d68ff5097637a401b44239986435c1534361968e) (ReplayFast.packedGroup 6 0x3c279803d136e157c79f42258aba4ad208ec01b02a202bc040807d0f1a164430e811d274a089400a882312c6573c128ca59049f07041534225823a164430c861d00fa0204057801b02a2061c9a984f308b6423c00d81510b2204742fd816b976a0ccc223411d82a216449fe85fb015e1e3400d8187176a174c20d9347109a1f643ed86b3186e0edc2cb80b502d601c656b8b8d126a2bc4aba8070815f006c52c8225015e0344176801b02a2330c128847f0ca2194c006878d030e4b5c9fe82cb130a1f1c4198dad1ca902be00d8a59049e18748d18151176a089400986510ca6003400a84df27fa0b2c128858f0bf6330c23f845f0f1a006c0c38ff10d1a25e408e80e1015e1f7c41988410f9a1f1c25f870d05024b6c15c834f042210b456b8b09171a2bc41fa8e6a885b3a2c5d0411d88f6018c165847f0236047426084bf069e1f247f8870d085a320c25c87ea885b2b5c584842d16dd093e3288653044a0034128824f2d8512e64ee89a484a3089400d8950849f00540a88bb5029e424c17b841b075e3c8427942258ca6194400d9641198612e423d847104a2194c328815100361e3403c82eb1aa255bc2b9861d27fa0b2c1278985044a009c3e491a31e7612fcb2845738ca2194c661847b08e201e46a896c289733a4c12843818eae394a128c6530ca2006cb208cc304a211c400d81510f1a01e41c0861d27fa163c165824f044a468c25c8a58844b107c11282b88703006c1c08a588a831f9420f822505e20d321c0c251293a330c238807920ce0e04b1f44b99e760a9a1c0ccc302a21e343298651176a006c20d8ca3028e096c19483f123463da401382cb044a1f241be84bf25b509463298651003609447488e8884a3054466182510d9646bc9d6425182a2164400d861d176a468c1288381088f2b5c5848b6f126a10b692b8b78870317ec199d04b13c22692153c37d023909460a8859127fa0b2c2f485eb0bf61e345da8cc30036106c199825122ae0e0479d83b105721f74168845d076e015c1088187091a1f2425c94730b2e048405a834f085a0a9c56b8b8d126a2932216cacf23f62dc2153cc5d220905ae82589ab10ea269465b8ff1173a5d54138823102d658242234271a60224ca118d13514cd08beaaf8b0082a308bc661801b054e11fc23d8151046215041768271107a15cc2f7842d0296232c52c442d801a3c7c3c7842d27f917be66182a708fe11ec0a88541045e08c4138857300361e4462d8c468ae728d43af42718026186ca9382708a83330c153823102a211ec238822f0a8215cc03b87550d160bac12b89268ae70a9c0a882310a82006c661822f08e21b94b7194e48a8308bc661847108f61504372847f00fa16843c880790cba0bac3af828b051254b4190858f0be5150600d861b1cc230d496b8bc523660364175857306fe0c72118c15119860a9c23d822f00361944329823105da0344006879104e23afc2a092ab1eee02cc2f7814500c63e5451ac28b051237aa2a0d3fd0bd226147ca427181a2186c7308c352556070c1388bc48463194c3288cc3054e11c400d82312dc63a22118c22f19860a9c238847b02a208c4329865108fe006c3c880790cba0bac2b9875f05160a24a0892bc8463186c73093b1236620cc7a6415194ba2e7c0a8822f003608c42a0954112f21e3c37d8d6300191506118801b054e2e7c22f8cc308fe29741178151107a2edc51a87610f1e00340a585f30bf63e744d289ab196631f44b785411b0928d61188a5d00360a9c5cf815114b2330c23d801b2a364aac0318a3518b71f647274a35998611ec23f822f00364a1451a800d0bda03d466387db1c9d08c600d823114b1311ea0496d92b6508c666182a708fe08bc3c8847b14ba006c5cf8e4f0fb228d43ed954108be054441e8bb72556032c2f680b31f3a03844d1823117965624580483d8b42210a118c45f176e44141188f9d222226942db8cb3168637dc5a34231907a2e743f58e8b134a268c65b8bcb065e08c45794b9f80362e7c52c4c1b8e422b525cfc01b19860a9c23f8a5d045e19440a88653001a1e442d0847b08be546c95580630bd617a450a96e10ce21f643ee870d00ae0a246638bb701c203dc7458b9e97431fac4d289a319662f2c349832f15d12e7e42e8b9f108e1fac1f989a5134632cc5e58693065a2ba252ec01b02a2186c73a46d78dae2db2494caff1a9a2a9a0a8c22f14ba0544372c7c11251054600d8a59045e330c1538471174201dc2b98151133a297400d86e4976f2e1c5b78b8d0e422eda3aad70f2b651b9623f847b08be546c031883d1f3a26944d58cb318fa25bc6c28c1b0ec21b9405a85950bf615062a086732a4a5e42372cf9d134a32dc74586e50eaa2b3a372cf9d135625bc4d28cb3173a3a2c33997910d2e1b94afb83c52c11306e34590910e1a4d045678b011a662dc25d0c48319860a9c23d951b00c6006c23f815114ba11c422f822f174201d434880250d16003c2b9883d2db23e7438689a5196631f46c2934129b92e862d085f52435054600d8cc3054e2974238822f0c3617cc0a8814d028201dc5e28573103a3a2c1db91130c3617cc2ca940b016a55d43728ecc82a3297430d85f3054e330c23d822f02a20174a8d840e82a3018c697815094bb006c66182a7045e11c42418a5d23922a5632986510d16)) (q (ReplayFast.packedGroup 6 0x166a372c6cd27bd1b1e7ab86bb9e6a197606c837927f6048a329c3590436305c6e146518ad62d62326c2e9063a4b0c06c828900c518562be80a08beb0f3c1648e27086917be1e784011a6e09cc90789c08bd70d942008d910b4323b41394583906e20e40d6457b8d0642e435a8207040a4f0428980628ae750047c542c784221b1a134cc6d16f9049e09382c7171a006c3188b8f26d227244708b8116f219ec00d8b8f10b6526c13490872b4a2ccc58483b71d162b5c2c095750b050b1e318801b0bde049c00d8631058e2e442bd8af2858f18c400d885b04d256942f541278c62006c2e98573141e295c54b8b81171e2bc45c3936516de2de43b1870f26d216a49e48c8d265e271c4e58221058e14bc22488f512ee398c61387a509f6136c49588d5112e015414c8127077a3ad22b9c631003617bc2b985a08bdf2e2c577857ba95a15ea2b9c6310ae617bc9b489c91942479a2b9c01b0c62243422f85728bdf006c9f345eb973a1fac4d189af18be21dc7b590a5161a405456d45a197222e345c18af306ba1d9465a4573ab0a5bbc2b985a11b2e44fc4e495ad16dd16865c0857ba7ca31849e14573ab0a5bbc3b28b8123a24f92216c42d1661141610386b089bf0044af144bb8f224e920c2c18502b6254a25cc71d0e3e2212241c7e5083221220a8d1031d0901c63c681508037006c050807088af2cd457c8ae116620efc5488447a46e2022216cecf16691036b00975087772fbca1f42b7856e370a1bfc14d12c50d069108b18867b2f2457043339e262d72138c76f04e10c3e33287ac859757dc71f42b984b21c1a153d1d3270909c6110809484cf0b9c07c874884a31c54982424f96522ee45ad4225877e42620e3caff07ea2b9a0ccd22115bd061e1dd886482d70b2448b40f1806203c20a8c7e51b4103d61dc9072815f2ba41368ac080e3006c5cc4039876e37ca015cb5f16b63924566401b82d64ff40a8802b0f0a187478290911d3e02bc0388cc30b862ed407a801b049e01dcab982ed01a202cc0d3884d0fb246c4382927f1bd5006e07a8cc302a200ac3c2801b030e05ac9fe861d1e0a071c8488e9f015e01c42e18bb5133a210c01c89b7007a163c26440f582d64ff40a8802b0f0a187478290911d3e17ec05780710036330c2e18bb50332093c03b957304a203d442683f3033a10849aa8267044903d658487db0fca03d457883f504490946128884d033a10849aa8a5904cf032c15342518fca2e74ad087ea81eb03d4663424f8056006c6618151030e02bc0b5878527fa1874782814b038f15742768d1e833305443c2801b0f8237f43ec857b109905ae0158bc3003602bc03881510f0a359c0a5d63d29c902be038801b1986054401585c30f0a2ed403e85a1274a02bc2fd861d27fa3c140a58e9f22be094c1658f810ce21f7434185ed00f243bc06880b302022e9c9fa845f179a0d3c0b58b091e2a28f20b5c7eb134a32cc63e91e90d2e07b46d58dea815f01c42f9802b0b4201f4ac540718ca6194400d9641005605440b58e470056054403880af02d74ff42f4915e80e3330c03884710036194c3288f1c82973c14b8440af82a2330c03884710ca600ac00d8a592556546c937807880e3194c328801b02a200ac3c28bb500e216449fe8a9526e217a474f915f1d1232ac99340718ca2006c0a8802b176a10342d085f510860c3c74a402b805602bc00d8cc302a2061c038861d27fa18640b5847f08e2163c01c814b0fca0b9ca8c89852b2a0664b56878b0d1a1c4cab4861483331f940a88cc3274a21343e4962b0aba363a0a5c01b14b202bc01580710c3a4ff430c8cc302d611c42c78039003605445da818702965ab43c6878b0bf21c4c0cc8e9b069e2f341a089bb11da32843f58a3d1611052e057802b00e218749fe8619198605ac238858f0072006c0a88187029615749db884d0fb62614aca87c8829702bc01580710c3a4ff430c8cc302d611c42c78039003605440c38963038e01f4b15814b00ee21341758201067a099c19041c788e2071c4b1858f0c324ff430e81c11c3e363c08d8985059612fc3e4403982a2006c17492c10c9a518c06f84bb063a08040a781c106fe009401c811a82d73a4c015407180365a84015c071049e17ec0158cc308fe05aa127c071297e00ae03880af02a2006c12796ad0f1a1e2c2f885f90a0a0534015424f998601c423d801b02a202bc0c39347049e18749fe858f066609449a38151176a528c08182f721e6340a127c0af268e330c038847f08be006c0a88bb50be605340a394a314b2093c05a951504e22b5c49a8af105a61bd2138cb9d0fd626946598cb72a5e09c2038c071090508965b18ad716122e3455d966f246e4462038c5910c324ff430e8071015e006c0a88187044a1d5c67f86b311321a145f142258b2217ec038816b803605ac0a8411d88ae17e2038c0af00e2006c0a88cc3030e1aec2c886b719b64ff430c827d050e080c3ee86850c9a340c1d683f31d5d01c600d8a59023a02bc00d8cc302a2061c15c8619044a01c40a6841d066617e4959884908ae1ee426142258a0a053c11285f880e302bc0a88cc30036061c08e82b927fa193430e85fb176a040c52a94dd049e55d405a80711fd21fac63f894a80570044a72802b12c50cce0a6841d2566213215cc5f10be62fd40a69367044a) (ReplayFast.packedGroup 6 0x23fa449c2e907be4b341d9841702a51a763f182e907be0de418e80c901a64aa4050831b0d3a08141038c812bb6397c342851324ca03e40a98e0924160fcc8e787028bd70de41ef92a90626272c731837907be4aa4050884f05d20c6c18e8f9910aa034c4498b610bd617ec72f870d178a40246cd45eb81422d2c4e388fb0ad217aa449c3df06f2215495480a111262d4c5a1808516d9224e1bc83df255202842b4884f1f32239444989259f462c9a472c9cb1cc60ba41ef8379063a034c95480a10bf6397c3868bc511ca2d443b28d9a91cb0de41ef92a90c6e0ba41ef8379063a034c47285fb0bfa397c3868bc5177a2cba472c63705d20f7c1bc831b11ca249492883f311fe4b32492c6371ba62cfa472c0a10ad2224e4e388fb05d20f7c1bc831b0bd71784092936089bf0ba41ef831b063a284447f80d9068750b4966414b85d20f7c40c881b189a32043a981732c02081494341098e423b8a071cee7165502f63b09220816f1cf434190d88157086c41381eb13921f4c72d403d904e405c906402d85aa15c409b80e3016e456c44988e4804b0b54642401185a617aa007c2d31b5e26d469b400da68600440078a99001a052c01684df01564a4401287e31fba0ddcaed834310a60bbc2144025801a003c008814b124a516494d80ab252200b426f803d004a02f41bc810923da16d4b3a86cf0992117c23f89412796497a039c40106a20b4c3dc402d80e659d4016945880e71e740a5800f0022003401e8025017a01cc3f98d3480e71e7405e8c5b02960044007800d213a250492f867318c24c9c7478edd00363f4c8f68e7d1dc634c44de923300e53186630814b24be0044007800d0f3a02f462d909d128219cca2c91ed0cae16e443892910ec23f741bc929b02120b240fd865298c3052c92f879d017a316c008800f001a42744a0945928ca1dac8f685b925223f74a464c5b8296003c008800d007a00943f88d34817b316c05e4c5d8dca275a62dc011001e003401293430242047c0ba81c098971d1c6c54c4780ba09649e8499993322d9261bc4952756335a4ccd33d168e2e4431d8fc11fd216d45c68b2113322bcc5c892251b79266606b8597186e2dec238847b13320bac85592c11f5d30de1bc80d705da4aac44c90ab063e14740bf8fb697b32cdc3068b908cef3a5c58582db15e5084e1b182c903f6100468a82d31b7e2724a2282131cf2238444e83cb079a4354183867717b1193e1f9864e98471f6c06c929e8c53147419096010b1e18a24cecafb133a23b44e48ccc8b670b6c6118c370b6641845964c37a0c22ad2611d061167d305e3ed94b497c7135c3ba86e6979b015c0bf86890d6a14742298c4b00c52f2623c859900ae1ad25e1ca7f00362a7a5dcc63b0c662bd400d8ae4976f06e40af843c82172bac57a876b02152ed603185130b212e9e6e68d06867f2bd458682db067d0ef602e862c830f0ef40c34ba1972218dc5ab4b9f95ce2ac45248afe867f27745b38af517222d2455f8b0d1e660cfa5cecf8717212a5659d8b470c022ce252ec60116b225447704a3595ce2d9c5b284011dc12896854801b0ad127869678af292970ecc1d681a3242915a64a585691649277685290e32cc126de7c48af2933b3e5cb1b833092f33db45c84953969a2d5c38b8b5092a31004572494b8ad23b0a09ec2ed027a5842499c58901ae0de42cd87fb09824812493d18f26620eba48bcd1508024dac4e448d595ce18dc57245879bb210aa219cacd15ce100423b44119fe252b42c384330822209a219c9c9139636d473186bf16ee2d7458c8b750aae1c3c3d2441188025514be28ae515be104457386370aae3234219895490f30bd443c48cb88b256ea421d19716b1016e391805a90832cdc2b580a116b120f61038062906f07ec390917289273a845be44918922124c5d948338992133429d80db0a32435a411ce7922aa4d023e6cb6116ba374c5b347c19de22d5c5b285fd16691ee61e7909a8f2b407c96b825d80ae48b2042c79517121804347808516fe0b9c1bb87e30ae218cc3dc8013002e1a2c12e90ab1fba035c1db831f100e308c4da834511b621642ef8839099e28923dcc68f05ce0ddc50680d704b91e5617387e3047241f412e8197a156035c4098c35012711ec2cd4085812632cc33a87b90d2a1f8c049823918fa0b9c1bb8cb3010a2e24427868f11f61e5433a81ed03f20c6c0cb84f91869024e0498b8b2cf62e24300868f0db6564433a82fb064a15c43198a0b14a62a4c5bb8ee326ba26ec4da8e7911b61a54349906d0bbe17840f884fd08863f6405182e481271b6c04947958c0615c43198794812718cc04947b986ea0b9c34786db2b221c6438d85710c661f8c33a88fb0472213c0cb86030f2b44342f08b07024a0f7c1d988ff0635065e1ba82e70fc6282c54986db110222145c586331416294c54995cd295a53e45bb89c9139e084410a82191b6a0d141a48c07187a0fcc070888d10ce06d409981968ebf366c3a4ce0d1c9906de21a8437057a06da38ac1a90cad1c4e0318c811d75196e3ee845c8caf195c00d865a8deb148431440078036001a2b4c56b0ad22ce209dc13b1eaa16b430bc30116910f5e6598f6103ea1e5463e86751a72356428482ff07ae244444290510c2d1b1e06c912f0d8d1aae06c837519de57e418e86ab02fe)))) (q (q (q (ReplayFast.packedGroup 6 0x1ecc3d886f30ec20fcc1be8b7316fa2bd433987f7069e266458682db1801266639b87350f121bcc3d887b30f0a1e1c00681a31e0a1bc4406883f0fee0d3c5be8b730e1a0ecc16882e923122b6a3fbcb7d16e619cc386834b07661f6c17487f715b647145c7437d8f0a1cdc78287350de21e243c3800d101a20fc0ce81ab03461ecc3d886f30ec21c341f9834b07661f6c17485f906fa1fdc41391c1139217ec65081810f823e4c06a958c86fb1f6c3fa837c90870b6c6aa483f87e61c343b087b10f66105c41f884313322df45088b729087105c3b0870d07e62c3442188271586039607289c69423105c1f9870d0ec21ec43d9883f133228446b28b8f25fe50bc4dd4a11a4ae2b6a4ccc7610e1a0fcc9bf8826908706740d187610e1a0fcc8e085fb030255b406c8ef0907f2dc45bd8b0b1046359441f482397222e34a188826901b1ecc3d887610e1a0fcc1db80572ada203420b83eb1aca210c4028b91171a2d945b88b7b104e2e844e488231421210e4da8c5f104e4002406c3b7101a0f741a5480d87e63e6451a899914ba22fc4068c6d16e62b6c5be8af5137619cc16988429b2b3e9c68a4315a5820c542ca8d918a3a165a6c7c415242d3616a1388550c464a8a08fc37901ae047a6b3cabf21da2d9a6b1cb1d16422c5c0758b189aa30ecc1d681a3085535363b592029a6741545a54d25883a106c0064d1f8c6e380a681c61d014133ae0678076998f0b4c6e34bf5a5f22fd403b4cc39ebe32d65be8af51d322c321f7c2e717360c74506820107dd32ae3f182e706ea499403e81a7044e5b72651c26124c1322e300914b1dc5321633e903899071ac435782070902018a63fc637165131de5b98b5b0c6e2d32636cb491c0a2d1a630c7db0635316e57285fd15cd2f463b28b86828305042fb4bbd81b2166254ccb0315d6292455a4a118f823814ab5495d968e2a545568ac91a6e48dc7e849419346317c4d288fb1bcd169e62f8bcb1eb2169c801491985ba0b7c43384d9254923a636593ac919715ac9ae4893a7fa4b5a3f6d2d70b2e14740bf862c82cf07d400292670606059c7eb475991b626d2348d3fd21610a8e41282a3105119362ab8601227517ae2b88c708b771a0c39e88170d5e1474686451b971e2bc43f2884689bf1e8421e442188420032117c8ed113a19cc117440da5c62cc20aad0ab00f205543f0884f1032206c02285211d4e4fbc2c787df032a036c97784c4832b4edc423854b1091055603c8155032a01fcae784de832b055406c819500c2034485580db0a3601dc206831b0512011440c92d311963cf2206c15501a203640ca806101b6146c03b92b1081a4b4c22c87f10fbd146e85580170402128c022831b098a132c2c787f31035137e0aa80d9032a034485580790102137c03b804504020c6c16785eb0c36163c7cc851b10320a343f781e88a371c343a28c950b7623a4765851a8bd7206c40e91a90fe61c343a28f99192a16ec4748ee50a3516ee48c8b8a8a375ba4a5689c9139633244768e630f4a30fa0cacea700c6065440e44df80f2055406c90ab08e2127448685911f3217ec753840d06360a24022881909923cf43f6854f1e8e3fec64a908b18da2464a19895513962f44731870f1d09103623880792562132479e87f30a9e2064781870d1ff631b448c8e0f286505568558079063a0c8483185950b2e4ac4753862508e24fbc10087f300ee1a4403f81552be501e61ef82e90bd6213c42a80790026005428d840d09be034418e927506ea4ac43f980610b2e257424281490d221566040842a8a37146c26f451f86ea0c7228dc07907be03446f582071d4e165226fc07b1d89119e2dc8abe807701e400a80130bd6213c05088e517ea424c2dd803b20cd103603c801305d20f7c2ac80a91e9249d206ec5b9156d01e603d8ec500f2397c06e8c8101b248a4356859a81bb037403c8e5f0bd6215417483df081a119c26f80630eb20364130927489bf17ac03d851f0a3624340228fff09bd119e2f58e5f0e1a2154427807b0c9a1d6428f890d09be1fccb198f57192a3fc4a7f94ad2f4e3654233908a8c9b173c5e2441181b22f12206c0dd00f2397c1ef82e907660d0e2c885950a3e1e4a06ec0791cbe17ac42a884f00f60ba41ef806100ba0a043a9864d259a0ecc1a1804506ea1fcc3f7814d121a10ac3ef92e701021a4203cc5eb10aa213c03d82e907be17ec40788e524f6037475386250c46096413e8255008a0c6c314807706ea1fcc3f780790d6e1f7c03f845901b6131464a94ff2bd6422c2068b8b16922c8c3878e0a881b325420897a7092a365206ec40d03b609f403b80dd02fa1a7418e86852641037603b80dd00c60c7493a851d0fe653322f5c3df1036224c2f588e58c360282449c3df1032206c290814b05d2004c34e8f0300c63bfc05493ee8d3b01740be92748bd70f7c40c881b0a42052c174927b05023a9c031840d02fa076c93a407b85d20f7c1bc92a906360c7405080d301920d0c13e806300f62064290881a80f70ba41ef8379063a034c95480a101920d0c18d81db04fa213c2f5807900fa09945e280770d12018c03f885509ca372a03cc2e902a637642158e0880ef01ec03c807700190d0e17483df068517ae42783df06f24aa481482e907be0de418e80d306364aa405080c91126213c7cc85eb0d3a) (ReplayFast.packedGroup 6 0x1f3c3678f35062248146028d291faa2f9c06387cf0d9e3cd41889205180a18c4328832f0b4a34a442a8e1911e2392c3b08871105e190c70f48f197ce031c3e786cf1e6a0c4490286511a5225ac4b98cb711e2330c5f380c70f9e1b3c79a8311240a3014328863306650cbe71c80c7165a19443678b190f9e0c4479a92051c7a38e40638b2d062234a43678f350f9e48146fb8c0486230c4442a832f1c7250ec5964311865e2154a1d832f00f238e406386cf0f9e2cac5878ae115562be433982db06222c92197ce390b4a031c3678e3f065e19445878b2d15c22aac56394cb0da219cc1b4804105a62652197cd29018e1b3c1978b19180a37dc71ece3d16f90cbe06386cf20fe031c3678e3f0ce63a2c2d2821b1c9e2c445628aa901ce0d4c8c8832e9c9f38fc3398e8b1c9e2a8c1888ac89c9f38fc3398e8b0b4a07ec1a98e4f004a2a9a727c21b00822652723c8c90fad38fe06386cf0f9e57626f3c347068a379c7a24e3d8b4a1f3c6028e8b0c62307c68987611fe236bc3e288dd18e20aaa421c3f5108538e606386cf1c4d38a62be8ec49c4f15f4af04e258b6a2d2a70fcb4d15ca2d3c5ac8acb05a6086c70f45a59a5216942b44e1f86b212a48e34c7f98fe2c9a708cb4f0ad62cb26f5cb130ad62c3a4b4cb3f1ba22d022d2c8550b4a3f7469480c70d9e37ac8218b108b4b194469480c70d9e3cd43e788551c2238649028571180a2d345658ae5169e16941a989689c23215406386cf0f9e19446948e111c332cf45888ae3167e2bec74c84a928762b22708c7d50fa215c45898aaf15ca0c445a74e0f95c615c45724deb8ae22c4c2de8aae9b0b2d242b88b589abf4fdc59b4d0d962e16d459e44a991de25bc43a88eb196619cc10d8d5f03f608ec2548c54980b34a406386cf0f9e2f9c3288e8b180a2c5c5888b1316323d942b88673232130163e7907917ce19446028afb15922b8c82e8b3e980b2f9c3288e8b1a521f3c42a8c0515a22c0c5a782ab2eee15c41dc88dd11e6236c6d7838f0ce23fc412093170e6e1c242fd9468980b2f9c3288d29180a2b0456e8ae50ae20092602c7cf1a522f9c3288c05092a3862602c96b196e30142b88cc39596011c57e4c0592de19cc745889a97cf3014063482f95b62dcc586802516f91f1659e8afb1592009459f478d962e2b1457b802516311a765958af9165a0094563465190aa361469640c790aa031c3fa437b87f62bf2063c7c510aa031c40d8e69287a4a8c39b87cf0b2a1f8c7458ff10fc227740508569113a1f5c4e488f106f632d2059c0b300ed031e42a80c70fe9159e42381ab1089128e00686570f1a307a244d25715910df60d58846852f194459b40c78f8a32c43a78ea70f9e015c3a687db018e0a5c34e8d552bc2005c022848920310a5e3e2874f1d4e2f9c3e78737196205cc02b870d052d031e3e2874f1d4e2f9c3e7873719621d3442a80c72bc21f143a78ea717ce1f3c39b87db196205cc02b870d0aba0a5c34e8d55002e011425184c8852f15a43f08f990fc61f6c14b83af07660fcc120856706fa2b6a2b3cff10fc61f841bd89c9138e39e444e8977260212fc6f08ad326e61ba225fcad105a6430a1bdc7e11f321f8c417837b0ee6430c5ae9319169d0dee5768b5f26322d4214bcff11d1622743eb89c911e2330a063c5690fc23e643f187db02fa05e40b98057052e159c25f8015002e1ff434e80c71fe20dec08d8103034e4acc74589dd045e36bc4e488dd105e55543b982aa8f8b215440b8d0d00c2146442a87c49a1b343442a8817103205fc1db8063186a509c1428dea9bef2cfc3218b4e845f3a2c470822f055537ae42a87c70ec21f8c3f089dd0f9e34a47cc87fd069e031c41789c911c223b474582ab17e227a656089e915d134a642a91f30141343642a87f48f9f215436487470f9e205c40c817f050a018c28c87c48f9f1d1c36488550f9e37ac6948d0c9bd71b2442a91f49afb1c3c6cd898d1312317c73c94890d1e1b6c0158d7d159137a615682269bcf004c1134de387f631bc80b90ce988f5a74623854525051bd640d86f5103131b65648fa10c76006c56d4bcd98da2f326e9c7e1109e42726e6d2af0bbd141636685049b973a645a745058b121f643ed85050e260f9c6aa4dc78356195a2d9cf330b6536f640b901d103136ce34382089b5b0bac17680768c5300fc26240d381a618a2626c2c90ca518a61b9831c8af718a440e414b82961cf49508c4d13e205fc2bd45058ea614126d5c84f1f86211ca4b8da18a96195a6cbc3f31e15359641e831a9aab0de4a244a818d061cd45404bcd8d061cf4626881702fe018c1438bcd2265345e68b8683014213c42a28e3c9a2f1a0c83547498e924882636c743102e304c28e80b68e271b3438941e7a3de37640f382f785ee01da352c6a50b31300614d866c94bb1a0c35786b10d42271451ad2830a8a1c12508c6831ab6341481a82f7133311e403b483f8ff61fe4367885890471e1c3c4800c901b452c40147b38eda3fb43d2455980fe15623d8cacb15b62b045648ac70de3190c303938c86fb2dcc5be8af506a626621a5c7351e0a1cdc1f987610f121bcc3c387b10f661bc43c2800d0346203441f837d06960ecc3ed87f5104526661698de11a2e2fc23fbc2e907650df63c287371e0a1cd437887890f0e0034406883f0346)) (q (ReplayFast.packedGroup 6 0x2b545b083cf05a6180482d8d37198602d44dd89b503ee07bc89788e111b62cc42b590890176227433e966310ce22c444884d107a9017e07b8b77010a2bbc10d83590ffe017c56a83cf05a64a3c4758c7d196e37cc18281fb016a2db489792731a6d017e07b86f100362d4c3f0808515de06145bb8a9314a6282c1bc858905d22db45b0860100be4b04961831d1aaa270a02fc2e90036017c27c8613076e0c7418d89c3819223fca1546138ce6086c1ac88071376270473c8db510ee41b46e18cd3086e10d429a81b90c251ff61bc82e90b121ffc80f80d712660edc9608a0d063e148428981ed22d635ea378cb77010a2bbc10d8359030a03dc5498a5314162e2caa287fd0d9a168456a83790b12236462e87d908fa2d0c59880a10d5e2d4c38686f08b43168494747fd810a551407b87ff17162ddc577821b06b22a4c5298a0b16da01643bf88df15aa0de43fe882f16a61cc418047fd81ee1ffc42c87fc8e6319cc92892df13920b7416f88ed1b6a0cc43988cd291bf0d641698c94810b021456a80f70ffe29e45b683770fc62ddc5b088df16a6006c41f48df83f60d8c1e78a9314a6282c3008d37198626ec4da87d505ae0b6473c88e1230a4a7446d906d06161cac3be863316851df62f085df02ba110c5e9408594f22db41bb87e319de2d0c4178b53010a2d820c2c1851716006c5a9877d14f22db446f8ad516c202145a148df960e06145c5877d14f22db400d8b5316ee00942b88b428efb2d8467488eb18fa06145c5801b16a603dc9748b06830b03dc58383bf020a2d0c3be8ce9030a36ec8cc477d960e01b456a83790fc633bc3be8b53105f4bac050477d81ee1ffc53c87e3160e01b456a8cef16860de4321936d0bf6181c59880d707de166c260865c830b2c1c1fd8b771526294c5778ce905b60d6410d81eb11d623b43be877f11ea24241c88185086d03de07b8b428b0302844868d8308f6509a10ac3632066237c92c40f7971201ee5bb80f715aa01ec5838215109e2e2c5b095050b5a3dbc59889c9032e23b41738c3e842b2ddc2828b6d0ce601ec58383791982467c67488eb0f2a375a07bd47105f615f46f78b6d0b021f8c1bb8fdd0ff6213c5c595052e520bbc07b882f007608542b88b5281ef004c07b9264905f0bbc79495ba842b07ec5c584a516ee294c5058b7f295a53e4ae689c3042a272416c8e791b6a30cc62a8c3d0a16002c43745819bde0bec5bb8aef0b0245ecad38b530ae2384c5bf882f23ba1f845c54e138b4e0f845f28ea7102d169e40d86251e051606577835105a62ddc6f78b6d0ce6213c5c595452a0a4b7c5a99063121a360c05a847b076e509c1828b0711ba169c2c04def96ee29e46e98aef2a8a2e2ca82821b2f3e20a26c1c03b0c36418c06a8130992b07ec64a4d2985a607ec6d7909699c70b4c0fd8d8299c30f3c1698e12998733841814c9584e60f3c7864121971654140908b42991b1fec01d801b0ff21b2442c4c058b6a2d02601d3fd0b221654a4e847b0f252f9e5ae90b516cd2ee62dc8ab487af27ec5418a431676432c56683d712d515b600d803b1eaa56447f8856c975f164422f94e6954316e42d241c1970a07045c5481588022a822b6cb710076006c5c8857d0ba6543c5c48b7b2bca2e0c8a0913f1392271c4e58db512ee398c3d988150f4a155c2b6499b93362a941b28ac0932b100456d485595ce2ee4571476595b625e45dd46598cb217e4afe94728cb3005403f8c02807700ec05043199ff22d9a0eec05f1d6639820e0cb231c162df2089c17b050e0c641f4403b80761964486403b8076186c0e0859120c6035442a8b6b08be2d7c00d8b85005a2dfc5a0863b1fe257345ba89c9186e39e43498b1b0e1a38ba01dc113005a07745b6801b171600ec56a861b16865414ae68b77295a272473c8db51c962c746529427103a1c346f041dd8c3607042c8906301aa21520e0c03b0c3652ca090c0e7122d044e4ca861b007600b400d859120c6117ca4e8147029a44040e088550226048464a870f265645fc200934119c613fa090c7e306ee57743fd812109820772089c01b0076265430d8591293a418c880814710aa2ebc3b281130592522464a87e30ff6535c013870d19192ebe3b28d7d159d265601d861b00362b6c2c8949d028e21545b98269291121562408c8128511e5e20e800c8ea7508c7538753254d02b617784190906211c2a594970f2e4fa4158826f076a0f8c0568152905f00b456a8b7f06b20b4c4cb821b23ba19ec475896b17162fc4360884f1bdd1f5e9108b1a85670acc11540ab95b642f420080aa8f9f0b4c2f7c3630bdd1e369ca8b7a8ca32b4c56a8a01159d169692e8abe86d30db41b18aa2865f2b9c5af94b716c10c463c787910019088e09f83b4818f2d845ae8b5f159a52dc573404189ae5082016c0c70d9e00b432895e0805b0c4442a832f005a2bec7ee953a805b169469487cf0f1a00b45a68b4f004a2b2a016c32f0f1a21541888fdd064a16943e787c5105e280c5b48a4b156a40ac568804103f60da447188e707720b5443a87d7005a08ec71a8679175e0af411148f185aa22d2417c7cf0b4a0cbc3c687c510aa0c447ee85bd15660094551478d90aa3304188432f8622169406386cf0f9e2154660878c8623169406386cf1e6a1f3c1888be70ca248143c68be7018e) (ReplayFast.packedGroup 6 0x3dbcb0740838e6a1cf409180830fc6029c3418859213a5774b42431381ee2ae2176c083024619b43668c01053729e4b354297a34e2d3a041c73d0032048c05387350e1a020c14b954505da0fac14d8bbb137a398c18c429b8e7a048c38687350032029c14b83eb05da0c4caa242979c2a484c14b8a0b14a62a4c5bb80f715aa2bbc1b4821b0b410a5e9098297158246dc575429786b20a5c0558ad0852f2eec1e789b51dc2317c2e7882681071cd4091873d014e006438681c30536020c14b83eba6a22e4214bc2ed052e0c4e8db951285db2654560429794be285c54f8b7d15b62d6457a8297166e181c169830d07fe48f41fe935d01761db482f40838e6a1cf4053812303860a6c00c870d1c2a020c3d88b5915ea2cdc30383590be90a6e5058a5315262e245c580f715aa2ae457793e31a7a2cc20e1c6e510b24272091c1c305361f841768735014e1fec39e967929261c3400c81230f821aec1a789bb11da115c19985ad2e090a6e14d82ed82465d7214dc7e10d061f7c05381230d060bd417b963b2069070e189812382461f8485c86830fbe445c60a82f31331048e091816d8d9a0a6a091c7e1014e006485c873d0e6a1c34341816d01ee048c5a38b3b15922a5458885570e5e3a12091c6830e6a1cf485c8019014e1f84176816d01aa3cd4386840f0d4e048ca5187f314220fac0e18181137659e42fd94930d775d04404440f8d061cd439e90b90032029c3f0816d01aa4fe20e1c8ed02ef3d942da833282db1c341b4873f29ee03fc35d81c302ee05b40ce819f109a1bcc1d8840f2e82468207fd2dd01fd1cfe5a1895d16751aee79a86bb05222c5235dc5b50b7a2ac4353c0d5023517468788aa28b2717ec2cd42ed8fc242e43fa86a718290bae2e88b42814f164c17582ed00ee42e405380d91751029e05387e11d8a1624af046ab87ea31ea354cb8916c22c1c55c96fb18f62d4a2e8cae3168e2cfc8c38afa8b271a0c6ab80a6881f23b42c98332828b2cd45938af9155631ec59440cf9caa3d1c03b40a7814e0ba4067837518c658ca09ec64308022b8a041c13d0ed6020a09ecb7b15d62cb4a508df72719033e39f80a711b24b0417490b91a0a033c704817318463b12067c0a705d2341439f88d90e7a4b04067933f0e6a011400c90b90e1a0fcc2ac95ed028a097c37c842b034e04f403b840f28c64b0c06c87f10ba24b4c7ab440f8d061ab4354845d09420a6c76241458ab20fcc39f80a711b21cf434192c1267e1cd4174804500321d0485c870d0766252c0b987930e16308ca3193a90ba21aa469a8f56819f0ba43418261040a3b54acd8d50814f0514067801921721cf439a80a705ce1aaa053c6c70e1a277442c909d0d76103cabf80a71392272c3b588ed1cc633b47b2440f96ee2c0c5a78ab516ba0b246f141458e7a006439a870d0ebe0b9c4ee96d3028a1f04207475f819e1cf400c87350e1a1d7c63187fa8ebf0d3c1ba89dd2da60514207878d0ffa181c3af47fd8da224623afcb5315fa1dac3af478da9422cb2207c803238226ec4e088ed10ee33a43b58b0315222baa067c73d003242e439a870d0fb61f8c06785fb2c021ab44ee96d3182a11140a2840f2382173e3b58df6819f1f6c00c90b90e7e1cf439a870d019e4af43568bbd0b9d1746abf87c112c1173e3f189dd2da605147cc840e888b03dc884440f8fc61f6cb748ee1138e0edc63e8d5525fe56c2067c7e3069e0de43f880ce828b2dec7878dbb0f19033e39e87352da62774386933f2afe27244e388ed18fa45641998a990b6a35847b2829b0889006685c8019019e028468185ce819f00645cc955d08fe4542052c00315b9006600d86f10e8242e400c967d27fa546c2e8401980361cf439a86f10e821c3434180a517122e2c5c38b0715aa02845388899136a317ca8296e90fc61ff464f8018814b1bc485c80cf2a360292067c01b0e7a1cd4378874121721c344be93fd113216542c8840f21ae033c1b386311e8601dc60087fd2dd227244e388ed18fa54f40a28987ad7a5a420a2c1452e5925f637880a48817102ca4141458ed6435c0a289c7139631f47318a7112fa35c45624145904a2efc31885f3028a21543fe80769267051403b491995f22cc459b8d5f15c22cb416d917c913313bc23c86908ffb1f8c88746f18ffa1bc405047fd8de22e623c0c70d09de1be417b83b507660fcc8b146f1a172051c3a093fd0bee13bc37c82f7076652c464442f785ea0bda351c6372b99047e319811f2a09066e3ec87dd06920794932411f80362d4a081c0d706f23cd432e8e07023e066c3518103240a0bb4240901f1f6e0c7a351c11f06f2381c0cd88990205134606b8b9a83ef44944e44185a07e06120ebc6011a3d061653089030e0503de5b0805f0d450256169867306a64112042c21b06a644e202fc0f716ee021457786f100361f845a981f716da19cc02f85fb0c0e2cc44998ad516860f3c2b88d2880bf2ddc0fb8b6d01ee0214577805f07fa0ffc1f986f100362d4c0c287e104360e0c1ea8ad506f20ba43fe8b310ad6025491383b703ae0c6a04ac67307e6006c5a988211526294c50589bb136a36d444e88db012a334c3b08535109a225c4488631130e24643c043d586b233820fbc08515de017c1fe83ff01ee1bc400d8b530fc20d640c2838316ee2a4c5298a0b0b12))) (q (q (ReplayFast.packedGroup 6 0x25ac4758b691fe204147988377143e0de425b894f0ec23f8494788531b2d24a63ff8935097326b44f387e11fc21ffc4bc87e313ea35e44e489cf11da36d443b89e70ffe26dc5b48a8713fe291c5b589290436310488a8499092e471ca06833105be218c0778867176212e415e91d2935b3cc45b48ff10ffe1fe48428853133a25e47f089ad13eb27d45ad49fd8e3e1c5c7d949f58e2e2d7a4f3cb410e2e2cf24eacb2f0e2e2caa4cecb1b0e2e2c5a494c929069e56444ce836f06b20d8c49a89b715b21f8c8428f3516421974b268b34933b0d3cac8899d06de0d6449a89b70fc6421458b87f916d23fc4ac8885312f23f844d7cb5b135b2e9c59e499d92520d3cac8871706de0d641b18935136e253c3f190851e6a2c6c4ce8b2f0cbb035c32e89f4933b1c5cb0b492992520db447e494f9afe2b3a494c36d157923f655b87171565068647e81a1002523f6b9281a100292186580801f16122c2c8258d23134a2b0c63e80d721ce200a04ec09d2191192632488608da702d489746b786ea0b9c1a28c43034e4e8a333c1a701f9192e7a68076898f2fc43e98dc2803f007c7dc41638d9a336a00fd68302c6007c165ca7907b211fc36680452c661334264853b01b61efc9778cda81b711fcaf680db19b61adc0308db282c7007c16584c702c6317423f86cd256220ca263cb0305962c1c56e8ac3098e2c342d1c76b11f9131e56e8ac306a60b2c5838b030436007c00d8afd098e213c5858aff2e820b243008c57061a26ec4e080b511da21dc8978d5d125210f479a80e1240d131e00f8afb07b2520457b42cb803e1b245ea8add05962b0c1ac8aff13ba2c3400f8b030436131c62e83791339131e165816315850b2e0168b0b16062b7410d82ca87b31b9484e42cb961a2b744f38a6f145e27742d040398d0a01da00fcaff003e006c57e87e1160200e40168853161618041658fdd04722b741ea8ac28597007c1ec803882c7040ca9e4039960e2c0c580801f0fc23ee44d78aa702c61fe47ee8239069e26b456e8ac32bee0b2c26388c30b4e32dc01c4163935e2a9c5838b031602007c00d8afd1f72213c0b18b0b15ba0424633821b06b226ec6728da3007e481212ec5a704ba4a821ecd4412a79007e57f801f15ba2bec5808b03161a18ec10d83d91b6a334c2d186d287b32c3400f8afb24462b7200fcafb161a199c5818aff0c7600b43f18b0b160205a41ec8afd003e0dd441f894e87b3199c5818fb9161a2bec57f802d0fc62c2c325853706ea0b9cb1983d92b6e3a8c6f3464b960205a44f38a6f145e2b0cafb97411a460d8c395864b11c24a746f8830a8c9718ec4dd89c91dfa192c53882a31105007e5858aff0c022c045378a2f158657dcba097431a460d8c66189bb136a1cac3ea82d905ae238494e88db003e0c2a369cb0315ba086c58689dd1ebe0d64a4c4667961a2c0c5838d1d1616199c57e8afb16061dac36987e31f7200ec88b8aff0c3615f458089e714de28bc61b8af7121a418c57c847119d60b2456195f7019604c47ae8aa7076e24244e846d399922c0a333cb0d16062bfc31b8b070ed62c044f38a6f145e1b4c4e489c7139636d447d8e6320ee403c1648cfb0e4a1c3c3d68afb0aa6199c2b88c3d0bbe178426e892b00aa04a444b49af8b722bea4d6cb050ec62c0438795f50f620dd456e48fd86c60b4c20091f08f3f19cc67146d38c6e048a263cb07020e2c2a1b8cdad0641058e5808b070592058c2638ac306e22c2c9a78d9b1d8226341db8e791942326482581ed1ae62c221b8cac305ce2c1c16487e513ce28bc4278aff1612412c1b791d9135626bc10882191cc621dc80787ad0e4a0a9c1f983710689131e58382c9160219cc1b193591c2e4d3c585884f15fe2c24369904b134a26ac6598e6310ea25bc34b87ad13fa08fc26386be82c7006c57e8821064a2c1c580867313ce29bc517876d0ede2ef4584904b135a26bc4ad887717c60edc0b183cd079e471402d8b0b0e1a1e7c446881d15fe17ec31c89d482c72c1c3b6876f177a2c043398ac3145e29bc583832510422c2482589af10ee2f8c1db89ad12b6269463e836f0ec20b2400d8afd0fca279c57f885d021230046c9870d0e461c943cf881d11fa17ec0b191d323aa19ba600c2e7145e29bc1928821209626bc43b8be3076e07b418d837186e60dc25f1c36f0592524421e81891a152ef63b18b051602213c58581071ada2b0a57ccd6d007529f605a80b283fb1c941e581fd22e129c62028eb093871c9439187a11a86474c44149998592350c8e982a7111a016c742499580c633fc065497d909e3c2a3becc1128fd007e00f877c836f0db40db45a186a216824aec6731b3102b600d80ac8cbf208432f491981a250123adc7d30eb51ece33987b2913300b46d547fd8ffe30ba3d8c67323791e3600d97168beb0d8c2fa4423834a108a3afd03718a51d0633d8be28e7f05249b140d385ce034a179ce3305ed054e1778d8e81a30bc40a9407781a201da0a1c14300ed05260a480768197032c03b40c9819201da0a7c14f00ed02a6054807682a70bcc03b4097812e01da00ac01502a5004e009815281fb004c07e442d965a2be4206842c8e5f2ae480a8aa68d771cf40418fee8977020403e86570975173e07b8a7c8acb0bdc682440f86320ffeba28b10863316e42b24123904a) (ReplayFast.packedGroup 6 0xb1616287291add08cea56823300761d845de884f0fc221c44be856704da195c3cf8b7716ea2d3c59f8aeb0ae24edc03c928b05a6270c2069179135d270e03c928b16ea2ddc3a99179112d1e7e5de87610fc208cc427856710e2195c136897d07e64edc03c928b0b9e1d8c57682d306a22fc41198761177a25f413687e1109e159c4388657276e01e4945803b07e6173c3b18aed06a22d045a88571151e281c5278bdd0ede149447689090b6a2c6c4d789c30f3d1dd63ba8b1c815f02bc5764a059366032c08d43558ae20d5416992e084db2ef4119884f1fba09b2206c77517ba28142e0840c84db09b44d797750eea2f7460c9766935f1b3444bcb6916d61d8c5b6426d84661d844be8419003e213c1f9803b19824a2c1b482d504da2dfc0fd82c907725112136d40f04da2d4c2b889ae8faf0de432e4629859234dc1e78363137a27047318877087a06e40da87d6846708cc3148775112e1d8c6028bdc912f1dd4bb38bdc8eeb2c643b18b1a8c5308cc262c313163a17345b042338d9a52b47f88bc92b2218a45b680f716fe2e2c5bb80450eee1dd400d8b5304662bbc10d8b610c020c4c5498a53094a200c0dd89bb137e39e46da895b0d2616e4669845f091a110424d84c51242153c44b86390cdd08ce31494ad17162d845e4801b16a618043668b7f06262db4ac888031a4606ec1b689bb13822b5473c88ab10ee0b9c1ba8f6103da57e418d80b5076e274421b823307e64c0c08746298d9a56445e48ff1295a2f345c28b6b16ea006c5a88bdd021226ec4e08e7910ee1a546f081ed15a618a46b983b70592274455b84d1165e2f8e2d68b408c532dd43668b6b00362d4408489bb137a398c6da8ce51ee23fc4698845f15da086c361848d06b23a14164823d0a9e18a25e6c6cd2b222f24a5687630ed22df45b4801b169e2f7408489bb137a270473c8e6310ee16147b0928b03da07e45e68aeb1496280c1ac82c91d0a350c87581b907a64bda5e6cb3f0b5a2cb42688bb897932dec5c4876317052ef61348b8a8c9f0dd432747518fc60bbc7a387509417292c5458a0315d6544c46f47518fc6577488b8bf5029e054c2fb91a9001a56a4720469f8a861c2a15ecc2d09b904860908dd90be617dc2a1800c824305345fc403d86c60af4201877b0079046600d8313023257740908aee82332d843ff801b10b22e2c5498a0b14a60c4c07b87dd02322ef405a875100e62bba08cc0a105f603dc880859708aa0464345814e82331f643fa87f90d3e04625dec7dd01422ef42f991a90bee166438a86572c9e39fa5dec3cf0bf64ff469b918f13820fcc9924751879e0bec3ff9101124e0fcc20b84151e4a003448391a918fa38c2352d101124d0c8e19182071912165c18e84791b590c8e18f86a506451ab66a68db719a1036e23f86cd099a132429d80da8a3f0b9c28f46a58fba2f246d6437186e20f9e75383e50d490dc63a88c8101b20f9c2cc86ad08f20dc23a8c7510b2100e634380388ea3120473046a58c4a3a9c64082070d4a0c843ee8dad08f21ad2352cea7040e1894640858f0ea115ee3a982e90d4a3a9c30d880f040e15ec19087518d6a493c01c46a585d2397c640875101b2308ca3186a50fbd1ff65ff8bf0815720840554731843633ec39847c38b8a0c4a05dd5710f3a2cbc5de85f506c60f3c5a89227138221dc3e181891c362e044de8e631376238417d81070ffa26d42b58a4f151e281c7338b5f03721f5c53c8aed05a60c3497890331b5e02ec0f7867d17991f5e1648b1b0fae35bc3b6876f0e4e1ca47df4bcd879e598c4318a710f512ef63038b532ae22d4258bcb9116e6041c5c546ef962e2bac57696870dde5ee258bc401295a13fc8e089c90e2223b46da954716e92c3691b8a90960f05bc0d04b0585020ec2055cad115820d640554b0387d63852580d161192129c63b7900c93eb15c497049b78e424bfa4d7c02516ed122659f8b41168e1c5c24443c18e220f020a5c14b1799210e10d8842935b366c4cece0d2405253e7f88b691fc22c5c4d78b728c9f0b9c029896b138e35ac327925289d32ba4576867511fa2a9425b8ae715d613a456f944115ea253c6598c7d0d265254401494f938e1edc57149298f161e5c7e148fd896e184c5748aed11fa510457a8ae7125242143ed8ae31a462b0402990c3138e1eda494c10506f2348c51648fd8c262ba425b81031a462b02309c4b70fc60ddc7ee908510a63fc479a865d0972184c9b98acd15a22b6c5d38ac88c2712dc5dd89bb1b6a348ca958b7289732c5c6918ac4896f1ffc7988a71133a28bc49a8b0111fa26dc3ff8a2f126a2c0c4bc8b0111fa12dc38b8a8f149e344420084b911be253a25cc7ff160625e42008a2f126a24a425c8b0111fa12dc38b8a8f149e29c44ce8f310d9e34444d680d706f21feca8192d7076e27d42fd8612936f1b3cb0c89b696071ffc517893514e22674a208f309603279c2dc89f495fb10f415d87ca95f31b0c15086be95ef0dcc80f4a7194e2279a553cd53100d29c62da89f4925324a44fa4a2f93ce16dc4fa4a1f8c163bea4eac14f016526b6395871d16d512e65b4871716e912de3f484b9096d24a64ea85ad13cd12e61bb84b8896f1ffc5b489b704361ffc49a8b6916d612dc494837706f24c04a6d899712f2006c4a98571167912de3ff89351252)) (q (ReplayFast.packedGroup 6 0x1b3403d80a108ce29e47cc800926d2273c43b89c711f6272447688e101ee52b425281c105da2d7c2afc1eb1599119e34190b30e7a27143578a350e11070653c80f701423e6403d800926d227244e389cf11c223b46da88fb10ee0704176c56915c229dc59789ef146e2b1c5928b2708020d4c169928f24120b242ef9033042e474c020429b8006007a03dc5051d8900265b3866d00f60a6c004832f166e119c176850520ad0bb614d866d00f61b34004868305da1ac4357847308fa0cbc68b446780f619b4366829b00121a0c17686b10d5e11cc23e832f08ce2714050854488cf19b403d829b00121a0c36682ed0d5e11f46b38a7911b25b4a176c07b05360bb4004432f8d061b340e1873d19b50a6e336807b0d9a0a6c56d902908fe317436392b10eae1334746855f10790a6e0168b9100f619b4252829b1e4e2afc7c682d310820cba14dc02d1722021414d8af4810b317423f83d90d9a510c26484cd0aba1efc977816280f719b45b9807b15b640a4233802d0d9e2e4404287e3260e01144bc88d12c0925e65c88b7312f2348a468c6cf0fc64c1c56d802d17220f3c1b181fb0ece117c94e89bb100e17ec3a88b9c8ecf0bbc2cb84cd220215744938153082e0032042c3cf16e62df433981fb15ea4bc463288e308be21d44b780851ea600fc24684c888cf40a45b98b7d00f62b6c0fd8b8b00122c5c164846712ce315422f88d1003e25d43b38af492eb1f8c2c887a39d4e0f843d148d180f6000a3d1c2ef04b23d1c6ef83b30d1602a42cb446796e601ec56d8b7d205219b40048b1717160b241b181fb16ce23244738877237608fc4f6821b007e007c57a8e1305de1f8c7a384671d4e204c12c8f011bbe0ecc1f984170d165c94a1f8a05157d119e3f18467076e509c185847b11a1119e1778f470262445c6758594867f1e8c084427185ee1f7a03dcb730cda2d9c54f8a1714be2df433984670fb60b9c1748af5196a277410d835911de23b4731887512de242492c86c31b8614d45a4807b157e25d419f407b86b20de441f908500f609c44cc4975805a50fc5c5446788ce2bd45be866d1ace224c6c2837906b22dcc3398843003e40a444bc0d7203e165c23d92c091270de4050889301ae343c80f44678cda1f8c1ba883f16920dd43f1866d16ce1fe4814819708cd1e8e62789ba8eeb16542c880d5178a5092191c0d706451d9e10d835303f60254856476581961652377c27f0e0d1b4e0d18012862b0ba4345831500ee0c822a2c7050e12151427846298c863812307c7212479136e4ce87ac89270eb420b841500190cbe3668bd516ce0cbc56d85890dca409a197c6cd17aa2d9c0168351079e0cbc05f8a8108fe07b45ec8cc2865f0f3c5b3802d170a0a6c5ec880713763f8c44e429ba9561b4c1864269853615f41348493053609a4004857d01423bc45a58f9b065d124e0508b5685370a6c0e18b288537002407b80bb0386028459a8b27165e1c440eb4269801209a414d432f81ee38043888be2853700245b2860714f21bbc07b42698c6e2f8c07b8a792b9a27244e38db518fa3994b1141eb807600240f58b1314f209a20f5c57d2d1200ec14d80090d1e1ffc05d85fd0c6e15ac9b489c9138e272c4e788e11b6a23ec73188770bc2177c0f589972baa135426c867b1822366c16b8a6b13c60b241b18251176e03020f5ca031516292c575951305a60d4c0f582c9042e350c90e908900810a6e5a58b150ad629e41978b5c84d32b94169835312a20a5a0e0c5ad1ec500260e08b8517162e4400489bd1cc62d9c1348493164509a61348adb170a2e2c00489bb1b6a39e47248b7303862e2c14d8af52baa2df2134c009137a398c5c28b8b017609a45b9870f09b509a600489bd1cc62e2c05d8269164648845b344db9b362e2a134c6cd001226ec6da8b8517162df4aea963315e9070685382688013429c59b8269038200240e18f568587011406d4009970a2e2c853826917221c445b38b37153e285c05d8b73021234e45ac85fb0c22183c2c8845f1eb6257c659897513163094613912d2e321e94267888900aa154c469892b09b6002461083832c7d07065c590a704d22e445c28711058607045b342c3a14e09a459b81c3214e2cdc5c2826917222dcc69c85fb25ae1d920e0c1c1169109a659b8d6716fa2d9c5a48ead170a02ec5c5826905862dcc37289d706ab045c89742c38e1e385c3d88adb15ea0b9c0cb8cc084d32e2c3eb8adb01b64b42119cb3b15ce2d2c5668355156102eea5685cf04d202ec5e487e10466390a05dc2c30b9e1d8ca56826917ba006c4e187e104661d9c94587a3156e02ec3fd83770c522bb4083830d0da6225a05dd4ad0b9e09a400d876701764a2a3b3d4ad0b9e09a43b187e104661d9c7e48ab68ecf173c3b18bc717b90b0e2e78bdd058610c62188ab485870b0c2e794ad04d21f841198fc925150b0e2e78b750e221d9c3b48a4b151652b41348bdd0036270c3f08761079e34dc08385f506c626ec4de89b51382225c1f988e11cc6236c43b92f7037206d44488ad514f20b0c3ba4ad594962a2c501801b169e2bac1698df3206607bc426804120a218c42ef49c397ba3dc43008763169d26be69b8edf1ee11e8e5698d3706ca26fc4e0895b10ee1d841e781bb28ce10f41f987a3109a18c4337479f93ca0c4a206c67b26b9) (q (ReplayFast.packedGroup 6 0xb9232ec1df03b62ecc33646218f9651ac16645bb8692199c1a244b1adee2c221ecca2f1bfd08ee5938633165107de6d680d7171500d65178ee2805f292c0178a3a80671e1c66e403197c209848d8402f847628fc2b88033006200d41ec8a57005e296c0fb85ab127624fc47d896f19a61b0c3628a470ce219ec3b08a4f0106290c381860128d107de3198a42805f0f6452b823b147e15c40178031006a00b452981f70b76293c2588df883ef00b4529823b147e15c40188035109e297c7cc81f71a9916ee1ec8a57047628fc2b8802f006600c401a85bb148e334c258c971116e1fd42d587e10c86297a11dc23b07b2295a11dc01b14be00bc521823b1972272425885b9144512c6b0c8d1b145508ee00d8a5f148618ec0178031006a16ac3ea85b9144658645158a5f006600c468a84012f2500be1ec8a57005e294c367823a805f290c01a80330962291c669896f139625c445b802f144e0f6452b80310c4216ac2dc8633144628fc1bc882e8c4315c451f801b1dd2297a258c3d914ae1b3411d402f806600d45238cd312e62324017423b948616d4519402f948e00cc017823a87b316dc521432f8d0e1a143c9423185ba188209fcd33164d043e49980b281d731b4566408d84c209640a4813f09ca018a045c07d00fe124c6a840899b5e337a043cb53005a2d52034c01f00d227244e388ed140a261a034cbbf10aa2092033c72116b501961d7804d8286018a024ca8300922edc54b404980922a0a025cf350fad01260248b9d14e501260438a9b01d62a7c427801b17862a0c0168a9301160224046810f0ec202ec4be88710c62012453b85fd12b21c3440c8dbd00c2304c383839b276901260438a9b01d62a7c087876112fa0fcc01680bb109e1f84045806900ce0194026804900960f64709825d0b4e1fe47d98a6f14ce0edc1a782d52bfd043e0438a9b01d62a7c4278a8300ca019c025806900920134823802d152644a44c68ce51b6a043c7d986731b8629ac7ee8a6319820db4118410f87b229dc2d68a7a81d72a0c0328067009601a4024804d208e021c54d802d152620843b591291312317c0758a8704d21b8419786a314fd03ae0328067009601a4024804d208e021c54d802d15261dac894898918be26346da8ce50d1e19cc6688dc3042229ac0758a6706c608c2075cd9d2db9021e0438a7b021e2a4c3ff806500ce012c0348049009a411c54184b114fe2f0c00d80a101d6070c54344b18116022404686010c66256438687110e422a3c543868302c616b453b410f974229ca043c4b114ce021c1a7836d06b2298c53587e3210a29cc79a865d1245021e2588a67010e44f448f83b7077e0fcc53782e9021e29ac2008a9f0fc2214c42488471e0e3682087c2e91ae65b740ec822701020ab424940878962242467288ab14ce0194033804b00d2012402690470116021c04490a1047a07b4108821b14d61f8c173837518860c7c07080b5021e298c84280d714e6248e53b85af14f512c617d8363079e44f44848ce5046212c454783cf06c644f44848ce5150207b485044b1879e0d8c89e890718fa24244918ce50ffe0194033804b00d201240269047010e02345de870d13fa34dc5248a73214207b4746845f0962125453d4a498bf6435c5244bbd879e0d8c91c913c976f16dc53d4bb38a261c225d0ca83173b16d453d4b8b88e2165a5c2c3c521812dce03b859496b31a0c00c800719b52cde59b860b0c12222259bc80710060f4c39588889647051c09044279c26109a58ec4ef05ed0f1617d83c500052c5e341820e95b7447c5aa4ad58ce62cf255fca57141e2eca1e2c01b140a32dc63e83c50ffe0b5440385fb0f823e4c1b5906495171f844298d130f0a211c1f981ab17fa090438385430945281665b8c7d078a1ffc16a8a8b140a1fec1a78807060a17ec05a8595149128160368cb718fa0f1416a8a051c76201c3ff903b0f812a2e03687e10011292605087c08b27164c69b4a3788e228742cb4a35829e0eca502c01b0012001a4e1c0092001267600d800892f300245c748d1ac4e419c2fb481fa1ea195c2f8453387ce3942297c47f07ce166401c80d91902323c40f449b893614bc29985de910719e41708dae9083535440b416b910a21fc0b5461f89ce1d0c30f94c2828305fc0bd814109de02ca3c9c0cb0b2d19b600b868b0a8915ce341820f003615cc42c861b20c6044c40e45738d06083c35081630ae6220c273801b084e19b49fe859510821e4cad9466d803e081c336806d2cf1220e068962c90831a0c10786a109da006cadb927f25e920f60a785f7286a0482129c7890e0a094ca54413d904a04f441346c799f61dfc2018cac8c5f03ac5ab447d9eaa31dc23e8637174203ac5a7413b84d204ea2afcb311dde2cba23ecb530c6e2d82066cb8915b203345c144738d9a020c0f5c68303d5119e55c8aef14922d0a134c2691d890bb64398b40827b04f44a8426980f61b34134868305da020c05086b10d5e11f423988d90a8a1a8493f808125050bb603d82690d061b3404180a103d71ac435789c508fa11cc2a241c19392272c6da8e63293e0944441407b9d8a02847cc80090d9a01ec23394ad094a29e407b93691396273c731887703820bb40f58ae1158e10041a982c90c5d07ae07b85fd16a207ac56542ed81ee2d7c2af8b288383) (ReplayFast.packedGroup 6 0x51c6e384b280d3019400c8b170fc21f6c103827d04060a1c5eb8a350535019605087e10fc61f6c3ec838b074201943c384a100d21cec0e7881f2d3a1c24b24801f0d4209fc79a8003240a0c8496389d900ed073e1c583a100ca208c3b081cf0fc200243ed86ff0a7e05341da83b307e606ac1db85f30bf622fc5bd8b472a1e2dc459088250b8f36dc725453f8742019437f903f09de0e2c034878901421f8400f8597000602843f187db0fb201dc10094f080d30e2c1d0806510461d840e780a100661f8400487e30fb64ff487a84e7207e1bfc2ca80630eaa39cc06a94b10c62007c0348f5915922b14568827b89d22722032c3a1071602843ec842704f64ff429f881f0be21c0c34880651efd14fe3ec83a1071609eca5480a1207e305213dc7db0fb21cec4e98705272609ec3e595bb0f91109e05087db0fb237f499a8a152952051c72c8120874300cc3f08009084e0e845ae8b1516be125420085a8884f073c3f087e3167e2d0459e8b4727e2109c31883c70a4725ac7b14427967e1f840198009043625a21d0c1cf084e0e82274cdb50b7a392c55944278fc212dc004863b0066109c2fd938c884f12dc3f080090c7602843f18d4b175e2722204d10102410e2e0e787e11eaa185c00482638b6a358a0e7c0a10fb200b401d861b121a40fc3c685f70e8a0d0a019c7e100121f8c3ed87d9218600cc579802d15de1dac0e7801f04c6028401d861b084e3934add89cf121a58fc43b8453069610242748a092d650d2e00f90e3005a5e6c56042638fc62b9c3f1803315e600b457187e100122b9432181cf003e5ba44e388fb1c1e430c2da910d15be0e2c1a58ac104c613a63f1803315e600b486187db02ab05541f28c351d4e32921c5c7e312b1073e3f18ae315ce5dc43f0800921861f8c571803315e600b40e7838515ca01e4560815915ce383c274834b95de278c1a58ae8870b0f8c3ed88e516450d2e024802f0ce61dac6a689c9139639e46da889d1cde398cb2b8c3d05b241dc5e941cf8fc600cc5798ae30fb2073c2fd834b02622b9ca13861f18b62b842c8847b2ee10d2e3f1803315e6073c2fd807921861f84004802d15de1dac571803b15da04f44e48db519222b7c1c587d90e261b340308cfc839f1f8c0198af300f200b45778ae321861f8400481cf06962b946a689c91b6a0e145768c9115be2b9c1c584e98dca098a1c5caed15de1dac6be8ae8870b1f8c0198af3039e0d2c7078ae30fc200245728643218600b45778d4d138e23ec2f081250fb22f1483a8ae70e065bb403185b50a7e2b7c2d68ae10c4611ec291434b805a1f6401d88e5178a1e320e7c7e300662bcc0168aef21861f8400484cf039e028401d84e7052b34bc03141cf95c62b9470786431b9a3532019c7e315c6430c3f080090fb222dc0e78aef15ce21544b88ae909d219cc019829515ca383c300834b099e4a0c2ef894711f6235c44e89c7137e33346bc8807070a1d8400f9335182a2ed21a5c0490fc62b9c14a8ae50c02383c01990c312e22ba433988b7039e2bbc27487e10012215457189e30fb20e2c00f822304b2097c006818306963de4031876109f235e470289c9138e227463e88fb1dc6178439680a302be51ea1a5c7e3116e073c577897109d20e2c00f822304c20964573829515ca18043ed834b100e0edc1e78ac101b249d21a5c7e315ce0a5457286011c1e1f8400488b70fb626d462f88db23d605fc72c42238fb61f64384870b1e0a0d2c111882287171f8c573829515ca18043f0800910aa4db214ac0330fc625c445b81cf15de13a43f0800915ce1ffc57187d9052a0e2c3b08d79138e31f42e3881f0e1217ec9fe880704b227822e3c8b70fc625c41c581cf15de13a441187db0dfe171cad487812f7a007a3c0c7e307162b8c3b08ae70fc200246bc89c70fb60f1456088930b722a922e3c7e3116e073c577897109d20e2c37f8ae30ec22b9c3f080091af2271c63e87ff0fb617ec2f68807076e0ecc4f0438b852a1f8c4b888b7039e2bbc27487e10fb61f64382870309ce13bc1c58063212209f413f8259003e171c19080028b8f007c03b800287171f8c45b81cf15de25c427487d9052a1c0c277870500661f8430e838b003e165406c800287171f6c3ec8dfd04c21c54675810e852b00cc3f18971116e073c57784e90fc2002442a870d1e0a187440f8295003e051c3c042958fc61f84004885526dd00ce3f188b7039e2bbc4b884e90fb21e1c01985c714824a14276861d068617da032c017120500ce024802f0fc622dc0e78aef12e213a43c3852521862ba433987e100122b9c42a8ae30fb22b94707860100663de438181590e1a200c9ae89b518be236c66682a30bc20e2c051818f1f6900ce01780490fc62b9c57286011c1e22dc0e78aef12e213a43c3852515d21f84004885515c6278c3ed87d9099e13ac27085df101a23ec46b872b138e26fc666880707e60a541db801f266a00cc03249718fc62b9c4acc8b715c61b94bb8493f8d921d5c641492380ee55bc48fc7e10fc61f6c3ec8d512b363b4a0e7c8b70fc61f840048ae321861ffc3ce81cf0dca2b7c2da8ae6916f1f8c455cae32a722b82417c049005e27cc5648b470f9e2b8a351c049005e2b1459089eb0f9e2b7a2f7c049005e2b3c574930113fe17bc5b8466795a2282c5bd42e5805e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23b447087e1006e3e6401980ef0b3a11dc076853f16d21b94857459d997223b433f867d050603b41d0c6bd0b550cb67e586e52b4503be1a88a690afa23ec195832d03a603bc076889f243a043403480c5060a0ee45f88b4f0bfe442c2ef8139043f11341d088b281e7197c4e78877139a256c4e488ed11c2271c3c480f30ae225442ce847681e727cc59d8b39167e2d0c6428579080229b423b83510ed6087c90e8283074222a408680690aaa17fc4aa8f75036a03ca086c3cd02191e26564857115951e1e56a8b3e8f0730e45e584c684e70d4413988ed03a11e0614180688efb16bc593475b848601a2109c569140637dc1098b2c8eab2da42d18ace8ccf199c5b445b193e62d1c0398ac886bf2dec5b88b5715b219cc2b885b0866327243e9896c8463039c1af8330805f00bc118404980922cda3a5c049157d1cc6024898282d701240b541c1805e01240e0471580921cc2389c02f009229c2020c049005e0102357c049005e2662348c049005e237a2d0c02f0092168232cc02f00921f3a0c3c049030d016e024805a82cf01240b34491805e0124248461f809200bc3c14073805e01240394605805e01243dc41b7805e01240db4011809200bc0084213809200bc10942a7805e0a9a078c04901e117be024877c8183012401780c08bdb01240178f5c83a300bc02481d08bd300bc0248a188b9300bc0248bac8adb01240178d448a9300bc0248fd884e7012401782728a7f00bc8df4539805e012495244ff805e01247dd44c3805e4142010c02f00920082250c049005e49aa24ec02f0eb5112e024802f22e9109e01780490c0910460248c72881700bc8754409805e21aa005c02f00150e860178868870b00bc4314353809200bc81142ab805e01248174295805e219a141c02f10bd095601780491761094e01780491121090e024802f1119088e0178049110d01be017804900dd080e024886c839f012444440558092015208cc0491109043e024886480d301244404065805e0124121403781421f843f187db0fb200dc372806500d2043c4498119023a073c2fd85910b2a11c406c807700c63c1412b820104a653c20e7c037021e1f84004803301421b943ed889300ca01a408c811d0fc63ccc99f81cf16762cfc59e8aad1ffa080c02c41cf806e043c3f080090066028437287db112601940348119023a4cfc0e78ab115662ad431d805926da080e3b08427003d073e01980e70fc2002405080370dca1f6c087889300ca01a408c811d0fc63ccc99f84010b722d745ad911100b20cc43b088eb084e31f4a94411d9eaa2a8430b41198c3639842089062821f028401b86e50fc200243f1810f0bf6186c2f78003003e0474bc38ff7020e046208ec0a1021e4ff403287e10c36000c00f82591a0617ec00487e30fb61f6478293350446472c5eb87611046252c2f485ed045652941db8fbd209e4a5c1f980b3019622fc99f410f814200dc03480650dca00cc3f080090fc61fa42ca80b5021e04740e789dd2afe02ac00f80330fc627244e388e111da0aac04a955e839f02841c28294823b012401786171eaa3fdcbc3863b122e08d4039410f8142165403287e10fb600b4001801f084e208c0a695a9124d01a630c8ca480cb00dc03280a10dca01a401987e100121f8c08785fb096e25846a5950929ae422c68d97a6821f028460180610b221654a4e84712ade02a496082550402247a032c0a1006e1b9403484b700ca300c01d87e100121f8c08e800310c2073c10185fb021e1642101c4b7100620bc4da8c5f1a96542431d908a839f1b3c05087e10fc61f6c3ec80810aba15641159107231e073c2618471029e09549bc9296839f157424e8549029e1f241449296823b028401b86e500d212dc03286cf1fe21f8400487e3039e26ec4da8e7918be352c31894d70b92300c02e8a37220217cc2fc8963023a163c29c84c2839f1f6c40188050bf60edcba084090b2901a601b803b01421b9401987e100121f6c5bd950f16e2579441289c700d2025456c406991264cfa032c0a1006e1b942b687e1001200ec05080370dca3d5430b863b2b2200cc03288151fed01963f0803b01421b9430b87db11262a8201bc0a10fc21f6c3ec806500d200ec0e780370e1a1d2c1458281051253f4101831b06421fc435984791245080e05d80330fc200243ed956104060ecc00f8bbf140a271a101c7e12ac200cc00481250406102c00f42038fc202ec00487db075a0fcc8e085fb22261f840048c9309fe27246da80bb238217ec4c487d901ee165486680a9252e08442df8bdb261100de0e7806900ca028401987e100121f6c3ec820f03da081c13e8287006e1abc36497692ac2165c1d682d3016a0fcc64988dd06a60c1a01bc3a1039e01943ec820f1e6a0a1c101827d0506081c030806901421f8400487e30fb60d9c23c858f08960ecc059801f09423c5c3f780371eee196408040378fc64e3c01b44a180da5582225c0a100ca11e40e787d9041e080c10387e1029e0a6a1d0c1cf00ca1f64107820300d202842c8949d08f20e2e0548594839f01a403280a127fa1644a4e84810895043e73f881e80d3019405087db0fb2006458b806927fa121c926881f09ce018c0e780d9040a043c49987152b65073e050806500321f6403493fd249a207c2738b1700c61f84104829b0cc2) (ReplayFast.packedGroup 6 0x15c0d385f903b6356c3ef80b30df6032c00387c702390d7e0a681410be6186cad9801b05ee463c19e825901160f6c1db8417034e0fcc2fd80370012356c05980b501964cfc40389b518be20a442a85b1061a346c5664141867a0bdc0d581a922ae050487a433d85ee01fc1bf81ab22ae0534a4e859084e72f445c0420f971a35645b741db829a01fc139833d08ba0bdc1af918f076a1f649fe95b321ea06a40a084f30e7e14540ed820e828305341d7918f09ce12cc0a0806288bb11743788bd7090e09649fe445d88f21a1400b8273067a053403e8fe705d211741a495b288bb001c3594349802e01f49fe826521ea16648e184e3284e4cc2139c14d00fa00dc72b827327fa56cc87a81ab069216641af84e309de018c132817b23850d7e72b85650e7d0d2623c8565293909ce01b814d04e611e417b85652c56463a139c0371cae0534139918f0fba0ba45ef86b505162c12139c01b001200dc0a6807f07e606ac20b85f304e617ec30d86cd0d92507c9b8837f1a02324c34289b52f3234dcab0433d829a06acad98349067a05340d595b3034e0d9cb1584790de20bdc67f80b2869305340d585f32b66163c19ec00704e701fc3598c290d0a0dfa07dc6850d0e28d206ec349068e084407d40c38f221e3c3cb405592422474b2b81f500aa04b41c240c1829e17da05fc63d258209640a787f680e71c7c38e806880b32d8c5a2971f0c66006c5aa40338bce178c26186030231008e5c68f9323f62b5a008c0c100223f04060801116ca016401b87e1001216d459080331a36272405f86e506bd004602c803700661f84004802313f62d2c5ae85710802004405f8273159900463f080371f3203040048033004634544e388fb18fa27244768059169615c45ae89fb00221f8c3ed87d90f82189c84a938d03a254a440385e10bbe1c3456683b7024a133c1bc8d55075e37641d99503063610ac13e81db01924374031846f096a1172011c0590fc200cc00484011a3627244e38db518fa008c05f80730c0234dc4ef8ad10b6a2b143728acf06b21c52039c0bf0fc200dc019800913ee2b2c69b903b00e502fe00880c1006e1f8c3ed92d72156035c0bf8597020611ec316402380661f8400480591a36271c63e80c1006e3e643e0936d271a201c69b83d107a60cb43f080c1006e271c63e87c1100e0edc00f856911f6272449b8011020a3e643f187db0bc2177c0928501075e37642158183017e04e445888b31146080c0618023197902fe01b80c10f8215a44e3805900660b7c07689110b5a0cf459640119d8a1f84060933f00b200cc00480dd017e16e44fd8011159903763f080c1267e016401b8f99006600243ec8aaf156a2ac44ed85710802346c30085b5138e0a4463e88fb0dca17842ef906f1566133c3398c491a724c7c96f936d100e0374386872b05be0f4c3818069104622b40c18138817f016405f85b9055102fe02c87e1006600dc1d0857101ce3e6400487d90dca119c05f85fb0c0216542c88b5d01b211c423d8673080234541ad807700c63f944e48201003e23b4915929688cf16e45ad43a18b722d2a05fc0e70ae216e44fd8b5d16b6100468a938d0ce61c5c395872d1392271c96f8cb918fa23ec16e82df0b56201c2ef8499092e0f4c2e540598fc2030401b8f990066002459d8b3f152a2d1c2008d15138e27344e78c7d12b621dc05f8aad07420d6c0dd8f751d8a173421d854f16220aec37286cf167a200c38687c90ec2016205fc0c1168e1f8401b8a951f3200240198d15138e31f469b8ac90fb602fc85580d70fd902fe0608b470fc200dc54a8f99001200cc68a89c718fa34dc564837911f6272449b8b390fc61f6c3ec8569164a231c40188070bc2177c00f870d076e049426783af0766540c18d8559016a09f40ed858d250e117cb7680bf11fd0e8655680c10fc22cec30b85cd01de2c4219ec5710fc200dc7cc8009067a24ec4e386b90b550cf62b887e1006e3e6401980090fb631f447d88070bc20edc09291eb075e27241f988ed19720e8204ac09511d50cb62d68b26842704ecaf040ef838609a2060c7e1006e3e6401980090fc600b406087d305a60b6c00f8079097e42f441289c91b6a5e42060c02d0fc200dc7cc803300121f8c32f89c9018215a444e80ef02ef3b140048f990cbe27242b4889d2bc203dc004826901561d54339821281e710cc2d68401067903be03c80ef01e62cec59287870a0a3f7a079d5c9005a01e407787e1001200dc3f18f990cbe272447686732b7e14140bb40ef803e00dc3f187e11f3200242d9803281831f8c01687e1006e3e64004865f139223b4060807901e605540778b9f1675055654c8b3e81df272401688ed00f2007c3f180f308ce273c43b89cb1cc61f84019800901de1dac19a8d7102aa16d43868aad103a0d6c1db84d282ab27241f384e92e8903ce3ed837925ae42ac409879481df00b43f187db0dca0552060c7e3005a1f8401b8f990012197c4e788771396398c4e388fb139223843ff803301e6227407789f316762ce459f8b430f0e2b24642867f0ce61dac20083510dca48740868b111ae2030428085ff0bbd03be3f08009006610043f187e1006e3e64004865f139200cc07989cf10ee271c2e780ef16ba168c56640ef913a1f8401b8f99006600243f4832d01de08d448b40ef913a)) (q (ReplayFast.packedGroup 6 0xc768b98909131a37b209fc3b705862d4c164805316ae02f45a7813f159601e400f89b91ada2b9209fc0bd169a021c0298b57109e2d3c33983b705862d4c0fd831d15ca3f7409f431d86c60b241698653288a0fcc27941df95ca57545a740539696014c49240318d1600c2029c0bd169a0b0c5a981071596014c3ff801107421f5c06b83791e6a1fec0fb84c121560c7c506859b11fe077c618431b9a9e2012029c2c316a602f45a6872116962d4405d831b15960f246cd801f13160ba41bd805286370b0c05d8b53017a183c5a642c3817a2d340168b5705862b2c2dd82c315960d8c05e8b4d03f600b45ab808710a600443c288470636007c20c8ae505a64bc446e8b4f179614fa18dc3631452348c46e870d11e62a2a161c2c30d9e2c4c043885300222ce42de8239155d0b0e5ea8086852f00443fa4087810e2d2a0cbc721059248ea0b7c2e9063a0c6c47f87f701161e6c0b78013002a0322043c0090fd2065c0438b57052e2b2c16185048b77254c6914505817a2d344fb8ae512a21a42161c7e9032e021c0089123107e0ddc16142978fd2065c0438011052e0dd441f9122852f1fa40cb808700220a5c41f837b86f20b0e2828aae852f3e8c59385bb02062aba0cbc009017a2d3416180bd1f462c9c5a6829715ca065c1bd8f99169e19cc05e8b4d00f22b2c0fd8009169e1dac6be882516a227244ba8e791da1065e1b68363155e2b2c7ee819700950dee004837b003e0b2405e8b4d13ee2d3c3b586c71c9a272c4e78e6310ee366c3d68725054d0a5e004832506b20a5a302c3cd081517e643f8252858718bc5a740bd8c0a0044161800910a602f456585f916261b342c480450c4e11fc41946278bf22c4c5a58011017a2b2c2c486a1155d17e65a580bd15961ae427d8626865b004450840bd96722d2c1968605058600244278b57017a2b942fc89bb11c20d4498780b5169644bc89345f98c0a0b0c004884f16ae0f3c4298b531696201c4d78bbb0f821a0c3868163224d14162dc8b38817b2ce47e38b27017a11fc7128b12817b3f1c5938011017a2abc2fc8b130d9a275ca2184c8817b2d3c30282c30012214c5a98b4b109e2d5c53c8b132ae22d4434184bb01062f3c35a801f24fe2814382898b01790b0e5a786bd0d662d4c36483a105862d5c00884fb260e141456546bd924a2d2a35cc77d16711ace161860510421e7442c43318d9a132214bcb4f0ed62b944a8821b052e0cc441343a187422aba2d1c9c5226d14164fb8ae512a2086c2d043a187422ce2161c2c300f20dec5a58b39199a273c43b801f0fd2021ca1f8aaf0a0a2c4c3a487e921f6021a161cb4f10422ce45658b4b005a1fa404385a30b6a2b94589826914f20b0a350c5c5164d18f66e789291089152e20c8f0b0a962e9451c81a9034a263a313c5cd155d10a62418d13085118163028b1321fa2d2a302c011213917e62de8b388b771734589404787722a140234429a77a004442284291f85052e7c7814a8b67196c17b45b1810201f432b453baa9a5402266caaf0c662ac2214c4290f1e06aa178c2f10b7501de03b8cab2745132623f84c9099a14ec97793ac8b3b01d47cc456783be23fc385453f843600445f891c707e63754004451580225e621cacad115a64a2c1ca97188a0306ac41c883b0a9913ee1bc832289e71d843b5897d001113a637793b48853507c21444e3839e260439944d38ffa575225fcb130c662c5225ac0110472065e0fb819688df376408d446780222264427802d06be4ca42b3445d83322bba020c3f7008110863b589ac877b01841de441f85ce2bda1e1c80f07862f121edcb3d14022d0208fc11f16850f66b54923486ff2ac459d8ae701ce10ca1afc0110cae0034aeb8fc28693007c1fd911b0e5d0cf6311874d08f63c42139cf7509f6149c2e6810f0b91076e4f28ab883ab4c646dd91c68357107c210419f8d061a8435a41818d96436a05bc47f016d050606a8180824f02ec139411b85de0d7c0064037942e280c3b98a06800f006c03e814d03b6001c00b837f006e0ba47f381ab082e17ccad985f90bf6186c30c83db08b6037c3fb87df01ae09f40088c61069e4cfc25b83d9171e2bc402c938c806f0dfc0038017029a00dc3ff861b007643d42f988d109c6521c0938349284e1d3c40e403786fe001c00b81db029a01f400d833d006e18c40d5819f0352521c7f382d108ce271c63e81410bf6047499f845d08e2163c79a811a806f05341bf833d003600dc0ed800700fe17cc2fc85fb1cfe116caee87df05a2117400d811d136a317c25b80090b2e02d423388550b62346c0ea8acc88cf006c6a5800888bb0024a878ad907d62bcc5b8882906a227242cb88e1016a5824183433d867a0dfe00389f909de1a2487a93fd04b25a7414591c2867b001c00b814d00fa0cf4177835f882e3f9a19ec01b03b6001c00b814d00fa0ce419e835f1fce06ac2f985fb07b23fa21afc01b03b60ce4003814d00fe0b441af86312a1e21542f985f90bf639fc08e89bb11c259a48008a550b2e100405a860486bf0cf47f4835f1a9640021afc9c718fa0474aae85fb1b3d0cf65c78059171a24d49b290a31dc105064688590823b12dc4014007829a0504ad982f7231e001c20b835f00361f9a003c14d028217cc30d82f72b66463c00d835f10ae0cf412c808b050a) (ReplayFast.packedGroup 6 0x29541b58a591fd22e143f58aff134a268c63e8c5f01220b4c57390d70bf6021c70d8873138a0edc5af826f16b204fa048c47f0b2e02d43f589a5196e0c1c0f690d7010f17ec6ff832f1ded00ae05e85b701122d843f480f914aa0dac5cc81fb012200ac0438fe90e42269c088869b0bf620d2043c0bd0b6e1fa407c8a5506d61fac4d2802b1732044405a906316963e943b8402b817a16dc0448b6101f21fa45cc8a5506d602440fd89fb174612945cb87d30faa1a5434b870d0e421c8c22f8fe905da24342218b4b0fd6269447d802b1f323114a6c402b8fd22e6405e85b701122d8407c868f14aa0dac048802b03f61f4c34a87211fd240dc34b845f05a62b9c4fd87e50f46021c2cd40898fd203e452a80bd0b6e27ec5d184a514b22e5c5cc8089087e11c40b5819316b6165c05a82c285db1f4c16b82d90d2e002c43742c383f60dac3f58111134a1f4c16b82d91966471434b82830a162454235416b8fd22e640448ba308e2305438687e901f2295405e85b70eae3c145ad94df16bd02263f48b9902d602240fe8fe90e1a17ec07c8a5506d637fa0fec625196102260b585fb0fd203e452a836b017a16dc52c8b991746022416887d3206e064c5ad81fb03fa18940ab87930fd6117c96a41fd8fd203e452a836b1fd20f3c70d41578c463a9c30d942702ae21e20c9c47f065e394a044c16b0fd203e452a80bd0b6e2e8c5cc819305862d7c0448fe903fa44bc5ad41fd8b0a259c47381fc8113186c5a585710b2e117c23f8b5b03f619d404442c382d61fa407c8a55017a16dc52c8b9917460b0c3118ea70c36077c5a585710f26117c23f8b5b03f60bb4338808885db2d2c623854515fe09fc9318d8d16cd0b0e3f480f914aa02f42db8a5917322e8c7f482c316b611fc19788e885870dac66581fc84af1a5c22f879283fb07ec1b583cf0605064e3f480f914aa02f42db8a5917322e8c05a80d50326032a0efc6231d4e186c12b866c8327064c088838116b504461b5811083270dac338868716b607ec820416b8fd203e452a836b017a16dc5cc8ba316ba1fac4d28cb321ae16446d38b5a827f3e643e640f98fd22e6452c92d70fd229645cc80d70b2e17ec05e85b70fd229645d1836f1732035c0fb845f08fe11ec2388b5b01f23fa461a90631d4e0c844c2827d03da04fc0488696827f19c433a854516bd03e65ad87eb1c3626941db8cb3064207b462a8b5c817b1fa452c8b99174602f407c8a5525ae07dc06b85970bf6117c23f847b08e204fc5a3904b02d626940f68c7d28c6558a0b5cb3d15c60d743f589a519661e1c34b413f967a035c2cb845f25ae30d48318ea7064226140f6827d2096269465986970ce2151484f40f9820a2b8c169835701f22cf40888b3d167e1e1c10d83570fd6268c5e589ab12de0b4c36191d90656357477c85350326223c4538252822307ec63440f988fe435c2cb8c150bf602d419793ad0d962d0c3f589a518fa32dc07c852c817b1fa45cc8a59174605ac52a80bd027e11fc365859727be4eb426487dd0d0e045c0889264827f2cf409f904b134a32dc4f68afb283a0bbc4d18c5f134a23ec65b8cb3167a07ec1b58b3b1692077c39b8e13167e1e1c62a903d08be1f542c888f90bf6204c8f58b3883bf2d244d28cb719662cf40fd836b1682427c8e28697207a1c3422f87d50b2223e42fd8b391f32250209fcb3d03f60dac5a387eb134a32cc63e8cb7079e0c2c8b780b50d2e117c2c940bd96860dbc3f48ba3173229640b58a550fd6269465b8c7d017a27cc0ef8597182a164405a80870bf62cf407c813f0dc23a9c92780cb002a1a1435a81ed138a0a1c69d830715f60b441d941df96860dbc3f48ba3173229640b58a550fd6269465b8cb313e6117c23f8471298a2cf4043810703f627b48388595168e1a5c57d870d19e63a9c3388c4682d74b5c8b6832303ee035c80f8b9b141a165c0bf820108f6018a09fcc7d0bf611fc5a3887316822d6434183bd0d6a197410440f9990242e41768b46817b1fa45cc8a59174602f423f90d70b2e30542fd80d714aa38b44d28c7d196e5a3406b80b506de3a9c640924f01961a1435a81ed1a760c1c57d82d1082e168a05ec7e914b203e45a18b9913e62e8c59e8087017a295496b916d03ee225c74d901f0b2e4e0c1f78057102627c205ed04b134a32dc65981071c9227b45a38b4115f60bbc20b85951e023a9a043d04b135621d44d28cb719660dbc3f48a59020a2e8c2528b99016a035c52a81fb03fa0c1c18587d3079a05ac39191c480a7002c48d404780a62d5c0238b5105862d4c05e8b4d010e02eca448acb0e1e0b243d3898d1b6a213c66081de808f0b0c5a982c9010e2d2c0298b57109e02f45a6813f04ba384c2d38acb003e0edc0fd8363008e0b54a228aaf07ea3f74572413f85862d4c16480871696014c5ab884f017a04fc40c881b0dea1d140be831d159601e428f8f37003e2b941bc83f5155e433c48488ed1b950c760298b57010e213c09f881b0dea05cc0ac88190e1a2c9c1618b53059202f45a6801113ee07ec1b1831d07720f2c00f8ccf15ca0dec73c8ce511c243547cf8cc702d50dee0298b57010e213c09f881b0dea05cc00880bd169a0b0c5a98b4b0592206438681fb06c60c741dc801f199e2b941e5815913ee24244c68d431b363a14205876f169d))) (q (q (ReplayFast.packedGroup 6 0x10f20ffc23b011e009c7cc8853023e089459f8761008e2cec31a86390ffe2a540cb868f1b6a339416482fb04ce0f4403a842f10aa086c76d83fd046e07fc45e825484cf0b24008967313a22ab42c48b1124423af4403423b81ce009c7cc82250f221e3c006808f10a6047c59f88390ec21ffc54a8b3b1b6a23b400885f52a8e03ac42a826700ea2ab4b399030844b089411d424f898e05aa11dc08f004e3e64429811f0ffe2a543188011109a0fcc59d82c92ce6198c21c4225811e009c7cc8853023e1ffc54a80e70c62004442683f30bea03ac0cb83bf003e1a0c28a4197804e3e640478853023e0b2400886311faa041c39080eb049e200c4de89c11cc621dc6cd8e850ec221341f981971676199421c843b00ea0d6442a4197804e3e6407386310022023c429811f1faa1c84023824f100626f47318d9b0ec221341f982c90a56270443b89b511e61b6c3228225032e013c1e991d308720d640ad8855268e007c1c98391053a4ddc4668254844b023c0138f9910a6047c7ea8721049e200c4de8e631d0a39e4281934102d5065e01380470c8a18cc0478f9910a6047c7ea8721049e200c4de8e631d0a0b242958d9b1cf24a640cb823b0b5e010c496892f0486043c14e83d103f209e20cbc027008e18cc7cc86310022023c429811f1faa1c841278803137a398c6cd8761109a0fcc74282c90a56041c0758e79253223b42be82251b4a065c252836d1e6a1f5c266424f804e011c0478f9910a6047c7ea810701d61c8473c929911da00443ff86310bf63bc454a86090c16093c3b0884d07e608940cb834f06da133406b87fb0fae1b54136c4c10b35089601380470c8219147cc83b7077e0f4403a801f00d22154174824321560a84112424f804e011c3ff8a950c82191430586091de2023c7cc8853023e041c075872105923b241e483b707a201d400f806910aa0ba412190ab042e0ff4112c2310999039e04780271f32214c08f8047017604fc38880e71faa366c33a898b18fa25dc9888802823f047c5b040e7827e023c0138f9910a602ec47680470ffe1c441128ef1152a18042ea86090c16039c91e80ea81cf009c4fd84fb099a0db401380470c82191409f87110592023c7cc88530176366c760898b07a201d44bb806910aa1b9c12180e70fa64572112c13f0e2221cc4de8e632f7205aa05fc1710341025e59d833f168501d61db83bf0a3e007c20c8ccf160e321a013c027003e01d442a82db00360024a848e9911d631f447a83fb0c62089203ac027003e01d409f801b0006004469f407580360024013801f07f60efc008863100ea5424983867b0ee6494c4e489c71b6a31f41e28d5901d6535c1ba82e713ae4afc81692651956341c9d185a9218e527c4f98b3b012e18fc248402781420bb4aee8011011e1ffc00d8859017e001c12787f30f76009c36485970336184ca9f424f811e1ffc00d88590022002405080bf05da4c1c02282f3069e0dd4075826d0992093a136c0eb079e04fc00d8009049e0bac13680f903762ab2179c0110ff50bb600d80092a12006c00488550802004404787ff10b2028405f813f000e18c43b99253138e0f1ca6b8e5705da13ec174979902021a1401c89d485db215490880ea817f001c31886611046356c030873b04b23a7c5fa82f30e0e02fc0a785fb09da03ac8c78d37001a0fcc4dd815311da215423b830d01c229f2175c01b002218c4a8480031b0e007c1f982ef0fbe395c161c685029e3cba136c01b001240b400886311676000c00f82ef0fbe395c3429509029e1254ad992010b51093ea6b84b71a4505ae5ae80f9167d006600c8572811f023c14b413f96be2d0407cc63b0c66002400d8046811f004431880f9011e3e64004863b027e047c0b5870d0e221c845a094d700ea0bcc682416b823e002431d8f990ffe028459f86170ed6047c004863b0ffe070c588923d18da173427d8aac827f023c00480f90c763e6400886310d9e1b2459f807501422cf40b58b4113ce5e9c691864f18d9023e07c87ff0c62006c0238633027e007c12786cf0d92344c59f8b111e6a2cf44f38489011e2c943eb9744849f03e409f801b008e18043198631023e007c41087ff05d610a413683c1168104fe00d80470c6600443188b3f10922114241841d0ec22b8c1af878b0f1e047c5a087110c9a2c4436687b1167903e6008863101f204fc36786c90c7a2d745ad8673002218c47cc8009014215f40b58b5f21162f9c32783d682d7001c3308d5b10461cec12c8e9f05e61c1c51a9393192d04fe59d80110ffe18c45b08b5d027e3e647aa80a103862c545808b5f1a0a020c179413f96c200443188849108a120c20e876106be1e3c5af81218e2204465b089910afd03e6318859d003e0efc5ae80f916ba18c433d8b5f1a2610a40888b6081f303e45b083bf0c62553c5af842902233f3442a40f980360efc59d86311a261b3c3648b5f162a3f5424a875d1aee093c2de88fd099902f658a8d4916b9024630d8131028e465458e81208113155c58c408784fa3a9a015c7e917462e6452c80bd0b6e03e452a836b01122d840158b5b08fe021c2cb87eb134a268c65b8c5f0dc22d2c05a80d519022d746a68b6708fe435c1978ea70d6a0a1c0f689c5060e0b4c81b826f15cd021e3f48b99174602f42db802b16b611fc0448b6101f2) (ReplayFast.packedGroup 6 0x2b320a8c15116ce5104ab341518afa028477895670d9e27ec0088e292c32421457383790cb22b32099c54b0905023e0478fc081cf19241518254819b3c1412c814f0e0e054c276800c813332ec1218dc8811f4cfc04780991fba216404c8b4700224c1c3678c6a8133033404c808f1722039c08186cf2f0d039e5798b7b0436023c5c8809916e22b645818a6d0d9e12a4590409585a60252066caf300221fec1bc8ad905a602641a7808f07d62dc45bd8095812a2fc204ccb4718d6026453c933e81332dec0478b9100222bcc99f858913ae2c0c56c834f04360b4c5b281d516ae0284a8d87570325023e00d84bd0132023c00880e710a64cfc2c48117019a1aec0f541178022275c23f84c9022e165a066c01b008e2cd42b58133019a2dea04cc4bd2882026209fc4f10e0d02660478011026604fc55e87fb06f2026209fc31716c904ce0478b65168e586468c40e992d6262c66a8edb0f660e1484640e7852e023e25e86cd0d9e039cac88b7b16e22e24047895c81cf4cfc00d8047168e15c407384bd011e2bcc1ac86cf17120b245bd821b0d9a2dc43398b651426026409f82e902a21db43b781970d86125c0b18909120a33948dd89a903da07c443d887d063e0e1412180b501d20b7c099888a82c712f45bd86cf17122d943668b71011e2bcc04c8163027e0ba4073929507e6337450680d71f81065e1ac8973119221dc4d48d430bf105461ac82c90ce6370c4b98db5119221dc4c689a9252a350c0a84163968e12f43678b890592023c5798b7b0d9a2dc43398b650ec21e443c78dc3001a25cc6da8183119221dc4c689a9252a05463d6887b07fa154c121413f95e60d6410d801f2efa19da04ccaf306b22e241648b7b04362dc43398b6514262b64b0482d30ca646ec10a876d1186230443a9515196632dc61c8bcb121637846f983070d8635746a18723079a110404c85ee81cf12f40478af306b21b3c5bd821b0d9a2dc43398b890036011c5a38571267e0de456c960905a6391c8dd408f897a2dec3668b710ce61b3c5c4801b008e0b2404787f3168e15c409f8b830176564407397b9131a262c4c489931cf236d44bb887717b6492c10896dd1c4636bc34a83f3003e0e1c85d413f897a2dec5a3801b008e15c404787f30d9a2dc46b68ad9027e009400f413f897600447119117044d047e0ec822681d7106466e40e78176243a047cfdd267d01be2d8884d1096004442e404f8fba0b0a013c0110ffe18c404780271f32011c429811f0592013c4c689bb01ce3bc454a86010c12182c322864113f604fc7ea81070e42366c0a880eb100a1d8425283d100ea01a442a81031e6621341218217099a0fcc1188caf00dd04fe09f8027008e039c30089fb0ffe2a5432086450c16182402789bb1212023c7cc8853023e0b2407583cf06c626bc09584350d0601a412183fd07ee2154aee801e827f009c02380e70c0227ec3ff8a950c821914778860b0c1217ec02789bb011e3e64429811f059213ec266836d027e20141e8807500d22154121821707fa08c4477887521ae01ba09fc0270ffe039c54a8ef109f613341b680470c0227ec32086450c1618240278909011e3e64429811f05921c443948801027e01a421a868304860fdc11140e7809e26ec4c68909011e009c7cc8853023e0b240238d3701d6039c07c86390c6a27cc40188070e521c9c1e9807500d2043c42a816b04860d64389830f0581039e0138b3b01ce12fc023808f1f32214c08f804f137634dc07590530c8219144fd89091006201c39483d300ea080c03488551176090c1ac82c10b7a06f2073c027011e3e64429811f009e26ec0b18d3701d600442c480e682c737d47ea40e7809e26ec013808f1f32214c08f86cd100621cc386813f0d06336c762406fa10612fa027c08f004e3e64429811f008e004431888ed032e07fc319864513f605ac03787130ec221341f980e70bea03ac02783bf07a20f4c03a801f021e215488884f904622364266404f811e009c7cc8853023e011c318801100de1d8442683f301ce17d4075819703fe1904322816b0ede090c45c87130c6627ec027816300a231e448381b70475058e02782c9021e058c3938446809f0b240278729088e058a073c0271f32039c0cb86830c62020c03787610e0a0904008884d07e6011c0ff86410c8a023c429811f02d61dbc12188b90e2618cc4fd82c90bae1824305810f07a2058c4838c7d11ea04ac1c980eb0447145400f4163886a10e41b681bc80df07fc0138f9901ce065c0b58083008e18cc4fd86410c8a1a0c6da808f10a6047c164806f1de218243058163097e12543628219048601a41e88c1c80df01bc0ff8197004e0044111836d047713342c484fb2bc1088e037802703fe039c0cb8f991b6a23b40478853023e0b24111823b00ea093c42a423bace610d2111c0470c6627ec32086450d063e640b5823b2a322152037c027008e07fc31989fb0c82191407386db1b6a23b40478f9910a6047c164882101d60f3c1b185f51a6e26f44da89c11cc623cc43b816b1b3610f461e87290e4e431c11d806f0432167c362406f84a6090c111806f052a01a448088d305b2056c12684128477370c1fe8225893a094a0ffc08f004e3e64429811f05921ffc59d8a95044a1d840ff80eb079e0d8c69b89bd1382398c43b87ad0cca)) (q (ReplayFast.packedGroup 6 0x11fc197415d9a6e33640ae413b805a2bcc572801113c61fec5ea834f06f22bd45608ae711aa180409d89bb136a238462f88db02ba08a40fd8ae8845307b45408d4a82bb0f3c661913106161f5416b85e10bbe38140ae8531045108ae56f81fd880e2b9a04ac00f15c22ba45738095003651045728aef020e042456089bb06f2035c0fb8e7915d64c7418f40958ffe003c5708011020a2ba457a883f069e0de4516813b079e07ec4dd8e7911c20c2c05a866703f6379462a4071890214ca020d43b04562c2400d8b551d4a0edc5b185fb0c4a07f4753826b050a09fc143823b27d62de41268b810cf6060404a8071001a060c5a2857115ae0b5450788f1113a235c1a9910d0082177a0c0cc3b2b89025657883f528760ce45bc8ad705aa006c5aa80950ec2060458f85eb168906060c08ad716de31d451e40958f8e1f2c2b086cb012a2dba126c78527764f4211dcea704fe0a140fe8625287608ac1db801b049a4edc11d878509d24f4422d8d26849b1f940d58c3b181508ee5c083f30bf608c45bc867b15ae2c2416a801b16aa283c44e805906a508c600d8ada8457506ca0a4221883a106c006878b0e6e08ac605854304421c1a115c7370fb21c14110c39b1031062611083fd065505663d08713086a062421e411796ba045c596800f16f6374ca364117933e2d7496c86cd022d03ee5b4800f165a00443fc88fd06f20f5456840998d0e1f744e2820901f60ef2028c00701aa3c142e18f811046018c74f80ca806f002469b89bb11c21ffc4128d1505f6000c00f8369079e011c028803717cd014641483f306d2084c16882ef13d2081432f4037801234dc4e08877137e256c4dd8e79104a1d84414840505460f3c00795cd228200dc11581f300a205640dc866f087a153c04c84af057608c4364946084633f8425b8ff103f61a620f9c0e7114222bc69b89bf12b626d446d89bb11c220a420282a3079e08a400282d702720c1418185e3018a07cc139422b951a1de45ba42299a6e26d446d8829080a0a8c1e780e704a622bc26185e102a208a2109c6a50b2a084c2cb4229a3f6088e16c8138842b19ac55242138a3a18b40b98bfa819b0bbc00380111ab6208c3a88f471a0603349fe420580221b2450841ff84c23b54790866c83d72ea42b241d5836610146c34073879e26ec4e48d37100a0754305807283ab1924323824283972b240838b3c837b08a411582b3056a33720dbc0bb248e0472074c20528a24ab405a930a80ab1b4c1d940438a4e14c489d402f99e227aa007ce27001e004401785891c5100be7148043003606dc02a8047005e03dc2d68ae3167e27cc59e878701d106de02194411c4d063e4298011032a0df4251416f8d9a03dc09080bb02de5a1c91e416f85a634dc1e789bb137a330c44e8e6303da19c497986b081d315ac30681090b821c8419f89bb137a31f49ae8d31039636d4731829305be118c234800b070a1ecc074892b04aa1d8c31c84dd1915003e0b780550086006c023856b005e18342d68ae315921e1c007416f82de2b2402a8ae305a62cfc021801b008e15ac017860d1a6e26ec2e0889d162219ec0908b4082df16b4017405580aa010c0c780270036011c017860d076e05bc03a97412b3a333c092915311b6173c4da810880eb006c03a405580aa05be01785c10b8a16b404bcaad14f22c4202ac02f031e1f0c0cb80430036011c013856b005e18340c79227136a236c2f08daf014601542ef89bb1cf20c942d68b3f13e62cf404b872126820a7c0fc81f10886152417240558086006c02380270ad600bc0c79227136a004417d85cf032e4d7c6d7801f05a210640b78054832f16b43c340558ad6183491389b511b617842ef89bb1b6a39e41a282110b8216b43c38b3f13e62cf4669829f067e112402a849a82df0ddc0b7418f8086214c2be8f4a82df0da4021801b008e00bc306815b1376270443b87c3217e0f3c41b86d682b73b8c4038d3718365672099c8530265010e02187ff0afa00440ad8375107e57820b1c2ef002220946828fda82b700bc0ad804302c617042e28ac518b22a8a0b1c043005e18340048615008e18dc9b6801f05de18dc2b5860d0ffe34dc1e789bb136a381449b8c5f11b620a415186490bbe17848f583f30a620494790824304aa463c48a88af1226018c0a881590b1a04e42e0844309fa0b64236912b09b9056e3ff857d0425054604d815d0271010e021802f0b82162a021c02f001218342be80a1008e18dc9b68151005e010c3ce80090afa028402386370ad61294306801f02c626ec4da89bf18be236c4ad882510520a8c8ff85df0bc2544c298818f0ce6095444e88af014604e4028815b013219ba0b1c151005e00242be80a1008e1ffc3069227076e38a42d6882f06f205ba0a8c02f0afa3b1400487ff0c1a00442c485ad105d04ee69b8ac0808715f43ff813a805f00bcab381510afa09a40218acd2ace00bc0a88b6116ba0484ab88b5e8243006c23940b196c22d7c05d8120808700bcab380110b1202c2017c15116c215f400887ff16b602847aa8043005e2b9c03a82c91d9211945ee402f8afa0284023856b16b62d74778802e80872d6c0b18b5c805f05445b086730e42559c25289fb100634c49ae89bb137a118c234802f1b6a398c49887b300863a120b1c15116c21c84566918d1782) (q (ReplayFast.packedGroup 6 0x1a2c00882ef1e8e058c3c98591042614642898417082a195424f81c390461534006408581ce1ffc0428f2a82c7039c008883f0d9e0ddca218766810b039c03987ff010a00441778f47007a1214b55883f260e510c1098417082a208c006855d09961f249d482b90599021603980470e1a3c140ae89b518be00441778f470012009c6a388290fbe050c1f986f7076901ce6b6803d979e1ffc073803d03861ffc004804700e618dcae6860110b23f74b2c81ee80e72d845af8b5d0e22108459d403d808e039c00886c9260e02140b18be716be2d7433d800915622c544fd801119de0da456683cf007a075403988e11b6a4fcc863821482c7011c30080110d924c1c677816303df271c63e8d371289058e364801119de002402386370c02039c983803702c505767718805079e2b32096cacd1a462d6a073cec506ee0044073911705de49947a391b481cf0b04047800f01ce04b40998b30825b02840078b29165e011c3888eeb137a398cbdc8b2c81cf0e0c05082c1011e003c0048c7f0ad22cbc4f7804700221f04594855f01ce2b1c1ba90851d8d039e7778d37079e0d8c4da8e0518be236c3bc81f30bc2177c0ae80e7025a13640f78384858300b403c82c101760b0c05695e104d20662161c2c1005a02ec03c82c30dd602b4592802d00f63c6a161c2c1058600b405d80790b823b1408285ad012e57c2161c02d08890b0616096191d890b06aee868b0d123d2c3f9819b236a3b1215dc0110fbd0ace34486f702860eca152c84f108202b20cccb6116b62b34a448b5e811b00ec02385711fe224443f482d5053e00b416882c906c610d404683f307c63acc1d781731039023601d80470ae23fc448882d300061fa416a829f015a25e47cc802d2b9a27246da82d70592066421a82410806023466b95be854306d4202843683331fa405689791fe200b405d803b05de0044164843507e6100c0cc808d058e0d32120cff1007602b47cc802d0fd225e4ae689c712ee272c731811b05de01e414082a500aa509c1db89cf10ee02ec008824103c20e6c1a2834f06ee1b5c1508ce70b36309c23d82b280ab00b405d803b05de2074386805504821ba46cd8b7e80ab01541d642a580223622140c01128f21f7a08dc03b015a3e6401687e912f20a04ae689cb1cc6271c4bb88fb0caa18ac05d82ef00f200442fd88130c4a188c0ab87df0d1a116422d82a51bb2046c2a6854f0ac628dc02f82c90f590a960238125002a1784045857104822d0c5a08c2716790a06056803b05de00441528ea70c4a055c1f087df10321a3414083b301160052152c02d1fba0bbc03c881719363acc15240ad805a004442780ac856700b426242a58b360a860088dc5143a362214fc01f16110a7626c84d50f010a5e75380a484f31da47914273879a0c12133c10f1bb5095e39a86830e0a394c38193930549093e3458e36811b104416c808c81a70dcc1738c3501a63592126c5b1274908b6709880f045908ee40e822d99ea0964753422b908e304c5f542218f0a214439b8d8d0442211ca1383e30fb2304c7bc41578c4a055a114c1710025085624886be840b15443b687a483fb0dcc19140a59b3e02920fdc2ef092602fe05f83b483bf1684169822c811b15d4488404d84be0964046800d09c24e9c0264199875a0ed41f181a0832b02fc1d64047808e00ac5aa410b96fa006c5a7410785ea4e72057c9bb136a23b462f8829267502962c8859508f633ac0314095800e121c17b814f076a46a412f800c8033384c30d801905ee20f2048c19508cd01460228330807f00b406d847f07ce164200cc61b01222044243400395ce0854001803f1581000e00c80030fe622ac00880d70a6e13ec5728ae902062bac36781f7096a2bbc18f8af303da0cfc573403f8032000c3f988ab002200fc4eb86c915de2bac5738051109e2bd43b581991312317c085804706ce2432028caef15be2b9c2ab836313c62bcc42c83cf00362b943008d37137a2704731887708ba0b1474284df02b21c9c0dc810e807f000c574803f15e6041c57786cf0455000e455801100061fea01fc02d0daa006457481fb005a2bbc164884f15ea2b9c1b188ab15d61dac70b870d007e042ca8e8046807f19cc3b589c9139639e46728db51cc61a5c11f8cd70f5a117c01f8eca803322ac00882390fea2b040fe8adf0d9e42745778ae900a2041c5798e13003101465778aed0176522200cc8ab03fa2b7c5758011213a2ba43398239158207ec3fa86cf15de2b74057925713da0be438688e3102e25940ef8256800700443fa801915e6029400d885900a217ec00180950455000e1bc8ac1079e201c4da8c5f00362bd4001801f040a04ee0138d4a814b0de4560801915e604ec577810715d22b941e78ae70c02201c4de8e63014a0d5406d40a595de0b2456f81991ade02ec386832d14b9006600887f5014a186c00c40a58022390c57a88d50451014600887f50036546c2ca859100322bcc42c8051219a1d5c240899480a3006c1bc88fd0456014405240198b2a006c1bc834f002200b401d8d8307860edc24380cb1ab63a2c1a58019197e27a2114cae3005a2bbc57380110ff6390c1bc8af5158235d42da801f15be08a42c0804684532b8c5758aef15ea1dac2da8adf13c6042c4d689c90e1a08a457481fb0b5a17b2114c26919b6) (ReplayFast.packedGroup 6 0x15602a85fb0c021d941194055811e19c40018055016a032c18685d1046501560478671000602cc07085cf02021e4c22f80ea809f0264056808f083a106c0068055002209c4338856505ee00a41f980130006211429e80af0766096437b80cd0bf6039c05980e1009e04043c9845f25ce188402f80eb9a6239ac56740e78022032c8fe40cd80221d948fe40af813202b420e805505ee00a4009839b0e0e0ca402b8ceb0eca040405940ad909e384a04cc055002209c417b80130ab201bc83a8ea7013200340d3964f19d62f14098839b0e0d02661578dd917ca1c1a037c013002209c4338802900320fcc047806f008e009c11980af0c0234dc2e8406f85ee004c065876501660ef40d380eb0b0d015600882710ce20bdc014801907e6004c3b086fd007a0ecc20e81a72c9e507c1db8009019600b404780470466180445f404f820236443b2402980220ba47a380131ab65e6472e864b0166069c014803d009e09641cd9274809f1fdc3838a21258100f6188921480531c043fb92c10a2614442cc4019800e006c1f980130ab210ac90a80190be6001c32b4019803600240088d5b0032023c2fd93fd1d3e079c1db8807136a317c02a401380220bbc0738013003600240148f470ea2445c682861b0c324ff4066814f04b221647aa918f07663f741f983b7258216947fb901b0c2d00a600980e705de00ec014837506ee00f4352804f231e4ff49c4404f802600ec17780e700221f7c014837706ea00f43528e21069a07940a784550b2d00f60148375002600ec047803d06ee039c00d8009000e0fcc20a800d00de440401385950bf6013a037c03b011e006c00491a90bf6009c027ca1b023900f601e802906ea004c01d808f05de039c00887df0036002400386870d0a053c02783f3082a01bc649800d2ac226d492d91a8809f1a14343814f1fce16c4027406f8026006c01d808f01ce0bbc00887df00520dd43428687029e002400383f3082a0cdc649800d016626d48d4858f19d617ec3ab88071d1a0edc04c403d8052510c073833100de00a41bb803d05de004434087de80df004c01d808f003600a4073837506ee300c02e803d1b8a16542fd811d136a317c00483f300ab009c414403d80520dd41bb80e70026300c02e8a372bbd00a6009803b0022006c41f801300223234009803b011e0bbc07380110fbe001c0cd802907e63f3c0f2868d27464c1c30986d48053004c01d808f0036253c25b82ef01ce00443ef86710012324c4af89b50d26525408e40138052039c009884f1c2602b2009c013007a00a420c82ef00220ef402a817f01d65b7464381a11951015620c82ef04de333c0b981a11bd20d32009c03d005204cc20c80e705de00440ab83bd00aa01bc0758ccf084605cc00940eb82fe0fc2037c02908320bbcb6e8037190d015676a868b04c230c201ec02908320bbc152803d00aa03ac76a84b304c20c440b894a5190e0ca40ff405581ce00a400882ef007a3d1c15284190eca34142328212807b00a415281330832039c1778011007a1f7c02a806f28f25c92037c3b5231e3f9c754806e80ab00a4073801105de0a9420c8c87068e0ddc109403d805204cc20c82ef002200f41a6854103c6263c0b88423002500f6014813308320bbc01b8e2306ee03f4a4b81a9268d00de0f080bf03c500a601b808f005200f408380e700f200b400482ef0022083436a930706d2046c7a380551d4e165405a910119d65bc40a9813103aa0edc1f9957f1392273c4708877251236a436b411b81ce004417787df0d1a115408d8590820f039c00882ef0fbe01e4016820d052e0154346811b050101561f0874504b20a341ec82ce807b039c1658037011e039c00882ef00521f7c0168d050c5602ec342875300f2011c0048f990caa127cae689c9138e272c6da88fb1cc6021401e8211020e15c402a85fb1026188c2f084f50ac604942a6846e820f2c449108b4280530bbc0088c0d00510156047802d0176558401680092b9a27246da89cf10ee272c7318011098a021401e834100aa0ddc9108363059208641a28b1b13d61eb41f98251054d02165af8b5d167619ec86540559b361c3491082c9103a2aa41db89d08053021407382ef006e023c0ab8079005a002402380290176066431b80548053041c19d92c9005101560428037011e002401681c300aa00440f78162820f1a2c08340559396398c4e3897701ce0bbc0ab8079103a01543a2868b0052041a0f7c2ef07c60e740d0834c8387351cae64163810a00dc047807902c61a2c651833b020d058e01b808f00f200b400482ef017657340cc89c71396273c4bb8e6310ee01541db83e302c60ed41f986511e4a0d8c462831282c7090407340559fe2039c1778157005a20747598054810b0bbc00881e50fbd01ce047802d001202ecae694ef29f225a44e586ad1cc61e6201ed4f90a760d0201bc7ff001200f401b8f5510b23f7483785b9060100de01e80e7064a01cc47e84b70ffe011c00880371392271c6da8c7d1dc62f9c05e815d06ea20fa01bc0270ffe0024008882517ce00dc1ba883f2eca4ada01bc0470c020024412803726e501ce01e87ff01ce0bbc0088f4700e6577434580851e42058c23d903f0a2e195424f81c3075a0ebc12f972503ab00443d541c3882e10540e14163810a039c03987ff2bba))))) (q (q (q (ReplayFast.packedGroup 6 0x188c702808e80df509c316405f8022356c02b838b00ab015c00c80111e8e1a241d5805f0e12114c02a8dfb21fd015602b80111e8e0eac344805f0e12114c27284cf1ab601540928591008e00f43b085fb0c5a02b40048f990bc64abc412405f8032015c0088f470756017c6fd8bc50a421c3401e8761011e17ec013862d1c06267202fc5910e1a00447a3847108f2017c5e28f050b2a02d403782e900ae049401e80130006023c3b0802710b2006c023815d137626d46da88db017a18042f0830d0f1101be00890b680bf015c1d5801900bd015e008803d0032026403786f307620a2c02b859108ea5442037c011003200f404c8f47011201bc2cb84750106018a037c0111ab6006401e809900aa011c0448f4705d20b44344843f0ec2004c00180b5143a02540478027014a01bc12c86ff00c613e423a85b30b222fa424685fb01521e1407b830d159e25fc56840a9891a1d8400480030ae2023c3f488251392271c7018e051972227447d82772b3a16ac2f08679046a03b40af878080df1a241d88709186201ba02ac05517ad02960088f4705d22b2400c8095011e004c0018a9506190256709877510263b5c75340898022006401e80990d12356c009808902f605f406a8175012a207407f8c1508e211e4052808f004e1d840048655035a208c41282750c2e09ec6b140898022006401e80990112114c37f8dfb0b3102260088d5b003200f404c86890e12015402e8c150b2a07ac22f84710bf63a9c0bc8089014a002432a81ad1046185c1318f54814b004418887850b0642da044c0111e8e0ba40478047007a1d8400980e1014a1e142e780a9011226ea054d34902b9022673c8db5017a056c4de8e631a1a453439093410111029604780270ec2002441286a3105e272447685b50865026617b8ddd04e1020e3ee82f708a65a7202fc05d1bf60d0a01ec03d00be0bdc3ee825901061c0c5d584e5182a018a041c03d00be0eac1cf82f70fba004400c8cdd00aa097c0098083001a026422880a512fa08b45e286550b321dd40ba80ff0359029602f82f70132114401e87dd0022006466e80550149026601e825f0106003437c870d00be0eac1cf82f705d21f74008801919ba015412c80131fea196c238847500c602640478185015217ec0bc8027015e03fc8fe81ad10a61952057c00300223cd435381a9109a4e3400440a9815206fc0a040a9802203fc8fe859510a605d4057409980be0bdc01e86f904b2196c23a806304be020c00683ab073e1f74008801919ba0154009897d045a19543ba80ff035a05d42ca408381061c3402f82f7007a096400c80130006004404c84510a8e166442685fb1d4e002404780272719026601e86f900be0eac1cf82f70fba004400c8cdd00aa3fd432d847108ea02643ff81850152214c5f640a9802219542a687bf0f7a1fd204cc08f005a25f432a961a810700f437c805f073e0bdc008801919ba0154041802d12fa08b43a186550152196c2a684710ac5020e01e86f90e1a017c17b82e90fba004400c8cdd00aa004c001808f016629847bd884d0012020c04c40b38fba3de40be80d5015200448fe88530f7e19542a640a988a21642052c5911e561484289870280bf004400c8cdd007a09647a387df1a0a017c1d780a916e6164405292e71e42004400c8cdd0fbe02a47a38765007a0964052849f0b2a5bc46758d050b224b9c28b805f0e02015412f897d0caa07142a681ad001902a600c805f075e00f412c817f00c614742cb803d0022006412c8ea700be3d1c05440af8caa06b2054c64b124d017e01e8011003233747a38259028602a40318d910022006466e8f470715015612f8259000e19849fe800d0a8646a406083ab1e8d00f600c8cdd002200f402a87dd07da0bda02acf47029e0ed201ec01919ba004401e80551e8e02a41da405580aa1f7417b806f0e15015601e80191bf6015402f8bc50c59017e66e8cf50e0a4b04a1387dd0d1202a4493403d8b2a00f402ac5210a261c1a01ec0190b2a37ec0088063007a09c49e8933514c2165a01ec01900c61f74780862d0b290066009801100320e9c1d481a31e8e013c0a780a9028600f42ca8055015a2f143118559027d015600c83a9009e00441d38f470152004c0d1803d0b2a050c0a780550c5a1384510870680ab004c00c83a900220e9c7a3804f029e02a40a181a3007a01540478d05073a000c692800900be1c1c3868a2100c60a2419080999fee11f440a40559e0a1c1c02a805f89e24a0c289859880ab15642a18c1e809f00446ad40198022356c00c4029a4422b1200cc011009e3d1c1d283990d1200a400c83f3002601540168e13015a3e642e7855900be026440790e0813302b400480131052272c73189c911da1a24098881d00ba1c340a0837f00de1c2c3b082971ae20cd2037c4530b21017e0ce89b280ab00440278f47074a1a240148019008e004c04780550e161c243b0803d0e1a1074004813d138e31f40ae4055809e006427284531e55013e0148019008e0fcc009801105ee15941388671009e1c041d9805f011e01bc790841d09e2150c689805480bf0edc00882710ce2004c001802d1c2602b4a138813001214443b2957f0b32266c11989c9016a1744470930c809f004413886710aca0bdc0148019008e0fcc0098099083a02b4047804f10a6) (ReplayFast.packedGroup 6 0xa60038011109e024200cc0071a261e140c7401386662b341e288ea800f00a405080070d1e004c00c804f00aa017c59686d1161e01bc04787c1288206da037c019005a01e405d86ea80bf0064003868f001e023c0168079017606642d6933880ab00a405080470032001c741868f0026000c00484012f4a5e9c321882925be003c4e4808f00e623b403c832701e5013e25295e10053001c347801900261fa4027802d011e12dc0148b3b2f4e25e4691944115922c4408197448053013c016808f004e0064003868f096e00a474180130006015402f80092116346c9c689c90bf626c202fc02d011e006434784b70026510458a84b902060c6202ac04f005a023c00c80070d1e12dc0148e830026000c252849500aa006c023857100be01bc4b585b52222334a037c68f096e3a0c6598c7d132e43946b4811d05be118430584a080bf2d7c653945312d501560148495000e129400c8e830d1e004c00180092116100468d85a9139236d4653404f803202ec01480071d061a3c0098003009e564401d8079008e4ce4245857105a63702027c0190176004c088879f0052001c00987b1000500a6003801916ea00a405d8b770e1e2d74027810b0ade52244c58ad128a601ba027c00700322dd40148b770026000c01ec401140100a600c8b75000e00b40478717167e004c001801102d62d74014800908024c7c77085b9008e0f3c55a853715a100a6016808f167e001c34780190036011c4298bb90c0203ea003c7e9000e25e401e87e9000e25e401494412af200a43f48007153a25e2014c0290fd2001c4bc801b008e006400980bb00aa023c0278b4116762d0c38894530a45013e3f4800712f2006c0238571005201540478019002602c42dc83130b6a013c164801300060d643f4800712f2006c023802900aa023c300805f003213ec1ca957102de2c6a02fc0190026000c5b584b716b62db4a29896b2ba9015600c80130006004403c8899109e0fcc3a985cf16d62b3c980807a80531fa40038979007a015402f8fad001e023c03c8013003600642e780bb008e000c6e9802880bf01543f4800712f200f400c8013000600445978b3100be01e444c8ac707e60b4c03dc35109a5017e00d8b2900322cbc02380130006017c04740558fd2001c4bc802d011e003c54e8b2a807b045c5b44007802600644108007011e00b401d807900aa00f4003808f00f200b4009800305a602aa02ac019000e004c0018401011e00b4abf89c91b6a02ec7b180130006001c047808306a20064200802d2afe272c731803b0b9e20847cc804707061fa42b880550bf601ec00c80bb16d22d7486b834080f71fa41c1801300060064003808f0076011c200802d2afe271c4108f990ae2020c02a85fb05a6272c73180bb00f6265c5b590d70b7d020e03c802d002602aa03dc079005a004c055870d003200ec02385710026000c200802d2afe273c43b89c7139236d447685cf10423e6405d83830fd211dc9048055046a17ec40e83b7086e023433490d70109001e0098003080202244e489cf11c223b46da8877000e020c03d809505a60d4462881de812b006425b870d0026000c2008ad115924e7c56685d103260d64a5d8bf080f702244e488ed000e020c00c84b709f6014400c8007096e02244e488ed010613ec04a8013011227246da88ed000e020c00c84b71b7213ec2188db5002600646dc88210b6a4fc403d4095866a2c52041c019096e003c0098003014227bc596856903a22b1c76380110315001e0098003080202244e38c7d139236d400780191776001c04180a1164e27bc5978b2d164a5524401880525be3b6c15f860b07a20b7c14e40838032004ca6d8089138e31f45dd8007139236d403d8db511da004c00184012a8e2b4203dc013003213ec0288f63010a16e414880831a122ad2003c00f1042006400980110fd2049c7e28fe11fb601ec17484fb17ce514c02380070fbe395c080868513a9022600980190275020e5b584fb156d01ee06c8039127d01be03c808e80bf0d847754057805a374c03d4029805215ac02b8b288053031c02f802924420b4c8eb8b1a80bf086c1648359131a33946da823d0d8a12b4b6d4057965a552415b8b0e809f006405d81db009e1c445f9404f83b6514c7224019809e023c007801913de028402387c10026000c1c18569004e2c9402b8ac705a634dc1e78351061a26ec4da8cc311da227446d9209039a17842ef809b043e054202bc019009e023c0078b29164a16e4555801105d23d341bc805701922834008805e80af004402b405f93ae3b1a02bc6892f31013e00c804f1c55015616983511a2a245c6ca8dbf1392271c11a81d311c223ec2f085df013e06342268295116205441398138809f0064050804f00f2004c7d8802d00060b4c01e884f10320edc016800305a615a401e884f0296015c02a8b2a80af15a40a58fad000601563398d28809f013c5f28bc500ae0aec00c805f178a0154420817317ca1bcc1d880c305a2028403c802d002600f202fc2d1178a015442081730032013c5f2805700f200b40508013007a2fb443883a50d3e349202bc7dd0565015600c884f00f200b40508013000600f41698fb0807b05dc0014019807a1d8400c80111ab6015c02a82f704e2050c0a781490dfa0c441d6805f0bf60edc0048f9900de)) (q (ReplayFast.packedGroup 6 0xf6a028c0a1008e004401d8379009e275c11c8055017603dc0098007003e10b4071884f001218dc415404fabc2012e025803a807f006c023403b802600ec1ff8013063200ee01d803f06ea3174762403f807600fc01680510142013a01fc0450076015402b803f005209a202bc0ef0036015c023403b80aa004c003801f00762da455a805f00065ddc1ad8067005a023c25b93d50d56042a033cb7501762ddc1dd850e80bf00ec55a837516d201540098007003e004402f808f096e0efc18d82c9107e51045bb405f80aa2dd4009802d01762ddc02f856e807700ec033804680770154008801b007620fc1ba808280cf01547f88013000e00442e980671d8a330467786cf00ee213c04795910c0201d440489bb138239e443b86d70d2a1a4c0f6845f1ae63604795407780aa02ec1ba8ff10026001c0048637024627246da86c10422310cb6e81a701fa01da02fcbef00bd019e0018007003e0fd47998007003e000c16d805517e223bc4b780831fe200b405d8dc2809f023c027800f1855015602a80671d890156048808d00ce0114198808300ce3ccc003802d04ba213c00489dd00aa55fa041c013000e023c041801b008e5104300809513763e1204ac003000e007c4768e9902a9020e0138082812302340b68d6c811b004c033840e8107002400389dd1e66020a02acdbb00a9020e7a7805480cf00441bc806701061f5c3fc884f1e6a022606b837900221fec3eb800703ee130480f831f27b6166a041c06700360de400380112bc242144eb80f70472213c04787c1001e2cac3908d6d08ad01be00795d3161d019e0098007003e002404184fb0142011c31b80890106002427d80110b12004c003801f005a03dc0378b2d0ed6019a037c007003e004c00480110106162427d8683014e028401680f700de011c31b8123138e23ec4e488ed126e0de42fe85c101d2177c7b284cf2aee034a037cdeb00de3842044c089011d020e0088465010502263e0936c8107001c00f800906f20044041808f004e3d7c4e38c7d0112421408180a10f82231a044c01110b208e2041c0070006007c0048013005a020c07b80a10ad23e647f28197084a2cb2033c067166100ce01985ff0bc5019e3a48b0e80af023c00986011e66000c003801f0d522c34463404f811e003c003801f2df20512009c007003e004c0828089011a2d8459d804f06ea000c5cf88ed12122a4404780570112013c1ba808d000e004c0828b3b173e23b44e481c700cd013e0468b61000e007c566804f0026023459d8091000e007c00d80470ae20414566804516ba01ec06d81210ebe2d7c66288dc8123006c0238571000e007c5668b5d004a2d6a046c02d011e009c04889c9011a5104009810500f50236003808d003d0246016808f001e2ca4009836d11c2001c00f8089020a2cec4768b9f06ea2b344f68b5b206e0efc18280b5225e01ea046cf6f00110226009801101122cec0468b61005a20fc154408d81120024003801f07f61e74abf808d000e007c044800905922d6c59d83fb00260db408280111392273c67288e111da21dc4f68b9f086a2b341db851f1ae607b411b821118861adc17896f0811b02240048b3b000e007c1fd801306da27ec3478b5d011a2d8482c957f059227244e589cf1b6a398c43b8d9b0f5a10d421d91d325da141c1df81b309c619ec60381c0811b0044738408996760224009808d18ba0aa2046cb5d000e007c046801306da00445ad8673004a2b34048808f1086000c3fc88531ada025203bc2e70022283403b92648123213c660805681130044594800f011102365ae87d100260db44fd8007003e02345b082c9012200241fd90591c9a27244e589cf1b6a398c43b86bf0d82366c3d68435087608642948507030e06cc12a409596c2001c00f8b5f01765172046c08d0123006c0238571167502360168013002220fc8034089a34a023a033d57f0011015e003801f0036011c009800306b60b6c0e38b5d1676213c014814b16b619cc4fa40138026022402b8acd002600b41898007003e013e004804f16b9015e0338013011a015caf0408d80ce2ca405080470ad6001c00f8013005a0c4c5ae8ab106f20b244fd801104722d6c4278673001240441fd876b1c9a280436382e71392271c4e68b3b1f3236d444e88fb09b6108469080dd187a431c60382e30a0e1c940708549084e10442e581b11129019e0098ab100ce020e25a804a80cf004c0168313000e007c3f48acd16ba013c0448978809f013c890401396ba2ac4047800f1652001c00f801100260234475833306ee4c1c0488acd00ce2c5401392cb10a6020c189406780221b3c4eb831300ce04b2048c011260e001c3eb80d709a23cd428f93db04d90236558800f1652001c00f801118fa0f1456683790fae13ec3fd8f3516b61b3c4db83128027001c00f80111fba08e400940899562001c04488eb2cf60cca044ccb7109e001c00f80112cf600a40a5823916b627b456640839676125400d80470ae22b340039037003e023c1e2933311d6241c49d8b5f0b56038404140858ce646b44db4083800e007c0088333202a0ddc25d83f31f5101ee207977a80f3213c0a5406f8ed61d2202fc2c9000e007c3f4943f13a20fcc1fd83b7077e5b744bc8d73011e047c15a897c80ab001c00f800305b64732027c76b2e75) (ReplayFast.packedGroup 6 0x1ce0018a5880df000c695406780062d8a02fc003141d0176001885a80af000c5c0405580062bc2028c003170d013e0018856809b000c5c6404b80062c7a01dc003168900de0018b32806b000c56b402f80062aea013c0030fcd006e00186d88033000c5bc401780062dba00ac0031731004649e82a30485001e0018b990032009c00a8785000e00ac00186890e0613ac26780170036011c5c68b6f16f22d1401080291f2619cc2b8894711ae0044692889d137e0b448f140078006006401380150f0a006c003802b171a2dbc56b8f9307aa00bc578824f0fca12ec20c82271231001e00a802700321e140018dad003600ac5c68f9314b2035c00383b7100e26d446d8021099e1c0c383868b0b2a23fc13f8a0d062a4f62003cdad15ee001c47f87050d16082c1de92d6805f000c0178ad715b22b0c1b78c9c805f000c017974313762384650904b16de27b4584402f80062e3458580f516e100a6001801b171a2c247c980210eb2231a00cc00314b2000c00d8047002a009c3868029005e00ac00c402f8056000c5c68b6f16f23e4c5a284b10ce600b62b8935c8033006458440298056000c00a8b6f005a34ac014402d800608c2014c003004e2e3400a870d00363e4c0238b631dc626d446d89bb1cf22dbc39c80590bc204940148ccf25822b5c6f08b788053000c0138b8d002a1c3400d8f9326ba011c5b18ee305a226ec73c8b6f0e722bc41698ad725822de40018c3303da504c5cc40278e6e36344289317004e1cdc1108785003605fc1f4828504fe06049e886891a4e4ffa013c73710a208843c2927d10324a8461a822b0a264ed2012c4cf0bc50056015800314b2000c01180151731008e001955a8043000c00d8047168a15c402c8b8d1f26177a00cc0032aba000c082801b008e1e145b187e5064a2d1402c8b990ae200545b78019181221344228b8d03563e4c1df8c570a4a15744dd89b5197236d446d85df0bc2133c09a81370a0212345bc86730b562be407840198006006c00c80b501aa035c7828ad707720b541b1802310a24c5c0208d8c8033000c00a8b6f0036011c5a285710f0a2d8c19288210032146c5bc81ab004a150c56b81f706e613442b38a0c8033000c5b787e50036011c428883b171a0efc62b89bb11c227b456b81f706e65aec26840158e6a064a007c00f08320bbc3f2801b003201f4010834d0a820ab41d683b51b1205c400a40218032006c0408419005a07ea00cc2ef0036106400c80270fca07a401040279fce009c0ca401980061f941778419068e0d3c1a68211001e006c02382271fe207840f18019076a0edc0d293470ec200a45c08b791d6e083a014cff10fd626944d58c7d12de1b045bd803516b9003e20c82ef0fca003c1a6802903c637a4137402985de10643f2800f069a00a40f082ad07463f9a014c02905de10641da87e5001e0d34017842325f6195c9a3402f88320bbc00d807f01020064113402985de10641da8171001e1d5c3f282ef08320d340178227056a00a2017c7e505de10641da834d00361a1c0ec8019034a4914358400f88320bbc00d800f017e0eb2007c01b05de10640078027005b0ac4014c5b1268d009e7f3826500ba0682007c41905de006c010825b001d0086a528018801f0bbc20c801b006e388c00793470906000c52c8b992aba045426487b510b9003e00182ef0036106401b8e230fca06a40068da101fa0454007955d0d963e4200fc0031fdd00661d682290769004e16c829c80231c140268702801f000c75c40098006283c5848b81026e04bc14e4007a826000e0168003003200ec003801f0012173c5689777202a045cb0a40038032173c0018011011d000e0048003000e007c00c85cf001e213c01485a7076e3f32007c007005a2084512803b0026003c01087c50b5a1a72007c02d0036011c007808e8043002403c802880230024001803b000e007cba08fcc801f00240018007003e0fd400c803b0026003c3008b310bea2b1a004c03b000e00240508569002200845928027161e29e434e40278b6a004a010c013004217040088105000e002405085690076025c3e240218b5a004a008cec50013006401d8007003e004400493071fba03dc016801b008e213c047802115a2045c1b18a5116d10086009808f0c02009c01d80072e82007c00c80f706ee004446389c110ee00848268ac903960b241b1843d23f606bc87b402180261804003801f118e26d446d89bd1cc626ec73c85710b6a44342f085df005e04d409b802105aa227433e867f052a0e1438987a9225a0462010c0130c0200ec56286cd159e250c19f84fd08860082022c5490065002602580130076591c009804b01f2011400c8013000e007c0048f6f202e0d22022c04b008a001c00f801b008e01ec2b88331009e2ad40128ab2809f16e4009404b808a006401d8013000e007c5648aad16860ee4818807b12120cc4470914480330064016c03b000e0a6a00cc02d011e004c00d80470c02214ca20803b000e5d040088a9d0ff20d3c0258019096e202c4dd88ed045e15c4b82404b80263f74207403b8026004401d8379009e00b4842808f009601ba027c03b009e014425a808880a3004401d804f06f2275c11c80551fe203dc0098007003e02840238051001e15ac047884f001218dc7f2800300e60844b6e83f30b5a))) (q (q (ReplayFast.packedGroup 6 0x232443b898b047e350c7428279003a154c2fc40dd80a20b2402a804b1ade26346da95d5003101860068979291e0dc4000805703ba01cc06b80dd03ee024c030806281bb00ec033948f00a2012c01ece0b003100360068371002e014402b803d00a9003602a840106e2026c033800d0bf602cc75393190c6e271c47d803b0b7215c496f802f0bc2028406b81250151003602a80670076346c4e48e790b7200bc06b800106e2005ca1e80dd102200340fb94191c39003601d800d002d0376033803b0b7200bc06b8371002e3984049800c81a732c402e40cb8056037c03c836d005e134406b841f050e30d47538092819318e412a40c78c0e232a058c0bd01623e0c06140b181621a2438140b98b6a019a04acefd0c22255a016c02d007501b602f8243013e02e4034406b824a0eca022c5af0075000602b870d0002005c0228979003219ec03580e300a201343b1801500da012c23f809500aa02d41978032816b11fc02880190d6a07b46264033805e00cc033409580ae022e23f80190cf600fc01d857100e614cc1978597006a02d41b187e50fbe0bbc14f83b901b901de40e81130b3101ae035801480db022c033406b8002005c3868067007616d40258065832601ca020c85118960104607404580ae01ac0228037003219ec04a89c900b23b62022c00100ae031c03280190006019c03b89c91b6a19ec017804d002e20843868045053e1d4c02e81930096341c01d4045809a005c02283e700da00d2022c04d002e20843868817008a0172063c0e30002005c3868065018e00ba03bc0771db1031e0c9804b00ce015c00c80030cf62e9c01d40998096022e2da803a80d701cc00080170e1a03a401b808b018e01ac16880990fca10643ef87e50d0a1a1c8da834d044e0ad412640c7804603a401b8001002e1c340c980e300ba01343a9852f00f9031603380ab8b6a012a04cc29f05aa00d4038c07101a5022e07480370002005c386805501420b4c01a80ab00d5021e169829f001e0152035c04d01c601160c98078806716e401d4013899e0322000c0e90d1e026401b80eb0e1a000405980130b2a01140198590808b03249ee80468067419c73f9789018d004e059881d12f2019ca13803b194a0036025800980ae006400185c70f6d0016033805700761edc00c40018d1e026401b805701d61c6c38c80670e1a0024022800500260194147800d12f218dc201882d138e23ec01b89cf10ee25dc4e488e1053e015c33a802f000201ac72f83df05d23874753827d01150006017829f006e015c02f80008027019c4bc8637080620b44e388fb139e21dc4bb89c911c20a7c01b867500be019401780870003031401a836311c219d4000810d0406046445984c3002600ca062c2ef07be2bda043c02f006e25e42ac806b1cbe0f7c1748e1d010e4b32035c0550c6e017c01a80a51b2a000408684c30231019608280728027004c44e403380d61bb412284c30066088c44e4005808a1a3c04c803700120a7c03380eb12f218dc02b871b0e3219d402f870d00ca135c41289c9138e23844bb86ed019617ec301881d1cbe080c0e783b7006a2294469824b000a0b5c0e4830306120d9406240cb80ae135c31b8825138e23ec07785de80cb011401b8009053e019c07589790c6e1a3c04c80570e361c64387870d00323b644e7887700ca18dc76c89c711f6017c0738955139236d406582670ab624b412181290bc203be2b8803a81cf06e40da875a819712ac66a406580be17ec301881d1cbe043c1db803504aa0d8c150404581d6000c4bc400980ce03ac4bc80ef01d625e41fd838300ce18dc347809900ae1c6c38c867500be1c3447a88fb01e6011437180f7001217ec2ed881d076e0e4a022c0eb12f20fec033863700be015c38c871b01e620b44e4897711f623d41c1868f0132039c33a870d0dda03d412382490bf6180c0228033103a043c21f8135071a0e2412a806501e2149461a804b01960cf2079c8fb11ea18dc3bc877b0dbe1b740798603021e095409a85e70faa0e5a004c5e100124df207bc7d50bba0e5a07ac6ed0bbe09242bb804481e71de43bd86dd0bc604d4097875a81e31c6438d8119021e19d41c783910dc6091c12481350a92130c12a8461091e113a032c979053e0fec38d87190cea019c02f803505aa019407888f5071e36c436f85d926f903c64bc829f01de019a032c3fb00ca03be4e38c6e80cb0b5447a88fb071e36c403282490aee1522075c68f01ce0264386885101d200dc69680411b1503a62be801480130a7c170800881cf015c028870f002d038e02b871100a103862ff86030bd1037e1b7835900a9037616a964481b71e9c28387ac80030b5c000406180c239ea066c5d309e1032e2e984f6808f17dc02340c98be2011a063c5f3008d030e0a780468183186402340bf8c3a011a05ec147008d02ee0a680468167186c02340b189de011a057c4e7008d02b61ac86ae800300040b340ab87be15ea054c06101bd029e02880671726012a001c0031fd501060018040814b000c19c405980060162050c0030961027e001874a8137000c88e4099800624d204bc0031479025600190808123000c9b2408f8006428a046c0032b5d0226001960a8107000c7a04081800659ba03fc0032dfd01f6001926c80f3000caae40778006437a03ac00314a9) (ReplayFast.packedGroup 6 0xfc01d8571004a005c047805f014a04ac5dd8d37143e1c3407187270d060464034803500961254022867d0cfe0a54076801b1be623745e58939089619042d5401b83da006c3584045913a31c4484805c806b00ac02d803f009a01d40208d37000a014400c805505a600ec2b880252956005a012c67326f500463b187112496291476d824a800b01d41b1801500b600fc015803b0ae200640208051009a023c03a80670022180402280810b6a00d414f8005137626f44da89c100960b542678e6311e6236c43b847f113a01ac67b8061033e19f433f81370e1a009404f405d89be05640b2810e80b701044e1802b00da005400c804100a21dac033804d011e00ec02c85b51c0a52ac0254035806a013402080e300ae016c20640138c62004a022c7e514ca003a020c02b006a0d8c0208075005600fc02680670c02001c000805700b6006433d802c8087011401b401398fa25dc40186e70bf6004a020c015002200ac026803512f2019c00c803b00821a0c39a8e5300f1010602b800101ca1eda014c0bf0182018a012c60125fa010c645401d8322177a008c02b00ce005c008803f009a00a40288109137e256c4de8e63137639e44da87210c0200d402f80150afa023c8b981f500de015c02d805d1eb609e452685790aee0a0c1c2889f122a0074012866f0aaa0102037c05100321b6c033803f009a04244da88db137a398c4dd8db51cf21c849a087b3007600842da84fd08860af48b4402980560044003809b00ce001c000804d006a00fc300805b00590046015806d009e00ac026808f12f2019c01a801700be016401d80190ce600444e489c7139e36d463e8877180e00a4150825508061dfc91793c88023348c395872d0e1a24f45468a75104a004407382550ec201a401480951382153c43b8afc8053129c4d08efd021d0016002802880430014010400f800a003a018c0050061007e002801e80db0014046404f800a013a026c0050099019676c8dd1138e0a64918404781821ce4023405d813636bc02dc00505aa021a01ec0bd1e0a00f2020c55708d5007631a80c8801b2e5400c4005802a016c01f802b000a003401a804100f2017439e868308fe28c438283111f1e20c46a08791023e20e403381ed0ec20d8c0c1806500aa007414f83b9007615c402c8051059202dc26780191a0a33e403b80d1041217ec21f826b0bbe251c4a4894d11c236d4731887722de0c2c35f90c720f6036c24c806c80cb0144164801900be0b4c05a821b046e230c4608ce5196e2f2c4c6916f2066062430287ac80bb0064028800100ae5ee44c68db52baa022c02a405b8056003403e800500f21d4c02e874700c9007617794a506990016006800500ea00740158017053e006402d80070002495a02dc02b002e0064339800d000a01d400e829f07720b5401f806700be014401d80590ae2244445a889d113625ac4c588d711ee2594886806b2cae016c1fb8af90ede0874044849720ee152202dc6730ae224444b5805a80d704d41fc405b881601ac391805b021e090c389849919a901ae33988b511ae24444c5896b22ce1ecc3d780e10bd213f42ef406187ee451a012c1b901390076002941d001a01d403c802b002e01840398019003a19cc70983c3004a204c753825904de015403588eb12d601bc11d87611b8501be16983f317e101ae0068075004a384c4098ea704b209bc02a82d3003219cc8224061a83a01d41a780a51c460bbc20c8a8903ca01c400ec01700ae014400c876329110016006802b00fa270c0158017001a00d403c803b00b2001403085710106271c47d806f00aa0bbc00e8e130bf63a9c40985e104b201aa037c06f1b29020e4148d4707e6024417780719e020a5a002c02b00b200ec00b800d006a0e0c03c800100ae026c00289c9138e23ec4bb80710ae239bc44e82d90106100c202809309b2135c04f40938a721de43734083801a00d400289c900ae00ec0388571113a0b6473789cf10ee271c4bb8e790002017c1c184a50afa000c37486e709b20a5414188cf122a30848b4869905fe0bf421a4071816600760398ca50b2a509c06a801c80c302cc709805d0e6e2074a138047815e011c01ec0b10176208a019c599207e011a012ce13194a0f0ca14401d9036034c40e400d8056007412e800d186a204c012807301ae024a012d2d701050036012800c803b00740068ea707ca009620f8072803b000402b800d00ce01cc06b841f00e230d401d80930096007401e8050803b005ca4789790012019a006c01d00a2003412e8371002e015402f80cb00ce017401f807301ae009475386250c46204c407826b059202640fb8e1d0b2e07b413e801908e219cc329821b0ec21dbc3b682370e0e4f4443a8ce5019a1f64485898d0a8651541f980ac804b035c033803b004a30d404980aa804b035c410806700a21b6c00b8055103a1c3403c81f71c3a166c0f6845f05921a6c4b38cb3119221dc4c591bb1a863a146cd82170436154c30f401d801a097402a948f0e6e019c4bc803301ae00742fd80b31d4e204c98c86371392271c47688fb004a025c14f402585d20964054894b024a00949ff401d81ae39840498078801b00344bc948f00a2000402b8371002e0154065806700c23a9c1f28033020a035c16480dd094a07dc70e859703da117c34d89671966)) (q (ReplayFast.packedGroup 5 0x5c19f8721021219cc4da8d3111b607e40f8803b004215c467b84fd08864d742a480a3003500260158023002a00ac000806d000f00d40394003800200ac02840018056019c000803b0b6a012c03980350029000600f805d0056000c0038001007e006402b80670c02200c4de897b0e8226fc4ad89b511b626ec6da867b0f3a002402a803b00b2008401685b509aa136416e82df070a527c2e44009803e01740158003000e000401f801900ae019c3008803137a25ec3a089b511b6005c33d800f053e00ec02c80210ae233dc27f84d9110604d409b8777013d000e00a801f0056004c4bc80030056002401d802b0d061cd472980c48007000400181d700cd004e00a802b003e009401d800912f20064014802700ae000433d80310096341c4b5896f1396004a018c6cb08fe00e40194027801200940228047004d009600a802b12f20a7c1fd803b001200640148e4d1392271c6da8c7d11ea017c015801f00ba0efc347879d0db61a0c39a8e530096341c3e988c725fe43e41c88161004900a6015897900121d84001804f04ad002600a802b003e017401d89790012190c03183830032005c339802900ae00040018ed9138e31f4624804911a60192014c02b003e005c4bc803b00d2019c3008073005200c403a8761076e18a2018c02b00d2005c035802900ea01c40308030805300ac02e8979069e016c02a80911a3636dc38a4009802a00ac4bc8063007601cc015801700d601040338029009600f400440638056017400f829f12f20fec1df8019002e19cc033801502d21b1c031802f21a6567c0dd836d1212241c5538e7918fa14242b64063803e00ac14f897900b24db42fd807880bf00ac00f89790002000c9c0405d8056017a01cc06f00721d5c0414047807a0114023804f04ae020420b8822806700cc2cc401380263b62019c0c1017e01dc02e8062805301f40148032800b07f4002401b80360b9201cc0390009020e64180048103305c002407d8152001203cd2d7000901dea31800480eb407c0024071941a0012037c0d9000901ae06b800480d30ba4002406187ba001202ec2070009016e1b98004809b00141748683037a2fdc06740459cba0012020c00501ae4b5c2cb80bf018211c403194630402030c0544035800a035c89740258a1a1cc200dc2fb000b005402d8075000a00ac02a82d300320104028805f009a029401f803b0ae2009400b8035137626f447088ed113a398c9788189241219c40f680450096006c10282248037005c386801a808b19c490482d30312017c026847f0d6a1c3491e849d0eda094a01ac02b00b601d4002804d0082014400c805505a6) (q (ReplayFast.packedGroup 3 0xfc0048383002600dc30380c71a62200c16f82dd08c611a44dd89bd136a10240058db51cc625ec14988db11a624ac3d9809f003613743b182510021006e00f86070ad600742f240138afa0004015801f00060174036803f007615c400c80170ce61c84002805500ce003c02c833f0c0220340f8802d1a6245a422182df00a50026000802b003e000c02e806d007e005c390800500aa006414f80a1136e0efc1fa944b010a26ec4de89b5258a39e46da8e6311e630cc3d9838f03920aaa002c02b0026012c02180130012001403d4013802a001c004400f805602e2004c0030056007c02e8009007e019c30083250032) (ReplayFast.packedGroup 2 0xa8007003e0004015800300ae038c002800d00a9001e015801f00020024002807f009a00ac0048067000e3a1c2dc800f005e00d402540078006000401582c9000a037c00c800900aa25e4048876b000e1e0c4c480a68013000402e802b003e000c00280550032005c03687210ce6))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2465411 : (runProg 6 (evenMask 217) (s2465411,get4 s2465411 0) p2465411).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h20 h32 h44 h52 h58 h59 h61 h64 h84 h105 h107 h112 h115 h122 h125
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2465411 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3178,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z876,Z3926,Z876,Z876⟩,(R u32 Z1541 32),Z2332⟩,⟨⟨(R u71 Z313 71),Z3372,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1093 70),Z3998,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1736,(R u57 Z2505 57)⟩,⟨⟨(R Z525 u107 107),Z3610,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨Z1286,Z4083,Z1286,Z1286⟩,(R u6 Z1915 6),Z2745⟩,⟨⟨Z682,Z3816,Z682,Z682⟩,⟨(R (R Z1427 u84 84) u96 96),Z4159,(R (R Z1427 u84 84) u96 96),(R (R Z1427 u84 84) u96 96)⟩,(R u44 Z2119 44),Z2830⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3211,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z916,Z3942,Z916,Z916⟩,Z1579,Z2365⟩,⟨⟨(R u1 Z383 1),Z3413,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1129 7),Z4014,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1797 u107 107) u115 115),Z2571⟩,⟨⟨(R Z578 u108 108),Z3651,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R Z1320 u122 122),Z4111,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1951 70),Z2764⟩,⟨⟨(R u71 Z723 71),Z3854,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1460,(R u44 Z2177 44),Z2863⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3256,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1004,Z3962,Z1004,Z1004⟩,(R u1 Z1644 1),Z2393⟩,⟨⟨Z440,Z3508,Z440,Z440⟩,⟨(R u32 Z1172 32),Z4048,(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1841,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z610,Z3722,Z610,Z610⟩,⟨Z1366,(R Z4127 u107 107),Z1366,Z1366⟩,(R u71 Z1997 71),Z2786⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3879,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1486,(R u44 Z2234 44),Z2902⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3318,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1048,Z3978,Z1048,Z1048⟩,Z1696,Z2439⟩,⟨⟨Z474,Z3566,Z474,Z474⟩,⟨(R u57 Z1234 57),Z4066,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1881,Z2707⟩,⟨⟨(R u6 Z642 6),Z3776,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u20 Z1384 20),(R Z4143 u112 112),(R u20 Z1384 20),(R u20 Z1384 20)⟩,(R Z2059 u112 112),Z2806⟩,⟨⟨(R u65 Z830 65),Z3908,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1516,(R Z2299 u61 61),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3182 u61 61) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z892 u84 84),Z3930,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1546,Z2337⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3378,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1102 70),Z4002,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1744,(R u121 Z2531 121)⟩,⟨⟨(R u44 Z531 44),Z3616,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R Z1294 u58 58),Z4087,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1923 6),(R Z2751 u125 125)⟩,⟨⟨(R u7 Z694 7),Z3826,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1436,Z4163,Z1436,Z1436⟩,(R u44 Z2130 44),Z2836⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z948 u84 84) u115 115),Z3948,(R (R Z948 u84 84) u115 115),(R (R Z948 u84 84) u115 115)⟩,(R Z1584 u96 96),(R Z2377 u112 112)⟩,⟨⟨(R u65 Z399 65),Z3427,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1144 71),Z4020,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1803,Z2580⟩,⟨⟨Z584,Z3665,Z584,Z584⟩,⟨Z1339,(R Z4115 u112 112),Z1339,Z1339⟩,(R u7 Z1965 7),Z2768⟩,⟨⟨(R u71 Z730 71),Z3861,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1468,Z2185,(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3260 u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1022,Z3966,Z1022,Z1022⟩,(R u1 Z1653 1),Z2398⟩,⟨⟨Z450,Z3515,Z450,Z450⟩,⟨(R u32 (R u20 Z1181 20) 32),(R Z4053 u107 107),(R u32 (R u20 Z1181 20) 32),(R u32 (R u20 Z1181 20) 32)⟩,(R Z1849 u108 108),Z2684⟩,⟨⟨Z618,Z3738,Z618,Z618⟩,⟨Z1372,(R Z4131 u107 107),Z1372,Z1372⟩,(R u71 Z2003 71),Z2791⟩,⟨⟨(R u1 Z798 1),Z3883,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1491,(R u44 Z2239 44),Z2908⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3323,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1056 u69 69),Z3984,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1710,(R u44 Z2448 44)⟩,⟨⟨Z486,Z3572,Z486,Z486⟩,⟨(R u121 Z1249 121),Z4070,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1889,(R Z2722 u61 61)⟩,⟨⟨(R u6 Z651 6),Z3784,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u20 Z1389 20),(R Z4147 u115 115),(R u20 Z1389 20),(R u20 Z1389 20)⟩,(R u57 Z2067 57),Z2810⟩,⟨⟨(R u65 Z837 65),Z3912,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1528 u96 96),Z2304,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3199,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z898,Z3934,Z898,Z898⟩,Z1553,Z2345⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3385,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1113 7),Z4006,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1749,Z2560⟩,⟨⟨Z555,Z3620,Z555,Z555⟩,⟨Z1301,(R Z4103 u107 107),Z1301,Z1301⟩,(R u70 Z1938 70),Z2755⟩,⟨⟨(R u7 Z701 7),Z3830,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1451 u61 61),Z4167,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2847⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3242,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z962 20),Z3952,(R u20 Z962 20),(R u20 Z962 20)⟩,(R u32 Z1589 32),Z2382⟩,⟨⟨(R u65 Z411 65),Z3445,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1152 71),(R Z4024 u112 112),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1822 u52 52),(R Z2589 u122 122)⟩,⟨⟨Z592,Z3691,Z592,Z592⟩,⟨(R Z1347 u59 59),Z4119,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1974 7),Z2777⟩,⟨⟨(R u32 Z742 32),Z3866,(R u32 Z742 32),(R u32 Z742 32)⟩,(R Z1478 u125 125),(R u44 Z2226 44),Z2886⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3292,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1032,Z3970,Z1032,Z1032⟩,(R u65 Z1670 65),Z2422⟩,⟨⟨Z457,Z3522,Z457,Z457⟩,⟨Z1216,(R Z4057 u115 115),Z1216,Z1216⟩,Z1854,(R Z2694 u115 115)⟩,⟨⟨(R Z627 u69 69),Z3756,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u32 Z1376 32),Z4135,(R u32 Z1376 32),(R u32 Z1376 32)⟩,Z2017,Z2796⟩,⟨⟨(R u1 Z806 1),Z3896,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1496 32),(R u44 Z2243 44),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3331,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1069 6),Z3988,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1721,Z2488⟩,⟨⟨Z495,Z3579,Z495,Z495⟩,⟨(R u121 Z1257 121),Z4074,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R Z1900 u69 69),Z2729⟩,⟨⟨(R u70 Z667 70),Z3791,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u20 Z1395 20),Z4151,(R u20 Z1395 20),(R u20 Z1395 20)⟩,(R u57 Z2076 57),Z2815⟩,⟨⟨(R u20 Z849 20),Z3918,(R u20 Z849 20),(R u20 Z849 20)⟩,(R Z1533 u96 96),(R (R Z2323 u105 105) u125 125),Z3087⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3206 u122 122) u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u20 Z905 20),Z3938,(R u20 Z905 20),(R u20 Z905 20)⟩,Z1573,Z2360⟩,⟨⟨(R u1 Z370 1),Z3401,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1122 7),Z4010,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1763,(R Z2566 u58 58)⟩,⟨⟨Z574,Z3635,Z574,Z574⟩,⟨Z1312,(R Z4107 u115 115),Z1312,Z1312⟩,(R u70 Z1946 70),Z2759⟩,⟨⟨(R u71 Z714 71),Z3837,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1455,(R (R Z2168 u105 105) u122 122),(R Z2857 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3246,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u20 Z974 20) u52 52),Z3958,(R (R u20 Z974 20) u52 52),(R (R u20 Z974 20) u52 52)⟩,(R (R u32 Z1611 32) u64 64),Z2386⟩,⟨⟨Z427,Z3469,Z427,Z427⟩,⟨Z1158,Z4028,Z1158,Z1158⟩,Z1832,Z2606⟩,⟨⟨(R Z601 u5 5),Z3716,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1355,(R Z4123 u107 107),Z1355,Z1355⟩,(R u71 Z1988 71),Z2782⟩,⟨⟨(R u32 Z755 32),Z3875,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1482 32),(R u44 Z2230 44),Z2893⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3314 u96 96) u112 112),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1039,Z3974,Z1039,Z1039⟩,(R u65 Z1682 65),(R (R Z2431 u107 107) u112 112)⟩,⟨⟨Z466,Z3555,Z466,Z466⟩,⟨(R u57 Z1226 57),Z4061,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1869,(R (R Z2698 u84 84) u115 115)⟩,⟨⟨Z633,Z3761,Z633,Z633⟩,⟨(R u32 (R u20 Z1380 20) 32),Z4139,(R u32 (R u20 Z1380 20) 32),(R u32 (R u20 Z1380 20) 32)⟩,Z2033,Z2802⟩,⟨⟨(R u65 Z821 65),Z3902,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1506,Z2283,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3341,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1079,Z3994,Z1079,Z1079⟩,Z1727,(R u57 Z2497 57)⟩,⟨⟨Z506,Z3594,Z506,Z506⟩,⟨Z1263,Z4079,Z1263,Z1263⟩,Z1905,Z2736⟩,⟨⟨(R u70 Z674 70),Z3805,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1417,(R Z4155 u115 115),Z1417,Z1417⟩,(R u57 Z2083 57),Z2820⟩,⟨⟨(R u20 Z858 20),Z3922,(R u20 Z858 20),(R u20 Z858 20)⟩,(R u32 Z1537 32),(R (R Z2328 u105 105) u125 125),(R (R Z3101 u108 108) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z878,(R Z3927 u115 115),Z878,Z878⟩,(R u32 Z1543 32),Z2333⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3373,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1095 70),(R Z3999 u112 112),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1741,(R u121 Z2519 121)⟩,⟨⟨(R Z526 u107 107),Z3613,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R Z1291 u58 58),(R Z4084 u115 115),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1918 6),(R Z2747 u125 125)⟩,⟨⟨Z686,Z3817,Z686,Z686⟩,⟨Z1428,Z4160,Z1428,Z1428⟩,(R u44 Z2121 44),Z2832⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3231,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z924,Z3943,Z924,Z924⟩,(R Z1581 u96 96),Z2372⟩,⟨⟨(R u1 Z385 1),Z3415,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1130 7),Z4016,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1798 u107 107) u115 115),Z2573⟩,⟨⟨(R Z579 u108 108),Z3654,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R Z1321 u122 122),Z4112,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1952,Z2765⟩,⟨⟨(R u71 Z726 71),Z3858,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1462,(R u44 Z2179 44),Z2869⟩⟩,⟨⟨⟨Z163,Z3257,Z163,Z163⟩,⟨Z1013,(R Z3963 u112 112),Z1013,Z1013⟩,(R u1 Z1647 1),Z2394⟩,⟨⟨Z442,Z3509,Z442,Z442⟩,⟨(R u32 (R u20 Z1174 20) 32),Z4049,(R u32 (R u20 Z1174 20) 32),(R u32 (R u20 Z1174 20) 32)⟩,(R Z1846 u108 108),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z612,Z3733,Z612,Z612⟩,⟨Z1369,(R Z4128 u107 107),Z1369,Z1369⟩,(R u71 Z1999 71),Z2787⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3880,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1487,(R u44 Z2235 44),Z2903⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3319,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1051 u69 69),Z3979,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1701,(R u44 Z2442 44)⟩,⟨⟨Z478,Z3568,Z478,Z478⟩,⟨(R u57 Z1235 57),(R Z4067 u107 107),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1883,Z2710⟩,⟨⟨(R u6 Z647 6),Z3778,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u32 (R u20 Z1386 20) 32),(R Z4144 u112 112),(R u32 (R u20 Z1386 20) 32),(R u32 (R u20 Z1386 20) 32)⟩,(R Z2061 u112 112),Z2807⟩,⟨⟨(R u65 Z832 65),Z3909,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1517,(R Z2300 u61 61),(R u121 Z3029 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3183 u58 58) u61 61),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z894 u84 84),Z3931,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1547,Z2339⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3380,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1103 70),(R Z4003 u115 115),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1745,(R u121 Z2532 121)⟩,⟨⟨(R u44 Z536 44),Z3617,(R u44 Z536 44),(R u44 Z536 44)⟩,⟨(R Z1295 u58 58),Z4088,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1924 6),(R Z2752 u125 125)⟩,⟨⟨(R u7 Z695 7),Z3827,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1440,Z4164,Z1440,Z1440⟩,Z2135,Z2840⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3235 u61 61) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z949 u84 84) u115 115),Z3949,(R (R Z949 u84 84) u115 115),(R (R Z949 u84 84) u115 115)⟩,(R Z1585 u96 96),(R Z2378 u112 112)⟩,⟨⟨(R u65 Z402 65),Z3434,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1146 71),Z4021,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u44 Z1804 44),Z2583⟩,⟨⟨Z586,Z3670,Z586,Z586⟩,⟨(R Z1344 u59 59),Z4116,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1967 7),Z2770⟩,⟨⟨(R u71 Z732 71),Z3862,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1471,(R Z2196 u59 59),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3261 u125 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1025 u5 5),(R Z3967 u115 115),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1655 1),Z2399⟩,⟨⟨Z451,Z3517,Z451,Z451⟩,⟨Z1193,Z4054,Z1193,Z1193⟩,(R Z1850 u108 108),Z2685⟩,⟨⟨Z619,Z3739,Z619,Z619⟩,⟨Z1373,(R Z4132 u112 112),Z1373,Z1373⟩,(R u71 Z2004 71),Z2792⟩,⟨⟨(R u1 Z800 1),Z3884,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1492 32),(R u44 Z2240 44),Z2909⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3325,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1057,Z3985,Z1057,Z1057⟩,Z1715,Z2450⟩,⟨⟨Z487,Z3574,Z487,Z487⟩,⟨(R u121 Z1251 121),(R Z4071 u115 115),(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1890,(R Z2725 u61 61)⟩,⟨⟨(R u6 Z653 6),Z3786,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u20 Z1390 20),Z4148,(R u20 Z1390 20),(R u20 Z1390 20)⟩,(R u57 Z2070 57),Z2811⟩,⟨⟨Z840,Z3915,Z840,Z840⟩,(R Z1529 u96 96),Z2306,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3200,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z900 20),Z3935,(R u20 Z900 20),(R u20 Z900 20)⟩,Z1560,Z2346⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3386,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1116 7),Z4007,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1752,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z556,Z3625,Z556,Z556⟩,⟨Z1303,Z4104,Z1303,Z1303⟩,(R u70 Z1940 70),Z2756⟩,⟨⟨(R u7 Z703 7),Z3832,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1452 u61 61),(R (R Z2165 u105 105) u108 108),(R Z2853 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3243,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z963 20),Z3955,(R u20 Z963 20),(R u20 Z963 20)⟩,(R u32 Z1595 32),Z2383⟩,⟨⟨(R Z417 u105 105),Z3446,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u71 Z1153 71),Z4025,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1828,(R Z2591 u122 122)⟩,⟨⟨Z593,Z3696,Z593,Z593⟩,⟨(R Z1348 u59 59),Z4120,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1976 7),Z2778⟩,⟨⟨(R u32 Z745 32),Z3868,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1479 u125 125),(R u44 Z2227 44),Z2887⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3295,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1034,Z3971,Z1034,Z1034⟩,(R u65 Z1673 65),Z2424⟩,⟨⟨Z459,Z3524,Z459,Z459⟩,⟨(R u57 Z1220 57),Z4058,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1857,(R (R Z2695 u84 84) u115 115)⟩,⟨⟨(R Z628 u69 69),Z3757,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u20 Z1377 20),Z4136,(R u20 Z1377 20),(R u20 Z1377 20)⟩,Z2019,Z2797⟩,⟨⟨(R u1 Z808 1),Z3897,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1497 32),Z2276,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3333,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1073 6),Z3991,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1722,(R u57 Z2490 57)⟩,⟨⟨Z496,Z3589,Z496,Z496⟩,⟨(R u121 Z1258 121),Z4075,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R Z1901 u69 69),Z2730⟩,⟨⟨(R u70 Z668 70),Z3792,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1404,Z4152,Z1404,Z1404⟩,(R u57 Z2078 57),Z2817⟩,⟨⟨Z850,(R Z3919 u107 107),Z850,Z850⟩,Z1534,(R (R Z2325 u105 105) u125 125),Z3096⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3207 u122 122) u125 125),Z35,Z35⟩,⟨(R u20 Z907 20),Z3939,(R u20 Z907 20),(R u20 Z907 20)⟩,Z1575,Z2361⟩,⟨⟨(R u1 Z373 1),Z3403,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1124 7),Z4011,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1768,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z575 u108 108),Z3641,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R Z1317 u122 122),Z4108,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1947 70),Z2760⟩,⟨⟨(R u71 Z717 71),Z3839,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1456,(R (R Z2169 u108 108) u122 122),(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3247,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u20 Z975 20) u52 52),(R Z3959 u107 107),(R (R u20 Z975 20) u52 52),(R (R u20 Z975 20) u52 52)⟩,(R (R u32 Z1612 32) u64 64),Z2388⟩,⟨⟨Z431,Z3472,Z431,Z431⟩,⟨Z1163,Z4029,Z1163,Z1163⟩,Z1835,Z2607⟩,⟨⟨(R Z602 u5 5),Z3718,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1356,(R (R Z4124 u107 107) u112 112),Z1356,Z1356⟩,(R u71 Z1991 71),Z2783⟩,⟨⟨(R u32 Z758 32),Z3876,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1483 32),(R u44 Z2231 44),Z2896⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3315 u96 96) u112 112),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1041,Z3975,Z1041,Z1041⟩,(R u65 Z1685 65),(R (R Z2433 u107 107) u112 112)⟩,⟨⟨Z468,Z3559,Z468,Z468⟩,⟨(R u57 Z1229 57),Z4062,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1874 u5 5),Z2700⟩,⟨⟨(R u6 Z635 6),Z3762,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u32 Z1381 32),(R Z4140 u112 112),(R u32 Z1381 32),(R u32 Z1381 32)⟩,Z2034,Z2803⟩,⟨⟨(R u65 Z824 65),Z3903,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1512,Z2285,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3351,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1086 70),(R Z3995 u107 107),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1730,(R u57 Z2499 57)⟩,⟨⟨Z512,Z3596,Z512,Z512⟩,⟨Z1269,(R Z4080 u107 107),Z1269,Z1269⟩,(R u6 Z1909 6),Z2738⟩,⟨⟨(R u70 Z676 70),Z3806,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R Z1422 u84 84) u96 96),(R Z4156 u115 115),(R (R Z1422 u84 84) u96 96),(R (R Z1422 u84 84) u96 96)⟩,Z2086,Z2821⟩,⟨⟨(R u20 Z860 20),(R Z3923 u112 112),(R u20 Z860 20),(R u20 Z860 20)⟩,(R u32 Z1538 32),Z2329,(R (R Z3102 u108 108) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z880,(R Z3928 u115 115),Z880,Z880⟩,(R u32 Z1544 32),Z2334⟩,⟨⟨Z315,Z3375,Z315,Z315⟩,⟨(R u70 Z1097 70),(R Z4000 u112 112),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1742,(R u121 Z2522 121)⟩,⟨⟨Z527,Z3614,Z527,Z527⟩,⟨(R Z1292 u58 58),Z4085,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1920 6),(R Z2748 u125 125)⟩,⟨⟨(R u7 Z688 7),Z3823,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1429,Z4161,Z1429,Z1429⟩,Z2122,Z2834⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z935,Z3944,Z935,Z935⟩,(R Z1582 u96 96),Z2374⟩,⟨⟨Z391,Z3417,Z391,Z391⟩,⟨(R u71 Z1139 71),Z4017,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1799,Z2577⟩,⟨⟨Z580,Z3661,Z580,Z580⟩,⟨Z1322,(R Z4113 u107 107),Z1322,Z1322⟩,Z1958,Z2766⟩,⟨⟨(R u71 Z727 71),Z3859,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1465,Z2181,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z3258 u125 125),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1017,(R Z3964 u112 112),Z1017,Z1017⟩,(R u1 Z1649 1),Z2395⟩,⟨⟨Z443,Z3510,Z443,Z443⟩,⟨(R u20 Z1176 20),Z4051,(R u20 Z1176 20),(R u20 Z1176 20)⟩,(R Z1847 u108 108),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z613,Z3735,Z613,Z613⟩,⟨Z1370,(R Z4129 u107 107),Z1370,Z1370⟩,(R u71 Z2000 71),Z2788⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3881,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1488,(R u44 Z2236 44),Z2906⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3320,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1053 u69 69),Z3980,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1705,Z2444⟩,⟨⟨Z480,Z3569,Z480,Z480⟩,⟨Z1237,Z4068,Z1237,Z1237⟩,Z1884,Z2713⟩,⟨⟨(R u6 Z648 6),Z3780,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u32 Z1387 32),(R Z4145 u112 112),(R u32 Z1387 32),(R u32 Z1387 32)⟩,(R Z2062 u112 112),Z2808⟩,⟨⟨(R u65 Z834 65),Z3910,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1525,(R Z2301 u61 61),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3184 u58 58) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z895 u84 84),Z3932,(R Z895 u84 84),(R Z895 u84 84)⟩,Z1549,Z2341⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3382,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1105,(R Z4004 u115 115),Z1105,Z1105⟩,Z1746,(R Z2537 u115 115)⟩,⟨⟨(R u44 Z542 44),Z3618,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨Z1297,Z4089,Z1297,Z1297⟩,(R u6 Z1925 6),Z2753⟩,⟨⟨(R u7 Z697 7),Z3828,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1445,Z4165,Z1445,Z1445⟩,(R Z2142 u58 58),Z2841⟩⟩,⟨⟨⟨Z88,(R (R Z3236 u59 59) u64 64),Z88,Z88⟩,⟨(R u20 Z952 20),Z3950,(R u20 Z952 20),(R u20 Z952 20)⟩,Z1586,(R Z2379 u112 112)⟩,⟨⟨(R u65 Z405 65),Z3441,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1148 71),(R Z4022 u107 107),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u44 Z1808 44),Z2586⟩,⟨⟨Z587,Z3689,Z587,Z587⟩,⟨(R Z1345 u59 59),(R Z4117 u115 115),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1968 7),Z2771⟩,⟨⟨Z735,Z3863,Z735,Z735⟩,(R Z1476 u125 125),(R u44 Z2224 44),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3263 u125 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1027 u5 5),(R Z3968 u115 115),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1659 1),Z2401⟩,⟨⟨Z453,Z3519,Z453,Z453⟩,⟨(R (R Z1210 u84 84) u96 96),(R Z4055 u112 112),(R (R Z1210 u84 84) u96 96),(R (R Z1210 u84 84) u96 96)⟩,(R Z1851 u108 108),Z2687⟩,⟨⟨Z622,Z3741,Z622,Z622⟩,⟨Z1374,Z4133,Z1374,Z1374⟩,Z2005,Z2793⟩,⟨⟨(R u1 Z802 1),Z3885,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1493 32),(R u44 Z2241 44),Z2910⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3327,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1060 6),Z3986,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1716,(R u44 Z2453 44)⟩,⟨⟨Z490,Z3575,Z490,Z490⟩,⟨(R u121 Z1252 121),Z4072,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1892,(R Z2726 u61 61)⟩,⟨⟨(R u70 Z661 70),Z3787,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u32 (R u20 Z1392 20) 32),Z4149,(R u32 (R u20 Z1392 20) 32),(R u32 (R u20 Z1392 20) 32)⟩,(R u57 Z2072 57),Z2812⟩,⟨⟨Z845,Z3916,Z845,Z845⟩,(R Z1530 u96 96),Z2311,Z3083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3204,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z902 20),Z3936,(R u20 Z902 20),(R u20 Z902 20)⟩,Z1571,Z2348⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3388,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1118 7),Z4008,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1754,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z561,Z3632,Z561,Z561⟩,⟨Z1307,(R Z4105 u112 112),Z1307,Z1307⟩,(R u70 Z1941 70),Z2757⟩,⟨⟨(R u7 Z706 7),Z3833,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1453 u61 61),(R (R (R Z2166 u105 105) u108 108) u122 122),(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3244,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z972 20),Z3956,(R u20 Z972 20),(R u20 Z972 20)⟩,(R (R u32 Z1609 32) u64 64),Z2384⟩,⟨⟨Z421,Z3465,Z421,Z421⟩,⟨(R u71 Z1155 71),(R Z4026 u115 115),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1829,(R Z2592 u122 122)⟩,⟨⟨Z596,Z3701,Z596,Z596⟩,⟨Z1349,Z4121,Z1349,Z1349⟩,(R u7 Z1977 7),Z2780⟩,⟨⟨(R u32 Z749 32),Z3873,(R u32 Z749 32),(R u32 Z749 32)⟩,(R Z1480 u125 125),(R u44 Z2228 44),Z2890⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3301,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1035,Z3972,Z1035,Z1035⟩,(R u65 Z1676 65),(R (R Z2429 u107 107) u112 112)⟩,⟨⟨Z460,Z3525,Z460,Z460⟩,⟨(R u57 Z1223 57),Z4059,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1860,(R (R Z2696 u84 84) u115 115)⟩,⟨⟨(R Z630 u69 69),Z3758,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1378,Z4137,Z1378,Z1378⟩,Z2025,Z2800⟩,⟨⟨(R u1 Z809 1),Z3900,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1499,Z2278,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3335,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1074 6),Z3992,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1724,(R u57 Z2493 57)⟩,⟨⟨Z501,Z3591,Z501,Z501⟩,⟨(R u121 Z1260 121),Z4076,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1903 u69 69),Z2732⟩,⟨⟨(R u70 Z670 70),Z3801,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1405,(R Z4153 u115 115),Z1405,Z1405⟩,(R u57 Z2080 57),Z2818⟩,⟨⟨Z854,(R Z3920 u107 107),Z854,Z854⟩,(R u32 Z1535 32),(R Z2326 u125 125),(R (R Z3099 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3209 u122 122) u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z911,Z3940,Z911,Z911⟩,Z1576,Z2362⟩,⟨⟨(R u1 Z377 1),Z3408,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1126 7),Z4012,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1773,Z2568⟩,⟨⟨(R Z576 u108 108),Z3644,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R Z1318 u122 122),Z4109,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1949 70),Z2761⟩,⟨⟨(R u71 Z720 71),Z3840,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1457,(R u44 Z2174 44),Z2859⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3254,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u20 Z976 20) u52 52),(R Z3960 u107 107),(R (R u20 Z976 20) u52 52),(R (R u20 Z976 20) u52 52)⟩,(R (R u32 Z1613 32) u64 64),Z2390⟩,⟨⟨Z433,Z3489,Z433,Z433⟩,⟨(R u32 (R u20 Z1168 20) 32),Z4030,(R u32 (R u20 Z1168 20) 32),(R u32 (R u20 Z1168 20) 32)⟩,Z1837,Z2610⟩,⟨⟨Z607,Z3719,Z607,Z607⟩,⟨Z1357,(R Z4125 u107 107),Z1357,Z1357⟩,(R u71 Z1993 71),Z2784⟩,⟨⟨Z761,Z3877,Z761,Z761⟩,(R u32 Z1484 32),(R u44 Z2232 44),Z2897⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3316 u96 96) u112 112),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1043,Z3976,Z1043,Z1043⟩,(R Z1687 u105 105),(R u44 Z2436 44)⟩,⟨⟨Z469,Z3563,Z469,Z469⟩,⟨(R u57 Z1231 57),Z4063,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1875 u5 5),Z2703⟩,⟨⟨(R u6 Z638 6),Z3763,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u32 Z1382 32),(R (R Z4141 u112 112) u115 115),(R u32 Z1382 32),(R u32 Z1382 32)⟩,Z2043,Z2804⟩,⟨⟨(R u65 Z826 65),Z3904,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1513,Z2294,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3352,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1089 70),(R Z3996 u107 107),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1731,(R u57 Z2502 57)⟩,⟨⟨(R Z522 u107 107),Z3602,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1271,Z4081,Z1271,Z1271⟩,(R u6 Z1912 6),Z2739⟩,⟨⟨(R u70 Z677 70),Z3810,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R Z1423 u84 84) u96 96),(R Z4157 u115 115),(R (R Z1423 u84 84) u96 96),(R (R Z1423 u84 84) u96 96)⟩,Z2117,Z2823⟩,⟨⟨Z863,(R Z3924 u112 112),Z863,Z863⟩,(R u32 Z1539 32),Z2330,(R (R Z3104 u108 108) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z889,Z3929,Z889,Z889⟩,Z1545,Z2335⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3376,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1100 70),Z4001,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1743,(R u121 Z2523 121)⟩,⟨⟨Z528,Z3615,Z528,Z528⟩,⟨(R Z1293 u58 58),Z4086,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1921 6),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z691 7),Z3825,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1433,Z4162,Z1433,Z1433⟩,(R u44 Z2128 44),Z2835⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z947 u84 84) u115 115),Z3947,(R (R Z947 u84 84) u115 115),(R (R Z947 u84 84) u115 115)⟩,(R Z1583 u96 96),(R Z2376 u112 112)⟩,⟨⟨(R u65 Z396 65),Z3425,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1142 71),Z4018,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1800,Z2579⟩,⟨⟨Z583,Z3663,Z583,Z583⟩,⟨Z1336,Z4114,Z1336,Z1336⟩,(R u7 Z1962 7),Z2767⟩,⟨⟨(R u71 Z729 71),Z3860,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1466,Z2183,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z3259 u125 125),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1019,Z3965,Z1019,Z1019⟩,(R u1 Z1650 1),Z2396⟩,⟨⟨Z448,Z3512,Z448,Z448⟩,⟨(R u32 Z1178 32),Z4052,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1848,(R Z2620 u59 59)⟩,⟨⟨Z616,Z3737,Z616,Z616⟩,⟨Z1371,(R Z4130 u107 107),Z1371,Z1371⟩,(R u71 Z2002 71),Z2790⟩,⟨⟨(R u1 Z795 1),Z3882,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1490,(R u44 Z2237 44),Z2907⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3321,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1054 u69 69),Z3983,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1707,(R u44 Z2446 44)⟩,⟨⟨Z484,Z3570,Z484,Z484⟩,⟨(R u121 Z1246 121),(R Z4069 u112 112),(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1886,(R Z2721 u61 61)⟩,⟨⟨(R u6 Z650 6),Z3783,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u32 Z1388 32),(R Z4146 u112 112),(R u32 Z1388 32),(R u32 Z1388 32)⟩,(R Z2063 u112 112),Z2809⟩,⟨⟨(R u65 Z835 65),Z3911,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1526,(R Z2302 u61 61),(R (R Z3050 u107 107) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3198,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z897 u84 84),Z3933,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1550,Z2343⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3384,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1110,Z4005,Z1110,Z1110⟩,Z1747,Z2541⟩,⟨⟨Z548,Z3619,Z548,Z548⟩,⟨Z1298,Z4102,Z1298,Z1298⟩,(R u70 Z1935 70),Z2754⟩,⟨⟨(R u7 Z700 7),Z3829,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1450 u61 61),Z4166,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2161,Z2846⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3237 u59 59) u61 61),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z953 20),Z3951,(R u20 Z953 20),(R u20 Z953 20)⟩,(R u32 Z1588 32),(R Z2381 u112 112)⟩,⟨⟨(R u65 Z408 65),Z3443,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1150 71),Z4023,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u44 Z1810 44),(R Z2588 u122 122)⟩,⟨⟨Z590,Z3690,Z590,Z590⟩,⟨(R Z1346 u59 59),Z4118,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1971 7),Z2776⟩,⟨⟨Z739,Z3864,Z739,Z739⟩,(R Z1477 u125 125),(R u44 Z2225 44),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3291,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1031,Z3969,Z1031,Z1031⟩,Z1661,Z2404⟩,⟨⟨Z454,Z3521,Z454,Z454⟩,⟨(R (R Z1214 u84 84) u96 96),Z4056,(R (R Z1214 u84 84) u96 96),(R (R Z1214 u84 84) u96 96)⟩,Z1852,Z2690⟩,⟨⟨Z625,Z3746,Z625,Z625⟩,⟨Z1375,(R Z4134 u115 115),Z1375,Z1375⟩,Z2011,Z2794⟩,⟨⟨(R u1 Z804 1),Z3886,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1494 32),(R u44 Z2242 44),Z2911⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3328,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1067 6),Z3987,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1720,(R Z2459 u64 64)⟩,⟨⟨Z493,Z3577,Z493,Z493⟩,⟨(R u121 Z1255 121),Z4073,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1895,Z2727⟩,⟨⟨(R u70 Z664 70),Z3789,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u32 (R u20 Z1393 20) 32),Z4150,(R u32 (R u20 Z1393 20) 32),(R u32 (R u20 Z1393 20) 32)⟩,(R u57 Z2074 57),Z2813⟩,⟨⟨(R u20 Z847 20),Z3917,(R u20 Z847 20),(R u20 Z847 20)⟩,(R Z1531 u96 96),Z2317,Z3085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3205 u122 122) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z903 20),Z3937,(R u20 Z903 20),(R u20 Z903 20)⟩,Z1572,Z2351⟩,⟨⟨Z368,Z3390,Z368,Z368⟩,⟨(R u7 Z1120 7),Z4009,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1760,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z567,Z3633,Z567,Z567⟩,⟨Z1309,Z4106,Z1309,Z1309⟩,(R u70 Z1944 70),Z2758⟩,⟨⟨Z709,Z3835,Z709,Z709⟩,(R Z1454 u61 61),(R (R (R Z2167 u105 105) u108 108) u122 122),(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3245,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u20 Z973 20) u52 52),Z3957,(R (R u20 Z973 20) u52 52),(R (R u20 Z973 20) u52 52)⟩,(R (R u32 Z1610 32) u64 64),Z2385⟩,⟨⟨Z424,Z3467,Z424,Z424⟩,⟨(R u71 Z1156 71),Z4027,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1831,(R Z2593 u122 122)⟩,⟨⟨Z599,Z3710,Z599,Z599⟩,⟨Z1354,Z4122,Z1354,Z1354⟩,(R u7 Z1978 7),Z2781⟩,⟨⟨(R u32 Z751 32),Z3874,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1481,(R u44 Z2229 44),Z2892⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3313 u96 96) u112 112),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1037,Z3973,Z1037,Z1037⟩,(R u65 Z1679 65),(R (R Z2430 u107 107) u112 112)⟩,⟨⟨Z463,Z3531,Z463,Z463⟩,⟨(R u57 Z1225 57),Z4060,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1866,(R (R Z2697 u84 84) u115 115)⟩,⟨⟨(R Z631 u69 69),Z3759,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1379,Z4138,Z1379,Z1379⟩,Z2028,Z2801⟩,⟨⟨(R u1 Z811 1),Z3901,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1500,Z2280,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3339,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1077 6),Z3993,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1725,(R u57 Z2496 57)⟩,⟨⟨Z503,Z3593,Z503,Z503⟩,⟨(R u121 Z1261 121),Z4078,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1904 u69 69),Z2733⟩,⟨⟨(R u70 Z673 70),Z3803,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1411,(R Z4154 u115 115),Z1411,Z1411⟩,(R u57 Z2081 57),Z2819⟩,⟨⟨(R u20 Z856 20),Z3921,(R u20 Z856 20),(R u20 Z856 20)⟩,(R u32 Z1536 32),(R (R Z2327 u105 105) u125 125),(R Z3100 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3210 u122 122),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z913,Z3941,Z913,Z913⟩,Z1578,Z2363⟩,⟨⟨(R u1 Z379 1),Z3412,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1127 7),Z4013,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1796 u107 107) u115 115),Z2570⟩,⟨⟨(R Z577 u108 108),Z3645,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R Z1319 u122 122),Z4110,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1950 70),Z2762⟩,⟨⟨(R u71 Z721 71),Z3841,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1459,(R u44 Z2175 44),Z2862⟩⟩,⟨⟨⟨Z141,Z3255,Z141,Z141⟩,⟨(R (R u20 Z977 20) u52 52),Z3961,(R (R u20 Z977 20) u52 52),(R (R u20 Z977 20) u52 52)⟩,Z1640,Z2392⟩,⟨⟨Z437,Z3500,Z437,Z437⟩,⟨(R u20 Z1170 20),Z4031,(R u20 Z1170 20),(R u20 Z1170 20)⟩,Z1838,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z609,Z3721,Z609,Z609⟩,⟨Z1358,(R (R Z4126 u107 107) u115 115),Z1358,Z1358⟩,(R u71 Z1994 71),Z2785⟩,⟨⟨Z766,Z3878,Z766,Z766⟩,(R u32 Z1485 32),(R u44 Z2233 44),Z2899⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3317,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1045,Z3977,Z1045,Z1045⟩,Z1693,Z2437⟩,⟨⟨Z472,Z3564,Z472,Z472⟩,⟨(R u57 Z1232 57),Z4065,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1880,Z2704⟩,⟨⟨(R u6 Z641 6),Z3775,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u20 Z1383 20),(R Z4142 u112 112),(R u20 Z1383 20),(R u20 Z1383 20)⟩,Z2049,Z2805⟩,⟨⟨(R u65 Z828 65),Z3907,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1514,(R Z2297 u61 61),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3353,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1091 70),Z3997,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1733,(R u57 Z2503 57)⟩,⟨⟨(R Z524 u107 107),Z3603,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨Z1274,(R Z4082 u112 112),Z1274,Z1274⟩,(R u6 Z1914 6),Z2742⟩,⟨⟨(R u70 Z679 70),Z3811,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R Z1426 u84 84) u96 96),Z4158,(R (R Z1426 u84 84) u96 96),(R (R Z1426 u84 84) u96 96)⟩,(R u44 Z2118 44),Z2824⟩,⟨⟨Z870,Z3925,Z870,Z870⟩,(R u32 Z1540 32),Z2331,Z3158⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2465411 ok2465411)
