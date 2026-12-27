import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s2267137 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3408255) (lf 286739) (lf 286739)) (lf 12819243183) (lf 1513254010252525640) (lf 130307900350637)) (node (node (lf 118208171548823) (lf 138552693194836) (lf 118208171548823) (lf 118208171548823)) (lf 105015911276699) (lf 136903761928345) (lf 25233924200)) (node (lf 14966595743) (lf 55530505183301) (lf 6376005665) (lf 3383707)) (node (lf 57727649128457) (lf 8560262142083443769540) (lf 1908841) (lf 3375445))) (node (node (node (lf 1417373) (lf 139648178307096) (lf 1417373) (lf 1417373)) (lf 11879686313) (lf 14295916739) (lf 69826438324271)) (node (node (lf 6789122479188201341064) (lf 138553766936676) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 139100906021021) (lf 122610245066907) (lf 25502392380)) (node (lf 1335331) (lf 1026937276696404162) (lf 15369789635) (lf 3195157)) (node (lf 1400875) (lf 129206509461699) (lf 15638257865) (lf 3375457))) (node (node (node (lf 5570224147) (lf 1753174) (lf 5570224147) (lf 5570224147)) (lf 12819259559) (lf 119311307415701) (lf 140203773485263)) (node (lf 120409073885339) (lf 140200551866527) (lf 995415378645057692) (lf 210015244501054)) (node (lf 8338730055520019054755) (lf 127007486189767) (lf 128108474425509) (lf 3326247)) (node (lf 1053944579064430763) (lf 14027432133) (lf 59930565173323) (lf 3391851))) (node (node (node (lf 1243039678521843730) (lf 138550948364346) (lf 1243039678521843730) (lf 1243039678521843730)) (lf 136901614182553) (lf 122609976631447) (lf 17248886993)) (node (lf 12684861595) (lf 5570617411) (lf 69825364451407) (lf 141304291885304)) (node (lf 1324083581899038754) (lf 12101532530700077023300) (lf 13208337187768711561254) (lf 3522881)) (node (lf 11879686309) (lf 7449731143) (lf 1941613) (lf 3424633)))) (node (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (lf 16040452267) (lf 114912791199944) (lf 15906676941)) (node (node (lf 14429642899) (lf 126458199326806) (lf 14429642899) (lf 14429642899)) (lf 855787295844155546) (lf 1117012018828214424) (lf 206716307046456)) (node (lf 12819095703) (lf 11953940561512800755778) (lf 193520355377184) (lf 3178765)) (node (lf 97318121824421) (lf 8560262142083443753096) (lf 66527500755017) (lf 3490133))) (node (node (node (lf 647199) (lf 116559507521576) (lf 647199) (lf 647199)) (lf 3959840787) (lf 14430134419) (lf 13503584176538449985582)) (node (node (lf 7969822190145161560200) (lf 138553901154406) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 138551150084252) (lf 999920078253867162) (lf 141304224653501)) (node (lf 2886000675) (lf 47833655337027) (lf 15504007331) (lf 3211543)) (node (lf 96218878664867) (lf 1053955576194228418) (lf 128108608430249) (lf 3514795))) (node (node (node (lf 12013707411) (lf 1917034) (lf 12013707411) (lf 12013707411)) (lf 104465954128022) (lf 990910679573217428) (lf 9372022478413690945710)) (node (lf 120409073868947) (lf 4228358201) (lf 1826911) (lf 141304358887615)) (node (lf 1315075283132653602) (lf 127008023044291) (lf 130307497435301) (lf 3457325)) (node (lf 3020251173) (lf 15906480325) (lf 13355938164155175485482) (lf 3244399))) (node (node (node (lf 117108525703317) (lf 125357748158536) (lf 117108525703317) (lf 117108525703317)) (lf 34638576115739) (lf 972895731106496662) (lf 1071986469257216176)) (node (lf 12684861589) (lf 14161584323) (lf 122610245099727) (lf 3219847)) (node (lf 11745435815) (lf 119310502125765) (lf 128108608643239) (lf 3342661)) (node (lf 15906218149) (lf 14966989007) (lf 68726792478797) (lf 3539321)))) (node (node (node (node (lf 40134926082057) (lf 109961363914776) (lf 40134926082057) (lf 40134926082057)) (lf 8781505959783715651750) (lf 5704933443) (lf 139104127590605)) (node (node (lf 18143619768341) (lf 139652339056726) (lf 18143619768341) (lf 18143619768341)) (lf 4094124077) (lf 1558295504352788506) (lf 136904835801273)) (node (lf 1318945) (lf 125907840311491) (lf 7181475939) (lf 3326221)) (node (lf 128105521160359) (lf 58829979607107) (lf 66527500738601) (lf 3473751))) (node (node (node (lf 1695919) (lf 126455112319016) (lf 1695919) (lf 1695919)) (lf 1466515) (lf 1744981) (lf 16040943791)) (node (node (lf 50031738707987) (lf 139653681234026) (lf 50031738707987) (lf 50031738707987)) (lf 8523341871) (lf 121510733455565) (lf 140754468831420)) (node (lf 11476967587) (lf 56630687899719) (lf 1876069) (lf 3490073)) (node (lf 129204227498147) (lf 7315497035) (lf 136904835899593) (lf 3457381))) (node (node (node (lf 12013756563) (lf 109963645616186) (lf 12013756563) (lf 12013756563)) (lf 1515577) (lf 1761367) (lf 17248936169)) (node (lf 1286173) (lf 4094107681) (lf 6376087583) (lf 140754603065534)) (node (lf 125905692598437) (lf 1035945575462789314) (lf 1062975421309026468) (lf 3309875)) (node (lf 4094009381) (lf 5436465227) (lf 131407411962027) (lf 3482023))) (node (node (node (lf 1237015) (lf 138551887888456) (lf 1237015) (lf 1237015)) (lf 11584834534455803985946) (lf 136903762043093) (lf 811091)) (node (lf 2214846487) (lf 15235342531) (lf 140202699612319) (lf 3293443)) (node (lf 127005338427555) (lf 114912455614601) (lf 131407143526567) (lf 3162443)) (node (lf 4228259887) (lf 16040714443) (lf 13429720636300764741676) (lf 3391869)))) (node (node (node (node (lf 13423018121) (lf 126454038577176) (lf 13423018121) (lf 13423018121)) (lf 3288703017) (lf 5839151123) (lf 69826438324327)) (node (node (lf 101715094462613) (lf 139652607492186) (lf 101715094462613) (lf 101715094462613)) (lf 68723570860061) (lf 122610379350171) (lf 136904768684216)) (node (lf 270361) (lf 125908377215173) (lf 6913024067) (lf 3260687)) (node (lf 8560081976655523119240) (lf 129206509478091) (lf 136904835916005) (lf 3391835))) (node (node (node (lf 1812111379) (lf 139649252048936) (lf 1812111379) (lf 1812111379)) (lf 12416606359) (lf 186922681532436) (lf 17114718415)) (node (lf 102815008792731) (lf 12819325103) (lf 139103053766813) (lf 2089087)) (node (lf 12013854883) (lf 12027736546106405347394) (lf 13134568226422340206628) (lf 3277083)) (node (lf 129205167055019) (lf 14027432139) (lf 15638012073) (lf 3408231))) (node (node (node (lf 46730922074131) (lf 125356808634426) (lf 46730922074131) (lf 46730922074131)) (lf 66524279021593) (lf 1540278906820018198) (lf 17248936113)) (node (lf 4093911069) (lf 1441184869865881632) (lf 8523603999) (lf 141304359002361)) (node (lf 125355869667493) (lf 44535120453641) (lf 61029942616135) (lf 3375425)) (node (lf 11879686315) (lf 5302214727) (lf 1071986469458690218) (lf 3506547))) (node (node (node (lf 87421443301523) (lf 125358553464916) (lf 87421443301523) (lf 87421443301523)) (lf 103916399648939) (lf 136903762043033) (lf 1859763)) (node (lf 6375596059) (lf 1613893) (lf 1004422578034032798) (lf 3449251)) (node (lf 1384489) (lf 119311039013061) (lf 1071984270166999206) (lf 3178833)) (node (lf 7449468967) (lf 8781650092566125297862) (lf 15906726093) (lf 3506557))))) (node (node (node (node (node (lf 548883) (lf 3441023) (lf 548883) (lf 548883)) (lf 16040468655) (lf 14027448525) (lf 139104127639757)) (node (node (lf 14429659287) (lf 139652204838996) (lf 14429659287) (lf 14429659287)) (lf 105015911211163) (lf 1117012018962530504) (lf 206716307046456)) (node (lf 10671579287) (lf 55531042054213) (lf 23623090256) (lf 3178761)) (node (lf 89464347826477860678582308) (lf 8560226109437932765320) (lf 66527500755045) (lf 3391829))) (node (node (node (lf 1679517) (lf 1376296) (lf 1679517) (lf 1679517)) (lf 97318457409704) (lf 14295916691) (lf 69826438291535)) (node (node (lf 7969714099905612644488) (lf 139653278580836) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916332482716) (lf 122610245001371) (lf 208915598770236)) (node (lf 2617548835) (lf 1026937276964839618) (lf 15369789603) (lf 3227925)) (node (lf 58827831877675) (lf 129207314800843) (lf 15638257833) (lf 3408225))) (node (node (node (lf 3422773267) (lf 1785946) (lf 3422773267) (lf 3422773267)) (lf 12819259543) (lf 121510330671253) (lf 140203773485231)) (node (lf 102815008776339) (lf 17114325167) (lf 1135028616763703452) (lf 1720444884026638398)) (node (lf 1351717) (lf 127008023060679) (lf 130307497681093) (lf 3457321)) (node (lf 1053944578930204834) (lf 14832771277) (lf 61030076801099) (lf 3457387))) (node (node (node (lf 86321931657363) (lf 139650460008506) (lf 86321931657363) (lf 86321931657363)) (lf 136351858360472) (lf 122609976533143) (lf 17248886961)) (node (lf 14832345243) (lf 6644392003) (lf 69825364451359) (lf 3162371)) (node (lf 96218610196643) (lf 12101532526851584983048) (lf 13208364209916567142438) (lf 3547567)) (node (lf 12685025453) (lf 7449862223) (lf 68726792478821) (lf 3449251)))) (node (node (node (node (lf 1597587) (lf 92369177608216) (lf 1597587) (lf 1597587)) (lf 12819226791) (lf 1728595) (lf 15906676909)) (node (node (lf 14429708439) (lf 128657222615126) (lf 14429708439) (lf 14429708439)) (lf 846779546229620890) (lf 1794139) (lf 141303956185305)) (node (lf 14966579351) (lf 117111478853827) (lf 23622975520) (lf 3195149)) (node (lf 101716168335525) (lf 1663051) (lf 66527500754985) (lf 3359063))) (node (node (node (lf 148439304618014) (lf 117659019165736) (lf 148439304618014) (lf 148439304618014)) (lf 1378133375235407890) (lf 14698569923) (lf 16040943847)) (node (node (lf 1269787) (lf 139653412798566) (lf 1269787) (lf 1269787)) (lf 1564735) (lf 999920078253801626) (lf 141304224522429)) (node (lf 3422871587) (lf 56629748359235) (lf 15772442819) (lf 3227927)) (node (lf 102816082665643) (lf 1679437) (lf 16712016101) (lf 3375461))) (node (node (node (lf 10403111059) (lf 2031736) (lf 10403111059) (lf 10403111059)) (lf 101167016493206) (lf 972894631594852500) (lf 17248936173)) (node (lf 837756402579759250) (lf 4228358177) (lf 6376087639) (lf 141304358756543)) (node (lf 95119098552483) (lf 127008023109831) (lf 1062977070778040516) (lf 3178801)) (node (lf 7315234859) (lf 15906611405) (lf 131407546245323) (lf 3285391))) (node (node (node (lf 85772108734610) (lf 126457259802696) (lf 85772108734610) (lf 85772108734610)) (lf 32439015923739) (lf 999917878962077846) (lf 1153052362329948336)) (node (lf 14832345237) (lf 15235326147) (lf 140202699612375) (lf 3227907)) (node (lf 127005338443943) (lf 128106595147973) (lf 131407277777095) (lf 3227975)) (node (lf 15906349229) (lf 16040730831) (lf 68726792478765) (lf 3187075)))) (node (node (node (node (lf 145140366901257) (lf 116558433779736) (lf 145140366901257) (lf 145140366901257)) (lf 1450033) (lf 5704933395) (lf 139104127590573)) (node (node (lf 18143619751945) (lf 125358956118106) (lf 18143619751945) (lf 18143619751945)) (lf 4094124061) (lf 12765570287405265141786) (lf 140754200363224)) (node (lf 270367) (lf 125908377182403) (lf 6778806339) (lf 3162383)) (node (lf 101716705222821) (lf 12175256455500821782594) (lf 57731139051561) (lf 3490135))) (node (node (node (lf 13825851550) (lf 128654135607336) (lf 13825851550) (lf 13825851550)) (lf 12550824099) (lf 46734814781461) (lf 17114718439)) (node (node (lf 10404224882845128286226) (lf 138555109113976) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8523341855) (lf 139103053766869) (lf 140754468700348)) (node (lf 12013838499) (lf 56630687883331) (lf 59930162520133) (lf 3522841)) (node (lf 129205167038635) (lf 5436448837) (lf 128108474212521) (lf 3506533))) (node (node (node (lf 14161240211) (lf 116560715481146) (lf 14161240211) (lf 14161240211)) (lf 3825541145) (lf 52232641470535) (lf 16040927441)) (node (lf 1946378261) (lf 1441185969646010416) (lf 8523604055) (lf 140754602934462)) (node (lf 94569275629730) (lf 1035945575865442498) (lf 1062977070777794724) (lf 3359035)) (node (lf 7315234853) (lf 5436465223) (lf 131407411765419) (lf 3359091))) (node (node (node (lf 47830836387863) (lf 139651399532616) (lf 47830836387863) (lf 47830836387863)) (lf 11584834533905444192282) (lf 119311441764505) (lf 679987)) (node (lf 4228128799) (lf 14161633475) (lf 140202699579599) (lf 3326211)) (node (lf 15503515811) (lf 128107668906183) (lf 127008828350631) (lf 3195211)) (node (lf 7449485359) (lf 14966972615) (lf 13429788191944845393964) (lf 3416479)))) (node (node (node (node (lf 13423149193) (lf 128653061865496) (lf 13423149193) (lf 13423149193)) (lf 1369121227842879528) (lf 102157552558725185994768402) (lf 61030076833871)) (node (node (lf 119307280507029) (lf 126459138850916) (lf 119307280507029) (lf 119307280507029)) (lf 8389107757) (lf 121510733439179) (lf 2072701)) (node (lf 10805821596) (lf 125908377247941) (lf 6913024035) (lf 3293455)) (node (lf 8560118005452542083208) (lf 129206375243971) (lf 128108608659657) (lf 3440987))) (node (node (node (lf 3422724115) (lf 1523770) (lf 3422724115) (lf 3422724115)) (lf 12819308711) (lf 119311307530389) (lf 17114718383)) (node (lf 120407194837147) (lf 12819325087) (lf 139103053717709) (lf 69826438225983)) (node (lf 15235080355) (lf 118210990497987) (lf 13134550210374361710628) (lf 3178789)) (node (lf 129205167022243) (lf 13758980293) (lf 136904835670185) (lf 3424615))) (node (node (node (lf 46731190509587) (lf 126456320278586) (lf 46731190509587) (lf 46731190509587)) (lf 12416524441) (lf 1540282755446259734) (lf 17248919785)) (node (lf 4093878293) (lf 4765294659) (lf 52232909938767) (lf 17249067261)) (node (lf 1368103) (lf 57729796874309) (lf 61029808365639) (lf 3408193)) (node (lf 11611234469) (lf 6375989323) (lf 1071986469458493610) (lf 3252619))) (node (node (node (lf 10268893331) (lf 126458065109076) (lf 10268893331) (lf 10268893331)) (lf 103916399648923) (lf 136903762026697) (lf 1728691)) (node (lf 4228112407) (lf 55530236715075) (lf 1144036915530088606) (lf 3482023)) (node (lf 26940786663461) (lf 128107132035269) (lf 1044962122311188646) (lf 3211601)) (node (lf 7449600047) (lf 1712209) (lf 15906726061) (lf 3539325))))) (node (node (node (node (node (lf 548899) (lf 3473791) (lf 548899) (lf 548899)) (lf 11745452199) (lf 14027448521) (lf 139104127639725)) (node (node (lf 10671546515) (lf 119861129461846) (lf 10671546515) (lf 10671546515)) (lf 855787295844221098) (lf 977398781112287384) (lf 25233924152)) (node (lf 12819095707) (lf 55531042086981) (lf 23623090208) (lf 3211529)) (node (lf 89464347826477860678582280) (lf 8560262138234951729288) (lf 57731273498697) (lf 3424597))) (node (node (node (lf 1679533) (lf 102265856147496) (lf 1679533) (lf 1679533)) (lf 1466419) (lf 14698602707) (lf 69826438291503)) (node (node (lf 7969822186296669536392) (lf 128658296356966) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 138551150198956) (lf 120410684874907) (lf 208915598770236)) (node (lf 2885984291) (lf 1026937276964864197) (lf 15772475619) (lf 3277077)) (node (lf 58827831861283) (lf 129207314768067) (lf 136904835915977) (lf 3440993))) (node (node (node (lf 10134659219) (lf 1867876) (lf 10134659219) (lf 10134659219)) (lf 12819161239) (lf 990910679573217476) (lf 140203773452495)) (node (lf 120407194820755) (lf 17114325151) (lf 1135028616763637916) (lf 1720444884026638398)) (node (lf 55528088969251) (lf 118211393151171) (lf 130307766132933) (lf 3195179)) (node (lf 1053944579064422562) (lf 15906513101) (lf 13355938164705535475786) (lf 3195245))) (node (node (node (lf 117108257235091) (lf 116561655005256) (lf 117108257235091) (lf 117108257235091)) (lf 1531963) (lf 999917878962176198) (lf 1153052362330144976)) (node (lf 10805813397) (lf 13356277955) (lf 69825364418639) (lf 3187075)) (node (lf 11342766243) (lf 12101532530700077006856) (lf 13208364209366475784230) (lf 3178821)) (node (lf 15906250925) (lf 14027448523) (lf 59930565189709) (lf 3473785)))) (node (node (node (node (lf 1597603) (lf 1245208) (lf 1597603) (lf 1597603)) (lf 16040452263) (lf 5839167571) (lf 16980484301)) (node (node (lf 963857191877664914) (lf 136353804124246) (lf 963857191877664914) (lf 963857191877664914)) (lf 855786745484361882) (lf 1558297154224275530) (lf 141303956185273)) (node (lf 14966841503) (lf 125907571876035) (lf 1859683) (lf 3244301)) (node (lf 128104447402149) (lf 58829979623499) (lf 57731273269289) (lf 3408215))) (node (node (node (lf 1433759) (lf 119858042454056) (lf 1433759) (lf 1433759)) (lf 1532083) (lf 14698569875) (lf 17114718443)) (node (node (lf 50031738724379) (lf 136355146301546) (lf 50031738724379) (lf 50031738724379)) (lf 4228341791) (lf 990912328639266970) (lf 139104127525053)) (node (lf 6644129827) (lf 47834058006599) (lf 15772442787) (lf 3277079)) (node (lf 129204361732267) (lf 5436448843) (lf 15638241481) (lf 3391845))) (node (node (node (lf 12013723795) (lf 2064508) (lf 12013723795) (lf 12013723795)) (lf 104465954029718) (lf 990909030104334484) (lf 16040960209)) (node (lf 981871590655615122) (lf 4228325409) (lf 6376087631) (lf 140203773386943)) (node (lf 125905424130211) (lf 963883583378350274) (lf 1062977070778040484) (lf 3195187)) (node (lf 3288703013) (lf 8707854109071898132676) (lf 130307900334283) (lf 3309935))) (node (node (node (lf 116558702747794) (lf 128656283091016) (lf 116558702747794) (lf 116558702747794)) (lf 11584834534455804051498) (lf 999917328870719638) (lf 1153052362061512880)) (node (lf 14832607389) (lf 13624729795) (lf 122610245099679) (lf 3252619)) (node (lf 15503532199) (lf 119311039013063) (lf 128108608413863) (lf 3342663)) (node (lf 8707709976289488486564) (lf 13893198023) (lf 68726792429645) (lf 3219847)))) (node (node (node (node (lf 110512261243017) (lf 117657945423896) (lf 110512261243017) (lf 110512261243017)) (lf 26941189365801) (lf 6107619411) (lf 9298226494919463764140)) (node (node (lf 10330428900450345598984) (lf 136354072559706) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 8389107771) (lf 122610379350227) (lf 140754200363192)) (node (lf 2214830105) (lf 117111747322053) (lf 6778806307) (lf 3211535)) (node (lf 97318121808009) (lf 12175328513094859710530) (lf 66527500509225) (lf 3539287))) (node (node (node (lf 1204243) (lf 136350717116456) (lf 1204243) (lf 1204243)) (lf 12550824083) (lf 186922681647172) (lf 16040911055)) (node (node (lf 10404368998033204142098) (lf 139654620758136) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 69823216705583) (lf 121510733455517) (lf 139104060407996)) (node (lf 15235063971) (lf 56630687948871) (lf 59930162274341) (lf 3162395)) (node (lf 102816082649251) (lf 7315529805) (lf 16712016073) (lf 3539301))) (node (node (node (lf 7748434236364146507923) (lf 117660227125306) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8120639529) (lf 1540282755446358086) (lf 16040927409)) (node (lf 4093878299) (lf 1441185969646010400) (lf 6376054815) (lf 1153061708313116862)) (node (lf 125355601207458) (lf 1646665) (lf 1892455) (lf 3391803)) (node (lf 7315365933) (lf 6376005711) (lf 129207851638955) (lf 3391859))) (node (node (node (lf 1252017190694215698) (lf 117661971955796) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 105016045559979) (lf 136903762043081) (lf 203416228479026)) (node (lf 6375612447) (lf 15235375299) (lf 140202699579551) (lf 3350935)) (node (lf 15503581351) (lf 119310502125705) (lf 131407143297191) (lf 3244363)) (node (lf 3154468903) (lf 16040714439) (lf 15906726117) (lf 3441021)))) (node (node (node (node (lf 630813) (lf 136349643374616) (lf 630813) (lf 630813)) (lf 11879702701) (lf 14430150867) (lf 61030076833839)) (node (node (lf 119309428007063) (lf 128658162139236) (lf 119309428007063) (lf 119309428007063)) (lf 8389107741) (lf 121510733439131) (lf 25502392428)) (node (lf 10805821592) (lf 954875284611965122) (lf 15504023779) (lf 3326223)) (node (lf 8560118009301034123400) (lf 129207314784459) (lf 128108608659625) (lf 3490139))) (node (node (node (lf 1812127763) (lf 1638472) (lf 1812127763) (lf 1812127763)) (lf 12819308695) (lf 121510599237829) (lf 140203773485287)) (node (lf 102814874558611) (lf 17114325179) (lf 139103053717661) (lf 210015244632158)) (node (lf 12013887651) (lf 127007083520195) (lf 130307766132963) (lf 3227943)) (node (lf 837765199746654370) (lf 14832738507) (lf 9150634525732254580904) (lf 3457383))) (node (node (node (lf 46731190542357) (lf 128655343566906) (lf 46731190542357) (lf 46731190542357)) (lf 16711622825) (lf 122610110881991) (lf 17248919761)) (node (lf 10805813403) (lf 5033730115) (lf 69825364451415) (lf 17249067257)) (node (lf 56627600613411) (lf 44535120437257) (lf 13208364209916567371846) (lf 3440961)) (node (lf 12684992683) (lf 7449731147) (lf 1062978719843958954) (lf 3375481))) (node (node (node (lf 118207768879251) (lf 128657088397396) (lf 118207768879251) (lf 118207768879251)) (lf 103916399583387) (lf 119311307448473) (lf 15168323762)) (node (lf 6375858207) (lf 46734412128323) (lf 1144036915530023070) (lf 3514795)) (node (lf 22542605918217) (lf 128107668906181) (lf 1071984270166769830) (lf 3342673)) (node (lf 11879702699) (lf 5436465225) (lf 139104127639781) (lf 3359103))))) (node (node (node (node (node (lf 141841429446674) (lf 3506559) (lf 141841429446674) (lf 141841429446674)) (lf 12819226795) (lf 14027432137) (lf 16980484325)) (node (node (lf 118208171532435) (lf 125358687682646) (lf 118208171532435) (lf 118208171532435)) (lf 855787295844221082) (lf 1117012018962432152) (lf 206716307046456)) (node (lf 14966579355) (lf 11953868503918762827842) (lf 193520355377184) (lf 3227913)) (node (lf 89464347826477860678565896) (lf 8560262142083443769480) (lf 57731273498665) (lf 3473749))) (node (node (node (lf 13691617436) (lf 109962437656616) (lf 13691617436) (lf 13691617436)) (lf 3959840803) (lf 14430134467) (lf 13503516619794991923246)) (node (node (lf 7969822190145161576584) (lf 136354877866086) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 138551150198940) (lf 999920078253867210) (lf 141304224653533)) (node (lf 3422855203) (lf 1630279) (lf 15504007363) (lf 3326229)) (node (lf 10994520702001000833058) (lf 981897982156300482) (lf 136904835915945) (lf 3490145))) (node (node (node (lf 10403094675) (lf 1884262) (lf 10403094675) (lf 10403094675)) (lf 104465954128038) (lf 8117540287063797563540) (lf 140203773452463)) (node (lf 120409073901723) (lf 1144019321196232862) (lf 1135028616360984732) (lf 141304358887647)) (node (lf 55528357437477) (lf 127007486173379) (lf 128108474179749) (lf 3309867)) (node (lf 1417261) (lf 14832738501) (lf 13355938164705535475754) (lf 3342701))) (node (node (node (lf 117108525670547) (lf 117661166649416) (lf 117108525670547) (lf 117108525670547)) (lf 33539064487963) (lf 999917878962176150) (lf 1153052362330144944)) (node (lf 14832378013) (lf 13624713411) (lf 69825364418591) (lf 3195139)) (node (lf 127004935774371) (lf 114912455614661) (lf 128108608643271) (lf 3195205)) (node (lf 12684992677) (lf 14027448519) (lf 59930565189677) (lf 3506553)))) (node (node (node (node (lf 13020446866) (lf 102264782405656) (lf 13020446866) (lf 13020446866)) (lf 16040583343) (lf 6107603027) (lf 16980484269)) (node (node (lf 1253401) (lf 138552827412566) (lf 1253401) (lf 1253401)) (lf 1548349) (lf 1558297154224275482) (lf 141303956054201)) (node (lf 8191210140627843104918) (lf 117111747289283) (lf 6913040483) (lf 3260685)) (node (lf 101716705222823) (lf 58829979639883) (lf 66527500738633) (lf 3424599))) (node (node (node (lf 1695903) (lf 125355600674856) (lf 1695903) (lf 1695903)) (lf 1466531) (lf 8043744303020015894674) (lf 16040943823)) (node (node (lf 50031738740763) (lf 138554169589866) (lf 50031738740763) (lf 50031738740763)) (lf 8523341883) (lf 999919527894007962) (lf 140754468831452)) (node (lf 11208532131) (lf 56630151028807) (lf 8634112179769926238370) (lf 3424537)) (node (lf 102815948431523) (lf 5167996997) (lf 15638241449) (lf 3424613))) (node (node (node (lf 14161207443) (lf 2080894) (lf 14161207443) (lf 14161207443)) (lf 104465551376534) (lf 990910679573102740) (lf 16040960177)) (node (lf 981886983818403986) (lf 4228259873) (lf 8523604059) (lf 140754603065566)) (node (lf 125905692565667) (lf 1035941177416278210) (lf 1044961022799544484) (lf 3277107)) (node (lf 7315267629) (lf 1695823) (lf 130307900334251) (lf 3342703))) (node (node (node (lf 116558702772373) (lf 136352864600136) (lf 116558702772373) (lf 116558702772373)) (lf 11584834534455804051482) (lf 119311441764553) (lf 1153051262549885104)) (node (lf 8117414157133615939732) (lf 14161600707) (lf 140202699612367) (lf 3260675)) (node (lf 11745419427) (lf 128107132035271) (lf 131407143526599) (lf 3457353)) (node (lf 1433647) (lf 14966972619) (lf 68726792429613) (lf 3375485)))) (node (node (node (node (lf 11275534473) (lf 125354526933016) (lf 11275534473) (lf 11275534473)) (lf 3288719401) (lf 5839151171) (lf 1957999)) (node (node (lf 10330428900450345582600) (lf 138553095848026) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 68723570860077) (lf 122610379350219) (lf 140754200232120)) (node (lf 270365) (lf 125907840344261) (lf 7181492323) (lf 3244303)) (node (lf 8560118009301034123428) (lf 120410416455883) (lf 15638257893) (lf 3359067))) (node (node (node (lf 1543675923) (lf 138549740404776) (lf 1543675923) (lf 1543675923)) (lf 12416606375) (lf 186922681647124) (lf 16040911023)) (node (node (lf 87421711769747) (lf 139654889193596) (lf 87421711769747) (lf 87421711769747)) (lf 69823216705567) (lf 139103053766861) (lf 1153060608667254972)) (node (lf 11476983971) (lf 12027664488512367419458) (lf 13134568226422340206660) (lf 3195163)) (node (lf 129204361715875) (lf 7315497029) (lf 16712016041) (lf 3359079))) (node (node (node (lf 1220629) (lf 119859250413626) (lf 1220629) (lf 1220629)) (lf 8120639513) (lf 1540282755446358038) (lf 17248936145)) (node (lf 2214830101) (lf 1441185969377509408) (lf 8523604047) (lf 140203706269886)) (node (lf 125355869642914) (lf 44535120453701) (lf 57731273482311) (lf 3350935)) (node (lf 90673421238059478307651620) (lf 7449747535) (lf 1071986469458690250) (lf 3424627))) (node (node (node (lf 1252047977422446610) (lf 119860995244116) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 105016045559963) (lf 119311441666201) (lf 1859795)) (node (lf 4228112411) (lf 8338874188302428700867) (lf 1144036915530088654) (lf 3416479)) (node (lf 1035923583082487970) (lf 128106595147913) (lf 1071984270166999238) (lf 3342667)) (node (lf 4228243495) (lf 16040845519) (lf 16980484331) (lf 3473789)))) (node (node (node (node (lf 147339658756124) (lf 138548666662936) (lf 147339658756124) (lf 147339658756124)) (lf 11879702697) (lf 14698586323) (lf 69826438324303)) (node (node (lf 119309428007061) (lf 136354743648356) (lf 119309428007061) (lf 119309428007061)) (lf 139100906021037) (lf 121510733373595) (lf 208915598770236)) (node (lf 10805805208) (lf 1026932878649893058) (lf 15772459235) (lf 3178773)) (node (lf 8560118009301034107016) (lf 120410416439491) (lf 16712016103) (lf 3318163))) (node (node (node (lf 3422740499) (lf 1736788) (lf 3422740499) (lf 3422740499)) (lf 12416508055) (lf 121510599237781) (lf 131407411994799)) (node (lf 120407060603027) (lf 140200551866543) (lf 1135028616763703500) (lf 210015244632126)) (node (lf 15235113123) (lf 118211393167559) (lf 128108474425541) (lf 3309863)) (node (lf 1053937981860438178) (lf 15906480331) (lf 1925227) (lf 3359083))) (node (node (node (lf 1243008891927830546) (lf 136351925076026) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 16711622809) (lf 122610110881943) (lf 17248919729)) (node (lf 10537361557) (lf 5033746499) (lf 52232909938719) (lf 17249050873)) (node (lf 56628003282983) (lf 57729796874249) (lf 13208364209916567371814) (lf 3506497)) (node (lf 15906218155) (lf 6375989319) (lf 1071985919098699946) (lf 3408249))) (node (node (node (lf 10671562903) (lf 136353669906516) (lf 10671562903) (lf 10671562903)) (lf 105015911276715) (lf 136903762026649) (lf 2039929)) (node (lf 12819112095) (lf 55531042021443) (lf 1144036915261587614) (lf 3547567)) (node (lf 26940786647049) (lf 128106595131529) (lf 1071983720075411622) (lf 3227987)) (node (lf 11879702695) (lf 5436448841) (lf 130307900350669) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p2267137 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c643e5872d00e91ff649587fc9527181c46f4a918f161ffc3d08a66951f046428287e10d111e9e3d487a6919b10744664a358016032451a4a8d8c5a1b5a545c9130b8d2a264b586a48ad7152c2b582f695072a0c2824a878b121a02542c2bd0da12a0e4e087a0950316043404a7f93a21a8253ec9d10d7929ee370866a94f314143508a7792d21e8a53ac5170ab929ce1168284948f0c9c523495f8106257a538c2cb0a0929be52d867c94db17441464a6b8bc214da534c4750d31299e08c850494cb200c531c7e30f75298629285d694bf020c0534a5d8c0e153252dc009001614ba52cc78d0fe61f52474c40d06620c0c22a88e90869295e15e828c94ab147433e4a5384ae0464342898f8a0a1f864c787e094a30a3c3504a4f93821f72526c0a3047a02a2525c6170cd129262068434948f185c2ae4a458c2e1af2521c2ab0d81290612e824a947f163c4f38926918f103421b47f1918e1a1237bc6f70fe21a7251ec9e70a71230e33a88c30d0d28ee0b9857e947305cc2bd4a3784ae1a1251ac3a9095d28ce157895c94630abc517c11905a928b6297867c8ec3202416a86ff8dfe1d82515c331145318642ae4a2789a61af2462c8c50f5d28962c18680944718642af4301860214da17dc2fb06520d8a510c5e30d3d287e208841311a9287628885e5060a14da475c6df0d5d1b9e3f686e68dd31ba417f88ea8e7b045c38ac71500551bb601587170dda1cf40b04a1b8b92171c1d883929433178c34e47018e021f7434047098e12007a463c8c70fc1285e2c783030a6d1b9617c83828dc71b943714a1586621152509c7e70dfa10da37cc7f50df21f843424a11860614dc507c8c70f5d25d62128974941b00ac313871b0f3e1f32505c1a3034a123c24680ad016228261c8838d11a91dc63f58770854f0b9c1dd8322854b0a9c01082a4940f107c2544a058d661ac425e88d29407143c28888a70c5622b2500c16d033927fe1e283c10a9527f631b81710af127ee48483a693bf0d2c4ef49f9878e0c724fbc3c7064527d631b866c93e714742a749f193e221ac2c9883093e316142c3882693df119c1b6846c91cf12e447349ed8c72101433649eb868215da4afc47312bd27a62d0857893cf23ec34049e58fbe1a024f1c1650495278640189870d011dbe3e8876e93bf18d42bb49dd8bc2152a4edc94d0fbd27660f3802693af14942bb49d582b6092a4e9c7010f1611524e8c9470fdd273e23c8698939b18b448749cb8e021ff44cb49c98b6a1a624e3c4d3132e2716498845493871f8c3c749c18ffe1e2a4dfc9290f5526f6198855c9377107c33e49b98a3e19f238ec0c900a90f5e1ea83d68deb00ac37a871c936f265c4dac7fd0e021e8428249b38cf217624d8c0c9095d1e0e3c187f30f4526be172834e935b188c35e49ab81920a324d4c609004d269e4a387aa934b09742db869893470c642a548d38c1a234a4d0c22d050d267e287855c933b143c2b0499b82da15e24ccc22d057a0a1a4cbc4d30d81265627986450d9d264e1a1857692a31b444a886d29323082c019498f8df21e924c6c50907af0f5c35e47ad8fe61eb2398c7a90e61262e2da86928acb18642b24989862a11124c3c6f90fc11cd63f58734930b1f843f1875c93071b041f186be8e6f1fb439b498192921b024bfc45507c21af24bec7010ffa1b024bdc22d049125e63f287bd0abd25de2d586928e870a5435046fb8df61d0a4bac4e9074612ba4b9c613004d25c631986d092df0d24236496d8d4225ae3ef89698fe61fc24b3c6f70fe21a824b2c4710d31258e238869692c3167c349495f883a11a24aec4cf0d81256e290855092b313b423649578e021ff435f4955874a12ba4a9c6330d9d254627a894f8c7600ca3c4c7df0d091bf637e8788929b1fcc3c1494b8d7e25263ee89478ffe1ff24a2c55d128724a43ee494189d611b249fc7fd0e021f74342493d8fb61cf23a9c7010ea524ee2d086330af924e61a1892c926f17f43584935866a11541f1855c9267115436289318f1e1f8c401476b8fb61daa497c5170ce9136e20a84db066a1152496c41d08de11a2495c7010fba1a1a494c7ff0f6d249e181853a924b143c29c4909877a2422491c41d08e2119a490c54f0a9a0f243058026923f153c2a683c9063924761fa89109237191c1fa8032923306ec2ef49178c56177a48ac5110bc61712489c7ef0f7f1ffc3df4911841e00ca487c6dd0d9d243628885c8921706d41464909877e1aba483c67b04f612a2482c1ab0511240e36d86d29203148c33e48ff8db623f631c86ce91f71eb43f987de8f7b1f443de48cb9196001a47cc2c109ea1b5a47bc6db0da123d6076828691e70a1c08684a891e3032425447b18df61ec2477c303086923a6474878a91db149433e48eb8dce001a474c7010f01239e25b802691cb0a8430148e38bb2177c0f588e1877e009a46fc6db0d6123762fb86b491b718b42ec48d98db61aba38ac7150e17007c374870a8dc71b8c00348d78a560e942ee48d5800e007c37187eb0e111816302871291a7183c01346058fd61de2301c6050c06009a468c3a309de129a467c679117523361a18464919700ac37387ed0e29232638a802a918f1a74462c6f90fe9230e3e987ff0fb9230617582e70bad22fe12d80a6917b020c23448bb82da15ea45cc573049d) (q (ReplayFast.packedGroup 6 0x1e343d1845508ae140c28283d301e22e4c3c087870dfa1d44247848d015a02c416f83ad0cea089c133826b0dce1bac46487750e1a0e5410a814703ad2e562878511108e18f44244b93886e10d40488303101a20f424087d30d2d2e4612f8696971b2e3441d40d78ec610dc24684350a0a035c01b82df075e0c0c5c58822971b20fc44c884110862114206884f10461b044018801100e1e144e187630f4e10d4463845508ae12342828303060a0bfc06b80371715282e3698b8c8f7f1d443df8a0b0b8d2e365c6883a83af179c0eb4b8f84be1a525c6c899109e20fc4118845108621042078b8d129a1d8c21a848f091a0c0c18282ff015e02b40588b8b08aa1d3440386c10d7a0ad413483dd11921dfc28a86e697171eb41ec8b8f0efe089c3758b8b0eea1c342c383950bce1d5a5c7c50f0a2a2e2a5c6c80116b12e2e1ec8339000e1db25c4c3950dd61dd25c3c4cb10a92e1642184cb10812e0e3ef8b8196f61a1243bc877099621d25bfc7df0fce25343b1877f0f4e10dc247848d0a261454281803907a2232a5bec41508ad2dee12a88229133226426784d31109226644884cb11312de60d685da96ef112c172846896eb13cc5b9c4f500652dc61f483f3070d2dbe00782f108d1238e0dd88e296db0de41be866896d70824106814096d305c42bf4b6783762cd42ec4b65966a175a5b1c03107de2d862ef879d03792d7e2d0857696bb16445474b5b87e60fbc17b4a238a2e288a5acc2af0d812d4e5a98b579162178c4514b55820e032a5a9c8b1169a228a5a8cad3169f178c29b4b4d8a2214da27dc02d09fd13de27d802f09ed2bc6328865b0bad1ffe210852b0cf91fce085808c8fdb149c2bb47e38fb6131422247db889603ac22247d98046032a3ebc5510f2f04c43cb47d384be20323e8c5a50d311f2e1178231001d1f161d282f68f5311ec3cfc5b10d311e762eb81df0bbd1e6608c825305b11e5e0ed81528eaf051c492401f8eae007a003c757000d1d063ab87408e4f1d5c393402b8f3e00aa378c79f0de11c3e3e5870e8de71f2c37946ef8f961bba20dc7db08351bae3ed86ea8e571f6c39547238fb61c8a383c7db0e0d1c663f687188f271fb43e247738fda1dca3a2c7ed0e891c863f687208e931f8c3a4477f8fe62bc23b1c7f30f311d563f987548e371ffc38d47518ffe1e5a399c7630e651d3e3d4879c8e9b1ea43c941d78fa2075a33ac7d90ce91d263eb86748e371f4c33a441b8efe106a115c74f04551c663a6822a8e231d4411541d78e92075a015c71b00551c3e38c802a803f1c4400f470d8e1a007a379c70f003d001e37980068de31bc400346ef8dde001a375c6eb000d24662968918937f143c4df456b8a4e15aa537c05114dd28d62168a3495df143c5774b4b8c0e21122b2c5170ac92c062cd8b00961308bc58449fd8a5227f248bc525122d29a62d88a68963f076c58f4acf87762b3a5a4c22d16152d1e07684c7168b00941544b438746129a497c34b0afd1f563f987d5125d2d0646986b0967f0e8c2eb4b3d87ee0fa433643eb8cce0fac3374b3b87460fe23e1c7d10f852a265448684815300540544b39927e289a3e0c7f30f812cde0838286966b17e42fd8026966706cc14247138e2600aa598c1df037d2cbe1e3855094eb0cc453a4b2d89b21b02595c4dd1653105422a4b278ce214da592c6a112d21e32591c50f10f11b9e373800696430c9c35e84c908d926ce4d982848ef71dec3b3c7ed0ecd2c7e0988156827304e409b8284963b186435e4b1b88021816302802a9633133c5544b1783760a1258ac5bb0d312c4e27586d69623109433e411182221422587c41510ed2c3618b854a91c70a3414280e111c526a630589a894df014c5374b0b82da091a3ddc7e30f76157a584c173049d2c1e20f84b30d66281c582c4a703d603844848026960712cc28284cb10852c0628e83410af5293e2c483310d02293c22d4aff8fea1e9455c86a0947314a451c4afd869a0f9c1fa866895f70aec48e4af9897a12ec0134af7899e294a57ac023004a0a8a579c10d058d2bbe2c1868312861582572c29510b90f161e2840892a32b9436e895105862bba578c7d50ce92bbe5728aea95db05342a64aeb858a00ca574c63b15cf0afc3684ad18b6e2b42572c4f311fd2b8e31d8ae185861b42477c40f11dd262e23a898a95bf16ac2a94add8d5e19bc0768adb83c60a8a56cc41d08e2112256bc10908d92b5627a82c50da50bce25484ab05e60ea2569c50f0a2222923f5c0e109591c4e3f5871295a3097434a4acf85ce0ea24dfc55d137e14da52cc0e911a51e2e33a8a5908a91c06380878a959b1b643674acb8dba1a4a564c5e10d392b1e0ad8560958b126c33e4ac38c5615da3c2c7e30f092b0631e86ce957f08b433e47af8fc61eba397c7e30e5d2ade55b8804957b17542574abb8b561a62466c46f11992ae606c8504956f1ef42ae4ab58dae09042bc4ab38baa0a32558c23101952abe08c850a955b1b6c4a94aab866224ae22a855d0f7a1e423dbc92b0f6d25264a486bc8ffb1ff43604aa993c21af2553ca650d791e3e34e87f50fc61e3c22a4aa592d61a0a551c28f12d92a8634089db93b610d254fc5ad13452a7620e846495370abc35f442f801200342174a998a2214e238bc717005525164a28680952f165c2a54a958056) (ReplayFast.packedGroup 6 0x20f435885b515b91d6626484d31082109413484b911ce2ecc40681190f9a1d643af89568f9b0b541478b408ebf185c30786b1051e078c16a875f0f4e2e9c28546e98b26161c41e884713162584420848109a6265c40688070d5b04643d38504810309940408253101a2e3c5d9884109a610344cb8b031389020630980810d82201c3d386070b562eaa040c61315ea0a3c26484d31082109413488e70d5a078c040880d02320b543ac89470d7e185c5de40818c26109413488e703ce1ab425c847901022e7c349846507ea16644d7895b069d184e35986b10c26239a17ec84d1046099415782fd0b221a043ef87e50fba1fa44a686fb0ede251c37f86bf0d82265c1f184c909b221042128b7b00b205140a3805b042e0b5c2808361086704644064361960a020c41e846d06060c9c1b0405b8e2623245eb8a13086a0c1417f870900b61b9a02cc94d0f5a2f0c464802b0f9a2f1c5ee880d02320b5414982911782016421986e897bb2c1441e4bdb8b42264a582c47717590bf64228b7b0d0a1f744a386bf0d82265c30b84c9160a1ac43578af511ce07740f186670cd616b42cb8409108e0f9430c85db1091017638988c900ba2f5c509405d80ba016438482fd0dcd1ba6289871b0a76089c37445138a2a144c3734a99953221225ecc4d3160d2f5e20884130dcd2f5628f854c97a704dc0de4bd189922f3e212847917592e7e2408b9e979b10344484bcb89d200ca5e4c34b00652f1e2c987ad124e14442878626978b0c0c2c984350ce2249a5e1c1f303f2060a5e0c7130e120c1421c42fd88220bf421a4bbf87ae140a582c607110e10945828268977b16ac3334bb78a22222a5cfc5b10d252e6623a83888103109423c846708ca020403e80cb095e0fb417683a9001e180c5bfc52d03621762583c40d08ad2c1625c88d29213153c2a5812f173d170e28e85f50b851fae28e85c38b2e1532134c6b30d5e2c1425440d78c061ac2057c4b30d661abc0f5841f160e02bc2fe8611004e038407484ad089a02c61f78ace815f12cc35986af03d6107c58380af01d2009c48484ad008e2d52057c1eb083e12cc224844d08f60f2418f802705ce1faa048c09101ae213c41f8823109a210c058884b015e211413486810b02162c2ca8847107a14741a186071472153435881e702a509a641f8843081e133c3ef87dd0ec6251c247848d0d821af413486170efe2e642e18848815f103c26785910d021f7c3ee8763128e123c36080af056a09a45bf40b1907e210c26780b1108a2e2440387a70a0a16ac5db8694971328cc42140b1899e02c45ac8229044e103c4018801100e1e143b187a7086a123428182ff060a0c0c1e886e30ef21002058c4cf16b2103c4018801100e1e143a487630f4e10d428985150a22123c2468503060a02c41e88b889427284c3424bbb85ca11b2219c671086614ea5dcc3d107292ed620884130dc52ece23c8b9081af035c048884f104621144268843099e0abc36088090dfe2ecc2388697176a2ede08c87d2976b11c434b825105aa0a3c5024bb3909616443fec2af04aa1ff25d8c4710d252ebe20e8473175b020c23340d781ae213c26788429197057c0ae88ca81af035c4274bab95ba0fec2814ba9822e14125d3c3fb0cd52e7623984449293252434140d781ae2e725d2c70917470ffc2814ba18a9e152c5cfc1e902a527fe303866492ef27fc20442198106092206bc09108e225da048c0d704322134427809111322e76411884b16b2200c4c382550d09274e4e987dc97371e9c2814b998a3e17f42eb86af06af1ac44848b928123213c4208531113216ac5cc8849107e210c2068b5910062004403878513861d8c3d38437086a115422b848d091e140c282803705b60e34056835701220c2402f87270ed12e6628f85fd0d5e1ac42a583c7172703b4260421981ae2e4c10c4b978dfe20225c9cb93109d2e561fe8714972722644218841082a0abc4cb8803100e270c3d3845516061a4c23f8b8d94ce2032581c5990b62211c198883c9523145c30c877f10021af24e5c3f506990866427884b04322102249c5970aed068e1f3840881af211427b826501ae068c42688411132213c411884b1086164420a8a910d022c643ef87dd0ec61dfc4e08947044e08a422a84570d820f8407d82b504d21c5c24982df0dd51dd615b82b50e290f6633c824884332dec34282af13961f720d1c899034621020ebc0910a09068e4218b03109a0aac20a884f1046265c54888031002201440389c30e921d8c3d38455044e08a40eb86eb0eea1234281848f07b20eb4056870d03460e520ebc3330652211c33a883c8347051c14882190346075a5c5c47f17212c0e20a884f109a2a4415789971006201c4e187490f4e115c11280710492299c3e94acd8b3e211a548c4150a2614542888849055e265c40088070ec61e9c1358b0315f21234281848f022e071c1d68a0b816223523c3c59f0d2919d623d85a50d2509ae2fb86ae81af282c1558b8d10762e1406b4215910e132c44940d7842a211441f8841081a208c42588430b221a043ef87dd0fce25344e087a708aa035c22b4215842a2112003c309000e1da210ac83f1082210c2068823109a2b345ca8215129a1d8c3bf8437086a123c246822704520c0c18282ff015a1b8c5c5871f08aa2a4402f4215881a))) (q (q (ReplayFast.packedGroup 6 0x3641694c2787662922612c2790379308e0dc85d88a6725a4299869c984318ac5ed4533929a1dfc2998434983f18d42bc475d821a041c144473b82320b543ae8987146d05265da873b0291307633c82370d2215ea60dc2410afd1ab635687f8983301cc4654c17820a12ba60ac71b0fdd304e1f784ac9823040408d46a58bde0a6c35246158046008430a4c0f85de0f9c1a949d98d621abc2a680ed13b1303614f82a115f2009c1e486ae981703042564c0985ca0d4a603c28703ba0a32602c1f50252069a601c2bd05092b0e2928ac29757149c5d3c529001d2e961ef80fd1191066e0b6825d03352d8633c8b6096830c545fd44e189c226b2582c62b0af12bde23483f3135d2bbe18d8a969533138435e4973881e123a3fdc04500d51cae3f787510919189e1b582e5063d140653189c30a010b8e30889728523007c3be40818a3a0b8a02cc84f1046016404085950992133c269884310821d0c3fd86ff05222f3c4064595855e2a64360450186621574338845486c3167c34c429184a62e9a0f9c2990d4105fe1178baa825b1e9457f8ba48103016434d86e101010166040884d0dbe016202ec25302320b5a02cc84d109e208c42581f3107e01742ca86810fbe1f943ee87e70fd21bec3b789470f4e1bfc5bd82af0ffa260c35f89970992133c26c86171082210c212812d101a020c0bf846d108e0c9c30c88490bee0a44422830315de01640be83628523147c33e85d7045e08c40d2c3a5001d05fe264808308da0c9c1a481a5108a0c0c02c836106c614040bf82d6834b14740c0c7cb0cf904b6157811914620b5c1498291042e232438583ff0a1501764258b7b107a212c42786850fba251c02e880d055e1b044cb84c9099e21044218077884a2c1202ec84b109a07cc41f86850fd21bfc3f387310fba251c3f287bd0fbe1d544a6884f10460abc57b811914621b044c186bf132e0b5c149829109b2085c02e88c90dea1c5c0008005044e1cdc3b687cf0e5602d419b827300ee06940968129012a189c0c0856087a3146c0ae855e83e7212c5bd884b10460f445a088450b221a043f486ff0fce1cc43ee89470fca1bec1aa884f055e1ff44c186bf132e132426784d9156e210442184b3094e07cc4068473180311145ffc2e717fb0eec18f41f38862004408c8a3103e6025c04a8293119200dc39080609683212c41183d1108a164441e884f10461ff426484cf09a62adc4218841096612a42378bf7160a264a1e8c84b16f6212c427882301020f4441e85950d0a1f744a38bfd101a213c15787fd132e13245a04bfd8d0a1fa437f8595109e1ff451884cf051e210c2598bfe87a3212c5fe84b30d4e210c1e884cf0ff92ff6425893f17f92ffe30386b497fb0c645fd8841055e265a4e2c59b13892cbe28f8b2f0a3e15442a686510b5a230418e43298652105a5fdc41d08de11125fcc47308912fde20f84b308911e7e240879e956f107420f8898865f188c1978ab713592fd618c844a882f105c22a4bf3814a029c072811a97e3103422a47d189021f425f7c7510f412f165e284a697db17d42a54beb8f2e17725f4c42d17cf08c433e4a5d8b2e147452e4be5915a144444f4be3845e2f86296867c97bf08bc4804bdd815a123a5e8c01106c52f1e0838054978b041c2564bbf82ea15fa5d5c16f048d275e44589d71111264e06f804700d50b8e2cd89928103020454c82e2973f0a5c34f81cb04d92e2615b82b511910b8e040884f17120b8c41f8b9f101a1d0c3fd86ff17562d625dec5ef0ead2eae269884108e21a5c1288ba7855e2c0a5cfc2e3171620fa5c4c081109e0b8c41f8b89100620044c389691096208c34e85e107a21a025c4c84b0102213c5cf8b88919b019c07741f384b218940f988470b2a233441e4b9f9046096456e41f383e618940fc8847030a2334008883c97132034171883f16b213242698b41975e21021e8c5810b22162c2ca8845108e271441e42e39682210c267840f1712200c400880712d21d8c3d3869d0d42123c24681d507620a64133801f0e921ddc17185c1072a0f442814b4190462d041298b9f101a212c1578ba715332a644004ba7932e1b045e88840973f2dec5a04b4b877210225a0cadd10960abc3a187ef0ff6251c37f89970d8221042648bcf101a2c0e14a8a2e95bb1a14566c7df153325a43a149c58a3a268a4c5c9d10d810eb61d6850292ff00dc20c845692b71864453475f8632154a3acc319088900f620c803d08ad1ba639c80b485fb03cc28240d189ca25fa057c3e108a9024626b8bbe81030994048884f10462134040883f083e12cc05782690d5e212c26487fd0b222d2a040c84d10460bf442582af01022114068825104a620345c78bb30d2e210424084d3081a265c41e8803138611541988acc81a31d6436088070f4e03444208bb31719034620686e90eb21b0440187af10121bfc40387a710021f043c282651316185c3af8145028e034435886af11ce140c0f18ba681a31ebc2f085f711a621240688511143a14dc3a4870905fe256a4c5c9c3081a11543c287af04ca1d7c0a2814713161ac414782d505a6140c5248113022e085c1e983050e29262e3d785e10bee234c42480d10a2228742e287090a6e1d2416e895b84521b8a3afc75f0d5e17842fb8a988f9b1444424475f8972140c5e288d307f6) (ReplayFast.packedGroup 6 0x38c6a44b37821a2cda6cec4b10959366e2ee85d7041206f26cbc5d71b2e176a6ccc62d16ca176c3688d978a5a365610381bc9b27181c58689d89b230c643ac854b0a9e1f6c1e581e9004d2f1e33c867702162f1a6c7c3ed05da0e9a6c6c00d074206fa6c5c5a70af13626044824e9b0f08d4119800e811b002c0464d858c8e1b5a58cc583081e2c626a4c1031a91360e2878a169aff04346bf4d818b3615e26bfc105095135f619f84649af708840ce4d798c322122699c5b91a6535de1628d75858600ca6b9c06700a935c610e866a9adf056c6804087810e003a6b6c785149135ae08480549ad3134c474840d100620044038785138625a43d38a49118e115434e86a119220c1406d83350bde0a4253bc66d0cce0fec2f08a770a052d2e1f28b4a80f301e40074d6780b220ea593cb270f4535960d085c69ac711d465c4d619536274466e4d5f82ea15e26aec77f10021b1253eca7d1431356e0f382849ab30cc430c89be9aaf33744e88b5887bb251c3a886c10d7a12340fd83dd141935562888b4e9aa70e941a64d51877a0ea26a7c4cb0a05353625784a701c6032a6a5c021098d352602580ca9a8f081c2ef4d45854e12bc25380e3078e131a6a1c169048d350608d811d01ca00540524d3f81d20aa269ec25d051a04dc0bb4d39858634e269dc4f30c821b3a69cc6430da134de1c2838707820c8a69ac109123934ce00a819c9a6308340194a118b0a28425aec25516b92d462df8b508987037c01344bf897e008c2614b2f8bea2cba67bc58915552dde2108b76951f095c5474aef8c122bba3abc5870ead2d8e1fb8b629453145c5144b6f8cee2dba5dec58717792da62948b68996f14b465b4c938c7a324a601c22d18052f4e1028bd299730fb467b45438a8632e2612c13d184932560988c949a5f0e141f3838893d727ac0194d2d86822d7a642c04b190934ae44088b717b2223a694c2330cf91cf6089873c9a4f107433e4d25845a0af41234d2388b624c44cb4d21801201aa68fc4d7135934761478a889a37098434c4d198b2e15e268bc47f0b5633aa508c50f1421345623e84489a2706ec2ec4941884a2502593c94d0f5a2c9a688c165048d343e4b48a18964f2c9c21a49e98c6627a2686c6250d7e07dc6804aa395461a02563ca63158d342e005806a9a13141453bca770d390d8623f83608f1f134c206878e9a0f0c145504d05839e075416c4d03876a142a680c50f0abd33fe26786bc99fb08b45884cfb9006270c5834cf9833e0674097815699ef0bb41a74cf5927e1af2679c41509ba2852678c0c9140d33be36080fb08ad33b62068aa099d7097c34c497b857a25ea674c303154114ce299830899cf04dc1464ce5885619f2671c2bd049102be1f180ae81a327044a380d091e310b44784ce18562189435f4cdf900620043c2896913ba10d266ec2950d3d336e1d284a69177167445d42e985d219f266cc6c10d7a1c2415882b31871335e178834e86a70bc41a94cd5839e0b4a669c24f03220922668c68111f614ea667cacd0d013336064828a999701942434cc9954a1a72148c2910801331e3de8805144d33162068aaa9987120423d806e99830bac1914cbf819212b265ec2eb063d32ee3d6878c99730bac1e4422b8dde08aa4eec2f913ba1a72604c38718120e225fec8c117f9315e1258c57049132de0dd85dc87c3134c35e845507c20ce239cc41d08e21112289c3cb01da009a07bc763091a25cc36083dd01ee00e406981fb0e1e1c5c46487390dd6144c05982270efd2c6626786810fbe1f743f38b1915421d8c4a387a7060a0c0c4b986c10122140c07b81fb163532d614f86b099671acc35782a111a50c062f6830087fb2e8c281850507fa036438a4cb18af215dc19e8caf82e6003a656c01f0f8e17c2609c41f1826281a655c04f0fe532a633d8247049604240464c0f8712303c1c24ca781d201aa652c37d13f1105e16d8416994703b4071828887930f2418f4ca189ba1af264fc47d00d532761dd83a6984b07746124c9b84ae1cea64cc0e10195325e30b857e992b076c0de4c938a4a15fa648c4d30a0532362878c8f191a32446494c8d924a1d5c6464c93919623240c181cf0e1532460af8bc30abd323e0a38c8d828a2352645c5250c7e308a644c63d0da1321e4b68688990b040c0464c838b46266a640c33118ff1054265845498fb01c412744df80e6137c5834c7b8fba251c4ae4c79853a1a8263bc08b049d139627289ac98df10546374c758c321afa109c3fb042619a2639c3fb070531c631d82b90dad275603889d498df137422b4c6d82261c52635c2b30e2931a626e86c098cf1054265845698cb1b7434a419b8b4e066a631c5910d0131862538c5f87ee175a62ec64109de1b5a07ac0f301ea1b0262dc24508d9316636b86510da5315e105817698ab042c0bb824e98a7091c127808304c50f5628583d5080131462078436839b07341694c4f8c661b5a626c28f050d312e0dc828c98930f7c2ae4c478372177a622c1b9057e0a32621c1bf051531063428985930a0b52196c4e5065a115261fc5a70d3130f65eb88c8987718dc10285789873187c3894c378bda1a7261ac205037d30ce20f844c9863133c360848f055602ac1434c2f94a20a1a17ec4d505f930b6236846f069d30ae38d87dc856f0adc5964c2985ae)) (q (ReplayFast.packedGroup 6 0x8cc694813b0d1928ae3d78a63134e39a2346c59f15a616dc2da803105561604111866b0d1a092c0388cbb0d82200c3d78a631cd2269c438888f115e28ac4544e69913a221c44d8869066228a265dc873116e2244455833116a632ec22d4e538e76304c13b86b51ca60fbc65b858105f20af447d84c905561b0440187af130e1ad42c082f9196e1a04456889f1aaa22ca729c73b182609dc15e841f001a1604253839707460c7c2d085b91ca5396640286be9ca70be435a8e4d8556381647d898110421f7c3ee87ad128e38144578c751151381635f8805134f2d444244981915a227c45388b318ea269c5a848fb916a22dc34088fb16a514ee569853b100a33444adc95b1159201644e861911351cee006873b0b6a16ac190473b8466003400482ab0b02393429185ad0a8e16bc2cb831d004600941dd83c1196e39a440284c909d20fdc72986b500da0a3c13a814102b6091411d8e050e76260472d88211bd622b2410cb7b0d111cee45a882116f61cea729c0311ccd393e45a8aa1110520167268e69001a16b418e83bb196e165c2a3852304660aac2c08e531cb212ac72782830c2e20140a04e5b8d02229a402c15b109e20143de8e5b1cc939a62d684ef0c7239647274e4d801a160419182a7064200941e08cb70b4216e473586771cde39340ac83f7006239a42648233055609d40a0815b109e260434088ad1bd6229a726c00d054e39bc2c082f9064600941e083210b4216e473584250cee32dc56982ab1ca612ac72682830c2e39c40a18e6d0a771afc40187af130e14ec340889e9ce32b4c11982ab0282056c42788050f7a157c732ce651151201640286be9cdf13bc31c8e4c9cd712b4253827709de0fdc7354e6d916a33444514e6b806239a635a8e67844629ea732c8a705922222731c8b709a6223a730c4d3110d397e26988889cbb14a433e4e5b9446158c436833111152b4e569889d0a2e226a72cc52319f9395e269888c9cab14446684e539ca20e5c6ef4e51895609dc35a4e4f8a8e148c119800d063a0eec1e084ab07f20a0c1a8856d02813936253841f06460c841e0836b07f1392e15080269c930de4723c3c106391d666e587589c8b009c1ce8b649c870424081828c8f6f160c3db8d0099b710ac66d4e4187e6335a71fc15f0c3a157a71ec41f18262b3c2564e3b8cd619940fe81d90b5e088a71cca49086a103c4424e1f84521c6a70ec63d0dad382624687510fb9282e28e859d0af102b60568a0a9b4b01ec1314d898a3a166c6c84bc9820e08b41468b3703ba06fa5b9c6c9125f13cc49786cb0d8e2dcc27a84f312a605d45e48679045e38725e4c175049e387c2318b6892a708c401981751b1124be3198da48d9324bc3648952925f385449782c3058a2f22497ce1504621b5c2ba8d888d931b2436b8d851c122c247108e07001d1b2616182c50d9224bc5e4800f0a4e389c122857e9c6f031c0194e358e6a02ca719c28d040a093a47bc63b11ed35f62378d7c9c6305a41274e2f88961f6c0354e2d82d2093204dc44d01361112715c5a9067a233a714c25b1c4931de117816518ed389e01983451c0d0d0632283409c4b0b14711c07f049938861a4800e9c13022c7044e1f98ee36247048bab1c3b386c0074c77858a31da45dc51d1175386e1a4857e9c3308043354e178b021324547882092230fdc08689109c2b0224214846c9c2718d431b803283cb19b433281e50445384627a808b058a00b458485751c0e11b4214800e9c1f0e946cd4d659aca0a12497c1730a5200cc322892e960705d44b3cbc908d91d6e14a8b0312ce1d6a706c63b1bf52bf61118afc9c1705d416182469c13191432380329c0f2dd4213846c9c0b006c24180a481bb028406e811a9c070af436b4e01843e19a26ffc5db0bae04fc0de4c398c4230e267bc6190a2e33da6fecae90da237ee31c803294e305b412542c989a637ec35082c90d0a1f743f389470f4e29c44cb42c989a60b2416889b69bf7134c3fa87ef0ff2261c4a387a70d0a265c16685049bf3198c32d81ec9427103c5094df59bea12a26fbc41f140e37d625380c1073a009a6f9c6770bbe1e745e94df1885637be216800e9667097c12e8016953b11c454e45bb853e2cca14cc5bb08f6097434c429788f616d4565427184e609c4113822905320a5c46a4ded829a153a6f5c619154e288a4e5c579139615ea6f4c74310a9379e085810d161106de0db80329bcb191c3684de3857200ca6f0c4c907e61af42bf86191111377e35a8ddd8542376e14f80269bb31acc35782a105c5375e36d8dd1140a375614f8af89ba728644474dd18db632ca6e7c2bd1a4a1b5c127825b0fe52a2e2888a210bc62a2a6e6c6770c8a1b5c1f9857e9b9710744204dc98d7e260c5064cd583aa33520e6c1d10399371e0668027020a0a7c0d782849b8b0a0c6ca4dc38c5e18c40194dbf9b7e14ac6e0c52d001d36fe2eb85dd041218bc0194dbd80ca34526ddcdbb105e162c44d4dbb8b0616444184c2b881a30ac3424db98b4218d41a0c3410af936de28785830a6d297e12d8a5e9b6b17dc2ed4db3896a12c40134db184b608626d7c5210a46003a6d6c4ef1b5713c40194da98bc628426d3c5a507060e0424080169b4b1b443678995021a35d26d1c6030bb134d6125857b1a6a15e26d0c3f1084a12bc4a084a71b3f) (ReplayFast.packedGroup 6 0x207a763c0331d8700bc0828acf095d3b060a18ebf096a107c018802d159e12bc06585a114dd3afe0a183c7054e1a3473989f719820c94005842b06fa0a0425786cd021a10ac163810d006213fc588824308d13a7e3d987b10dfa1f94747c68110fe29244464e5995a61a743fa87ef0f5e251c5a985371cb13a064fb842b054e39d60058e71850212ba496c881111e33b445946cd821a1b2c36684ef1d3d0a0607181050195050e0a18281125a39d429f85471cf639c41898e811d1e3ae40074e8f9bee281c0d982770bb2195632a81ec9ce339d42d68e71021a24b41408e750a7e39ec7578ebe9ce324b41408e751d1e39c273ace751d0224b47608ec31d720a040a18ec70616003a763cbff12223ada762c4ef00653b0e15c892c9d8324b414081431d27336c478800e9ceb24b41408143054e39d465f8e711d263afe75b83f700653ade2eb85db0cee0a0c2564e93841e23040074e71894e12ac33b82830bb924b64968e7102863a04140853f1cf63a4c73d8a071686032c0108d950bb218b41634e71850224b429f8e7b028639c40868e9396c600ca738c281125a14fc0a18cdb0b5a39c25a1c42d168600ca73bc105001e10b42544e719d5e3a4c18e492d925a050c1408eb71d020b1c0a182811d6e3a04496841f11a200ca5fec41f094e12a45ff873b1ce124b60a182811d6e3a0420f8031041e28bc4608bfd001e0df41b5837b08921cec0228a07125a39dc27f4eb7854e39d451780331be2129c5b183f7198200946cb4e93804a366a517c20f16f2365a140c281145e14fc75b841f1d2638f275eca6518e93ade0a182811d6e28ba75dc8f11c2e129a75bc5ad1d6d3ae601983ef197d3ade29f822d19ca3abc74c4eb5845a339265fc42d197d3a5e4788e171d2d3ace3ee8947109e3ac66bc86be97a321b441988a511162f4440d4eaf87760b9c18e4e8f87760b9c65d4a2f9d1e0a0429f8143145e0b1c0188df1159e3abc35a84ad01c22f9e5f380ca9d5f0a042d58a2f1d1e0b1c100820f00623ab25e8c33117a13ab674d8a7a9d5722d4456886f111a229c63a833114ca28a2517ca2f1d5313bc6bb4e8f805e2b3c73a4a2f850214fc0a18df10cfa12a425380511c2d14ee2648e8e850314ec51781431c7a0324140841f0cfa0bac0074e8f85f23a3270bc2e7001d28be29d8e81083e0aac2c08e8f0d6a38f4357828f0e7603845fb80cb1a920df4345805117fe129c26486cb058e00c410584ff08e6092c1288e170d82200c40489870dfe1a24517881c9c2f385c45a4d799af2211a753c89f115a22cc4378d59911a229c2f18d588a031864362850110053a3e29d8e811d1e0b1c10782011d4e00c474d84ff0cd61b8456c873b1c793a9e29d841f00622b3c2534ea585ca0d32751c8af0c3222a2750ce9b0cd61a2c3704e8f8a7638f40828e8f09de1b343658e9b1d3f38640194e9b86f60f042044e8f8a7638f4082873b083e129c1dd82e71ce20c7a3ecc6630b72055415281ec8a771f641538e8f02863a6c215853a9d3b05540f64e9b854e3a666f784ad1d2b03240074e8f82861f6474a8e8f054e16d4190842b05d612b4749c2810cf93a3e74982ab05f2160474782a711e23a5e253842b001d3a5615c87d982861f6474a4e93854e39d47494e95854e39d416382a71d2700cc748c4ef1be2129a747c4c91d1b23ec36088031002261c4b48681113e22b450c88b29933326435a47d9805a0a9c0a18df1095a3a342538e8f0fb20df4018868d09fe11a46a480e10d693a3e36586ae9d1b0a9c0a18df1095a3a34253473b808e1cea746c02d0fb208041078e730cd616d436586e09d1711a427f4b579146220c43988b711562d5c5084b5396a622da744c9a710991f66190832500161f62739c37b07820c92346c36b05ca0c820a1ce730d1a050c7408de29ce71a340a18e81006639cc2a389910066081c291822f02813a1e22e834c9d0b10243354e81821a04145034e739ce63a02741c7f719b93a060168143083e0024740837d08921cec71e4e81805a050c0068009063e008c0658e3c9cff08041078a7a9ce714b473d41438d1a003473981430a46151c73f8033018e04342558acf073a32ea73fc233041639f60da81409cf30afc728c2c10065050e739868d001a0be4153832106d6050c0868de28a771ad413b84ac828732dc11982ab1ca212ac25380c7050619dc0198991041e0afc0a08b69028616d429d4e738d1a39cc2d68e789cf7083c10385d89cf31a34739837b001a0c8c1538e750046002406584ab1cf212b421284fe8a771604569898119a214ea4c0c981116914ee29d88a29cf3002406584ab006639de100820f0d9619aa739c00d06420c74291854700460eec7398e75821a04142554e73801200cc4c880cb040e12b433d8140920300c4163473b81be032a346c02f0d1a00c4163873b083e1a34017800909de129c60983970196037c4808e7186fa1122480c41f001a2f7c18f473b801a1cec4808397197539be28b855e9cdb10942324e6b90aa10344294901805e1a340188901058d394e34088ac92031cec346802f001a002448080cb004632ee2d6831c8e771a34006873a920313bc255473b854e00c40178e6f058d1a36119873b083e240439d800d05f2394c2da831f004a0eec1e08e6f083e129c27483f7099232dc60982770d6a)))) (q (q (q (ReplayFast.packedGroup 6 0xcc0b7824f00e2212c41087dd1382115c4204be782fe14fc2d68eaf063a12b40118be69dbb19f4669852d1dc93b562eb82090bb93a2e3218b789cab052c0a04dff8c8606b42ec4c55818a003a5fec6d706d6129a3eccbfd1c7a3b84224436b87e22b3a0bfc17f0fb23b545fb836b1dba3a025fbc677083e09ac1538af086d705fc4fb85a106d60df409a87d91daa236413586b50ca237fc18a8bf71dbe395407482a307462dfc0ee8da30cf23bac27f802d18a937fe76a8323054e008c01284a7095a2f146ff8b55009600c474547d982fe1f6433b841f06420a9c2dc85d70c5a359a775c4691dcb01140074ea18a5a06dc2ec47d98fb23a841e38e811acd3a863ec817f1dca3a042dc8023004a0eec1908ed7095a3b7c5e28b550012370c2ed81bd089200c410f8ea09ccf2f141ce802d1dd2281c08580551302399a774c0bb018a26040134ee7820603141278137001d369612782471b4a003a772c7d91acd3b8e5bd89489b8311a433e80891b813b7e2538ee1095927de5ff85bd0c5629823ecc17f0fb20f1c313831f06f62cec09a89f71b6618b462c84f1092e2de40194e558952130c023898196fe003a3ecc7cb026a05fc62c84f10c5a1b4476f837d0b72234433e852d1302395418a8449004e1cec25685d50fb1395615380330bb612b41028e549303008c191844900d2019c13189809dbf04d40bf862d17fe0c7c2eb85db095a008c012867917a639566a4824e86ff223c4548a1510e105fe0bf837f083e36741904b9791162ac44cb4981848e003c0b7803286ff260476a8edb1dbe0df42d0817f0b720dac1bf81350b023b5477182a7095a0c8c0118b55008e00240838d490992240423484ff006205dc12682510d6a30441478e550146217c40e8b59172e28c2771ce3d17ee3b86083873a9cab132476a82f906460a9c01183ab095a041c6a4846909fe0f3c34087dd0fce251c3d386c10d7a2ac476c86191caa20c442d814717521dd276fc9811daa0c7c76ecaf50d6929164a38a4499a305d41274981930205fc09a8cd11b3b16e46b34cd189920be42c08bff063e0c8447d8023075636745aa8d49020e01446b385a319a213a4718803299a33a9c56986810fbe1f744c387ad128e1b0435e880519a214dc0e98ea316a2217444588a509ca2bfc3ba4b53914622c445b8b53118a286276dc4a717fa0a9a76cc2af10b1280e157885a93033b5c2d08d4506f605fc37082f90b0223ec4c08a0317f93b5e5ff831f078e129a501cdb30d02280c3ef896902863a0e15788609303217c157898095630abc42e417f826a0be42c08ab1083e109462c89f7064223642d08dad1be205fc1288e8310993b5625989f697fb129c5fe802f159d3b463d7898716a2394a558c1351562316427884ef030214bc09f8033027618ec368866304213a0e7688e831da7227c43c8ced110d3b464568ae5190d3a0e2f18b510f631ec43f28e830d02217a558c5a10c662ffc18f83210da21b5c01180251b3a198c27884ef01962ac40048033038608442b4867c82872d3c3508a1915c904d609a8eb5028529362da8324828729340a183c71d813b3e5e58a9c9d8316ac7604ec5840e08040f64c43857208b46214ec3857e3b1275fc1b30bb9293609a8a4d1d6b0bac75a4ead87f200ca526c143078e2934740c5af0b720c7a702c4d3111532960868ec297a3361c33e4bb7976e221a526c1431d5a12cc09a84431c0a165c18c853f1d7e36cc25a8ca505f216043708e8119fa006c15582bb023629344278bd1036617741d1803297a33aac34087e50fba1dbc4a3897d17a231d472f4e8180623a02702c143078e0c7c2d0837b1d7e3ab46d984b3026a0be42c086e11c323812766c23302a9381615582bb1c0a06cc764c0331b860e8c2ed4ebf857a04d259dc4ef0c822cea756c1431cd627da754c8e7053e184a652c43d194939d62d78d669ce3289c42a46cd8856002c1d28e70826b04d42d586cc9203016443146cd8d9a39d40868901026a39d408681430a8e13a40198e9b040e080475488e703da1aac70c4ea99cea043427480330402083c3668eac9d033a6c70c46cd8d9a39d273fc881081a223a73ace7f08560b9c73a81429cff04d429f8e7f083e060273fc135028639ae2d689f89c9b01644ddc8531cd62a8209ac135028626ec24b8a2f021a3aa416349bb826a050c4dd837b1d02110c1858e4d0966107c2da8e7f17c60424082800f04620152726c143026a26ec1bd83c70c4e18b459d8d76969f1d0c42c49bb878e2d3c1924135826a393408689bb1203240427f49bb82860f1c3138ebf083e10f476484690b6a32f412189ba9d933934264813502863afc25982ab05f216047464e7f9cfe0b1a70cc20f1c31393672685b51d91396602c885d10b221842f18e589c9b3afc76481350286160417c84b30b4216e47264ec982860f1c75f8b4f883e2ffc73a831e9407280c33582211acd280e30b86bf10061ebc4c38681113e22b44598a03169d3b1e2358d49095d04d609a86cd89de3a6c3664ec18b6a0c7a09acebf083e050c09a800b05ce39c209acebf083e3b0c0a18db3096610f422184b5078e0be418f837f1d823b1c2da82ab0236060452685810b4218e429786cf027e04d433181ed051e3b24765c89f10be22b445985e31d061ec45a84ec98d021f7c4b486a11936) (ReplayFast.packedGroup 6 0x3b540194041808201b42e9804111d60bf2346c6dd15d10bf617e817f00da010434680b1095a03045a28ec08d1b0bf4020806d02fe04d43468233050a04fc55f468d8b3e16ac2978abe85fb010403682fd0ba7129c1dd8ec085fb04d40bf8ab305f90dee4e089f685fb01042d5817f0b6a2ffc74c4041826a05fc02082fd156630344d3813502fe010417e8ab312161a3403685bd06f6174a559ccb70946120a2e9c5d31d32195633c84a31565174e32a83bb054e37745b58655094608b414681b30372174c01380e9001e399c75c49a7808205fc09a8b17134d303674083bb1d312ff633c824e962f08cc58b49a785fa0104036817f026a269a5b5c321001d269e4d384a3050e29be11a800e934f32fc5e28dbe92170104036817f120f08b44dc4655895a09f42ee448384663cc2190c4f1046a03246228eb885fb01b425383bb1d020bf4020817f00da37d40d984a9018e129c1d1813506420a144d98ecd0ca90c86478890703ce003c29688e316d600ca17ec17f008201b46fa81b30a7e17642a38655008205fc03684a7074612a40638df5036614fc2ec8d310a8e23c44838483001d01063468bfd1216048463e806d02fe04d42c089a7099202c42568bc500820bf40bc85b906421ad4606827d0ca2198c5378033079e13a44278ee7115a229c75582b105661bb46f54ee78d023b463ee89471ab335e435e4a6f82c6084217ec9a70d1a2ff42c084c9109e212c6bc8ee2808301b40bf89a701622f14264868d17fa242c119812118fa04d417c858114de16e47688285036a00cc27488fb1d1a250c6ac868105fa01026acc8ad10de356444f42fd95a61a043ef87e50fba1f9c3d687bd128e1e9c73486bd0a6e2d440fd85ef11160bf44364ed194de3a04012817f00da269c0588bf7095901063ef87e50fba261c4b487bd13821a7c73485e30bde2294445886d149e0ca450a812d00821b8a75dc8a311623c8c45b4a6f97fa31f40bf806d134e02c425680c1178a1324346890b046604d417c85810b7a213c537828502721e5c0d7813f1cfa009c27483151da63c244268ed10d021fd450c88ac94df213c26482f9051e29bc72d88ad1e4622ca4d3cbfd02fe242c1198c7d00da04d476b84a7134e0dec1b581af050a0a7c0f18a7a9cb720843ef87ad1d1229ba5fec17f00da242c09a8bfd11b23bd406082331b5a18ec0da828505520874108813b0cf92ff6036813517f9378645688b31e46227a63ec06d02fe14fc694890a98233c347274bf781820aa24fbca150ce215824d3c4a709520eec0608026921701b40bf8ebb01623a623d9c0c705191bf62d085a313ed1a36036859702fe16845ff8cbf001e12862948d28890706bc0a0406d883e01b479085ab00db10b420f867b02fe04d42c0806d06460c8473982a70d1a009424186af11b22fdc2dc865102b2003c25080c7051a04dc77344a19096109434087dd0cf6102c33b86fd07f21284146813718fa378237ec67b0cee3bc20c6c18d0421120e20f806d054e10b40bf8483196e003a241c06d0906107c21282f90b023b4c42689a70f661bf47794483883e01b42d0832080db01b41be841f084a120a036c597085a003c212841f00da16b4757840b02fe0be42c08cb71216393c7328f0d1df61a043ef87dd129a251c7838619144e2a8443a490b8cf6242a036c42d001e109420f817f0d5e10b42d6831d004601b41e08eaf0a8e19ec2058677026a160465b88d90b5e194400d8f3509921284608828d036a04dc79b80a300e23be40198de10fba208472d886f111a22d445685170c322aaa6f0c4c9128e270422b888b1bc2224279bc263048d3cd621283510cf619dc25583f9018e3bc2799c11910313cc60dd828c9e4f14fc33e4943916622dc454888f115e21c4340851712853c8e5a888c5144129be44f882f100a29ba73ece7d00653bc601981b502de0502537c2551291242e778853f02fe04d433e8df118b213bc250890b006506f63168e4482ff05fc2cf817f1e46107c78e8f270b6a3b045ff8023004a0f1c7978471094e12b45e28b5509fe002453780310c5e06f227dc03109f506f60de85da9e5f107c76f84489e5b05d41234f2b9dca315a794c02f0e753c9e09a817f0dba3164792c6d109e213bc4a74f2382fe3c74790c5b506413c762d5817e9cd701643408f1d10c10bf617e83fc97cf218445b888f106e134c3fe41818e86274454d417f97ce05fc0c08e6a9e3f1a0478ec7df1e3725a478cc6a11e2f0a5441d4f1580fe00ca789c88319da2242465c8cb0ac13c4630c8aa897cf2f9c73a817e9dfb3bf445a4099848e026412749438c32250c4de4f0f855e2142786cf091cb61a044568f0b90de21fc44686190a2e3312784c7df0fba25344a386bd1e0e18644448a4910f53c1e4458a4910f93c163608f03956218645014f0187e60d3a77fc04b001d3bf642f82af1d55256621289589c9f2f347274ef982163be277dce5711693be608184aa979b2f344414e71953639c2773cee71df2093a630c3a318c13be608584aa98bf0e8c62f4ef789a6215277ac4a9095a13bc5674be79de22f9a779c841149220fa778c4f11dd704d462c4be782fe2f9c0c0c41f0a7e06025f3c17f026a2f9c212842d0cf6102c7758c589ddf19ec0b7824e9dd716042d784ef09923bac0074eed90f621d450a88649dd7)) (q (ReplayFast.packedGroup 6 0x122229dc5af0b02213c370853b0556212c2a3c8210fba251c758453b845a2d1c143828501c6131c01283c31c7608240df813918a514067558eb310410df60f382a8864b32e4191c9b1001d04d60f3828880830a9c2cf853b026a3164020417f885600cc06384ae808301040bf84b3054e0f1c191832482ff0a9c29d804106460df40bf86fd078e189c21582e7095e038c6a4800b0196256417c858111f6168c5f3437d86fa107c1538041078e0c8c2d08cbd157d0df61918041078e0a9c192c5a106490c8e2cb82a7925a14ec09a8c590a02151c1538041078e0c8c215853b134e12e44a18627064a0df476383250b720be42c08e4d1095250e2808547054e01041e38323085614ec4d384af018e239c14f83251ce6189c09a85b90d6219444a18c60934f14042a38041078e0c8c215853b1a89151e2a3892d80820f1c2808a4c8a8f14ec09a8c590a02010449689a71e3a0c344dd854711ce29ec59788d703ba1ac253dc5af05f216047268efc937701044d38f1d05ce24b425c842b0a7612bc6a48bba929718644a5492d8a763bac4d38f1d05ce10ac29d84af0082140418682e505f216045a988c10c2e29ec49689bb116a060442f4b53895e0be453d892d1dfa26ee66789ba94f7038c6a4846c934f151c280853b00820f1c2d68eaf063a10ac17284af01c6031c01389a7053e184c3308651128637e24d3c5010b5a3abc02083c7063a140402083c70a7610ac25780e3098d140629d813518b2140429d8041078e16ac3138a9d0b6a16dc65e84b3083e0be42c08a7b157e3ad472c8f03134d29ee28085ab0b6a2ffc29d8041078e189c54e85b7197a3b042598db311823afc30b89a693a3143c4de49a79456240478c89d11ce1140609a85010a76316229fc5170ac11406020843d0a760f1c280853f0c4e39b24a1c1ab1d5914fe280853f062633f40bf4501808212cc2808db305f216044d3830b14f62d4c4a18ea70d021f7c3f287dd12d21ef44a3869d1cd2178c4458d79144d29ee17582e711823afc30b8c991df61a043ef87dd12d2251c78c8e71116d269e02084b30a0236cc20f853b078e04d417c858102fe3a0453d8b53134e03240078233035e0a141478de11cb6208473087df0f5a3a224d3c4af134e301c11a8e1694f736cc0d98a7b0cf214b474a8c068a03107c189850102fd29ee6d985dd093e32ea526c5ab149914ee29d8041092a0f1c09a85ab0b6a16dc65e8a7b16ab2afc6b34a7b8dba3c924d0cf330a0914ee6088135008212644d088e714f623ac482853b078e2d546ce832496ab317c6088135008212644d088e716aa29ec475890503de071c2648581061a165c6b888ad116a229c4378dbf0a2e0cbc40387a717462ea463685049ae3165c4d085af18be04d4020849911ce29ec4758905099216046ed8c11134216bc09a80410932239c53d88eb1202241614f890494f7304402089a111ce14ec62f8b5509320f1c09a8a7a982301044d088e709de13c436d8e9b006618ec6b84a7b89920be42c08a7b064a168465d884b0d021f744a38dbf1e2529ee2648581061a165c65d8ef8934301041e3853b098e03b424c8135182213ac53d83250b7226846b34a7b982213a474d8c5f09d623ac02083c70a76131c0768499099204d42c085af0b2e399c275828903fa082453d40f381e60ff2608c041078e14ec26380ed18be2d5424c84c918220be42c0892d13323c7c4254c1185f21604727892d18220c947698e9f0b422d447848e5298230be42c0830d0b2e304229dcc5f008212cc7468b5506260bac17282f90b0214ec6d6863b177e3b34765453b862614ea746c13500823a0e24c8db3197708b4603496d92da1a0262fcb5505d6010424b82f90b02230462f8ed50c2e23ac0198cbb09e2132472786bd10061e144c38e8e99772d54020849705d63b5462f803309e212cc46b8db30366230430b84c90b0232664268f190fea1fbc4c389470d021af445a4b55808204d40bf83c716aa32ec1914b55893236cc4d38a6f180d269e11981af051914061168f268083010428082e70856129a475c4e909da00ca345cb4d1091140664c88eb00820b9c175806d134e32642da85b70b5610ac0058501064a008c5aa8ef51acd140609a804105ce3264175806d134e167c2da85ab09920be42c08e8308e21a2c79285009d073264020842b05ce0bac03689a70b561f62515c05910c1140675a85011456200c6df4d578d1a00ca280c8af10e222a44478e830a013556555889a97cf2f9c42f88b3115a227c72b85e31aad2f9e3408be70fbe1f743d68947172e3c147468d551cc13c1676c8d551d053bce131824899330104173842b0016269c77984ad178a32623d8c8ad1e16229a29dc58105f223ec29d8ed91d062ac428885e30f6214da77ccef90fba1a0477e4ef9928e27046df8873112222ac5e68a149de7269c7784c0d843e3032778c58110963b363408ebb8fbe25a478c884c9d6b218c45b82951d75399e7338863116a22dc41c829504aa321a733cddb10be16544594ddb9b7e200c4c388209b7f3c1435e4c7d8d6a0c3c6ed4ab3956621b2630cdf91d9a0a12606c16904212dae4028aa88e0321b43808ab390fa229444589f7881a28524d3ceb50081242e1f483f70cd5174e77186bd115a21bc453888d05fb200c28b8a63137901b62158bc518c2) (ReplayFast.packedGroup 6 0x16041aa815c81b3326426480fb0b7a0d542c085c9106221ec45486810fbe1f943ee87e7129a25a437d89470f4e397c34e84d709b21a842f685ef01b214d40c1825900ee20620c1cbc30d7e07c40fb81828a6b051429a84391542036c50f40d98e26036438a45c9993216042e48d5b906e1a046a5c7df0fca1f744b48cbb0f7a251c34e8d0d0bde333a2e4c5810d02326407d85c90b79204e264881309a601dc43a40d98ef20364200850a8f8b14ac3e2415d8fca1ef40af850f0fbe253426984d709b20e4c0ae87168b9316043f287bd0a1e1f7c3d687e90dfe1f744a386fb129a0d546a585c91101352e3ef87ad177a32ec2c087e50f7a057c4b48ccf89ae13644648c790e15057e0af86251a01151e3f486ff0fbe1eb42a34ccd8366009a65dc969186d326607d884498db016442c4b178bee29ac0d9829f11ae26ec007852d04662c5c17e88b7051604140194a6b91ce37d23ccc39d079905763b5815c8efb007c385877d1192100407a85088e33160417c8a6b054d141e3858401022e141a383cc7918d5172612a84d909ae134c0e786bf0c4a1c5c3b5815d00b6151e66a8756839f095426c84d70d760ac41e883930e2e1d5c0a381cf03aa1c1c0c3879900250576002815d066e1582229c3050bda14da1c9c4d900b50b861ef845305c20cda134c849108e18642a380fb0b7a160477184c90726107c25982690952196c0208445186611f44c9439390421f943de8a230fba251c63a81f70c323b8c51483df0fbe1f043d68ad309162114411883f174a0f441578a1d0e8a1dcc5eb877f0e32000c1c985c50b92179c60245478a8e2132465c46f1cd9151e07d858110421f7c2a38969045a050a2a3c58101f620843ef896910921f943de88471446056c30c8ee30f82151c1558ad3048e093c13180831ace398451085e311953186044833b001d317e12a82571015314e42d861910b930d654d883a8653299c40e40fb8652181c07d8e74984701ec0074c118a3215725f3c46d06e6119a29ec0e3095d0ca619485af0a7a0ca42d785811cd5174e56686828a8b1514153453d80b2217a280c1df05090ca607d85450a7a17d42d785ad0c1626a42c085d3099203041168cfd06520a1c1558500979736cc60943298a2603a46198329109d174e2c085d3055633f42804bbb9b66281a2e9c0c10b0208b467e82870a26281c2e94b5b857a316427785210cf236bc0648c07050e0aa401180ed149b0ea465f45419d7223c2192c0410aa20c942d780fb0f2e15040a98a4d02a61e5c15e8233051a03041be4a4d84660104526828b0cc2030433e8027094a0f32380c7011d212d4e27788fc965f0a1c24c8c58864b03ec02083250aa129ee4388331111d0c962d78797064a054c6d98233168e29ec14543258b5e1e5c1924a7b893a19f2526c23305160a1406082bf1cf2009c1118639080619aa2a0c5af0f2e03ec192c1e7180503ee02080fb064a147c2a884a30a3e16bc32887970bb1128e75486ae873f0a7c4734325909e0e7c29185210cf219dc07d85ad0b5e16042518daf115a229c19284c91bd6056c6d282ab05760ae45e58eaa864b0324478832511ce3aac1558c0689470e7c2a085230a4219e407d85ad0b5e01042c08a7b149a2cbc35786b50cc20a8414f8027079a128c272828d186a3692597c8e709320a7c6038b37154f3b140194a4d805e00c400784e91d7203244738c0710420aac5264a7b8a46148433c8677001e032447884af11ce32e460382ab10423854526439f873e213a272c2bb1bc50e7e2d68581073e229c456886f0c3233f472b84e511190e7e2d7804101f615443cb8581073e08cc0a7812f11ce1abc35a86610ca2198c1508027079a0e5c24a82ab04ee29ec0868b1109fd29ee2548425104229363ee897d928e25f472f8c751c091256119828d042238da1cfc5af01f601042a8879702a6079c35a89bb073e003c3ae849509322d6c01982b9026926ee11a8ccc873f010407d85510b5e16040a981e70d6a184c3308651001e20843ee87e50f7a054c0f38797073e26ec526849f14e708b41454a4d857205fa4ddc15303ce1e5c539439f873e0fe41938345045a0a14155897d1cbe28a470249a7819223c46038287095e36cc07683bd098d232e1478d64826b1e5c09a815281f703ec2d780410a3e0bf445b80330aa2031c3cb88d71196054c15d84829197079c0a78a6f051522de3188c22916b2d1c14447b19ab6054a1feccb908d90bf61d1862f0bad03ee17e85ad10e616bc45883fd01f503ce6d986a10a0a071c07943fd9156160441c8517116a1a043f287bd1c7e1f9c3d387df12d222dc26486a10d3a14142f5811307f914ee2648ee689cb2a9c53a43298f621a043ee8847128e270435e861915650bf62c080fb09923b9c42540fb909e16b42d7853b0b0203ec453886f115a223430c82fd144d03ee2c088470d021f744e089470fca1ef44d3886d111620cc4cb84d3066213945278a15065203ec3388419119526c63128712934f1a043ee89471287186451388408a7716b429d841f064b33f42908523064a24b670a8dae91f7301c6d94701873e003a37ec39f0065189e0128d4a8a7716b42d785810a76174e42785011cca189c4568efb0c32174a313ce6510421f744a38841144e1aec30c87008a7716b4212853b094e32e423684650106))) (q (q (ReplayFast.packedGroup 6 0x298c3a980f882930c0c287880310021ebc3c28a630eaa03e649384350292104409181251a021aec1f1827101f209ca191c32310951ba626b84d903e6057438489b10d7d052e0d989bb02950c8e07d80010b7205e42c0848b06462b4c374889b100a21a4383889c8dd30c8c07d8ad3000216e40bc858109161ba445488af10e23a8c383c6810e071f7c3f287dd0f821ef44a38a23145231d40fb83df174a0cac07e87170ee624f450d812902c11ba619185810d021f7c687884886471ba419180fb0b021c0a374c707109909ce33984130292048c0928d010d761894139826d0e1e035437447078b021a041918581159a1c1a382c52d05fa1c14019474b801a14ac70747079a96216a382c6311d411c0e45086810fbe25a45a745478a560e9417b8a4716c9052e007814b036207b229bc74310b514d63a188508647132407d80010b72160419185e10bf6004c34087df0f5a25a456488a1115221c46c18880864703ec1918844894b0e7465b4323800216e419184c9002606cc29a84c900260884012841f0b92003c0648235134e12bc1d186e1081219ac15d8dc28647160400084c90d021f943de85370fba251c2e483231bea12940dd8dee894b19ec33b85d90bba185c25286bf05560a32191c4c90b92151c0dd81b91bde1c0c263839d06451c0e07580c1095e0e8c0078235134e35ac019454789921c0c2a384c68e0703040768a728b9314ac1d282fd116e05fa2a3c39d0bb6177431786311c6e19dc25745378c4e336c47888470366003c296823316fe395430b8d6e8a6b14b40a5823302ca050224dc67709363afa283c8a7115a0ed630c8a7c8003000442543ab818e0e4e6038bba86df10940648235134e25d414684ed060f06e401942d78a5a08cc47142cf846a269a134c2b10e0d086e2008502839f056c12341878bda283c229415f977a231435240139b6637da000c0fb108a03ec2de82690002107c00984b30bee010435a844517f630cc23e899304c6329c2548c130012011427f84fb1afe05dc1264013908e004c07d85bd0b02208c1aa88211dc61f7c3ee87e70c4618944a387a70d820acc46487130ef221343d68cbb177a141a06ccdb30d4206cc14789b2802703ec2de82690002051420f84c901b2397c23780130bf636cc5dd84c30891004e07d85bd04d200040a280d9115220c412a801315ba216a009c0fb0b7a09a4000814501b222a42c086810fbe25a435287dd128e004c1588c37199d05162fc839d080e0c5425883cc81b309a400084c90b0203642fd8db31776130c4f3850f0e3230ca06cc5811ab616044f085810d02359c2c087e50f7a057c28787df0f5a25a407d85bd0002004c35d855d064e03645de8cbb199d036626488cb1cc5004e134800109921afc30b801319b633c44c08df6802703ec2de84c90dc236cc0d985d90cf2004c14781e30d4219ac731836f1195004e6d981b3039e176a000c26901f616f42c08001002620c444d80d90bee01040c286810fba251c36082ab00b2051442d40d986aa160445480d907561a043ef87dd0fce261c57f8969128e1e9c34e86bd0d8202440c340d99152160406c41878bde07ec3be40d998c61ff43ef87dd10b625a44a386c1055608b452881468027000407d82690b7a160406c85f70082061400986810fba251c0c341f19bba23720c3c6c10556051476c401386aa160400988290d021f7c3ee87e70f5a251c3d3850f0d7a26b4312817a802717dc0208581030a004c0c341cf893e0a2a0c3cc630ffa1f7442989470d820aac0a2401384aa318c4a487df0fca1f743f38625129a1bec4a387a7002506162fb839d080e12dc1e6417b8a0a140c07a87130ef2100418283b50a6d004e36082ab135a17dc1aa87fd0566004c0bd839d080e0f320bdc83b028b08b402dc1470b76392a009c7130e060954473850516ba071c167801300b605140c340d9800203ec2de83550b02036445086810fbe1f743f3898715fe25a44a387a70d3a1a8435e89ad0a06075431283b50ef9036600080fb0b7a0d542c080d9106e1a043ef87e50fba1f9c4c38aff12d232ec3de89470f4e1a7468689ad0bde1df20aec1f30ee90366000858118c61f7c3d680d9177a21320a3c287050a030466640d98fca1ef40af87df0fba251c4d686c1109a01764b48cbb0e0d000607d82690b7a0d542c084c919320364000883110f6397c3408255084a1f943ee87e90df6251c37f8b1710b6136426485bf00ee2a6c02e8dc9028e2f0a03bc2ab03e2280a02ec4d91b921afc10b8bc303f230a402e8145030a004c3818705176a341c3854001899216040ae882909a61a0441587dd084a251c58b8825039e2a6c312800104ae01dc40540018d021fa437f87df0f5a143c00081cd19aa14e2000c4d909ae232439087e90dfe1f744a387df129a05ec1c9801d0002060c02f8bc0839f0aac15781f1104905ee35f862511921c4c385874b043630a20aec58104aa1a0c2c0815d09a621d4212869b099216fc1aa82590a8e073c0bd425985560abc42981f1845a16ec53541cf9026060e3f387a70fbe1eb408c8d030a160ecc6db417b89b21f943de815f0a1e135c46487930ece1f7c3d687e90dfe17cc3858db7124a045c18382db0aba158435d817b05ad05762c0835502ba1f7c3d687570fca1ef43f486ff0df625340e78cd482bb) (ReplayFast.packedGroup 6 0x203c3a1881e83a7104c02f41cb8e122ed470f86e2830f056c3db40018002213a0a5cb350e090526119828a81f7081c14340778966281413586af11a62964070806b9c7a30ca02ec9931865016e59a863116f1007652d82350cf90006425805b0002160429d400180b6017400085b901f6160400e806b00ee227444d86810fba251c049ced918e901de2c082650d022274434880511362b4c24587df0fca1f743e087bd128e288c5148e69163a31d40fb83df06562e9421287450ee6129c50d838b180a072c2e2406b908e016c2c080fb00022b4c0bc809300d6122c34086190fba251c3818b1c80d7016c035858101f600042dc805d003a01dc20f8a071db6129c6198a811972037c39d87dd1a92251c4ac8b9680ef2b4c0bc86810fba251c6df848b00ed024e00085b900b621b40358f0f12962a02035c8470b02016c0358f11109101ae02e858101f600042dc805b003a23c456981790916024c20f8a07094e03045ff8445186601ac34084730fca1f74096897d0f7a1aec4e887031115024e2dc81790b02122c03b8680803b2b4c0bc848b11ce12cc0e386810fba251c049801d100a052a00ec7dd128e1a6c0bc848b108e01dc58e86c1135a21b443e885d003a2e22049c6810fba251c3f287bd0fbe1f0456982650126226c4028869113a1afc737855d163a135c0fb832b174a1d143b98c051435024e3ee8947108e01dc58e884880ef1f943de87dd128e01dc42486190e0501de436886518ea28a451184d309ae13640fb86f50eda0cdc17082ff1541016e425809300ba000407d858100ee016c0a485f7008203f40f88023004a0e743cc8cbf196e194c007852b1c8903f64738497093203f202dc5b90b0209640c382730b02016a0c3c5810b7209642fb80410a1e061c20f86b50d5e30cc330865101d21a043f287dd0f7a251c2a38799004e07742ec86790d820aac76e41878b7209e42c086810fba251c0e9818684f3160412c805b8d021f744a385f700821af43608617055609e402d839d079a198435742798cf2176413c86b484e3377435b42598bee239c24b84990d021f743f389470f4e03f43608365140503f614f81b31d7e19e414540778126017400085b901f6160407e8077113621a443c86810fba251c4e089f7110e109458b8b5910b101de07e85b90b0201dc12c86810fba251c13885f7162e19dc6f886af037619442ec42598b0216e407e86810fba27044a380770d7a1b0430b82ab06de096420584251dda3c3c4fb884084b31a043ee89470d7a185c36082ab06de09640e9c6810fba251c36086bd0c4a26b43f387a70a1e1f7c3d68b5910a2285c51f81d306450dbe66d88f102470b5c00740778d021f744a3812310d621ec1818aa10d82102c03b41238d021f9c3d387dd128e048c1b2c8e7038e1af436089ad0c4a3c3c191cba3175231aa049c84b01f6017400080931089052e76c86be8127132404980fd8bee010420f84b3140e129c35a8cdb0d5e30cc1ce865109863ba414f873a812716042dc85f70082024c72f85810b7203f2096c4d310cd03f634087e50f7a03f441e89d11081007639087930039048e47385f7093604b2049c4c9084a024c2598a07088a30cc23989928127211c26484250a1e1a043f287bd0fba251c41e809301fb1a0441e850f0fbe1eb42df869b07c6189426c883f147e285c0e9870f0dea1c943e3801c81271afc2ae8d0101fa07dc1ef8259060628fc55081231879007628786810fca1f7c3d687e70f4e1dbc4a68303142e2a8421c85f3082600741ff8d0306ca024c02f412d8bee1724535829f0442052a02ec0fb06460174096889f0a0e22ca153c3b510d904b602e8323000216e407d858116d6160407d82a715a604b443588a50d021f7c3ee89870f5a25a44a38aff06020dbc66c412d8b0203ec1538ad313c21af436089ad0c32189443686810fbe261c4b4812d06df17bc51e81d10d3d0a9e7518aa882f708bc688405d909603ec422858113c20172079c705001d017602e832301b32d6441d405d8b02278402e83230b020364454850f0d021f7c3f287ad0f7a1c64079841f0d7a1b0430b82ab05ae003c0648235059e0dbc603828709f636cc2a0810b1ae60aa2079c41f074a151c06084b5095903660bd805d083e0c8c07d80010b72160435e86c10c2e0aac34087df0fca1f9c4b487bd0f4e036415386e9108e1af430b86c1055625a406c82d703f6143c155841f01e621040648235197e293c603839d00e235cc01346e98d7a185c36082ab12d2036416b836f001e14ac1d28cdb188e23aa096c12d05661c4a06ccdb30bf60362079c41f001e03cc1d28c0b0a8d0a9e1538bff18162cd20bdc0010b7220f202ec05d109505760b4803280bb0c8c07d80010b721604423805d108a211c426883d107e143c19786810fbe1f743d689691976251c50b86c10bde057441d405d8b72160402e8869114221e434087df0fba25a44a389c10d7a1b0430b82ab05ae27dc443836f001e14ac1d28ac90bad0176426850f0b72160434087df0fca1f743f387ad0f7a251c3d38d0d135a05ec41f89470d8226b402e417b82f62192139c6810fba251c138ca030d8105260a4885880bb1eb4287805d142d061e5ac8852829327845ac40f581ea141202ec5ef00b903e6181850f030e28442f781490dd21fd43f787af0f0a)) (q (ReplayFast.packedGroup 6 0x4962f18a290dee1ee2049c0010b5616d42c080931136229443d886b1152178c1818a19118a2d32049c001083616dc51580010b56106c2da8b570f9216040a187ef128e024c092886d1e1e31d2092c7cf10ba2b9455881248127024c44e47cf8606178c5078b508f932204429887d10f2220c3c985e31ac11f16112877e8f3b35e44274799900a228a3c9c87d0c32220a3bec85b1136229445485e3122a244c66e441b80021b7420d46118c2212dc3574775894e367c257476787e20ea23b0c1e705451d5e08c881a8ea7095c4064721908a143c42347078c822cfa36ac3f51b4115160ed88d689470e8c3ce437386e61b4a07fc0ff0212029a000c00110950c9636d807681df0b0c62c400181de000436a870709e216bc2a28721064a0d9400043258002128c32d8b5b0649128e30384a28e0f1c1c36a47418582003c167c42d059d128e36d84a28e33147c17e46d581de16b4000871909de13c436a86070db6236446f88e7096e078c204894f0cd51c8628f862d0bea1f5c2ec471981de16b42a280010daa181c36d826d11b2237c47f88e7096e078c0f384090aa219ac33b85210c76316401983a9182d1c0e1de84ae8dd318b42fa86528dab21342c08f1e8d6f281c61981050e75194e28f8e7b0bb232542a8453d91ce183c65a4453846a0dba0e5c3a3039614f446840138746004a1efc2071b6a125c135426d8db60f7a0e5cb3505f9049628786a10fea1ebc22987ef0ea61e141818927142210d421c85ef0ce61044137826d01a604940e546298c761b422f9c487089503be077884a86cb0af46fe40ef800217cc27884ef01de0d9457480328be7000438183648b93179c3ab44a5894a21a21b7c49911f503be00086db01de2a043ef8845109225a450c884c86cb00041b2836f09de13c40198547858623da252c89b10f227dc443436f80020dbc20dcb530835127e571803284e31094138441b8d9e31641b9c63b15d509c6275850716a6316431d803309d604240828271095d0dbe00086db06cb03bc5408321831a1f7a138cbe707f906364b48143109903be00080ef0cb60634574862d1b5a1b3a091c2bf0245063607785f70bc21604340884d028f1f7c4b480fd99ba20ea079c41f09521cec22640ef81fa063403b80f3000203f40c6827106e613c427781470c5a010419085b900661c140aa82a500da107c007836501de0dba1b2c2a50c5a3b1436843218b7a1024335821f006509c600083df031b03f402080010c5a1b6c33080f3054a09c42de832109de13c4365870506e601b43cc8033001e0634013806718650636331849f035a0632190c0f30cc203f420f8041000218b41b28cdb09521e6419043658b0209c400085bd02f2198407e862d1b662dfc25283650d021f943de87dd086216fc35c848b00660f3c59d82fd064e0bc4007850d06a200d422888470aba15840fc86290f9e1f243a08161000a04ac20d871a894b0004223c2c3151909c600086db01e60a9407e80410b7209c427784f10e0a05541b9806d0066051420f800f093e009c077c0bf00ce111c077847d0239127e0d68df886e713c42778db3092e3a2c019427181fa0514079841f00820004316827119b612a4190cee90e7630ca138c00118b203f46d980010db603cc15285b90c5a2dfc0aa8df9035a1984366800f15d6107c0208b3b07460dcc25780470895061615e8a8c81e703f420f80010ca636cc6fa832100da13c40794147804600941b740fd828e16e4000862d030a03f45a988d911ce12dc1108e8481fb000431681850a0e03f40a385b90b021a043ef87dd12d227041f183b507be132413843df8c5a1b3a0c2c0fd028e16e400085810db61a043ef87dd12d227041da818518b2132427583e304e33c640dec8a913ee2202036c52b074a01b20c2c001030a0b14382418580021b2c07e86db030a0b0c35b41858c5a189c13886cd001e365c6ca842d073a127c2ec80270cf203ac0c240fd800218b40de86db07be1b5407e88d887bf1b6c1ef41bd800218b40de86d107bf0afc2a341bd8c5a17cc25286e907be03042e481bc8dd318b45a389b30b9306e46d68c58894b0afc16086cb0e0a17242528541001d12965a3800f085a08d4183c67d0cee032455e89ba828f0004374814711ce23620a3c581028e0c1a1b2c2c518b10c1e75d882084e314b42ec85d7027a2b120c2c05502120b0c76441478dd216f40208001028e1b6c0c288e704e1051e37480010c5a051c1ef80c1150a000438384f109de18b43658307037b176433c828c828f00043168b47150a0004316814700460e7425281bd0bb619dc33c8365165d051e00087070d96125c0a3867915e11c1e0008703857a3162374c0010c5a194c37486db16a61b3c36884f10e06125c46c4703945e00ca374c0010ca618b45bf8155054a1ba45a986cf0da213c455346e98002189c32982a50c5a2dfc0aa8df9035a36b435bccdb18b2003c73b8b428ca700042f9c62d036617642ed82bd0caa31622a3c2c10a772d4c019453596a635da283c4eb0d9d0dbe1b78026893710ac3e243e39bd2223a1efc0410c5a009c1ce87991d6e198436843b58a6a21c203ec07d001d0dbe1ce8d9886cb1b2c6e284ae84b301a412c432b8ec231d2191c603097209e647286b284e711f42224259883e34520fbc39d1bb9004e3ce801283e3) (ReplayFast.packedGroup 6 0x14d418384750b6a1a6429e8425045a33f459987b900de277400e833f0676003c272813f050a278c5a38463094e35141d483b9173101be11684250a42148c03747b9845a14d42128a7d140e01be308800f00de23aa191c66f0cca080c1114307860e14f429a8cfd107e14d4212884d108e20f44248da9108a1484291800f0f7203240448829095d0c1e1918535045a281c2128a7d060e1ee627684e9045a00cc037800e860f14d41168a07084a1ee45a3830686471b7c191430794fa361c183800e94fb08cc5f04a738d3a28c642485e310892846518880c82bb117c0ae824b049a19e41178231058e081c1078a11001d29ae0df8288944f12bc6a884a893c72dbc09d824e93bb0e141758d3693a308b415c8d42879b3af4514439f8d6a0f346ee406f819210941cf80890572015414380e900dd273615d8032923307ac154479f8106278a1cfc22d179e097c10c84e909c90c8e191839e8e8333ec58e467f89e21d02304c609161914d642088470cfe127c29a86170f3e243c27784f11aad1e7e33f849f123214d442786171af2147c2fa8a690bae176446089cd1b0e10b44dc471d980e06fa29ac9dd0a6a200c513884e8e2308b412346f18666304229ac9c30f0a20fc20689190cfe127c378858113ba213c29a8bd9109a01c451388c719be015c33b86790a42148c38e800e8de3298c4e18785107e103448c867f093e09943cf89dd109e208c2698bd907a211545248333118e0be401b8a690de21c444e84a698b56146a52dc5ab0dba2e3a3cfc9c3107e103448c8981109e134c50a8a27107a201c3cf87a7171929662788a5185821b4a08ac1150a0929061168a40948f296c5f4439f8d5e0e7c3584123824608d40648c4494770e940bf41238c8606e4091852b14230e942ef49198cfe127c48c853d8dbe14f465949198cfe127c4ee8a11108e210441f8845109a213c6b48997144e0aac6bc822d0746246465f80c9168e0a1a48cc3a30c5e281c48c800e9423277433f849f142213fc27d81070216043450f4a2f846a2cdc6038d3f00a9287e11682491a7a093a50bc249049e09740bb4a1193ba19fc24f8847108220fc422884d109e35a44cb8a270556185c6bc822d059e0b5c503800e941f1b0435e82ab0c2e0b5a503c52b19c9279e12f89e1890227224eec67f093e1a3436e8b531b561b7434689d99ca21b4a4e8ca91109127361d281bb001d271e4a6896913ba292224fc49f1095146e28f8bec8a33146c28c850f052a1a843fa87f90f0a270c3d38a49118e27dc5838503006e309c003449f893e20ea3e7c40d0e861fd43fc878513861d243d38a49118e105c11482271752141437181190e3e017a24fc49f12ea1f3a24fc49f01f126f612d8e2c87bf0f7c47b43c58cda0f1433349b1858618a636e8628934f147c2fa8e7a932b1b7c56849818dba2b4229ac6df0b5614d434949758dbe2b4402c49598b6a1204565449f89de13c436e849e81ef103c07b47d9883e1f62067c009019d252e086894a8aff16b46c945078b0a2742248c40f092113d631e85070a4a32244ca86cf09ea00cc10385df1cf60efc4c88d8f0afd253e2c38c8c8fb31f6422240cf9b8e033a4a5c02d179124962c18d0c839713bc0e54915821a39da489c2331cf9096625a825880b7008402d41238c86048a366c6cd19b524060868ec291f7108c6de48e58a5228ea471c41d1af9237628e8d808d0f160c34348d78a5a2d9a465c3f31d0d23160188d8c916f1474577488388c232aa436c2e71939144e0f58512855b0ab40898c4090cf17f45ea44d589aa2196089850490bb134c58e471991fe35dc48144ab8bea1c6222ccc151e3103761c1832707da116403880a101ba046c07384aa90a31b5c124863b0c723c5240dc51f0bfa152c40d854c9053119c6b1846c90170c9c639461387da0e1a308c47508ce318423245358dbe184c30386110d5e148447381e703c62b7c724866e81f314d407c88058dbe2b446b346d98cde0fac204453581f21b6429a46118c22181c4ec40b58e6a02d21fec3fd0d2503e6402809301f22144414880b0d2618641fec6cf0da62d4c31d83fc90a3202c23a80930d26201636e8805101603e40498a6910a220a430cc84d108e213c78c87ef128e212430c8c3490a3024c63248299052147c2fa854b0a9a3abc5f5482f8c16152a414c51f0bea152c2a68eaf02a205346cd481b9d5e204e76a8c950bb9202e41d880b0f9d04ce33e81330a991e7e130879e90171b74369890f0c7235da1c0c32707f60e0207cc0f90ffb1b7429ac5350da50ff621284750066041408483fd095d03e607c88468faf11e468d40f99076024c07c87fd0d3103e641d87d708ea122c422883f00b220f4427884d02f2161407c8594900b09746b347d78fae1f3c42a886310c221642698d6901b11f3e42788410f9e21323fec25d00b11f5e4298881110621d43e7c4d30b2916361e583c30cdd04962c6882e8127024c00081250db21b4c47f8d76824b049400047b999b61094253867d197214b470a800e883704bc00742a78662271a049c00101262734092c5b71acd024e423841b000216dc515841b000216dc48080010b6e106c3dc8581000216d42d585b70836024c6368ad3024a0a9c2f186191ac21f3a153c12d054d1f3e42a87c9998e26f2092ca9d064e04943dcc05910b9))))) (q (q (q (ReplayFast.packedGroup 6 0x87401380bf1b5e04cc0074281883e30cc2228edf090e01a40328daf0a6d072e07783250026213442288490bc6051c51286810b1e21aa077c1cb016238f465f80c1002628bc000832509e213bc116836500661b1c07784090502009a077c30f137603bc0074281843a0f1433486cb123214020e5c4eb145e107c6198445090e026c04f897a81df08cc01981b51cf20a12009c0130c662c4c162801301de18cc589841f1aea05fe27580310696385437e40ef802613ac1d54041818a289a009c0410a4a004c20f80ef1c3a1b340e5834d19260b144c840ef808218f429284ef09e236b404c8301123d026631e852501320e941a68c9313220814644865b0bb10266292863f15e2081c6444041883e026402080ef0a3a19f43198ab481df010404c841f01de293476b86330fd903be31980ef096628bc009817f031b212c0c68b8282ff107c04c8041050207140bf4281805e2b120e2c6d7058605b401983ed0af905fe04c86d7002628bc20f8775095e0a04082873b00a229c412d85f281df0264009841f094e2ffc35b8c4e8083165c04c8013083e18cc1928c590b461b3c331865b00821adc6d980ef058a00cc37e8009054a071204cc0990b2e05fa04cc4f109de18cc04c803306020d3447843018a4e357a04cc325145e13240098581013236cc0e38dad03de032c340886f111a22b444f88b30a22050c3fa87f90f5e1e9c18085050a06135408b8b9481971f7c3f389690f4e0ed40a1888f0a0a140c26a811707fe2e5204ccdad019602641e48040813313bc27885410196003c517801301321f62065c4ef09e215040098a810a4e18cc278841f0cc61b2c5df800b05da15b42568211019600840e141ab8c8e05ac2bc8abd0af905fe27784f10a82147456e8313123d02666658c3280270264292863d024636b40098e511c3902661d58099083e13bc278854102fe36cc24b81ab1b5a0afc229800e835718cc29389011b5a25c40d5821d0cb60844020856d05ed05fe27884ef0a8205fc6d68dd1001e08d40648cbf00de18d64dd83a882ff107c2938abe8133107c04c8a6f17fe05fc27784f10c6a3a9431989d10fda2aa2537c51d062603ec537867c82ff13ec76b8bff059e05fa04cc09907550b3e29382ce875713ec70182bd045a19141d58032813328bc20f84ef09e218cc56480330d960a246198445090e08b40ba809893c722b444f85e311650a266d984b1093206ac10e840913c60a2256ec4f109de1474417854f13a2054c6d6891b02d6282a48fc4ef09e2247a566c16b0af92b265738032958b1b5c0828a27095e0bb43f64abd8a4e0d323c3c6dd0f0d2ac6319890e955332f42588e98954f0b0c6684a818586379253fc22f1cb907160e28e9c8dfb353437e891d001d28be36e8a2e94d70b0c36b4a5989de13c4365803302d2093412382310fe529361728ed6947701942254a3597fe176c5ff85430bbd28be5a989b115d636ac36949f18a86010248fc34d13a10c7648f8ba102a6009418e495382da097469a8b0a8c7f18fc2ef453b834a14ec36e8a588cff031c16084f1005a00bc33f842b09520bcc3138a6a8a77069436e868d0a7515060068033069a191c5b4453d8c8e003c19e87ec89f70afc6c242cf8c8a0d1c2bb41a584e20b3c0d285270a52149427d80c7021a1c0a27dc53d04e2167c0d285250a52149c33c82cf09f613a45d580330572254a27dc4ff09f6003c1f983e907ee03242a0857d098e189c0b682231886278e289866891e305d42be479393762d1c5264703805a003c11a84c68c6b27f4019439794fe1af20d2c2cf04e2167c38e81a513fa379c01941a584e20b3c2cf871d0a7a37c4381862b072e391406081a50c6a003c1d28bc5168e08b459b41a58f660694019470384e20b3c4a5859f0e3a1ecc381800f006630ec3c947038b3e1c7400587028e3b0fcc1fb85768e0713fc71089d08c6b042c0868a2e898f1c7414641a58c7e06e42ef879303490e5e0d985fb0bb10b3e138853d059e19dc2948525175603244788635095e189c0188397098d18d6064870311e10b3e138859f0c6a0b3c0b98c1e85e72d1c17989bb80462d1231ac2710b3e37c41678635135615dc25783471d290b3e16782710b3e0aec3d944c7898e06fc07689ba923b0fc41f688e4916b06bc14547038e0628d21bac37503311ece4e88991123a15e2167c53d059e09c42cf8bab0f6618d460f8577068e32ba3d9c53d04e2167c45a823313fa1ecc019862b018e301c14382a9004603b417948b58a7a0b3c138859f13c6003c21589f1116a0bb40bf84af0c6e03042bc84c703fe0f2c1e1866893e3129c25480c713a20bb400749e3859e278c59a800f018237c44aa48b58a7a189c138859f0af615dc31b8d31037e031c45a49e38a6a322c01947b38af205c409b87b30065277612e8b4893a315ec698857693570fc41f6857691c300cc414c25d13a120161198495050a0a340f18bf68f7324641424793846a26aa092c9f110d2049444d4619844607640f182848a6f20bc470854a8a6b0ff406382cf0906003a1fec02d005e28ea138c535003a13ac36e827107f90c1e3c9887a833b11d458a415d843e05a40ce40f98a6e22a200ec01d01f2186400e880481f314d400e80f902ba00746b3415d89da13a42db825d02ba1a6207dc5231a5101be07d828a803b) (q (ReplayFast.packedGroup 6 0x7a436586668193002c00982bf019208d447b879300dd032e27584f109de15046f880cb028a0b0c47b818c828b0afc1168175157e149c6d240cb8b4606aa036c5a91599016e0ef81c28093239c24c890480270124316805b00260b1436b4013809228bc009805100da032c3168db3096a2cd4019840507460a2208ec52513d5032e20f804911a201b402d862d019600ca036c05b088e012202dc0491b5a01b46d9849700b501b6024806d1a71037e32f81fd0bb101b62788013009201b4185814b023a0c9406f82a502aa107c0a2828101e505165178013009213c4036830b02960514316841f166a009c3828b6d1bfe003c2248679008a06a20a5c8fb04b2052c0074155828a197c10e8705004e003c12c811d050101b6024806d1b66125c02d8dac80db36b40368d39009101b66d686cb064a037c15284f1002601240a2862d00da05c459a80270e0a06b46ff81ed0a3e30340aa4281817e23320b8c04901be107c2268edf00ce0e94079cbe3001d01b620f865f043a1c140368027001e019c22640df89e213bc14080488083002c020404b9b761a0a024c01300960c2c18c8049064a28bc20f80f302e218cc1b5863b0c721dd401980df0082329400787cb02ca093a0b8c0f30026012c18c8a2f064a0124028841f14d61b5c65285e281e7012c024841f02e20dac07984a682e30124701404b82e20124517801300a2107c02584b51b660c6c4d4814f105e154c29081e1001e010431c84050cd10106020803286370c6c0248325145e17cc36b863310960c8619085848be70c6c0b88a2f064a004c02882c50bc700cc190884b17020d042c2c8470a932894422434182da0d021bac10504e709cc257431b809203cc0254171809205be31d8a6a81bf1614425404b809201740094049945e004c02880df09de13c40198049009636cc10e8013063218ec1618a4702ea15f4108836703be19a2028c5a10001012e27784f101be00cc00980491c7a012c0288a2f11f606a2024ca2f0026037c02485ad09de13c4019863b099205bc25a8db3135208742a9866902a20fec4258171170105be00985ad0c76002c004841f02de30cc0338edf13520ea42a98025080e38040a9430182ea27a2024c4ef09e2037c01980491b660874004800b0c76004c517841f0a92291c11882c303521684705817512763b94131821108962c7c1ba41a985860c02024c0df09de13c40198c33008a01245538a4682df002c19280c9197e08d415f8635050d037e6d6801301be0c2c31d800f063636cc10e81a9058605bc108431b81be004c185800f09d60c6c3f9854f858605bc117824e8637037c009830b001e02c423e8f2f0c7613bc19282bf036a05bc40240df81be36b20b8cb9b0fcd037e2778013083e037c2d68daf1b22153c304882f08fa36cc6198993194e12b41d4800d02a613bc6d9841f1866264c25683a9001a05c40e1863b058630320b8c9931331037e20f801301be125c0b88a2f000213ac6d983250636212c0b8821d0c76161416183ff02d230343f98b1f0352077c2588199001e19a433c837105ed0ffe12d801502b905c65d5817086370ffc06f430189623bca0b8c3ab13d205c400740df8c7613bc1928013145e107c2228301063630cc23e8021194e037c25683a9001a0bd4176899903862efc425863b058630342c2cdbb064220822b6c0151811152623e8a3a8a6f00bc1d18d4c8a0316cc6f644b1858638c2229c59b0a3a20ba139c3ed05da289a02ec41f04e601721ffc2bd1d050ed61d9850287570cf417b431b80460c54180c41f088a327c619418586361532009ca2f0026212a065ccdb094e12a41ce80bb166a3ba2009c0cb0c5a004c5178001030a0c0428f85f5095625dc2a685d9063719a464a821f0f2d0c0618081850636051c78f431b8026211a180c0cb060209b4426418581960c040c2405d883e01742544301945e212c0658013064a058c27884ef05010a262ed81d90cd10a060918032819728bc065884a81e703cc6d941978c72380a079c2bd01e503be1fd8a4a819703bc25980cb0026058e4268f190fea261c34088470b1220f2065c0ef1b660af406580f3845a380c603863b0c7238da077c0cb0026107c25384a9197203bc0b1846d0096040c0198e0d0e02380c0798bdf17fd058e5178163032e107c06584a717fe2b3c1f283bb05ce0dac1928013000212a43e58bdf0cfa1c042a180bf0cd2009c1108b7b03973aec342419782c6032c35b8a2f064a107c009800102c60a0406584a7071612a40798c33088a264c04f884515a6389436b815b0c2e1df4512858312f1053e291814f0a99058e20f80cb0952031c7068e02828f160c2c4886882670b8c01386b503ce1532077c41f0196129c0188acf005a31c407940cb89de03bc25884091b6612d41928a2f002613ac2788001019600cc437888d115a22cc453863b043a04cc1988517078a19a442f82950d9617844d481df0d46227c10887f50b0a2b1a065c013145e000427780ef096210246d981c7096a0c9427584c91b5a07bc31d821d02660f1433486cb1352077c10880cb0d0205a46dd413389de18ec15f828881df28bc4258013145e0004077832509d6107c0e582811c7a0c4c18d84f109de00cc2778409026617844d48549017e003c42681470d0a09445bd8163043e065a099c63b0cd2) (ReplayFast.packedGroup 6 0x1afa277c72b0d3913ae2118421001e19dc18c8500893f14941df8d8f093d12ae236846706861222251c10d15ad127e2e585768933113c226841d090d02ee05d84ac892705b42d184918a4a2c12216c52516c90a26450821505110d0616182c5068200ca20dc7510fdd0f7e00a8bad0106297c0808d4087b7163c34043c58b8212321bfc00106fe17642eb8d95004a363a1bfc0010bfe18046c78d950bbd07ee35e81fb0d810ba6174854a85df272c177857a86ef17a434e4371876a10d21b5c6030d690cde15589b6864b181c46c42f3878a0bcc0f240f781ee1af2190c01707110c6e6e5844886030e3c30d85c4800725a44a6840f0d421a7421a81d501b60edc379801f0e4a1da43e3830100be000c01d8532860325342078435076e1d8c18185f100be00ec01c877f0b82124217bc003007212444b983db07290bce204802504450b3e01084c4854b1d5c2824289902e1ab45a742819b7200ca136c1191a110966269899712622fc2121cbcd0002065e121819710e9090e0cb8b0e846b299c40a42318062088a10fcc071a7e0a1a10ecddd1b0e0a1a108c2331169082e238841d15ee248a022c41d089638bc022800b12463c0423441ed88960e2433b841d0846195c6588c0e83d30b6c19b401b86ee006a0efc5a712a5076e4d583a8838b042c0d6405180a222c20d5c1ab10fd070e33c867b05ed06f62878a3c835b13e400084fe835710dc0cbc40f081a22120c4c4cb0fbe1f743f3894d13821e9c5248c7f0a060be4405417f8002215a091c5450e95042615e86d280270db42be400180021ff400940f98f9638ac19e8da681bb0bb41a640138026212a062c0c7144d004e06e84250002031407c81090daa2c4c0cb8013128224b4121867c8127182c334401380021b54212817f012600bc0918013067e0fb41a283e71a9a129c25787750f96189c4fc80bf135219a42a982230326062412541978212000406e80c50daa2c4c07c842503b60c840bfc02f084a05fa084c0c50002065a07ec51d092503e6062800111fd03160918001006603141628a8c818b000409180dd084a00cc0d5810916261b4c0d680930c96022c4a0846701f206f419d8369144e1f2c2a980c50836093a07cc0dd0002048c2128033011625041938109162606b407e861703562b4c0e1833b144e1f2c0628249001e094463b86851b761f7c4a2896901f1070e5698847028e25120deccd7135e152a0d6c0dd0002048c0198c4f02131094084810504e625020d5c0dd084a048c00080131ca203f401980c70cfe003451340fd8002240a06ec001002603740de80fd093e18f436781c5038503f60de80dd000206b40e186410746317436786cd095607140ed8677085a37cc38385e10cbe197459d8351108e06ac34287df12d2213466e80fc835709445bd8d33195103f642c81ab01f9076e1d18641002614dc46884af0c4e02fc59a8d96838b0e8c292891709462bc45e985788387000409180dd15d62a320dec0dd024600040d682bd18ba14d401941ad800209b406e41998366176a06ec0dd1095058e3198e0281bb21040de81ad0002070c0b1840d0332071434080010126211c2c48b81005e1a14128840d000228dc406883b107a005414a84050d421fd43c289c3118e292402b82f901b9071634288471aee094451b880d1092214428b822508b106660cc81ad1d75070e0d681bd038618cc0e2816f1e3225ac5c041c5824618cc00086d7058a00cc0a187f5130e1a141288b81059e1f2c36b82c5133629c433b81c50ee9070e2c086810fbe25a42cb8142837b066442641ad8026066409180011c0608b431c8033018e0bcc06382c1050d06ae4b58a24835323fc575419980021c620c6c1db037d05c645d816d02de38a448d416f82da282a0a5c77f13c9051628e8d18824700040b740999242054401340518a221e2a024c5190f9d00066d68049000218a400982710a4a190c27884ef09d6082c10387b31926177c2d28d52800313ac420801309d602640a584c90092048c24f800102c6211c41d81710d0216242c5883d146e014428c814482e30124091814b1d75058e009883e8297052c024415584a238b45bd409989d6012432184f109de14941808175013215e20a5c6430db60f7a024c4ef002618ec02482710c521b742cf820b040225842be83c506da27d20a2ca3700a21f3c41283ff101d014641b83ff103d0126009854700a213ac0a2849f0092000431d8ebb17021a1412883ff14b22b820a2c84b09d6210402484eb00a20004278814517021a14128836507fe29620a2c013099220fc024835503de1f7c3ee87e7129a27043d38bf1160e29242818505076a0f4c20080f10c09032e0a380c990d601b62c7889a809313ac02880130092127c0b18051000218ec27786db078a080447b4049909613ac2778841019213ac31d804900da2e02024c4ef0196052c009804900a220fc00087df0fba27040a2414b819236ba0a2c4eb099210344e3837e8197212c009804900a21324275863b148e01b45c087df0fba25a44e08ab3094a343c6e981bd10e101b611681691b9d012615f80491ba1014631d80510b2e14746af405b94a6205a028c4ef019601444fe853d0016032402d8175058608c46d2405b93fa18ec10f816b00da05140cc83710586303402d8668828b18ec58f81570422))) (q (q (ReplayFast.packedGroup 6 0x55e13085a7000205b407c807f0a7a14045798374828709c40a184250b4e09740ce8a7f0032066c0ab8a0082fb09740b6819b140214dc0abc1e102ad050e00982e90002069442681430fde21044a384d301b1056612e8c3e82830d243f6412581d21d8207cc67b0cee077a04bcd7700a313cc47e4037885206dc1df401d899e2c7200bc525191218f4560810d035a2d8c1f988e48027007436f80171766014400985b50b3e064c41f8471083a1a5c0928044803b014400e401780a2005c00ec01d107d005e41d8051107e004c2cf88470326004c2db859f002e056442086df171616044ba80f9032e0f3c47f84c9142a1e443ca876f0f7a1ccc406884506622674411801104a6046417d8097012a00dc60c40f98662010416286170c5a240c56984c9125501460ac814112a210c400b80130b3e16dc0c986df00a203e4420405180a2004c2cf81930dbe1434569826b0bee18b41ab85d681f32b8c2c0884702fa185c36784c901f105f62c08cc5099206a462c4159802616d441e4141802616d441e8193108a014442186df02822ecc427880d099e23bc3c18a668283004c2cf805103262264422884111d2211a07cc845142a1e443de876f0f1a1eb419883030a1e26741b1892702fa208a00bc051002e03e4238840b0dbe064c009859f0b6a2e2c022801d0d2e04961058239140a19f457a8cbc81f3014403bc841082a210a028c0130b3e1b7c03b8270803b1b7c28c8a04802f210c207883e80271b7c0098cb3132a005c35c8d66802f265436f8013003a1a4c0ac848108ea0494659860f0bee17840c9884f00022b8c111805101f2065c02082c50c2e193448184c9108a2b4c00b814110b5005e5698017108d056609286df0d261a540ac825f090a25444274159824a1b7c34a82510d26265400e80130d660a3c65985f70bc2064c0e08479107a21144118593107e0c0c34581590f69070636f869504be1b7c09284850d25049636f86930d2a004c359828f196601dc238847f024a070411bc2af107504964ca86df003a1a4c23d847100ee183c2fb8193046e224c10a8887114621a420a8ae30446014417986170c662b4c0928d54846f01dc11b823f105a20e4413882b09961054571822300a20bcc30b8633024a2aac418423f80ee213c4218841170a20f457184150b26088c02882f30c2e18cc5558846846f1434569851111622b8c3198aad0e3a0bca0e0c6b911321b04128880902b31bfc508883a80ab01540074013803a183c36f80130c9e0564368820115a2088a0acc6df15a20074307801311a6088c10081fd1946359a075c7cd1089004e36f869504ba004a020c6d1021a1b3a009c6df03260074009804112a20144075895902b2065e01981ad0c76243a0acc60f15f21ae42fb8ad311a6038c47385130bc2266416289030da2132430b864d108e21140a0c83b002f005c12188411092208c42185870f7e24ac3d583270dca2d32075c6df008225443498695003a183c57c825f0909014659e88fe8083004c00e81930dbe1a4c3078af911ce144c2f08b8f008211d444c884f09fe359a020c125109e211411b883c80271b7c3498695003a234c071860f15f2239c0c985f70a2617845c784bf002611d44a8884f18da0de441e4013808219cc112801d0bee183c473851311a6038c36f8695097e2e3c0c981590d2603ac0738af90c1a121407c889909ee213c009823f067a0db433689f51c2615d42b781c10282043a009c485055608ec00986170c9a1b14401880713861e9c11a805108a9010600e85f70c1e144c46980e30dbe1a5425f8b8f0d2603ac0738af911ce064c30683eb090a010407ccae30c662ab44f68033021a1b42020c485032e056444c84f718da010411f833d06da0da433689f51c2615bc2ba81c1021e03e40a0c141010b0214007423f983a178c5af857d0fda19dc5d3823f00a9178e3268e131b4e043c660823f0af50106155823b0026185c326804100a30c9c6d38cc10af5010602080511121004e009866c87d7183c57c88e7032617844a883ea897f08b414382bb0516310c11d8e13027e15e21f5c475107a211442783799046164c11bc843107e20342678303164e299a020cd5d12662eda00ec0410dbe1abc35880ed0d2a1a4c1bc802703c619bc36c847b06da178c000801d0af608dc33e8a391be1010636f86af0d6203b433b869306f2009c0f1866f0cce0fac36c847b19860db42f18001003a2b0c709863717562f1c02043798dbe03b401284bb07860c8c25f82a283271b7c2d5860706f21a5435786b101da078c01383c707862b7c0c9832286f3181c2d586df0cde1a4c35786b10b1a03b436c802706f2079c56f46018b5a18222ffc1fb152917ce69d8d3915aa00ca2f8c841170a134c174c001109d01ee03d8daf05d2003a2f1c6af17261ac22efc51d152d172e11186688b8b0d9c72343f787ee06b22a3c5a70fad151613083608a830fcc08580328a7b096c7114537801a14a44e54061812a025c01b80608a6b0cec45e44278cee17641f885dc877f19dc21384250bb2177c1df83a6885310a4213800e8a670ae462545199bba1b7c25d8cb28a03233c53844ff832e203442181190a0a08b43d187a10ec6251c61844f985562d2225fc53b132a12fa278c4b504e1019e033800e885710ac4aa41498376052215ac625056a) (ReplayFast.packedGroup 6 0x98623d822d0ffe10742b5830117c60cfc130808909fa00b415d86d48dcb107423887390fb6131236fc7970f611a3608c8a7886c320ec34683610d9d0d9615e89b106ca042c36ac107143d1b4e2fa85af0bae0f9433241c38386361a366c031005a06b20d1c1a303c91b1e3b58716870b1f2c0448c5686a70c641c2838907ce0d4c6078d9085e71b7448782f307d20792362c6c50626099a362c41d04ce2f7c23a46b78f96093a359c8d30d69172e20e8bf8869700c431c85ca859f009416741578696055a1d5c52707550bbe05e841d02e60bba118c3230db208c4204416782ce02f229bc61702dd059e0b3853683c3008404981e112411abe19380fc8d5b277c7098d5f00651a8e2d6875e81b3036442746418232095c4c2868887fb3a5432040c5845a0314019427387d219a20f5c41f11d609cc54e40238d46008c20f83fd074a14ac5e28db303663afc0f5875c8d47008c00680c70d3300b411680c58576131a05dc6f914e5008e06380231776361c15d8c068047008c6c3841f021a042c1b780bb1789008e20f8d87005e0314086836f178a0ea401180c7051a0bec09b841f018e38f4222844d02160434690809f0499120e4598a21113d02ee0638287180e0e7424180bb004d069607d81a505f5190e29085230c850e564468efb0996000444a40b5816a1c2218bc5f5062d007e00f83948d2f2c8c43d46578cae22222bdc841108633cc41e450794ca141a1a1c85f10aa065c429408186861474040859b0c8a15ec70889d08d2b14a4044468b8da21b3c73d8b74869b096c1a6467f8a46148431f42018b4227d410089708ceb37c405f805483771d8c4b940b9837606cc06180b90736009a1cac777072919be237831909d61f6a336c677085204bc2a642ef8cee0bba333c00f004d182e3e5830b0c15198e18584448c4b166c33a86250c96271232fc7e10d0915ae2928c2087ab0f5428242ed85da192c172856a8caf143c44346558a3e236a223c331088d183e292860e8c9f11fc4d246478616342c22546439d2a0a2a320cdf11d2e02c4256451589a2219213cc515044e1c6a06bc2791baa035a13cc2790d5d02ee6f880ed01d202ec1d280548c7f0194225460d83ce03a401341f79be23a5425681f70c190c5e28f854d062e152a1f8cc95006221b218bc797062e0c341f8438194920be4281838117e117f628f88670bfa204c2a5886d062e0c340188c9507e107b611681ed0712264c202821f047e2732301c42108921114034860318f918f62928bd0812b046412980948c6f11c40224635957e08b43ff80bd03760fc4213863487e317642ee83f1074d18d64dd862989ca0a12312c62511b9189e018802d035a13ea312c47b1b120c6405e812f13e50dde12f83768adf10742388ad90ade112a308c22d140e107c55f8be31d263a5411f84ad182600cc48a86548c1f18ac2ec460d8c1a01bc25484ad07de00ca306c0c711e5182e33d84448c13138c3898c39153118164c9821e83af132c0eb8c668bc7014c516404180822b8401945a78a4a08b455f8c8b017a32dc0dd891d09ca00cc7218b088b27149c04443618c72276200dc47f04be2e2c1b0869913c21b7456985b7107a11fc12f86990b021e744238d67109e1f2400d88408aeb0a7464342b385662cb22b7c3c7197907e62b081f90ab9099e238825f008903c626587df0fba1f9c4b489c10f4e1a840ea8763082a115c55c85050efe123c078803f0e12099c71a4547882a230a2a2c5a302da15f229ec679183514ce0ba8bfd177d01b60a3806c8a33167c36e8a810c662ac44b88665058a0fa401944e789ce33ba280cc7b0d0913fe27f8103001113fe77f8103001513d64d686231891091e69a824689c7138c15986c089870c9c63f401789ea005a079c52501e512fe23f8d0a88f304bc0a944758112082a22dc1190859111e58e88031386298c22d89d50ac910b62658a831901108e2da869487d73c64430437788fe1a620bfc4d7099a05fc43142f786121dec2004029881e123c24682f7016600a41ca426998f20ddc384826918721afa1efccbb124a1c521e7c4c908c6325c35e40f589b203d21dfc0db0871000e4a6800318a10de612d847707bd0dd604280b700a90db605e867c86c71f2c6d2435789a6348a180c7cb1b81080e28b8300823b18f408e40df8406037a1a6c22f0f3d0bee0618702858f18ac21642618852184211fc22d0a6508e631e8a60819b38ac3e540bd88420332007c0bd001d02de05b800e8187030c00740898112003a031c063001d0196032800e80a7014c007404d809a003a066c423001d011e023800e809f013c0074035806a003a005c00b0199002600480cc83bf0cfc23b846a838300c401681ad088d06de00a88be8353225c265888e834b361c4dc419d99be1af2079cbe901e502fe05f800e83372dec78b8a88832f10344e9868483271034068411b881a03fe4ed8684814b19e4125813b18ad006e20e808304be08b445e80a50036273a06bc6b3097a035a052c249014e029407f8069023505f620f8db3088a112471e8315098505ae23d89c882b315140ac847b003211c42d3817c82af384c2be414384e2050c13087d10286098413885a7000206940c9816b02ae266c1638679161505ae2d3803102d6362c2be85270a8e0d320c9c14304e200040d286371c26)) (q (ReplayFast.packedGroup 6 0x17842fc8b350d3a1fbc4a3836d04c20f24372436d890208b43ff884f0be2283c360836d001e0aac2e7828c8807100c1fc404f8d3608ec240804f0b560c643d4847b16660d4c5cc84070dc9013e4278843099e16ac11d8481009e09744b284be809f12042d583770476138431b820b00e2013c401872f0023208c40680111079013e4278843099e08ec02744f19006201c4e187a718ce08d2270c23b109e210c26784bf908e013c498857a847708ec240822f0b320bbc28e8abe847712fc34d869d0ff21e9c240859f06ee08ec2f88b8c847712042cf8377045a107423880dd0b3e12044b282bb057208ec0ab803289bf08b447644bf890217842d38a3086c30af4380836081a7034c63444a5801e0a2a240c01309011216270870289032134003883e88f30034210836d05d6111425f844c863b2be418e437986f20c6a229c651126d113e2fa851f0bb22a7c2eb8b4b1c7505862968d128253058409480051435073e0bc858b04c6073c511443b845a2afc47685290a4e0bec0448b03049d0f5608b83d487af035c35383d688471ad41ebc9b303662be213ac62d0db609d436843c79806380c0dc8b74819f12f406743c598b21532004c0e100110ebe08386fc863b02f4331831c828716cc0a1438d80ca098a1bcc60300c90dce1168629065f1be414640b9837206cc05c80330732231433343178a1e13d41ef42478df20a120e2c2bd045a18e41fb81c5020e0c5a117c51d045e091c066867c8643264c306828a80bb132444c8db300b908be2cd851d06320c841178ba08643147433e8247864213ac18c84530b3627cc23c8b010f2e19ec28e89a30bc2091c303862513d20cbc227851300b218a442f819b10c10cbe23e8262864313ac18c84530b3627cc23c88dd0a3a268c21d8319135219340348320848f166c28e82470632114c2cd89f302da11e218ec0bd088a112418a8067004d07de6c381f684ff162453a413d8fbe1d8c4b4869d078a03c2026cd270dae176413f841d0bb2175c329813d19720c4c026846c858311f433f42bf921623fa13ac2c1057e00cc31c85f711fe0fbc2ed82750d610c5e4a58ce7049d0c2639b83b080a30144574803316ea2942138c6330b2e27fa10ccaad0c6625c42a283f31aed01f603e846c82a7148c33c879702a6190c16741e5871a12320f0c379069a10a207ac7e70f4e1f744a380f4837b160c66a81cd037906762378758830309c468b801a828b045c53c40dd8c0a112406e844a828705443af40dd878e131407188f481ab08b4011841f14fa370c30887ff09e20f5c6d940d392622caa020c9ab01b900e63a88972800f00e412f80070f0e035201cc00701aa00e449780d5000e1b2401cc00701aa00e434e85e10a3100e621885f10ff21e9c28183fb000e035436e859f159626040f28484800f035436e80d5008206742188143090a0d542f880011086078412e81450a620c5c0c0840f0fea1fbc3c289c30ea210dc21a8847109212342478039075e0b74184851701a6001c3b287490e6a089c406884109be02ca0a2c0d5008206742f8800110861a6c1b0883b0e86051414441e1808206742188143084612120cec143090220f40a18481008217c406a8431033a078452d8b250949078606a83611e2d067606a8001108623bc3c287f503030d8478c414381aa0d8402080d50dba3c5c2f88b910285010606a86dd008203520a1c43314f103de20787f50fde1fe43c287510f4e10dc2478a67175200e402f40d5909e050c42180f701aa133c2ca883b009e200440387a70e39013e11686c10d7a0aac30b8d7905ae17d4534851f1372176446080530372013c50f40d581ee213c0a18843099e1c844228847028a31e461b86a50e1606042c085b5107a035419787028303213c267819d0302188c38141458fea1fe43c287a711de299c41e89e7101903de42781431086133c2cf814503021b0427182ab028a155442781431086133c2ca883b045a103c42280f714ce1e8c3d0896914320f7207bc4cf081e20343e982190492210403880f717b1060642784cf0301067642784cf0d7a060640380d50f4e0dcc5c641458b3e213c0a18843099e165441d822d081e14744a981450c2e06720a2c51d0b3e213c21880fd028a0c9c0b9890905ca171418e81e117b6054c3f585e10e35050e427843104e214ec41d8059030214dc0a143b18072034c05940d5909e20044b48a730b7e1a8434e81d50ec6200c3c2840f099e123424783b101aa32b4477883c8e3b141408c80028e371e3c4204317800216c418b40958b3e0252072c0e5023d1c56009884c81ef1e344e1894d1006292421b82ff01ed1c1e06182868e0b0c14524470389c607ec46446f391de22020a1c2710926050a1ebcb3503661bca176c3d7163503e628e8953133622ec07c82ed0f950dce2408cea85e70af416b40958c662ac436682f28023004404a4041808218e431d8b7506e5010636e805100811c0636e89708dfb00b416084c685cf1484173854a872719e41c946f981c213fa379c5db1d2a0e8c11f80328727148474a83928423000442140cf89762be42598ddd019e084233fc319153e19dc33f43658cee1122100c5b9080e0e22080c25b1846092a054c06901ce02a2053cb71038a06b408080a683cb1684319820103c90d8636e826506ca0d8236ac0e1047d) (ReplayFast.packedGroup 6 0x10c5044159800e08b400082bd009e3494128807109922dd442581538002210c34287dd13822df442040f98002210c4b9888080130a14004828c81e7361c38340d5800e185c4598249049e09440c340c38bb202e42eb40b594a6207a02bcdf119da231c17c8057016a10ac6c38054816b37c4264849708aa0c9c24d81c300a902960dc82b91819025600388b3103e00040d48a52811b1604193855907061b0c17c8d6d100501ee00086070db60b0446c88df0afe03b433c8523098201ec6718af480930af441d82c51086213478c8f170fea25b44e189870b021a145c08251011a20f40f08015068221042f8884718ce01c40248bf308fa20fa046c3db0b1221140b8884680e73aec03587530d0901ae003884a8033107455f822d0026015474a80c300660ae4127817509fa30b42334013845a04ec272824e80232c4442140078902004400386dd0b3e0a5c5d889810129001e00c883b00b2004c4268007107e00442cf815901f22b42008c01309020044035864f109e00644268f171076269414c84710be2211c406883d108203641578119054e0cc44008807085a19cc20c835712d21d543d3807303e62e7c1378ba3016901ae00880191acd00462408297002211c423f806a80231b742408297159616dc0088b8b00d7211c420883d101a000422d88428023004c4268007107e004c42680191e2e359c36e86a112c61fd412f82670e5e082c0388010808b04c40c640239b0e29b45e8401b888a1f8c1e583bd0bad00661168481008a107c00c87ff01e6035200cc045090208b4009801b04be02943028019180e36cc0354019808a004c426822d0902107c33e808d0046006c12f80a50c0a15bc2f88019190a093c09d8e950a4e0bac0bb844b03fe0834347869114ed029600d804500262134011808d04be08b4240841f0cfa000442782ab0572054c4c9856f0149054e009884d0002213c0f580a58be20602011c08d003601141168481083e19f428e86c5004614842918e95098e1b341c94023808a0004009884d090208b420f867d0a3a0064046801b0d8a14842918e95109e008c15582b9047a25f401980550fde304c221806713521a8456f828f02a5023600d8b3304be0114009822d0902107c33e847b02fa0084323808d0a4614745fa85b11d2a18141a982b903d5023604685b5014902360228013109a000400d848104be11ec0be8021011a3484116841f0cfa0d9453987f70f86112c17c813f027612840908a31038e0064286884f00460994146836f049e0a146428465051e078c4718327092a00cc30b81ef072e136426b88c90e8a069c2e388a5113a20cc2c389be814b0114009884d0002006c240847b083e29cc3f789471666213c15584e5047a2dc423385f10d81023600d825f090211ec022841f02fa00843238b33045a19f4011852f1d2a169460382b9047a00cc02a8c13088634ba00dc48102d6006411680450902107c33e801b08e225944f8873908961f6c04682f10ace335c1f98385179e3482046c481008a008c7678a9d05723a0a00dc481008a08b420f867d0032006c291851d0a42029455d8ee5011a10f41fe408d808a08b4240841f0cfa0064009844d096a26a456f837d02a5006e0228013109a17c41168481083e19f4000884f003614a42938e95011a0aac0c0c98b14e502361168f2d098d006e00c8045045a120420f867d004602940c082ab0e2204ec297801b011906060228013109a0004427897d0fde29ca00cc04500262134000884f0902008c116829904ba23840c082ab0b6e0ddc4b280190be20664538897d0fde1e841188db3046a0884424819f143205440f6886884630604240829904ba01142db8965045a008c47083770032066420f867d148204ec60980c108f23a520f6c89b088e22720ccc245190a35ec5e5418190520974022822d0902107c33e802313ba05ec12484c71d2a0bc476781811909021607682a8808b0d84022404f826e0cbc09c4045808a1c52023c41d045a1ffc53e8088808b013c427823b10861204022801b099e213c51886f710021e8c35e8799054a213c50c87ef0ff2251c3d38b1d13410116027823b0d36120411687ff06da18d429680471376011418a8bff078211d427b8351010a0a1414381b91dfe285a042c2bb05720662022c04709021a6c1b686350a5a19dc11687ff047607b4042863f088a037402283c3077a0aec15c84f706a20662042c69b03da011c4dd848106da18d42968677045a1ffc027823b08e211fc27b83510032021422689930c0a08fc14582bb006617542e88402810b120423f8471004a08b43ff83c3077a10fc042805504620974348868f064508c61168c5704922b442db8cf9050619642ed4085990a021411f81999b863ab2023c4810d360db431a852d0cee08b43ff884f0476210c13085f1033207b43f1804708fe0064118844d098a038c0768055050e01c415584f10d8108c6240822d0ffe019c772802718ae06cc11085b70642067a023c4810fc608b43ff825d0d221a3c36c823103c60b3c0d9828b008e11320f6c48102d611ec2da825f166607b4349419989021a6c1b686350cee08b43ff804f063e3b040b5829908f60ddc59980dd05760ae46e18033080a0e1c3348d8f0332088a130c481045a1ffc11d869b04c211d4372436d809e120411687ff0d36)))) (q (q (q (ReplayFast.packedGroup 6 0x2142e680010cba014c27986d707f20cfc044854308ce019c02a80e3089a1224024806a80cf001c03380630911021604380b700aa018c0394053809a213400380330b9e14ac29685e1001618b434e87f5130e0b0c0448c0d07b20944025884a801f2cd43168053166a021433c852d0a56173c0078a56810b021403585e1009a002c3168001108616fc1168e03057a0bcc54281c10992196c05c80dd0d3a1fd44e189870d0a0944124807116fa035206ec04d109903564438a2513ad02e615e822d0a820fcc1278249006605dc128825b166e347404a408580d61784026862d0c4e021473c80330dae041c085822d13320924147825115122132042c62d010a15dc1f98e02813b223c4388c7f0e9a1f9c1ed88a0810b18b432d8a8480fb277c01940539c060f1c36a8b74809b17dc46f86db04d617dc13a862d000203b415181e303ba0afc6d1852b13f636d2021c58f19d100de1488502805b17b4078401b8b7215b2005c01b057a006c005862d0bea058428f85d7017200b428d85510b5e04d2016c01b0c5a17d428f85d7000221b41f78e028037147c31685f50bae002c000801b0b5a15341f8851a8037147c31685f50bae002c5a581850b0218b428f85f50bae006c5a5806b0716002c71d86db005a000442186810fbe25a43b1848d082a0f8a016c001108606a434087df12d21d0c5c3401b80d6147c31685f50bae0e2c00580010d161b6c02680531696010c03e8031005a081c06f886d006e1b5c33484c90b020214239801a810b000442186810fbe25a43b183eb091a103c3a1888080fb18b42fa800b0a3e175c021800116ea1b5c03e886d0dd101f631686d70bea002c28f85d70086014c1f6895f1d5e1ba2021c8f902c206e4019842916ea010a026c62d00fa1b5c15e862d00fa1b5c4d385f50a3e175c0058c950a9a15442e185ad009a3aba03ec5f50c5a147c34586db00d6175c005800109922dd427981b901be21b403e85ad0a3501f65a586690b021a043ef8969151e07c2029c5ad0002014c1dc83e505ce0e9a029c4770cd207f40ec8223002a0e1c1c4833f10d9013e00380011086223420a83950919010e1d083ed00f9002e2fa8654801300e415e822d000200240168043049e153c1028175050a0a342f180e10015010e004803100720af40008373040a08246928e0304a213240218083009e02ec05a404f800e00e4004800100620af41b980430412380c04184c91166278c136881c808700240008031057a0dcc10481808013001c4258007045a000415e80090086013c69280d5050e09440ac813f0cfa014c2058131035e01c401c821f010a098c03f8083013a244c217831b1b9a012c31c87dd1c062704264845681ab08b400082bd0012010c0278d2504a2056409f867d00a604c403880391086040c4898dcd0c72380c2648b75085e01ac0258dcb0fba27045be405380a603544cc4053857a05ec12d88831c06185c128822d0002013c0ac813f034204c401c828f00a6022c06e809514622a2206ec007116622b4545889e81ab0af40bd825b1106380c1168001009e056409f81310206014e31c89128087131c0b582468013002411682bd00720924127816500a6063c669804312962dd40e282730359014e30a80528087001c11682bd0492093c0b682510072380c0218a310d3a1fd44c386851095010e45080d51151002611682bd049e000402180dd026e002414681071c06192c08440dd8072010c30a822d057a014e59887b8808708b415e824f008619f409d81770ad2149c2b882fb1c0600cc1f486190cd1010e003822d057a0924128824f02b600e4000804302ee2b4c09b813900120a3414781071c06185c02988ad113e229c41a84830b0e1eec3fa405395a6012c6dd87df0fca25a43de855f14e622a2021c22d057a000458484c700a603740df828501c2010a06ec2bd161208b400080210087002c1d781628073010c11682bd049e00e409c8c03040a2cc40df80250042076411682bd049e05c466980990cee14840d280330c7209cc7014039845a0af4021824f007204dc102827d098d00e611682bd051a0384021824f109a00044d480dd02fa00e40b88b75001a2c24097800918b2154c017866d08da119c1b4834e8073213402180dd01c226a4055828f045a0af4124824f000200c4016854f041a07fc0ba800b0852380c26486df030e16042d6834f000e0004421826312be1a844b687ef007221fa0c3c6690aa60f040c3840906ce11a20c3c3c116da10220bec22d057a093c0be8171041a06063668e0282fb08b415e828d049e0004291812f0012041c1e2417182ee18cc07e8e0307e6252c01940dd800e03844d480ab051e08b415e8249049e0004258816d19a6096c0b2818b0aa60aa417c817102fa02f40a1848701b905f600088430d72090c35087f50fde1e143a8843510ee123a0b8cb750852119c701846d06d218e44d74043857a08b40008043065e0a12021c043057a08b4000816b0412380c366808908c2148455f416b898e06fc01084fe80870af4116800102b206d402141599c860022021c1591c06010c0458dfa808721340ac8e03045a000415e804f1a4a0944090807100861a143ef89690d420a3c4cc8639020600ca021c0070002210c456888d072a10545be878d13861d8c37b848f091a17ac2e0877f15fe) (ReplayFast.packedGroup 6 0x123c19982270bd217ac05640dd8f3a002478d8f170f1a25b42ac8c7e818721244268257101a211c5bd8001109e1e7406180d585922102061c083069a10a40f0883d0b121a043f287dd0f7a251c5908a2881730b0418c847d09d61f6c4d440b787ea34c4324820f049d02d623683e713de0d3a054c08304b6092a04ec6790a5205d4293809c814b148429180888147046412b850904260b6204ec089049d001e00381ce812b001c4ad4085800e0e32039c0070729019e003849880a7001c255404f800e0d0a026c00717c9012e00382628093001c456403d800e1b8201bc00710dd00b600384868053001c4464025800e207200fc007114d005e003889e801f001c2de400b800e16fc35c8001108618b4005804d001e005c012804b048600a401b88b3113e229c446839510fe007c474806700920be40168a48806f1ae41218001108600dc450888f1152220404e8095144a16e400a8188806f00dc43d887710ea1a5c0398878806f00dc10a84cb099a010c4448583144a25b455087df0fce0a7414d830500061e9c1488aae806f294c00187a30fbe1414281868505a21a843fa87ef01ee1e143a8871f1c7212343b883b505ba2ee200fc0070d72090c00088431166227c453888d072a21fc024806711d221bc2dc802d1c720bfc01b87a50f46270c4b4876309b61a9400f804e806f001c2818a6707f6207400180150f1a130c1c1402d8f0225343c289c10f461fd426d85030d4a0a42014c0070d72090c00088430b7e00b4459889f114e22341ca805310fe20d4024850f00ce23a42c3815f0e121c343e787350ee21c8c41d8161006a00a43c0894d125227043d18935006d00a6003887f072a06ac71c805f05fe299c5f78028805b00044218dbb0d021f7c3f287dd0fce1eb44a687630df61ef44e087a7005a228444781a91152220407c88370a2a31fc26d8705175200f412a8333129d00b66dd802d0d01012e00b8025001e0134005862d009614ac2eb838b00a6000442180851142223c0d488a9082a38245124085908a211c0008843005a2892029c0070a56175c1d0838b001a000442188b3113e229c446804f00a6143c20a879b0e9e030c73c87490ff20894617404b800e009400b800f009a002c3168085009605840e082bd02ee0d8a016c7df12d21a7442288410e4200b2042c0011086002c0268017004a211c21880a3010a01aa051c0071096002c00b88470a921f744e080011086013400b8025108e003c31680a50b72005423e80b50152175c2968065014502a62dc80a90776080205ac677181e175c18a80a9874e0f9430940a388fa0054000844908960c5426280a901ce094405180710be2054a052c841190220f204eca7b0139021605a8085110e195c40a8583144a095c08c8a5312da1f943f3818309a2133414e829b0f7a1cc43d3870d0e12142c3918713052201841ac81f8810b10542658a53102e143c039ca2500921f7c07886f680cf0a740a240498bda1bdc27787a307590096024806b004a0134005884d1e361f7c51b884507b620340f0883c809300943168e03014a2dd2012c00f009a18b400080250062012403381b9136617642ed852b13760e9a033c00b009a005c025c0071096213441d8dbb16f6174a024c2c3004b18b45ba86d7004a35dc0038017001e002c316833f07da0f9c2de85db0cd207641a540258c5a2dd4701802516ea18b436b8017009a002c6bb804b009211b2025c00f0c5a19dc21484270bae06c41f2834a80930aac041806718be3aec0254025800e18b45ba86cf002e003c026800b0cc216f401281610092020c0394067800e20d440e825300cd012636b8d7703be01ca012c0070b7a2dd436b842917ce128c01983f90742022200bc00f0c5a005c645802516ea380a012c007001e18b400b81610a4a030c11c838b009a266414780251166013c20d86a0804b18b40078239010a149401285810716013400088430092223c0d48681082a3822042c00f002e322c31681610472149402680011a5a16845af811d067a39e46c789bb01e50126007862d002e058429280c3047200942c08aa3133100960208576802f003c11c838b0c5a14942ec804d0002005c5e98205026e00946c78ac30b0201247668053800e22cc42f804f08361d0a024cb750852316c36b4017800e01347788490801f00042fd800f0092005c32d849f09222f4c48b4049801e1784026800b000201240298085016e02d60d480b4816f021434e87f50512261c51b80b6810b001c459885f103a0e5414a868c80a7001c0008843001601342f0800f0092023c02988b3113e217c453888d072a1a7414a850f082a1bdc53c87f50fde1d2413c878d022608a45948b7d00ea0ccc377872c80a7213434e87f5130e1612024c00f166a1784026800b009202140358001108617cc0418847017219ec11287cb01aa014c23b81470d021f7c4a689690d3a2284379887080a720ec041800110862eb445e8b750d960cec4de8155028e066c029850f11410356239806916ed02e633e8429069a066c4264085800e003c2f0804d017222cc430881f010a28da05cc00b0bc21a743fa89870b0a01aa05bca251031021e0038328810b1f7c4b48cdd1099012602485f280cf001c459885f0eb62072029c14b0ba6103c4404049800e18b40268b35001e19dc33c852d0a56)) (q (ReplayFast.packedGroup 6 0x4ac5a68539024e04bc542883a825f084411486eb021a0b6c63f8840825717942f383d50e1501460358847007221142c180ad0d061f7c42482110faa03b43f387a70fca1ef43e087ad0db602a439087b7133e04ac09785e50bce04d441d8051108217c45d48d4f066a0a4209ac7e50f7a1f7c3b1806b108e00e44228583042208a438c810d099221045ee86f111a904be0958b4d0a72080c2e382db03ea072446487450dce08a40d340ed80d6211c01c88450b0602b434187e70f4e145410840ad800201aa054c06b000200e442280ad015201ac42386870fba2704076811b9082043636d871915c62dd2076c84719020842056c039108a002403586b90db6375c028883f0486010a054c84900d6211c2c1884d015a3c5c5528a208073211c01c806b0002084408d86db0c0e2a4c1928af501da1a14013810d15b61f740f380a913821a8c41e8409190219ac420863b16ea1c6208dc06b0002072a01cc847001600e4298806b0db6375c0008051107e21042f88685032e0cd4198811b0fce0ccc3d3808d0a05048e42085f1024501e603c8032824710543ef813d0bd21bda08ec5a302da055a053c62f014d044e36d82188223122c27e410d89161302085c48b09ed04262568842820f129c42141058952210a080cc55108503e674a8842817f02fc42140f78972210a060c0c11085031e063884281e7127442140f18966210a073c4b71085038e276884281bf0e8c42140dd89d2210a069c3a51085033e1ce8842819b37c442140c3884a210a05cc41f108502a636d82be814f147c36940a18842191a04cc5af013102361d982f680ff103c0f2407b8f960dd203bc451033901b636d827080c710740b340578a4e386a008c25b0021011625d8b40808308cc067401b86aa01b200ac2e50b890046041834d0852015a000cb7b04a2095c4068011108217c40228041000220f400a801b0b52057414040018022210402280008023095c4068b7b04a2020c1a6842903c220f402b88470b1201dc0ad81690022185c0318db100fe08b43e587bd1076158c193807b1c0e0abc427401196f601dc0b4883d002202344278b750dad02365bd8257101a20f41288083069a10a402b884700ee004403f87bd1b6208b441d816902b616241578a2300f6212465c8b6080ff1f94543401196f6056c1288257101a020c1a6842900ae211c2c482ab048201ec1938a870fca1f743de89470ac2143439080110a7e213c42482bd06fd00464ae801080f72dec0b4825101060d342148057108e11b45ba88eb150e213c63d884280ef09445bd8257101a020c1a6842900ae211c41e80a9049a08b43e5806300ee11b425184c9150e1f744a380d90586389a03bc2ab0f9608b433c883d04a22dec12b880d01060d342148057108e16241938345197235dc42783cd1092351c5b04063855609445bd8257101a020c1a6842900ae211c30b891108da0fd45438d770fba255c427405782da29c412686790f960d2470d891108d900065bd825108a217c40208057108e00043ee83db108a384c0b7400188a22dec12889471382000422a8457064e01c41268a71045a14f406c86451aed00065bd825100ee000442780d909f21b0202bc451150e293c3ee8071128e27041268a15055601dc4cb82e8808b11442f88b7b02b605b44238045107a162419886810fca1f743de837a808b2dec0b680448083095c406807f04a238941268041108e0aec06c8803130e037c022c25700362032020c45104ae203403f8b7b04a205b45388e25049a19e433d822d019a213c1558105021a036441e8803130e0f6c42288bb0b3a0c9c02080d3005f12bc421401b84a22dec061884700ae01ec42780150b7207842f88841011a01142a487df0fba1f9c4a6894713821e9c42e88490bee0e0441f806300360e24017862f06162fcc0b08c2280c70fec64840458172018c41f8849081a2c743a08a91100601c401f89c3130e2fc40228680811b078442085f1002a16e441d80d9055e200c40389c3130e1e9c5128845017220fc12c8b07064e01c41c381b707f6044203dc5b9002a0784053871880af2dec00a85b904a211dc23e8841107e015c4278001108601ec0c4854880af11dc420847d107e10342f8808f16f6094402b8849163a1d045488803100e01c401f89c3130e1e9c5f886810a920ccc022883b044e1b9c39484d500e901163038333044a16e41ff826504560484046854b0c0215341868ddd01320114252408d802a14841ec810105560aec4c884050119015e23b884108fa20fc20685f116f616e41ff825101ba018c42285490b062c643ef87dd108625344e08b0700e20284296852b1d2a015c0fb40a1845a17dc17e803305760922031c5f7002a16e428f88670a3618040a6830d1bba026461186b500c6039c05040dd8bee1ae423b884108fa20fc20685f10b7220ec06c82af100609644e18987160e1a042a480710ab2155c28f88671aba18042fe814d0246089404c80630ce9030e056800b109e21345bd81e101a902b60618843109a095c406884716f602b43ce80091e361f7c543883d03c2037442040ad8186210c424884d04ae20344238b7b015a213c00e84cf100e0e5c3d382d10a0902b642480091e361e343ef80ad03c2037e543883c815b3c643f787511076210c28b884100ee17c463f84590f7e) (ReplayFast.packedGroup 6 0x1acc0368ddc80bf0d7c1ae8b4c80ab1af43608055012900ee07881b902be17dc0678dde8033006c078804d01ba00ec224844d08be2ffc0a288d318fa006201dc01b01e200ec08d80690d663774187806500be03aa01dc0f1009a132400086850fba251c36082ab016603744c980b10212111422f822d157e00ec718801305ea021202ac2ab013a2afa026c16b020a041c239899317fe019a00dc06b00360004342802d8fba251c2f880d88037006c016884f15f203c401a80370052105411688ed0b76007c15582a6806b03c457c829f000224fc67f895d0c2e0aac1eb402d909e006c02084bb097a03c404f80370052005c0268073082a02041168abf0a4e32f401a8079089600b40478c2300aa02ac247879b0ec6270c3a487a310020cb426a80ec80f3025c012807902320cda04fc01b01e22be414f80010d0a24fc3ef8cff12ba1d8c35d82ab045a0a1c055848f082a210203cc9931a16087200dc01b0bee1ad46ee82a100d6026c08580010d0a1f744e0807910e6224464084df115501e600086850fba251c04d895d19fe0aac30b82d70196361c04f8449089a00b45ff83c1146a0b1c0dc827d06a201541fc8078813f0b5c032809e819714ac1cd85d6813f00b407289931a161fec222810f17fe0f0451a82c703720d44756409b819e0424018c153018e370a00dc06b109e000434287dd128e006c0858cff12ba185c1558031089211340168bff01361ad46ee830f078205c41168abf0a520bec611824f02ea15cc756409b8a862afa018c01b0062000434287dd128e257467f86bb012e0602018c0010d0a1f744a3801b12ba0aac67f8617005a264c222822d050e0a8469087fb098e00c4752853302e1006e0bb88d30d66377400d8449089a00b45ff80b118fa0f04083827704f6031c07c88cb0d9a0fdc472809b0c32003c334409b84b605ea00dc17d00362ffc08384c9012e032c000812c803705f400086850fca1ef43ee84450136027c04b897d055609340ad801b0303032c096c79d1291006e0968e611cbe1aec00d8d0082fb00b44c980b1088905de06080b1089a1114034802c82e3212441e8841108e105426e8cf682db1ad41508ddd132611043fd823f073e0e6401982bb021d05ae05c8c01020d03a60748449063602f426e8a0e81d3264c0b580e9053e348418e416b86d60524010831c82d3264c0584167817203a407080b1089902a605c80a9089102c608480b1020902a605c80ad015211120b1c4cf1b7d057e6e18db482bb133c4a44159804e2be422480e90d69055e18583aa82ab037c08341538182053446b80f8829b034c29585d681df1af407785028297033c083414581820422057c415194207ec27383e1015e1b1a09ec0f9020900562cb851d190603f430c80150cd104ee2cb851d1c26320c07e8d5f13d63a941a38afc826f07ec30441358a3a165c356412f85f2177a042c7cb010a3caa092c125089903ae4af8f01175d03160178105077a076a049c5af020a00bc07b80e705ce0ea43b3802707ca0884049406f818608b455f80fb01d601bc06280b3125a00bc19f8cb88257376435880e71bb9049e2918aec82471484189854a823710745ce410d845e0432089c0f900a9043628e859705de2afa079c0c314a903b6339802900e617fc22b40eb81f203cc290867c800b23243b98511121a286c00282df145215942c386ec8167038c06e8032815b041c7708108815302c45678f290209025e55f85290a4e0192040c049003e0254283885c80fb11f44c4406d81e202e42988473008a172c2228bff061e041c03280dd00be26bc4af405f8a522f42028c4c70d9a041201dcabf087614a404e852701ba03e40624039845a107445e808311722afa005c3910919002603580010f1200ec01c80090422002c075877f082a2dcc420403b8072014441e806b00021554108822f107e103c50986850fbe1f743f3894d13821e9c21a805f0a0602044208c7f12fe105c1e9803a80bf014441e8039010217c2028c0510bc20844005806b0012000401c86850fbe25a434e884d0c0e1b6c42280eb12e2163c2a3809710810146005806b000200e43198051099217c4556884d0d0a1f7c4b48f1b14e623e427d85970a3a01f2028c06b0002197c01c86330422002c424806b0002140c28283fb02320144426868502461f7c4b480031e3629cc41f85970a3a349c0a08d8680a300e43198211001600240358001155a1b6c03689710cca03ac70c85810a8e2dd4420403b80d6284c42085f1032e075c5d4833900be1c9c3b640098ce601ac00080390422002c42480510fbe1f743f387630f4e02a441f8a13007614540048aad0992294c246848f1752140c02f839107f61c7c03687350dc6211413c80b2801301ac00080510fbe002c42680091e3502a601c806b000201443ef89690016212411282110152213453981230a3a349a054c03900d6000402887e90dfe1f744e080a904221b6c6eb8971140a20ec086811305560a3c114884110460b4c64d82ad18ce085c54a40a98ce601ac0008211099a002c424838f1c120146342806a8073002c0358847007221142c180ad00a221345188cc880a30844028841502350146076806b108e00e44228583015a1a0c3f387a70fba27043ef87ad0db602a442487210faa014430b861b0c3a232438987170ef2))) (q (q (ReplayFast.packedGroup 6 0x1e8c3c280118ec610dc1d88972800b004400287dd128e1af43ef8763129a002c2718b59005a21e444e840f0c3e008421b402d8fba251c00884e3000a002c016887d081e2c641ee402d8fba251c0fd86bd0fbe1d8c304861f0ef2003c03f87e70f4e1f7c4a688ef043500460088585000a0044768402985661dfc176803f0a12046454a4019963a211a008c845002e001400787dd128e2d6400c80c3000a1b0435e82ab0c2e00440598175013a015c1e786b6803300143ee85550032222c4a386bd03f60acc0c98a0c80331f744a38b591382144436086bd03f60acc15586170c3e1c3c396800100520064112822d18562152014c511011e21045ec8c2b007e01d200cc7dd138200a400c881480532f645f88071064e09242a2804a802f0004342400f801620fa002c4cf000a2112003c0c3128a39bc1938129000e11b2002c00f0002135c26c8ad30f3a212434287dd128e2a6c3f287bd0fbe1f043d686bf056200ac37a873f0e8e1ddc42387b7025200142e48c04801f21142f880c30992003c00086850fba251c54d8011802e20ea007c5f10186002c000883f10921a143f486ff0fce1e9c3ef894d0f5a1aec30b84d909ae13243108c39002e003c0088d66801f1444029800f011616040a086950d59003e3bc8a1d00521c24007873d08020b5418183be8053179c0e68538804b039c0a5402192e60c24381401f9bb204ac07b82e2800f020c003401b819a04f2005c06b0012002a009c22d1c86093a005c001109e004c41d801b0026002c303802101e202e435a828f003e0c6409286a2803f02e4427883b055e211c000883d0b121a2432087dd101a251c06c84c90be2041408384730b961cec0818cb908d5004e0058607109e00840008013099e007c41e8a9f0a3e1e7467a401f909e133c42385890d121f744a389c10d7a32043ce8dcb120d004e00586070042211c427800101e202e400f86b50f3a21241478025107a2a7c16080130cf210cc01482ab0655009628b884f0b121a243f287dd0f7a251c13f855d0d7a210419384c9125a2afa010c00b0002213c010883b055e14042cb86070246297445b851d045e03c405c86b50266079c0b380e102b2183c315810511962f4c2be4021821a002e004800a801f1cf4285400b909e003c1aa802100d6002c0128037001e00b400580351006261c0008683001e03c4005846f015221142c180398ad6211a01ac0b3099203c45fd830b08de112405486c105560c04305803517c6118c7188084806f003c01680f108de11240828bad132500b60008685001600b201ac8ed0f96034c0ab400b909e003c1aa800b00432adc03580b9017a048420580011b961a143ef87dd0ec6251c4e080d103f61af42738b2b16fa232438b803b0dce1dac01f83390ab61dfa005c00b109d004e00f846f01e200dc01c400b80d6000449f8013099e003c00580451bba11bc4ae86bd0556185c01083d7006e03a2010c0451bba11bc1168abf050a04fc18e8021006a14bc29a80a0806b164c49c400b80260004007835502161a143ee894712ba33fc0058035006e03a42fb86b51bba0a8418a8407023e05b4226400b8d0a1f744e089470fbe1d8c005403b85be1232005c6bb1082212442e8415001602ba009c00f01e2007c01b801308de00e65fd81690891004e007800100261a143ee8947045a290c014403788fa01f42248ddd00d21aca014c01f01e200a46ee82a1062a01f422689931a420142014c0f10d660304143401f81e217dc35a809b1bb9004e07884c9020a0304359829f1bba0c5402e400f8026003c427841d081600e401b802910760abc02c82a7003e168c0314039817202f40008dcb0d0a1f744a389c119fe257459586171e1e0c9c19888e51405003e427806b002602f455b80b900021a143ee894712ba0aac6e589c118de01c4595832719fe185c3f387a7008219ec777824f11ca32cc09c81650d52003c30c80ee8027213c009806a803724fc51940138026006c012c001099e1a143ee894701b1006e03580010036004c34287e90dfe1f9c3d387dd128e03c402680250992038c01d8b590072203a01dc0f10b96046c5ff80ac80732f8c07881191b8617dc0a686b50f96022414788ed05aa028c1558cd3001d009600080b3099203c4054845f08ba1a143ee89471b7e1b0435e82ab0c2e14ca009c013109d005e55f85290075004e03580130bee006c2288001002e11cc01280390b02051c064862b028218f201cc0d70d0625243ee8617128e0584360837905561aac1eb402588e613245d640178002004c2fb801b0d0a1f743f389470f4e015436086bd0556185c2118ddd0196361c023824f0492012c0c8818f01dd004e00b801b004a11cc55f8baf117a020c1f982f10222004c27282fa804b005c01c84cf0036009408c89b5157e08b42678049003a007c2938529007602244a581110d820aac0324039800224fc00d805b08e6015436082ab157e2ebc45e80391c81016e02a801700c2017c02d406194a6204202fc0010d0a1f9c39887dd128e1fa437f87a70fbe1eb42188ba31092203409b811502321c7c38480610a12341402f4065849204740254055899e005a01dcabf0876149c15c82bb0112259a00bc017109d006608c898e802f006c078804d01c602cc01d84c90032005c02a88070f4e021c07885cb00d2) (ReplayFast.packedGroup 6 0x3c02c80070035002e00280110d0a1f7c00c8f1b01aa001e06185970a3a002c09a80e3000d004600c8005001a02e428e8b54801f004c016400d800a005c34287df1e36006434287df12d2165c28e899b045a22ec7098afb0d42031c6264007818e1a6400680c4800b01ac427800f003a20fc02c86850fbe1f943ee87e70f7a251c4e087a7004600fc017801f1a3e004467082b30b1600140058037007a145c63a8b1d07a20aac264800680170054061823f004a002a00ec06b109e003c00e826502f21a143ef87e50fba1f9c4a687c10f7a251c4e087a7107e008c0178d1f0022338415988c900561bd43b9873f0eda00142288027006e00f428b8b1d025200842b2858903d20b8421a40278d0a1f7c3ee894713821f9c3d38ce1000a09940088035003200540538026800b347c4a6802d0082001401d8bf113ee1af41b8855b0051009e34287dd128e0994008800b845a08fc005803300720aec14340238d0a1f9c3d387dd128e1f7c4b4894d003214c43f880f50d4202440ea884718f233841348713195a1c7c1db8d03086a10e408c81d2803b1a143ef89690089003e035884f003a016400c802700461a143ee8947001e211c4a18848801f00d400780bd156e283a011c01d00b2009c00c8685083a00d43ee8947001e008c3ee8947099e3562011c22d083a2afc07d8521014a0214089400f889e185c35e86bf0992133c1558015001e008a013c01b1e2e216c412858b190d007600c8035003a213c4208b390c2e113c6bc401d806a0064013883d109e211c54385890fbe1f943ee89690f821ef44a38d1f19c20acc01586f50e7e1ddc02288471a3e05e41168043109235e428b801c808b3c6400b40278b5e0c6423780770cde26a40a1875f004e08040ca858c808716bc2fa89b9024e02f200cc01900d500160028e7e80830014731403f800a28aa01ec0051d4500ee0028d2a807300145a34037800a22ba01ac005007900c60028880805f0014454402d800a223a00fc005106d006e0028860803321140048019108e213c00285830d061f744a387e50f7a1f7c4b487ad0a1e213400d82b3003d009605980df005d008600288a909ea1c5c49e86f50eee22bc751801d803a04a4511401f8aea0c5a00dc5ef0d3e074429c401980120014422884d00321644411849301750066002884d0d061f7c4b48019092629ca00cc84f108a15546b3801b00320014664884c8033001400c80b9109a137c518401b800a1a0c3ee894705661f9c3d387df12d22134267815d12ba286464381fb141a0b2c4c6401980d620fc000884500320014004884d109e20f434287f10b1e0c0c02187df0fca1f743f380f5146217bc2f68c870ce2104c208894d0f7a251c3d38a3f0872024406d83df191e211c2498822803300040028009109a211442787f10d0a03d451885ef0fbe1f943ee87e712d21ef44a387a70d42024414e82c907be00e44204017800a213200ac0c1166a00c2009c4d3032e1a1419387dd148a15da005c0c30166002a007c0d3005d002e0aa8105018e00ca002c00900d6213c005800f000a000434287dd128e16fc519883f099e103c3ee80f5128e00441ee400f800a002c00780171ace004c00c80170a3e17dc2d781271036219c2a580cd0c02204c0a8830d0132037c07b80bf0d6a0054306807b0359006606189b88027005c28f85f70f96053406986310bba204c612845310cd003e035884f000a005c11b8005002e003c00c80010a921f743f489470dfe20ec15b82b50026260c42281bd0e261c7c34287df129a160c5e087091a0e060c0e94019800a002c0008847002e17dc3158019029a1f2c47680c3019a3bdc027832711c900662498058802f17dc018801701ce033c04d8cb70199005e11f822d1bba0524143828b019a0aec0d98033004e037c07b8144802b009408280f7004d004e08b829305a90016035884f002a004c0028607001620fc00b840f0fbe1f744a68947086a04bc0b14015909e099400980050a62006c00a801f114a0064008c4cf12ba1214271873700221e8c3ef8505059a1a12008c40f129a004200fc4cf081e007c4018801100e1e144c387630f4e10d40168680803f133c35e81fb0c3e138c01088c90d0a284c39b87df076206ea00dc0130016133c00a83070d7a00664018987002d005600984cf045a0014303800b0b2e14742ef80010d0a1f744a3895d0d7a0aac30b8d5f0029004e42480130a2e003c00288470ce2181c2ef82f9000203fa009c84f001e0014009801900021a143ef87e50fba1ef44a3801b1b7e132400f8059104a314c42d817f09b21afc2c582ab07a23384003c7c111921c5c3b9893d17ae1f14003401f8186001430385af003e19e43e5854b06220b9c04c80f7020d007e06180050c0e024c2d7801900362f7c33e8521014a24b405a80bf020202dc334822115b6009c07386b48037030c5ef822d157e148405280f9003e006c05982b91c65007e00f86ab00dd006606180f3026a1f2c071808b12dd004e002801300021a143ee89470be20062009c6070016297400086850fba251c00985f10d7a2d6402786170d5d004e2ef851d0b2e2afc0668173029e04c451c857902762bec009400580d60014427402d891a140c16e838f06b60232002c005002d008620786bd0d82138c5ac861f059a1c0c28287370f4a)) (q (ReplayFast.packedGroup 1 0xc41f4005909e0064002822f116e001c01a85970a3a133c34287dd128e1af430b816f1abe068c07e4007909e0014008800d0032165c28e800b0062) (ReplayFast.packedGroup 0 0x1ac000800900d6001c002884f002e133c34287df14a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2267137 : (runProg 6 (evenMask 217) (s2267137,get4 s2267137 0) p2267137).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h32 h44 h46 h48 h58 h59 h61 h64 h90 h91 h120 h122 h123 h125
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3907 u26 26) u90 90)
  have u66 := (R (R Z3908 u26 26) u90 90)
  have u3 := (R (R Z3947 u26 26) u90 90)
  have u67 := (R (R Z3948 u26 26) u90 90)
  have u8 := (R (R Z3983 u26 26) u90 90)
  have u72 := (R (R Z3984 u26 26) u90 90)
  have good : Claims4 f s2267137 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3882,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1144 71),(R (R Z2034 u8 8) u56 56),Z2786⟩,⟨⟨Z507,Z4121,Z507,Z507⟩,Z1466,Z2269,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R u71 Z721 71),Z1705,(R u48 Z2444 48),Z3341⟩,⟨Z970,Z1846,Z2647,Z3707⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4031,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u120 Z1202 120),(R u121 Z2098 121),Z2821⟩,⟨⟨Z574,Z4151,Z574,Z574⟩,Z1517,Z2315,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨Z792,(R Z1743 u66 66),(R u121 Z2522 121),Z3413⟩,⟨Z1004,Z1890,(R u120 Z2679 120),Z3758⟩⟩,⟨⟨⟨(R u1 Z383 1),(R (R Z4053 u26 26) u90 90),(R u1 Z383 1),(R u1 Z383 1)⟩,(R u91 Z1359 91),Z2158,Z2846⟩,⟨Z616,Z1576,(R Z2377 u112 112),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z840,Z1778,Z2571,Z3506⟩,⟨(R Z1054 u69 69),(R u70 Z1944 70),Z2706,Z3803⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u26 26),Z4088,(R (R Z446 u2 2) u26 26),(R (R Z446 u2 2) u26 26)⟩,Z1421,Z2209,(R u120 Z2902 120)⟩,⟨(R u70 Z667 70),(R u1 Z1655 1),Z2396,(R (R Z3313 u96 96) u112 112)⟩,⟨(R (R Z919 u3 3) u27 27),(R Z1820 u44 44),(R Z2618 u59 59),Z3619⟩,⟨(R u70 Z1095 70),(R u7 Z1977 7),Z2753,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1152 71),(R (R Z2059 u72 72) u112 112),(R u120 Z2791 120)⟩,⟨⟨(R u91 Z516 91),Z4126,(R u91 Z516 91),(R u91 Z516 91)⟩,(R Z1478 u125 125),(R Z2275 u112 112),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨(R u71 Z729 71),(R Z1716 u2 2),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3372⟩,⟨Z978,Z1851,Z2655,Z3713⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4037,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u57 Z1235 57),(R u121 Z2106 121),(R Z2830 u56 56)⟩,⟨⟨Z579,Z4156,Z579,Z579⟩,(R (R Z1533 u90 90) u96 96),(R Z2325 u125 125),Z3199⟩,⟨(R u1 Z804 1),Z1748,(R u121 Z2529 121),Z3424⟩,⟨Z1031,(R Z1901 u69 69),Z2683,Z3763⟩⟩,⟨⟨⟨(R u65 Z402 65),(R (R Z4058 u26 26) u90 90),(R u65 Z402 65),(R u65 Z402 65)⟩,(R (R u91 Z1371 91) u123 123),(R Z2166 u122 122),Z2858⟩,⟨Z625,(R u32 Z1588 32),Z2382,Z3246⟩,⟨(R (R Z866 u2 2) u26 26),Z1786,Z2586,Z3531⟩,⟨(R u6 Z1063 6),(R u70 Z1950 70),(R Z2726 u61 61),Z3821⟩⟩,⟨⟨⟨Z460,Z4106,Z460,Z460⟩,Z1440,(R Z2220 u123 123),(R u120 Z2908 120)⟩,⟨(R u70 Z676 70),(R u65 Z1675 65),Z2419,Z3320⟩,⟨(R u91 Z929 91),Z1827,Z2624,Z3641⟩,⟨(R u70 Z1102 70),(R u71 Z1993 71),Z2761,Z3864⟩⟩⟩,⟨⟨⟨⟨Z161,Z4020,Z161,Z161⟩,Z1158,(R u57 Z2072 57),Z2796⟩,⟨⟨Z528,Z4131,Z528,Z528⟩,(R u32 Z1483 32),(R (R Z2301 u46 46) u61 61),Z3098⟩,⟨Z739,Z1725,(R u57 Z2493 57),Z3380⟩,⟨Z986,Z1869,Z2662,Z3721⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4042,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 (R u91 Z1258 91) 121),Z2117,(R u120 Z2836 120)⟩,⟨⟨Z599,Z4161,Z599,Z599⟩,(R u32 Z1543 32),Z2360,(R (R Z3206 u122 122) u125 125)⟩,⟨(R u65 Z824 65),Z1754,Z2541,Z3437⟩,⟨Z1037,(R u6 Z1915 6),Z2687,Z3780⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4078,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1375,Z2170,(R u120 Z2890 120)⟩,⟨Z633,(R u32 Z1599 32),(R u48 Z2386 48),(R (R Z3259 u123 123) u125 125)⟩,⟨Z884,(R Z1796 u67 67),(R Z2592 u122 122),Z3560⟩,⟨(R u6 Z1074 6),(R u7 Z1962 7),Z2739,Z3830⟩⟩,⟨⟨⟨Z474,Z4111,Z474,Z474⟩,(R Z1452 u61 61),Z2252,(R u57 Z2926 57)⟩,⟨(R u7 Z691 7),(R u65 Z1682 65),Z2424,Z3325⟩,⟨Z937,Z1832,Z2633,Z3661⟩,⟨(R u7 Z1118 7),(R u71 Z2000 71),(R Z2776 u56 56),Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4026,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u32 Z1174 32),(R u57 Z2080 57),Z2817⟩,⟨⟨Z556,Z4139,Z556,Z556⟩,Z1491,Z2306,(R (R Z3102 u122 122) u123 123)⟩,⟨(R u48 (R u32 Z758 32) 48),Z1733,(R u57 Z2502 57),Z3386⟩,⟨Z1000,Z1881,Z2675,Z3735⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4047,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u91 Z1351 91),(R (R (R Z2143 u44 44) u46 46) u58 58),(R u120 Z2840 120)⟩,⟨Z609,(R u91 Z1571 91),Z2365,Z3211⟩,⟨(R u65 Z832 65),(R Z1769 u3 3),(R Z2563 u58 58),Z3446⟩,⟨Z1045,(R u70 Z1935 70),(R u120 Z2692 120),Z3786⟩⟩,⟨⟨⟨Z425,Z4083,Z425,Z425⟩,Z1395,(R (R Z2194 u44 44) u59 59),(R u120 Z2894 120)⟩,⟨(R u6 Z647 6),(R (R u32 Z1613 32) u64 64),(R u48 Z2392 48),Z3291⟩,⟨(R (R Z897 u66 66) u90 90),Z1806,Z2600,Z3614⟩,⟨(R u70 Z1086 70),(R u7 Z1971 7),(R Z2748 u125 125),Z3840⟩⟩,⟨⟨⟨Z501,Z4116,Z501,Z501⟩,Z1459,Z2259,(R u121 Z2943 121)⟩,⟨(R u7 Z701 7),Z1693,(R Z2430 u112 112),Z3333⟩,⟨Z951,Z1836,(R Z2642 u123 123),Z3689⟩,⟨(R u7 Z1129 7),Z2005,(R u120 Z2782 120),Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3883,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1146 71),(R u120 Z2040 120),Z2787⟩,⟨⟨(R u91 Z510 91),Z4122,(R u91 Z510 91),(R u91 Z510 91)⟩,Z1468,(R Z2270 u112 112),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨(R u71 Z723 71),Z1707,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3351⟩,⟨Z973,Z1848,Z2649,Z3708⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z4032 u26 26) u90 90),(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1210 u72 72) u96 96),(R u121 Z2100 121),Z2823⟩,⟨⟨Z575,Z4152,Z575,Z575⟩,(R (R Z1528 u90 90) u96 96),Z2317,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨(R u1 Z795 1),(R Z1744 u66 66),(R u121 Z2523 121),Z3415⟩,⟨Z1013,Z1892,(R u120 Z2680 120),Z3759⟩⟩,⟨⟨⟨(R u1 Z385 1),(R (R Z4054 u26 26) u90 90),(R u1 Z385 1),(R u1 Z385 1)⟩,(R u91 Z1360 91),Z2161,Z2847⟩,⟨Z618,(R u91 Z1578 91),(R Z2378 u112 112),(R (R Z3236 u59 59) u64 64)⟩,⟨Z845,Z1780,Z2573,Z3512⟩,⟨(R Z1055 u69 69),(R u70 Z1946 70),Z2712,Z3806⟩⟩,⟨⟨⟨Z448,Z4089,Z448,Z448⟩,(R (R Z1427 u90 90) u96 96),Z2214,(R u120 Z2903 120)⟩,⟨(R u70 Z668 70),(R u1 Z1659 1),Z2398,Z3317⟩,⟨Z925,(R Z1823 u44 44),(R Z2619 u59 59),Z3620⟩,⟨(R u70 Z1097 70),(R u7 Z1978 7),Z2758,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4015,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1153 71),Z2064,(R u120 Z2792 120)⟩,⟨⟨(R u91 Z519 91),Z4127,(R u91 Z519 91),(R u91 Z519 91)⟩,(R Z1479 u125 125),Z2276,Z3095⟩,⟨(R u71 Z730 71),Z1721,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3373⟩,⟨Z979,Z1852,Z2656,Z3716⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4038,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R (R Z1237 u26 26) u27 27),(R u121 Z2107 121),(R u120 Z2833 120)⟩,⟨⟨Z580,Z4157,Z580,Z580⟩,Z1534,(R Z2326 u125 125),Z3200⟩,⟨(R u1 Z806 1),Z1749,(R u121 Z2531 121),Z3425⟩,⟨Z1032,Z1905,(R u120 Z2684 120),Z3775⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z4060 u26 26) u90 90),(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R u91 Z1372 91) u123 123),(R Z2167 u122 122),(R u120 Z2887 120)⟩,⟨(R Z627 u69 69),(R u32 Z1590 32),(R u48 Z2383 48),Z3247⟩,⟨Z872,Z1789,(R Z2588 u122 122),Z3545⟩,⟨(R u6 Z1067 6),(R u70 Z1951 70),Z2729,Z3823⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u90 90),Z4107,(R (R Z468 u66 66) u90 90),(R (R Z468 u66 66) u90 90)⟩,Z1445,(R Z2221 u123 123),(R u120 Z2909 120)⟩,⟨(R u70 Z677 70),(R u65 Z1676 65),Z2420,Z3321⟩,⟨Z931,Z1828,Z2626,Z3645⟩,⟨(R u70 Z1103 70),(R u71 Z1994 71),Z2762,Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4021,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1163,(R u57 Z2074 57),Z2797⟩,⟨⟨Z538,Z4133,Z538,Z538⟩,(R u32 Z1484 32),(R Z2302 u61 61),(R (R Z3099 u122 122) u123 123)⟩,⟨(R u48 (R u32 Z749 32) 48),Z1727,(R u57 Z2496 57),Z3382⟩,⟨Z988,(R Z1874 u5 5),Z2663,Z3722⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4043,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u121 Z1260 121),Z2126,(R u120 Z2837 120)⟩,⟨⟨(R Z601 u5 5),Z4165,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1544 32),Z2361,(R (R Z3207 u122 122) u125 125)⟩,⟨(R u65 Z826 65),Z1760,Z2547,Z3439⟩,⟨Z1039,(R u6 Z1918 6),Z2689,Z3782⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4079,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u32 Z1392 32),Z2181,(R u120 Z2891 120)⟩,⟨(R u6 Z638 6),(R (R u32 Z1609 32) u64 64),(R u48 Z2388 48),(R (R Z3260 u123 123) u125 125)⟩,⟨(R (R Z892 u66 66) u90 90),(R Z1798 u67 67),(R Z2593 u122 122),Z3589⟩,⟨(R u6 Z1076 6),(R u7 Z1965 7),Z2742,Z3833⟩⟩,⟨⟨⟨Z481,Z4112,Z481,Z481⟩,(R Z1454 u61 61),Z2253,(R u57 Z2928 57)⟩,⟨(R u7 Z694 7),(R u65 Z1684 65),Z2425,Z3327⟩,⟨(R u91 Z939 91),Z1833,Z2636,Z3663⟩,⟨(R u7 Z1120 7),(R u71 Z2002 71),(R Z2777 u56 56),Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4027,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R (R Z1186 u8 8) u56 56),Z2086,Z2818⟩,⟨⟨Z557,Z4147,Z557,Z557⟩,(R u32 Z1496 32),Z2307,Z3158⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z1736,(R u57 Z2503 57),Z3388⟩,⟨Z1001,Z1884,Z2676,Z3737⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R Z4049 u26 26) u90 90),(R u1 Z376 1),(R u1 Z376 1)⟩,(R u91 Z1353 91),Z2147,(R u120 Z2841 120)⟩,⟨Z610,(R u91 Z1572 91),Z2372,Z3231⟩,⟨(R u65 Z834 65),Z1774,(R Z2565 u58 58),Z3488⟩,⟨Z1048,(R u70 Z1938 70),Z2693,Z3787⟩⟩,⟨⟨⟨Z428,Z4084,Z428,Z428⟩,(R u91 Z1409 91),(R (R Z2195 u44 44) u59 59),(R u120 Z2896 120)⟩,⟨(R u6 Z650 6),(R u1 Z1644 1),Z2393,(R u120 Z3292 120)⟩,⟨Z898,Z1811,Z2606,Z3615⟩,⟨(R u70 Z1089 70),(R u7 Z1973 7),(R Z2750 u125 125),Z3854⟩⟩,⟨⟨⟨(R u91 Z503 91),Z4117,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1460,Z2263,(R u121 Z2944 121)⟩,⟨(R u7 Z703 7),Z1696,(R Z2431 u112 112),Z3335⟩,⟨Z952,Z1837,(R Z2644 u123 123),Z3690⟩,⟨(R u7 Z1130 7),Z2011,(R u120 Z2783 120),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3884,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1148 71),(R u120 Z2043 120),Z2788⟩,⟨⟨(R u91 Z512 91),Z4123,(R u91 Z512 91),(R u91 Z512 91)⟩,(R Z1476 u125 125),(R Z2271 u112 112),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R u71 Z726 71),Z1710,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3352⟩,⟨Z976,Z1849,Z2650,Z3710⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4034,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1216,(R u121 Z2102 121),Z2824⟩,⟨⟨Z577,Z4153,Z577,Z577⟩,(R (R Z1529 u90 90) u96 96),Z2320,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨(R u1 Z798 1),(R Z1745 u66 66),(R u121 Z2525 121),Z3417⟩,⟨Z1022,Z1895,Z2681,Z3760⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z4056 u26 26) u90 90),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u91 Z1365 91),(R Z2164 u122 122),Z2849⟩,⟨Z619,(R u91 Z1579 91),(R Z2379 u112 112),(R (R Z3237 u59 59) u61 61)⟩,⟨Z849,Z1783,Z2579,Z3519⟩,⟨(R Z1056 u69 69),(R u70 Z1947 70),(R Z2721 u61 61),Z3811⟩⟩,⟨⟨⟨Z451,Z4102,Z451,Z451⟩,Z1428,(R Z2217 u123 123),(R u120 Z2906 120)⟩,⟨(R u70 Z670 70),(R u65 Z1670 65),Z2399,Z3318⟩,⟨(R u91 Z926 91),(R Z1825 u44 44),(R Z2620 u59 59),Z3632⟩,⟨(R u70 Z1099 70),(R u71 Z1988 71),Z2759,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4016 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1155 71),(R u57 Z2067 57),(R u120 Z2793 120)⟩,⟨⟨(R Z522 u67 67),Z4129,(R Z522 u67 67),(R Z522 u67 67)⟩,(R Z1480 u125 125),(R (R Z2297 u46 46) u61 61),Z3096⟩,⟨(R u71 Z732 71),Z1722,Z2488,Z3375⟩,⟨Z981,Z1860,Z2657,Z3718⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4039,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 (R u91 Z1255 91) 121),(R u121 Z2109 121),(R u120 Z2834 120)⟩,⟨⟨Z590,Z4159,Z590,Z590⟩,(R u32 Z1537 32),(R Z2327 u125 125),Z3204⟩,⟨(R u1 Z811 1),Z1751,(R u121 Z2532 121),Z3427⟩,⟨Z1034,(R u6 Z1909 6),(R u120 Z2685 120),Z3776⟩⟩,⟨⟨⟨(R u65 Z408 65),(R (R Z4061 u26 26) u90 90),(R u65 Z408 65),(R u65 Z408 65)⟩,(R (R u91 Z1373 91) u123 123),(R Z2168 u122 122),(R u120 Z2888 120)⟩,⟨(R Z628 u69 69),(R u32 Z1593 32),(R u48 Z2384 48),Z3257⟩,⟨Z875,(R Z1794 u67 67),(R Z2589 u122 122),Z3555⟩,⟨(R u6 Z1069 6),Z1952,Z2732,Z3824⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u90 90),Z4108,(R (R Z472 u66 66) u90 90),(R (R Z472 u66 66) u90 90)⟩,(R Z1450 u61 61),(R Z2222 u123 123),(R u120 Z2910 120)⟩,⟨(R u70 Z679 70),(R u65 Z1679 65),Z2421,Z3322⟩,⟨(R u91 Z933 91),Z1830,Z2630,Z3651⟩,⟨Z1105,(R u71 Z1997 71),Z2770,Z3868⟩⟩⟩,⟨⟨⟨⟨Z187,Z4022,Z187,Z187⟩,Z1164,(R u57 Z2076 57),Z2804⟩,⟨⟨(R Z552 u44 44),Z4137,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u32 Z1485 32),Z2303,(R (R Z3100 u122 122) u123 123)⟩,⟨(R u48 Z752 48),Z1730,(R u57 Z2497 57),Z3384⟩,⟨Z989,(R Z1875 u5 5),Z2667,Z3724⟩⟩,⟨⟨⟨Z368,Z4045,Z368,Z368⟩,(R u121 Z1261 121),(R (R (R Z2138 u44 44) u46 46) u58 58),(R u120 Z2838 120)⟩,⟨⟨(R Z602 u5 5),Z4166,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1549,Z2362,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u65 Z828 65),Z1763,Z2560,Z3441⟩,⟨Z1041,(R u6 Z1921 6),(R u120 Z2690 120),Z3783⟩⟩,⟨⟨⟨Z417,Z4080,Z417,Z417⟩,(R u32 Z1393 32),(R (R Z2191 u44 44) u59 59),(R u120 Z2892 120)⟩,⟨(R u6 Z641 6),(R (R u32 Z1610 32) u64 64),(R u48 Z2389 48),(R Z3261 u125 125)⟩,⟨(R (R Z895 u66 66) u90 90),Z1799,Z2594,Z3591⟩,⟨(R u6 Z1077 6),(R u7 Z1967 7),Z2745,Z3835⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u27 27),Z4113,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,Z1456,Z2257,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R u7 Z695 7),(R u65 Z1685 65),Z2427,Z3328⟩,⟨(R u91 Z942 91),Z1834,Z2639,Z3665⟩,⟨(R u7 Z1122 7),(R u71 Z2003 71),(R u120 Z2780 120),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4029,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u120 Z1193 120),(R u121 Z2093 121),Z2819⟩,⟨⟨Z563,Z4148,Z563,Z563⟩,(R u32 Z1497 32),Z2309,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R Z1741 u66 66),(R u121 Z2516 121),Z3390⟩,⟨Z1002,Z1886,Z2677,Z3739⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R Z4051 u26 26) u90 90),(R u1 Z379 1),(R u1 Z379 1)⟩,(R u91 Z1354 91),Z2154,Z2843⟩,⟨Z612,(R u91 Z1573 91),Z2374,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z835 65),Z1775,Z2568,Z3501⟩,⟨(R Z1051 u69 69),(R u70 Z1940 70),Z2697,Z3789⟩⟩,⟨⟨⟨Z434,Z4085,Z434,Z434⟩,(R u91 Z1410 91),Z2201,(R u120 Z2899 120)⟩,⟨(R u70 Z661 70),(R u1 Z1647 1),Z2394,(R u120 Z3295 120)⟩,⟨Z902,Z1812,(R Z2615 u59 59),Z3616⟩,⟨(R u70 Z1091 70),(R u7 Z1974 7),(R Z2751 u125 125),Z3858⟩⟩,⟨⟨⟨Z504,Z4118,Z504,Z504⟩,Z1462,Z2264,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨(R u7 Z706 7),Z1698,(R Z2432 u112 112),Z3337⟩,⟨Z954,Z1839,(R Z2645 u123 123),Z3696⟩,⟨(R u71 Z1139 71),(R u48 Z2016 48),Z2784,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3885,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u71 Z1150 71),(R u120 Z2049 120),(R u120 Z2790 120)⟩,⟨⟨Z513,Z4125,Z513,Z513⟩,(R Z1477 u125 125),(R Z2274 u112 112),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨(R u71 Z727 71),(R Z1715 u2 2),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3353⟩,⟨Z977,Z1850,Z2651,Z3712⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4036,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u57 Z1234 57),(R u121 Z2104 121),(R Z2829 u56 56)⟩,⟨⟨Z578,Z4155,Z578,Z578⟩,(R (R Z1530 u90 90) u96 96),(R Z2323 u125 125),Z3198⟩,⟨(R u1 Z800 1),Z1746,(R u121 Z2528 121),Z3420⟩,⟨(R Z1025 u5 5),(R Z1900 u69 69),Z2682,Z3762⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z4057 u26 26) u90 90),(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R u91 Z1370 91) u123 123),Z2165,Z2850⟩,⟨Z622,(R Z1584 u96 96),(R Z2381 u112 112),Z3245⟩,⟨Z858,Z1784,Z2583,Z3524⟩,⟨Z1057,(R u70 Z1949 70),(R Z2722 u61 61),Z3817⟩⟩,⟨⟨⟨Z454,Z4103,Z454,Z454⟩,Z1434,(R Z2219 u123 123),(R u120 Z2907 120)⟩,⟨(R u70 Z674 70),(R u65 Z1673 65),Z2401,Z3319⟩,⟨Z928,Z1826,Z2623,Z3633⟩,⟨(R u70 Z1100 70),(R u71 Z1991 71),Z2760,Z3863⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4018,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1156 71),(R u57 Z2070 57),(R u120 Z2794 120)⟩,⟨⟨Z527,Z4130,Z527,Z527⟩,Z1481,(R (R Z2299 u46 46) u61 61),Z3097⟩,⟨Z735,Z1724,(R u57 Z2490 57),Z3376⟩,⟨Z982,Z1866,Z2661,Z3719⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4041,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 (R u91 Z1257 91) 121),Z2112,(R u120 Z2835 120)⟩,⟨⟨Z596,Z4160,Z596,Z596⟩,(R u32 Z1538 32),(R Z2328 u125 125),(R (R Z3205 u122 122) u125 125)⟩,⟨(R u65 Z821 65),Z1752,Z2537,Z3434⟩,⟨Z1035,(R u6 Z1912 6),(R u120 Z2686 120),Z3778⟩⟩,⟨⟨⟨(R u65 Z409 65),(R (R Z4062 u26 26) u90 90),(R u65 Z409 65),(R u65 Z409 65)⟩,(R (R u91 Z1374 91) u123 123),(R Z2169 u122 122),(R u120 Z2889 120)⟩,⟨(R Z631 u69 69),(R u32 Z1595 32),(R u48 Z2385 48),(R (R Z3258 u123 123) u125 125)⟩,⟨Z878,(R Z1795 u67 67),(R Z2591 u122 122),Z3559⟩,⟨(R u6 Z1073 6),Z1958,Z2733,Z3825⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u90 90),Z4110,(R (R Z473 u66 66) u90 90),(R (R Z473 u66 66) u90 90)⟩,(R Z1451 u61 61),Z2251,(R u120 Z2911 120)⟩,⟨Z682,(R u65 Z1681 65),Z2422,Z3323⟩,⟨(R u91 Z935 91),Z1831,Z2632,Z3656⟩,⟨Z1110,(R u71 Z1999 71),Z2771,Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4025,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u32 Z1168 32),(R u57 Z2078 57),Z2806⟩,⟨⟨(R Z553 u44 44),Z4138,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1490,Z2304,(R (R Z3101 u122 122) u123 123)⟩,⟨(R u48 (R u32 Z755 32) 48),Z1731,(R u57 Z2499 57),Z3385⟩,⟨Z999,Z1880,(R u120 Z2674 120),Z3733⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4046,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u91 Z1350 91),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u120 Z2839 120)⟩,⟨⟨Z607,Z4167,Z607,Z607⟩,Z1550,Z2363,(R Z3210 u122 122)⟩,⟨(R u65 Z830 65),(R Z1768 u3 3),(R Z2562 u58 58),Z3443⟩,⟨Z1043,(R u6 Z1924 6),(R u120 Z2691 120),Z3784⟩⟩,⟨⟨⟨Z421,Z4081,Z421,Z421⟩,(R u32 Z1394 32),(R (R Z2193 u44 44) u59 59),(R u120 Z2893 120)⟩,⟨(R u6 Z644 6),(R (R u32 Z1612 32) u64 64),(R u48 Z2390 48),(R (R Z3263 u123 123) u125 125)⟩,⟨(R (R Z896 u66 66) u90 90),Z1800,Z2597,Z3613⟩,⟨Z1079,(R u7 Z1968 7),(R Z2747 u125 125),Z3837⟩⟩,⟨⟨⟨(R (R Z500 u3 3) u27 27),Z4114,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,Z1457,Z2258,(R u121 Z2942 121)⟩,⟨(R u7 Z700 7),Z1687,(R Z2429 u112 112),Z3331⟩,⟨(R Z947 u67 67),Z1835,(R Z2641 u123 123),Z3670⟩,⟨(R u7 Z1127 7),(R u71 Z2004 71),(R u120 Z2781 120),Z3877⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4030,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u120 Z1196 120),(R u121 Z2096 121),Z2820⟩,⟨⟨Z569,Z4150,Z569,Z569⟩,Z1516,Z2311,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),(R Z1742 u66 66),(R u121 Z2519 121),Z3412⟩,⟨Z1003,Z1889,(R u120 Z2678 120),Z3756⟩⟩,⟨⟨⟨(R u1 Z382 1),(R (R Z4052 u26 26) u90 90),(R u1 Z382 1),(R u1 Z382 1)⟩,(R u91 Z1356 91),Z2156,Z2845⟩,⟨Z613,Z1575,(R Z2376 u112 112),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z837 65),Z1777,Z2570,Z3505⟩,⟨(R Z1053 u69 69),(R u70 Z1941 70),Z2700,Z3801⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u26 26),Z4087,(R (R Z442 u2 2) u26 26),(R (R Z442 u2 2) u26 26)⟩,(R u91 Z1411 91),Z2203,(R u120 Z2900 120)⟩,⟨(R u70 Z664 70),(R u1 Z1653 1),Z2395,(R u120 Z3301 120)⟩,⟨Z905,Z1818,(R Z2616 u59 59),Z3618⟩,⟨(R u70 Z1093 70),(R u7 Z1976 7),(R Z2752 u125 125),Z3859⟩⟩,⟨⟨⟨(R u91 Z506 91),Z4120,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1465,Z2265,Z3052⟩,⟨(R u71 Z720 71),Z1701,(R Z2433 u112 112),Z3339⟩,⟨Z963,Z1841,(R Z2646 u123 123),Z3701⟩,⟨(R u71 Z1142 71),(R u48 Z2022 48),Z2785,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2267137 ok2267137)
