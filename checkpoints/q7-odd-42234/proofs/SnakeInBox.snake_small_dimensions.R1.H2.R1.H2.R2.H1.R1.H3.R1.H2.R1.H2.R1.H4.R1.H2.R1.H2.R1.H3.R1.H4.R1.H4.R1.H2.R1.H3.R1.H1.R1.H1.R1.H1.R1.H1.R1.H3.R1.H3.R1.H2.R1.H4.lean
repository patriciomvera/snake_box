import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 141303419347153) (lf 286739) (lf 286739)) (node (lf 125906229502117) (lf 16644087928) (lf 125906229502117) (lf 125906229502117)) (lf 95507501207548606221221916) (lf 5839167561)) (node (node (lf 1433759) (lf 3285391) (lf 1433759) (lf 1433759)) (node (lf 129204227498147) (lf 92369177608216) (lf 129204227498147) (lf 129204227498147)) (lf 141300197695665) (lf 7181475939)) (node (node (lf 963853893275631750) (lf 3473717) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 97318524526761) (lf 126457259802696) (lf 97318524526761) (lf 97318524526761)) (lf 8486466157489772093574) (lf 132506789404841)) (node (node (lf 6375858207) (lf 3285391) (lf 6375858207) (lf 6375858207)) (lf 3825541145) (lf 14027448519) (lf 132507057823917))) (node (node (node (lf 172037) (lf 15168323762) (lf 172037) (lf 172037)) (node (lf 127004935774371) (lf 14227767303) (lf 127004935774371) (lf 127004935774371)) (lf 69823350956091) (lf 14698504347)) (node (node (lf 5570224147) (lf 3260685) (lf 5570224147) (lf 5570224147)) (node (lf 7315267629) (lf 105564391079976) (lf 7315267629) (lf 7315267629)) (lf 14161584323) (lf 15772442787)) (node (node (lf 6789122479188201341064) (lf 3375425) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 434227) (lf 128657222615126) (lf 434227) (lf 434227)) (lf 1044949476249747652) (lf 8855486620552901755048)) (node (node (lf 10625473221738958618640) (lf 3424633) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 101716973658265) (lf 14027448521) (lf 69826438324327))) (node (node (node (lf 79791760533807327459983364) (lf 2089087) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318121824421) (lf 17046683655) (lf 97318121824421) (lf 97318121824421)) (lf 140200686117051) (lf 69825364418591)) (node (node (lf 46731190509587) (lf 3244315) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288719399) (lf 14631206964) (lf 3288719399) (lf 3288719399)) (lf 125907571876035) (lf 130307766132901)) (node (node (lf 120409073885339) (lf 3342667) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538930286629) (lf 131956831289446) (lf 33538930286629) (lf 33538930286629)) (lf 129206509461699) (lf 131407411962059)) (node (node (lf 6644097059) (lf 3473791) (lf 6644097059) (lf 6644097059)) (lf 11584834534455804051498) (lf 14295916739) (lf 140203907735727))) (node (node (node (lf 1417373) (lf 141304358969585) (lf 1417373) (lf 1417373)) (node (lf 128104984289417) (lf 14362001425) (lf 128104984289417) (lf 128104984289417)) (lf 11806208975238779502624) (lf 140202699579599)) (node (node (lf 6641530511650192507012) (lf 3424553) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226791) (lf 136351925076026) (lf 12819226791) (lf 12819226791)) (lf 56630687883331) (lf 128108608643271)) (node (node (lf 1286299) (lf 3391845) (lf 1286299) (lf 1286299)) (lf 3825623079) (lf 14027432133) (lf 59930565189677)) (node (node (lf 55528894275619) (lf 13422862408) (lf 55528894275619) (lf 55528894275619)) (lf 855786745484361882) (lf 117112082825364) (lf 1657386792662171728)))) (node (node (node (node (lf 1204357) (lf 9445818464107210014896) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 10200743943) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 103916399665325) (lf 5839069209)) (node (node (lf 139273) (lf 3416479) (lf 139273) (lf 139273)) (node (lf 129205167055019) (lf 109961363914776) (lf 129205167055019) (lf 129205167055019)) (lf 9445602264933595545760) (lf 6913024067)) (node (node (lf 18143619768341) (lf 3408183) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030849705) (lf 139651399532616) (lf 132503030849705) (lf 132503030849705)) (lf 40136939708425) (lf 136905372803301)) (node (node (lf 14966595743) (lf 3441009) (lf 14966595743) (lf 14966595743)) (lf 35737953542169) (lf 14966972619) (lf 1067481769849749676))) (node (node (node (lf 1220741) (lf 17181909224) (lf 1220741) (lf 1220741)) (node (lf 1035920284480454790) (lf 1785863) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 69823350956079) (lf 120410684874907)) (node (node (lf 10403094675) (lf 3211535) (lf 10403094675) (lf 10403094675)) (node (lf 11611234469) (lf 14631108648) (lf 11611234469) (lf 11611234469)) (lf 15235342531) (lf 59930162520101)) (node (node (lf 828750302635278472) (lf 3522881) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 483379) (lf 15302606948) (lf 483379) (lf 483379)) (lf 1044949476249747592) (lf 1925227)) (node (node (lf 106113677893785) (lf 3187075) (lf 106113677893785) (lf 106113677893785)) (lf 136902151184553) (lf 132505178579145) (lf 69826438324271))) (node (node (node (lf 7379454313395251101828) (lf 210015244501054) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716705222823) (lf 11274616849) (lf 101716705222823) (lf 101716705222823)) (lf 140200551866527) (lf 17114587355)) (node (node (lf 46732801187861) (lf 3277089) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243499) (lf 131953475846196) (lf 4228243499) (lf 4228243499)) (lf 125907840344261) (lf 1062977070778040484)) (node (node (lf 837756402579759250) (lf 3391829) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464594523139899412) (lf 136355146301546) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1053955576194228418) (lf 1071986469458690250)) (node (node (lf 12013838499) (lf 1089553) (lf 12013838499) (lf 12013838499)) (lf 11584834533905444192282) (lf 14430134419) (lf 140203773485263))) (node (node (node (lf 253969) (lf 141304358904001) (lf 253969) (lf 253969)) (node (lf 8560118005452542083208) (lf 15301640209) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691421873) (lf 2105567)) (node (node (lf 1237015) (lf 3195179) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 117660629778496) (lf 1450033) (lf 1450033)) (lf 118210990497987) (lf 131407143297191)) (node (node (lf 12684861589) (lf 3539301) (lf 12684861589) (lf 12684861589)) (lf 1396149973103820822) (lf 1941709) (lf 62129722662989)) (node (node (lf 55528894341157) (lf 14362386518) (lf 55528894341157) (lf 55528894341157)) (lf 33539064504365) (lf 6376054807) (lf 1657386792661942320)))) (node (node (node (node (lf 1335431) (lf 9445818463007429755056) (lf 1335431) (lf 1335431)) (node (lf 56627600613411) (lf 12080021511) (lf 56627600613411) (lf 56627600613411)) (lf 864795044787683500) (lf 8120868889)) (node (node (lf 1187977) (lf 3547567) (lf 1187977) (lf 1187977)) (node (lf 1053944579064422562) (lf 125354526933016) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1597507) (lf 15504023779)) (node (node (lf 2214797333) (lf 3522871) (lf 2214797333) (lf 2214797333)) (node (lf 132504104607917) (lf 126458065109076) (lf 132504104607917) (lf 132504104607917)) (lf 114912455614661) (lf 136904835899561)) (node (node (lf 12819095703) (lf 3359091) (lf 12819095703) (lf 12819095703)) (lf 66524279119897) (lf 16040845519) (lf 69826572574827))) (node (node (node (lf 188423) (lf 140754200363192) (lf 188423) (lf 188423)) (node (lf 26940786663461) (lf 15435874311) (lf 26940786663461) (lf 26940786663461)) (lf 8523341883) (lf 1794205)) (node (node (lf 12013723795) (lf 3326223) (lf 12013723795) (lf 12013723795)) (node (lf 12685025453) (lf 131952670539816) (lf 12685025453) (lf 12685025453)) (lf 55530505150531) (lf 1603336999258325028)) (node (node (lf 32437539397651) (lf 3227973) (lf 32437539397651) (lf 32437539397651)) (node (lf 12550840499) (lf 16644784248) (lf 12550840499) (lf 12550840499)) (lf 1486230763086635074) (lf 61030076801067)) (node (node (lf 7084274890716363292816) (lf 3416479) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1116998273120764072) (lf 1728595) (lf 132507192090855))) (node (node (node (lf 368669) (lf 141304358887615) (lf 368669) (lf 368669)) (node (lf 128104447402121) (lf 12482723857) (lf 128104447402121) (lf 128104447402121)) (lf 1144019871287591070) (lf 14967038111)) (node (node (lf 99516071190675) (lf 3227941) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449600047) (lf 109963645616186) (lf 7449600047) (lf 7449600047)) (lf 8412634141899923931268) (lf 1892455)) (node (node (lf 2214830107) (lf 3424599) (lf 2214830107) (lf 2214830107)) (node (lf 103916265447573) (lf 139654620758136) (lf 103916265447573) (lf 103916265447573)) (lf 5167996997) (lf 1062978719843958954)) (node (node (lf 15235080355) (lf 11275378728) (lf 15235080355) (lf 15235080355)) (lf 105015911276715) (lf 1744981) (lf 9372026984762366017742))) (node (node (node (lf 647215) (lf 17249018049) (lf 647215) (lf 647215)) (node (lf 58827831877675) (lf 15704342545) (lf 58827831877675) (lf 58827831877675)) (lf 141300197744825) (lf 17248805025)) (node (node (lf 5838659603) (lf 3178801) (lf 5838659603) (lf 5838659603)) (node (lf 35737416605737) (lf 128655746220096) (lf 35737416605737) (lf 35737416605737)) (lf 127008023060679) (lf 1071984270166769830)) (node (node (lf 2214846491) (lf 3457383) (lf 2214846491) (lf 2214846491)) (lf 1515577) (lf 6376005711) (lf 7315693645)) (node (node (lf 99517145063587) (lf 15301910628) (lf 99517145063587) (lf 99517145063587)) (lf 4094124061) (lf 52232641372183) (lf 132507192107217)))) (node (node (node (node (lf 1597603) (lf 203416228479026) (lf 1597603) (lf 1597603)) (node (lf 6912532515) (lf 12885426183) (lf 6912532515) (lf 6912532515)) (lf 864795044384964764) (lf 14967070923)) (node (node (lf 1204243) (lf 3227913) (lf 1204243) (lf 1204243)) (node (lf 4094009387) (lf 136349643374616) (lf 4094009387) (lf 4094009387)) (lf 5033746499) (lf 15772475619)) (node (node (lf 101715631349911) (lf 3522875) (lf 101715631349911) (lf 101715631349911)) (node (lf 8855301943827497320592) (lf 139652204838996) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128106595147913) (lf 132506789159081)) (node (node (lf 1318945) (lf 3539315) (lf 1318945) (lf 1318945)) (lf 66524279021593) (lf 62127843418185) (lf 62129856897103))) (node (node (node (lf 1237127) (lf 3113020) (lf 1237127) (lf 1237127)) (node (lf 10920688686960707141640) (lf 16107044871) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 8523341855) (lf 1745053)) (node (node (lf 7748434236364146507923) (lf 3277077) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15906349229) (lf 105565196386356) (lf 15906349229) (lf 15906349229)) (lf 55531042086981) (lf 128108474425541)) (node (node (lf 1270046982769180699) (lf 3162443) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12550824083) (lf 131956697071716) (lf 12550824083) (lf 12550824083)) (lf 120410282221763) (lf 13355938164155175485482)) (node (node (lf 3422855203) (lf 3359103) (lf 3422855203) (lf 3422855203)) (lf 1531963) (lf 5839151171) (lf 140203907735783))) (node (node (node (lf 1679505) (lf 140754603065534) (lf 1679505) (lf 1679505)) (node (lf 101716168319113) (lf 13422362641) (lf 101716168319113) (lf 101716168319113)) (lf 35738356228145) (lf 140202699612375)) (node (node (lf 99516339658901) (lf 3227943) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040468655) (lf 125356808634426) (lf 16040468655) (lf 16040468655)) (lf 1630279) (lf 1612349146651181094)) (node (node (lf 4093911069) (lf 3277151) (lf 4093911069) (lf 4093911069)) (lf 846777897163571348) (lf 14027432139) (lf 7584194667)) (node (node (lf 1351717) (lf 12483338298) (lf 1351717) (lf 1351717)) (lf 855787295844221098) (lf 5704818709) (lf 9372026984762097385646))) (node (node (node (lf 1695889) (lf 3187075) (lf 1695889) (lf 1695889)) (node (lf 10994736874783114616866) (lf 16643981329) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197728441) (lf 17248690337)) (node (node (lf 118207768879251) (lf 3326257) (lf 118207768879251) (lf 118207768879251)) (node (lf 91880723694654925561987088) (lf 116561655005256) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 127008023109831) (lf 128108608659657)) (node (node (lf 2080595991) (lf 3441003) (lf 2080595991) (lf 2080595991)) (lf 8120639541) (lf 6375989319) (lf 132507057873069)) (node (node (lf 125906229436579) (lf 15704563818) (lf 125906229436579) (lf 125906229436579)) (lf 4362575917) (lf 122060220809366) (lf 132507191877809))))) (node (node (node (node (node (lf 548883) (lf 141303419314385) (lf 548883) (lf 548883)) (node (lf 6641602578041397330052) (lf 17046683653) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115557187765) (lf 8120885333)) (node (node (lf 1695903) (lf 3293443) (lf 1695903) (lf 1695903)) (node (lf 129205167038635) (lf 98966247473176) (lf 129205167038635) (lf 129205167038635)) (lf 141300197630113) (lf 6778806339)) (node (node (lf 963857191877664902) (lf 3506485) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 106114751783085) (lf 128656283091016) (lf 106114751783085) (lf 106114751783085)) (lf 8486466157489704943750) (lf 136904835915977)) (node (node (lf 10805829787) (lf 3309935) (lf 10805829787) (lf 10805829787)) (lf 8120639529) (lf 14966989007) (lf 1080994218402152652))) (node (node (node (lf 303109) (lf 2039929) (lf 303109) (lf 303109)) (node (lf 127005338443943) (lf 14228185172) (lf 127005338443943) (lf 127005338443943)) (lf 4362592303) (lf 122610245066955)) (node (node (lf 5570256915) (lf 3293453) (lf 5570256915) (lf 5570256915)) (node (lf 4094009381) (lf 109962437656616) (lf 4094009381) (lf 4094009381)) (lf 15235326147) (lf 8634112179769926238370)) (node (node (lf 720660063086346376) (lf 3408193) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3959857203) (lf 131955757547606) (lf 3959857203) (lf 3959857203)) (lf 936859236700815496) (lf 9150634525732254580904)) (node (node (lf 106113677910169) (lf 3449251) (lf 106113677910169) (lf 106113677910169)) (lf 136901614280873) (lf 132505178595529) (lf 61030076833871))) (node (node (node (lf 110512261243017) (lf 69826438225983) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716168335525) (lf 17046757502) (lf 101716168335525) (lf 101716168335525)) (lf 140200686117039) (lf 1576312102153994270)) (node (node (lf 46732801122323) (lf 3277083) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228259887) (lf 125356405981236) (lf 4228259887) (lf 4228259887)) (lf 117111747289283) (lf 128108474179749)) (node (node (lf 102815008776339) (lf 3178833) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464596172608782372) (lf 136354877866086) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129207314800843) (lf 131407411962027)) (node (node (lf 87650737709102135901454371) (lf 3539327) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 11584834534455804051482) (lf 14295916691) (lf 140203773485287))) (node (node (node (lf 1679517) (lf 17249067257) (lf 1679517) (lf 1679517)) (node (lf 6789194545579406164104) (lf 14362484822) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11806208975238511067168) (lf 140202699579551)) (node (node (lf 7822122132367603810436) (lf 3457321) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452263) (lf 139650460008506) (lf 16040452263) (lf 16040452263)) (lf 56630687948871) (lf 131407277777095)) (node (node (lf 10805813397) (lf 3424613) (lf 10805813397) (lf 10805813397)) (lf 4228325415) (lf 1712333) (lf 7315742797)) (node (node (lf 29140078370853) (lf 14227767301) (lf 29140078370853) (lf 29140078370853)) (lf 1548349) (lf 1761367) (lf 1657386792662171696)))) (node (node (node (node (lf 1335429) (lf 8892402629997261095088) (lf 1335429) (lf 1335429)) (node (lf 8412526040113757855876) (lf 10201653272) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 103916399665309) (lf 8120885273)) (node (node (lf 270353) (lf 3449251) (lf 270353) (lf 270353)) (node (lf 129205167022243) (lf 116558433779736) (lf 129205167022243) (lf 129205167022243)) (lf 9445602264933595480224) (lf 6913024035)) (node (node (lf 13745439023113) (lf 3424567) (lf 13745439023113) (lf 13745439023113)) (node (lf 132504104607919) (lf 117661971955796) (lf 132504104607919) (lf 132504104607919)) (lf 5436416071) (lf 132506789388489)) (node (node (lf 10671579287) (lf 3457393) (lf 10671579287) (lf 10671579287)) (lf 66524816023605) (lf 16040714443) (lf 1080994217999302828))) (node (node (node (lf 1351813) (lf 140754200363192) (lf 1351813) (lf 1351813)) (node (lf 1035923583082487942) (lf 1785991) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 69823350956063) (lf 999919527894007962)) (node (node (lf 12013707411) (lf 3244303) (lf 12013707411) (lf 12013707411)) (node (lf 12684992683) (lf 125355600674856) (lf 12684992683) (lf 12684992683)) (lf 8338874188302428700867) (lf 55531981545509)) (node (node (lf 828750302635262088) (lf 3547567) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 417827) (lf 15436824678) (lf 417827) (lf 417827)) (lf 1044949476249731208) (lf 61030211084387)) (node (node (lf 10805813401) (lf 3219847) (lf 10805813401) (lf 10805813401)) (lf 136902151184537) (lf 16174948557) (lf 69826438291535))) (node (node (node (lf 237585) (lf 1720444884026638398) (lf 237585) (lf 237585)) (node (lf 128104984289447) (lf 11275477032) (lf 128104984289447) (lf 128104984289447)) (lf 864796144299262110) (lf 14967070879)) (node (node (lf 83417800140907063963435012) (lf 3359011) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449468971) (lf 136351522422836) (lf 7449468971) (lf 7449468971)) (lf 125908377215173) (lf 1044961022799544484)) (node (node (lf 981871590655615122) (lf 3424597) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363464596172608667668) (lf 139653681234026) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1053962173398221003) (lf 1071986469458690218)) (node (node (lf 15235063971) (lf 1187973) (lf 15235063971) (lf 15235063971)) (lf 105016045559987) (lf 14698569923) (lf 140203773485231))) (node (node (node (lf 385041) (lf 17249067201) (lf 385041) (lf 385041)) (node (lf 8560118009301034123400) (lf 15302008932) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691421857) (lf 1826977)) (node (node (lf 1677910035) (lf 3244331) (lf 1677910035) (lf 1677910035)) (node (lf 35737416622121) (lf 14631305280) (lf 35737416622121) (lf 35737416622121)) (lf 127007083520195) (lf 1071984270166999238)) (node (node (lf 1286293) (lf 3359079) (lf 1286293) (lf 1286293)) (lf 1396146674166186006) (lf 1695823) (lf 62129722662957)) (node (node (lf 88253503491431971867082756) (lf 1785861) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 33539064504349) (lf 5839052823) (lf 1657386792527724592)))) (node (node (node (node (lf 1597575) (lf 811091) (lf 1597575) (lf 1597575)) (node (lf 3154452519) (lf 12080701492) (lf 3154452519) (lf 3154452519)) (lf 864795044787683484) (lf 8120770585)) (node (node (lf 1319057) (lf 3383707) (lf 1319057) (lf 1319057)) (node (lf 1417261) (lf 126454038577176) (lf 1417261) (lf 1417261)) (lf 4765294659) (lf 15772459235)) (node (node (lf 88520954929301) (lf 3359035) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607913) (lf 128657088397396) (lf 132504104607913) (lf 132504104607913)) (lf 128106595147973) (lf 128108474212521)) (node (node (lf 14966579351) (lf 3391859) (lf 14966579351) (lf 14966579351)) (lf 35737953443865) (lf 8781650092566125297862) (lf 62129856929871))) (node (node (node (lf 319495) (lf 140754200363192) (lf 319495) (lf 319495)) (node (lf 31338833174565) (lf 15436144742) (lf 31338833174565) (lf 31338833174565)) (lf 69823216705583) (lf 14698586317)) (node (node (lf 14161207443) (lf 3358995) (lf 14161207443) (lf 14161207443)) (node (lf 15906250925) (lf 136350717116456) (lf 15906250925) (lf 15906250925)) (lf 55531042021443) (lf 13134568224772871192612)) (node (node (lf 32437673615379) (lf 3211591) (lf 32437673615379) (lf 32437673615379)) (node (lf 12148170915) (lf 17047437438) (lf 12148170915) (lf 12148170915)) (lf 1486246156383649867) (lf 13355938164705535475786)) (node (node (lf 1335331) (lf 3441021) (lf 1335331) (lf 1335331)) (lf 1116998273120764056) (lf 5839167571) (lf 140203907735787))) (node (node (node (lf 9887797121271134814212) (lf 141304358756543) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716705222821) (lf 12483436602) (lf 101716705222821) (lf 101716705222821)) (lf 1144019321196232862) (lf 17114587343)) (node (node (lf 117108257235091) (lf 3309861) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702699) (lf 116560715481146) (lf 11879702699) (lf 11879702699)) (lf 8412670170696942895236) (lf 61029808365607)) (node (node (lf 1946378261) (lf 3490135) (lf 1946378261) (lf 1946378261)) (lf 101716973625493) (lf 7315497035) (lf 1071985919098699946)) (node (node (lf 12013887651) (lf 12080021509) (lf 12013887651) (lf 12013887651)) (lf 105015911276699) (lf 5704933445) (lf 9372026984762366017710))) (node (node (node (lf 9961593105864873607174) (lf 17248952513) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831894059) (lf 15704662122) (lf 58827831894059) (lf 58827831894059)) (lf 106115691323553) (lf 2105553)) (node (node (lf 5838725143) (lf 3211569) (lf 5838725143) (lf 5838725143)) (node (lf 62125695672361) (lf 131954281152576) (lf 62125695672361) (lf 62125695672361)) (lf 118211393151171) (lf 1071983720075411622)) (node (node (lf 2214846487) (lf 3539303) (lf 2214846487) (lf 2214846487)) (lf 4362543157) (lf 7449747535) (lf 7315693613)) (node (node (lf 125905424130211) (lf 15435874309) (lf 125905424130211) (lf 125905424130211)) (lf 35738221977645) (lf 12617996332616565440534) (lf 141303419363561)))) (node (node (node (node (lf 873787397950718084) (lf 1859795) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6912598055) (lf 12886007872) (lf 6912598055) (lf 6912598055)) (lf 1564735) (lf 14967070875)) (node (node (lf 1543675923) (lf 3178765) (lf 1543675923) (lf 1543675923)) (node (lf 7315234859) (lf 139648178307096) (lf 7315234859) (lf 7315234859)) (lf 97322144410151951708749891) (lf 15504007363)) (node (node (lf 101715094462601) (lf 3277117) (lf 101715094462601) (lf 101715094462601)) (node (lf 8855301943827497287824) (lf 14631485526) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128107132035269) (lf 136904835670185)) (node (node (lf 35736342749213) (lf 3252619) (lf 35736342749213) (lf 35736342749213)) (lf 106115288703145) (lf 12396576851988690042896) (lf 62129856897071))) (node (node (node (lf 1368199) (lf 25502253116) (lf 1368199) (lf 1368199)) (node (lf 10920724715757726105608) (lf 16107233392) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 96114251527134608856825886) (lf 119860996178076)) (node (node (lf 1220629) (lf 3227927) (lf 1220629) (lf 1220629)) (node (lf 8707709976289488486564) (lf 109963242962996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 97926090784102505085681668) (lf 128108474425509)) (node (node (lf 102815008792731) (lf 3195211) (lf 102815008792731) (lf 102815008792731)) (node (lf 837768498751226002) (lf 136354743648356) (lf 837768498751226002) (lf 837768498751226002)) (lf 129206375243971) (lf 131407546245323)) (node (node (lf 6644080675) (lf 3383707) (lf 6644080675) (lf 6644080675)) (lf 34638710399027) (lf 5839151123) (lf 132507192058063))) (node (node (node (lf 1286277) (lf 140754602934462) (lf 1286277) (lf 1286277)) (node (lf 128105521160357) (lf 13422960712) (lf 128105521160357) (lf 128105521160357)) (lf 96716463925156082222497824) (lf 122610245099679)) (node (node (lf 117108525703317) (lf 3309863) (lf 117108525703317) (lf 117108525703317)) (node (lf 11745452199) (lf 126456320278586) (lf 11745452199) (lf 11745452199)) (lf 56629748359235) (lf 1612345298024710182)) (node (node (lf 10805813403) (lf 3318163) (lf 10805813403) (lf 10805813403)) (lf 828761849185206420) (lf 13758980293) (lf 62129722712141)) (node (node (lf 24741763391523) (lf 12885426181) (lf 24741763391523) (lf 24741763391523)) (lf 855787295844221082) (lf 1531270608053633044) (lf 9372022478413690945710))) (node (node (node (lf 1302663) (lf 3195139) (lf 1302663) (lf 1302663)) (node (lf 102816082665643) (lf 16644186232) (lf 102816082665643) (lf 102816082665643)) (lf 141300197728433) (lf 140752388227232)) (node (node (lf 118208171548823) (lf 3375413) (lf 118208171548823) (lf 118208171548823)) (node (lf 91882494582086001678942224) (lf 117661166649416) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 7896134315035445444742) (lf 128108608659625)) (node (node (lf 6375596059) (lf 3457387) (lf 6375596059) (lf 6375596059)) (lf 4362543145) (lf 7449731143) (lf 130307900350669)) (node (node (lf 99517413531813) (lf 16107044869) (lf 99517413531813) (lf 99517413531813)) (lf 4362575901) (lf 118211594469526) (lf 141303419347177))))) (node (node (node (node (node (lf 548899) (lf 132506789224625) (lf 548899) (lf 548899)) (node (lf 8412490009117514285188) (lf 17046741118) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115557187757) (lf 5839167513)) (node (node (lf 1695919) (lf 3326211) (lf 1695919) (lf 1695919)) (node (lf 102816082649251) (lf 102264782405656) (lf 102816082649251) (lf 102816082649251)) (lf 7121298999747529801888) (lf 6778806307)) (node (node (lf 963857191810515078) (lf 3522869) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 132503030849709) (lf 131954818023496) (lf 132503030849709) (lf 132503030849709)) (lf 1646665) (lf 136904835915945)) (node (node (lf 10805829783) (lf 3375473) (lf 10805829783) (lf 10805829783)) (lf 8120639513) (lf 16040730831) (lf 1080994218402152620))) (node (node (node (lf 565253) (lf 25233924152) (lf 565253) (lf 565253)) (node (lf 127005338427555) (lf 14362001415) (lf 127005338427555) (lf 127005338427555)) (lf 4362592287) (lf 122610245066907)) (node (node (lf 82814444134824463330082835) (lf 3326221) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315365933) (lf 116559507521576) (lf 7315365933) (lf 7315365933)) (lf 13624729795) (lf 1876069)) (node (node (lf 828750302635278484) (lf 3440961) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3557187619) (lf 136353804124246) (lf 3557187619) (lf 3557187619)) (lf 8560226109437932765320) (lf 9150666052579047833768)) (node (node (lf 10805829785) (lf 3473785) (lf 10805829785) (lf 10805829785)) (lf 136901614280857) (lf 16174948559) (lf 61030076833839))) (node (node (node (lf 6198790635083801870468) (lf 210015244632158) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 92919941079177) (lf 10200743953) (lf 92919941079177) (lf 92919941079177)) (lf 140200686117023) (lf 14967070935)) (node (node (lf 29139004497941) (lf 3178785) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449485359) (lf 126455917625396) (lf 7449485359) (lf 7449485359)) (lf 125907840311491) (lf 130307497435301)) (node (node (lf 120409073901723) (lf 3211601) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363464596172608782356) (lf 139653412798566) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129207314768067) (lf 131407411765419)) (node (node (lf 11208532131) (lf 1089543) (lf 11208532131) (lf 11208532131)) (lf 11584834534455803985946) (lf 14698602707) (lf 131407411994831))) (node (node (node (lf 1679533) (lf 141304358969537) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123428) (lf 1785873) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 11806208974138999439392) (lf 9371950412022486253726)) (node (node (lf 7822230220957683957892) (lf 3522857) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040583343) (lf 109964048269376) (lf 16040583343) (lf 16040583343)) (lf 98530627489893313900199942) (lf 131407277777063)) (node (node (lf 12684894365) (lf 3457381) (lf 12684894365) (lf 12684894365)) (lf 4228276263) (lf 1679557) (lf 7315742765)) (node (node (lf 55528357437477) (lf 14228168788) (lf 55528357437477) (lf 55528357437477)) (lf 35738222026805) (lf 6376054867) (lf 13577312605488510795824)))) (node (node (node (node (lf 1597573) (lf 9445818464107209818288) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 11274616839) (lf 1368103) (lf 1368103)) (lf 106115557138605) (lf 8120868937)) (node (node (lf 401425) (lf 3482023) (lf 401425) (lf 401425)) (node (lf 837765199746654370) (lf 117657945423896) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602264933327044768) (lf 7181459523)) (node (node (lf 1677910037) (lf 3473719) (lf 1677910037) (lf 1677910037)) (node (lf 106114751766697) (lf 14631469140) (lf 106114751766697) (lf 106114751766697)) (lf 5436416069) (lf 132506789388457)) (node (node (lf 12819095707) (lf 3482023) (lf 12819095707) (lf 12819095707)) (lf 31339638497305) (lf 14966972615) (lf 1957999))) (node (node (node (lf 1613957) (lf 17181909176) (lf 1613957) (lf 1613957)) (node (lf 1035923583015338118) (lf 15301640199) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 4228341807) (lf 1794261)) (node (node (lf 14161191059) (lf 3260687) (lf 14161191059) (lf 14161191059)) (node (lf 15906218155) (lf 126455112319016) (lf 15906218155) (lf 15906218155)) (lf 1613893) (lf 1603340847750594628)) (node (node (lf 1269787) (lf 3391811) (lf 1269787) (lf 1269787)) (node (lf 417811) (lf 15705260138) (lf 417811) (lf 417811)) (lf 1663051) (lf 61030211084331)) (node (node (lf 12953329821) (lf 3375485) (lf 12953329821) (lf 12953329821)) (lf 136901614182553) (lf 16174948553) (lf 69826438291503))) (node (node (node (lf 368657) (lf 1720444884026638398) (lf 368657) (lf 368657)) (node (lf 101716168335497) (lf 12080021521) (lf 101716168335497) (lf 101716168335497)) (lf 1144019871287689390) (lf 14967038159)) (node (node (lf 83418980732527781374738436) (lf 3178789) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228243495) (lf 139650057355316) (lf 4228243495) (lf 4228243495)) (lf 125908377247941) (lf 1062975421309026468)) (node (node (lf 981886983818403986) (lf 3490133) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 101716973740197) (lf 136355548954736) (lf 101716973740197) (lf 101716973740197)) (lf 1679437) (lf 8781713157805590528170)) (node (node (lf 11476983971) (lf 10201636888) (lf 11476983971) (lf 11476983971)) (lf 103916399648939) (lf 14698569875) (lf 140203773452495))) (node (node (node (lf 647185) (lf 17249018097) (lf 647185) (lf 647185)) (node (lf 8560118009301034107016) (lf 15435874321) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197744829) (lf 17248805073)) (node (node (lf 2080579607) (lf 3260715) (lf 2080579607) (lf 2080579607)) (node (lf 62125695688745) (lf 125357211287616) (lf 62125695688745) (lf 62125695688745)) (lf 118211393167559) (lf 1071984270166999206)) (node (node (lf 1548445) (lf 3408231) (lf 1548445) (lf 1548445)) (lf 1396149973103722518) (lf 5436465227) (lf 7584194637)) (node (node (lf 88255274378863047984037892) (lf 1785989) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4094124085) (lf 52232641470487) (lf 132507192107241)))) (node (node (node (node (lf 1335443) (lf 811059) (lf 1335443) (lf 1335443)) (node (lf 56628003282983) (lf 12482723847) (lf 56628003282983) (lf 56628003282983)) (lf 864795044787617948) (lf 1549304248285167640)) (node (node (lf 1450129) (lf 3178761) (lf 1450129) (lf 1450129)) (node (lf 3288703019) (lf 128653061865496) (lf 3288703019) (lf 3288703019)) (lf 5033730115) (lf 15369789635)) (node (node (lf 84122774184073) (lf 3391803) (lf 84122774184073) (lf 84122774184073)) (node (lf 7084346957107568115856) (lf 131955623329876) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 110514274869385) (lf 136905372803273)) (node (node (lf 14966841503) (lf 3424627) (lf 14966841503) (lf 14966841503)) (lf 66524816023593) (lf 1712209) (lf 62129856929839))) (node (node (node (lf 581639) (lf 3113068) (lf 581639) (lf 581639)) (node (lf 31339370061863) (lf 15704342535) (lf 31339370061863) (lf 31339370061863)) (lf 69823216705567) (lf 14698586269)) (node (node (lf 12013756563) (lf 3522835) (lf 12013756563) (lf 12013756563)) (node (lf 12684992677) (lf 139649252048936) (lf 12684992677) (lf 12684992677)) (lf 55530505183301) (lf 1603340847750348836)) (node (node (lf 10404224882845128286226) (lf 3227975) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12148170899) (lf 126459138850916) (lf 12148170899) (lf 12148170899)) (lf 113813212455107) (lf 13355938164705535475754)) (node (node (lf 2617548835) (lf 3473789) (lf 2617548835) (lf 2617548835)) (lf 1116994424494424216) (lf 5704933443) (lf 132507192090831))) (node (node (node (lf 1286289) (lf 140203773386943) (lf 1286289) (lf 1286289)) (node (lf 97318121808009) (lf 12885426193) (lf 97318121808009) (lf 97318121808009)) (lf 1581121) (lf 17114587295)) (node (node (lf 99516339626131) (lf 3326245) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702695) (lf 117660227125306) (lf 11879702695) (lf 11879702695)) (lf 8412670172895966150788) (lf 56631493189671)) (node (node (lf 4093878299) (lf 3342681) (lf 4093878299) (lf 4093878299)) (lf 103915996881045) (lf 5436448837) (lf 1941613)) (node (node (lf 15235113123) (lf 12080685108) (lf 15235113123) (lf 15235113123)) (lf 105015911211163) (lf 5704933397) (lf 8855513644349823500462))) (node (node (node (lf 1302673) (lf 1157564758855909568) (lf 1302673) (lf 1302673)) (node (lf 58827831861283) (lf 16107044881) (lf 58827831861283) (lf 58827831861283)) (lf 141300197744817) (lf 1712289)) (node (node (lf 84023517438318590189256710) (lf 3244337) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62126769446957) (lf 136352327729216) (lf 62126769446957) (lf 62126769446957)) (lf 127007486173379) (lf 132506789404901)) (node (node (lf 4228128799) (lf 3359083) (lf 4228128799) (lf 4228128799)) (lf 3825639465) (lf 5302214727) (lf 132507057873125)) (node (node (lf 99517413499043) (lf 15436128358) (lf 99517413499043) (lf 99517413499043)) (lf 35738221977629) (lf 122609976533143) (lf 132507192074449)))) (node (node (node (node (lf 1089541) (lf 1859763) (lf 1089541) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 13422362631) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4362592315) (lf 14698569931)) (node (node (lf 1812111379) (lf 3195149) (lf 1812111379) (lf 1812111379)) (node (lf 3288703013) (lf 98967321215016) (lf 3288703013) (lf 3288703013)) (lf 13356277955) (lf 15504007331)) (node (node (lf 88520954912905) (lf 3277119) (lf 88520954912905) (lf 88520954912905)) (node (lf 8855301943827363070096) (lf 125358687682646) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 128106595131529) (lf 9150666052579048063176)) (node (node (lf 35736342749209) (lf 3375481) (lf 35736342749209) (lf 35736342749209)) (lf 106115288703129) (lf 114912858317001) (lf 69826572574799))) (node (node (node (lf 1630343) (lf 25502253116) (lf 1630343) (lf 1630343)) (node (lf 10920724719606218145800) (lf 16643981319) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 106115691405487) (lf 1826911)) (node (node (lf 29138736029715) (lf 3162395) (lf 29138736029715) (lf 29138736029715)) (node (lf 1433647) (lf 116560312827956) (lf 1433647) (lf 1433647)) (lf 112713432342723) (lf 125909316706469)) (node (node (lf 102814874558611) (lf 3244363) (lf 102814874558611) (lf 102814874558611)) (node (lf 1482805) (lf 139653278580836) (lf 1482805) (lf 1482805)) (lf 129207314784459) (lf 131407546245291)) (node (node (lf 2886000675) (lf 3408255) (lf 2886000675) (lf 2886000675)) (lf 34638710399019) (lf 14430150867) (lf 132507192058031))) (node (node (node (lf 1417349) (lf 1153061708313116862) (lf 1417349) (lf 1417349)) (node (lf 128104447385737) (lf 14227767313) (lf 128104447385737) (lf 128104447385737)) (lf 11806208975238779568176) (lf 140202699612367)) (node (node (lf 117110136316053) (lf 3375401) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226795) (lf 128655343566906) (lf 12819226795) (lf 12819226795)) (lf 56630151028807) (lf 1612349146650951718)) (node (node (lf 10537361557) (lf 3342687) (lf 10537361557) (lf 10537361557)) (lf 846776247694688404) (lf 1679563) (lf 7315742821)) (node (node (lf 29139809902627) (lf 12885991488) (lf 29139809902627) (lf 29139809902627)) (lf 855787295844155546) (lf 117112149942421) (lf 1974385))) (node (node (node (lf 1433735) (lf 3219847) (lf 1433735) (lf 1433735)) (node (lf 129204361732267) (lf 17046683665) (lf 129204361732267) (lf 129204361732267)) (lf 141300197728417) (lf 1859683)) (node (node (lf 118208171532435) (lf 3391797) (lf 118208171532435) (lf 118208171532435)) (node (lf 91882494649641645491191824) (lf 14631370824) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 8486430125394151096454) (lf 136905372803303)) (node (node (lf 4228112407) (lf 3162479) (lf 4228112407) (lf 4228112407)) (lf 4362543129) (lf 7449862223) (lf 130307900350637)) (node (node (lf 125905692598437) (lf 16107217008) (lf 125905692598437) (lf 125905692598437)) (lf 4094074925) (lf 122060220711062) (lf 132507057856721))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 9445818464107210014928) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526037914533249156) (lf 1187975) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115557187741) (lf 8120885321)) (node (node (lf 927837191354318982) (lf 3350935) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361715875) (lf 105563317338136) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933595545776) (lf 7181492323)) (node (node (lf 1253401) (lf 3359031) (lf 1253401) (lf 1253401)) (node (lf 106114751783081) (lf 136352864600136) (lf 106114751783081) (lf 106114751783081)) (lf 44535120453701) (lf 128108608430249)) (node (node (lf 12819112095) (lf 3408241) (lf 12819112095) (lf 12819112095)) (lf 35737953542185) (lf 13893198023) (lf 1080994218401956012))) (node (node (node (lf 1122437) (lf 141303956185273) (lf 1122437) (lf 1122437)) (node (lf 783718705347707014) (lf 14362402902) (lf 783718705347707014) (lf 783718705347707014)) (lf 8523358271) (lf 122610245001371)) (node (node (lf 10134659219) (lf 3162383) (lf 10134659219) (lf 10134659219)) (node (lf 11879686315) (lf 117659019165736) (lf 11879686315) (lf 11879686315)) (lf 14161600707) (lf 59930162520133)) (node (node (lf 828746454143238280) (lf 3473729) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3557187603) (lf 139652339056726) (lf 3557187603) (lf 3557187603)) (lf 1044945627757707400) (lf 9150666052578913616040)) (node (node (lf 12953329823) (lf 3539321) (lf 12953329823) (lf 12953329823)) (lf 106115288604825) (lf 14027432137) (lf 69826438324303))) (node (node (node (lf 7379382255801213173892) (lf 210015244632126) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447402149) (lf 10201735192) (lf 128104447402149) (lf 128104447402149)) (lf 140200551866543) (lf 14967070927)) (node (node (lf 46732801155093) (lf 3211553) (lf 46732801155093) (lf 46732801155093)) (node (lf 3154468903) (lf 128654940913716) (lf 3154468903) (lf 3154468903)) (lf 125908377182403) (lf 1062977070778040516)) (node (node (lf 120409073868947) (lf 3342673) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363446580124630417428) (lf 131957099724906) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 981897982156300482) (lf 129207851638955)) (node (node (lf 11476967587) (lf 1106053) (lf 11476967587) (lf 11476967587)) (lf 11584825526706189451290) (lf 14430134467) (lf 131407411994799))) (node (node (node (lf 918828892453732484) (lf 17249067249) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560081976655523119240) (lf 1786001) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691421881) (lf 1827025)) (node (node (lf 7822230220957885309060) (lf 3162411) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8781505959783715651750) (lf 116561118134336) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 113812943986883) (lf 128108608413863)) (node (node (lf 1319069) (lf 3506533) (lf 1319069) (lf 1319069)) (lf 1396149973103820838) (lf 15906480325) (lf 7584194661)) (node (node (lf 55528894308389) (lf 14362001413) (lf 55528894308389) (lf 55528894308389)) (lf 4362575931) (lf 6376054855) (lf 13577312605488510795824)))) (node (node (node (node (lf 1204359) (lf 9445818464106941382832) (lf 1204359) (lf 1204359)) (node (lf 2751782947) (lf 11275395112) (lf 2751782947) (lf 2751782947)) (lf 106115557138589) (lf 5704851481)) (node (node (lf 663569) (lf 3514795) (lf 663569) (lf 663569)) (node (lf 1053937981860438178) (lf 14630977560) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602263833815416992) (lf 7181459491)) (node (node (lf 18143619768329) (lf 3506487) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030833321) (lf 125358553464916) (lf 132503030833321) (lf 132503030833321)) (lf 12101424440460528091144) (lf 136904835899593)) (node (node (lf 14966579355) (lf 3539313) (lf 14966579355) (lf 14966579355)) (lf 66524279119913) (lf 16040714439) (lf 62129856929895))) (node (node (node (lf 73735) (lf 16712007864) (lf 73735) (lf 73735)) (node (lf 1384489) (lf 15301927012) (lf 1384489) (lf 1384489)) (lf 4228341791) (lf 1794253)) (node (node (lf 10403111059) (lf 3293455) (lf 10403111059) (lf 10403111059)) (node (lf 11879686309) (lf 128654135607336) (lf 11879686309) (lf 11879686309)) (lf 55530236715075) (lf 1603340847750594596)) (node (node (lf 32437673631771) (lf 3195205) (lf 32437673631771) (lf 32437673631771)) (node (lf 3959840803) (lf 16107913328) (lf 3959840803) (lf 3959840803)) (lf 58829174300739) (lf 59930565173291)) (node (node (lf 12953329817) (lf 3391869) (lf 12953329817) (lf 12953329817)) (lf 864792845361676440) (lf 8855378520966094717072) (lf 110620845065368920025317422))) (node (node (node (lf 630801) (lf 141304358887647) (lf 630801) (lf 630801)) (node (lf 128105521160359) (lf 12080783412) (lf 128105521160359) (lf 128105521160359)) (lf 1144019871287689374) (lf 17114587351)) (node (node (lf 86321931657363) (lf 3195173) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449468967) (lf 105565599039546) (lf 7449468967) (lf 7449468967)) (lf 7822338331541218279556) (lf 1062977070777794724)) (node (node (lf 1286173) (lf 3359063) (lf 1286173) (lf 1286173)) (node (lf 99517816152213) (lf 139654083887216) (lf 99517816152213) (lf 99517816152213)) (lf 5436448843) (lf 1071986469458493610)) (node (node (lf 12013854883) (lf 11274616837) (lf 12013854883) (lf 12013854883)) (lf 103916399648923) (lf 8043744303020015894674) (lf 140203773452463))) (node (node (node (lf 385055) (lf 141303956250817) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 15436226662) (lf 1400875) (lf 1400875)) (lf 106115691389089) (lf 14966988961)) (node (node (lf 5838675991) (lf 3309867) (lf 5838675991) (lf 5838675991)) (node (lf 62126769446959) (lf 126456722931776) (lf 62126769446959) (lf 62126769446959)) (lf 127007486189767) (lf 1044962122311188646)) (node (node (lf 1302559) (lf 3424615) (lf 1302559) (lf 1302559)) (lf 1396149972701069334) (lf 5436465223) (lf 7584194605)) (node (node (lf 95119098552483) (lf 15301640197) (lf 95119098552483) (lf 95119098552483)) (lf 4094124077) (lf 47834326425623) (lf 141303419363565)))) (node (node (node (node (lf 1597587) (lf 679987) (lf 1597587) (lf 1597587)) (node (lf 6912548903) (lf 12483354682) (lf 6912548903) (lf 6912548903)) (lf 851282596235411612) (lf 14967070931)) (node (node (lf 1712273) (lf 3211529) (lf 1712273) (lf 1712273)) (node (lf 3020251173) (lf 131951596797976) (lf 3020251173) (lf 3020251173)) (lf 5570601027) (lf 15369789603)) (node (node (lf 101715094462613) (lf 3440955) (lf 101715094462613) (lf 101715094462613)) (node (lf 8855234388183685070992) (lf 136353669906516) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128107132035271) (lf 136905372803241)) (node (node (lf 8191210140627843104918) (lf 3473779) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 66524816023577) (lf 62127843434569) (lf 69826572574823))) (node (node (node (lf 1122439) (lf 25502253116) (lf 1122439) (lf 1122439)) (node (lf 10920724719606218145828) (lf 15704580202) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 8523341871) (lf 1745101)) (node (node (lf 14161240211) (lf 3178773) (lf 14161240211) (lf 14161240211)) (node (lf 15906218149) (lf 102266661453876) (lf 15906218149) (lf 15906218149)) (lf 55531042054213) (lf 130307766132963)) (node (node (lf 1270031589472165906) (lf 3457353) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 12550824099) (lf 128658162139236) (lf 12550824099) (lf 12550824099)) (lf 129206509478091) (lf 13355938164705535279146)) (node (node (lf 2885984291) (lf 3539325) (lf 2885984291) (lf 2885984291)) (lf 1116998273120665752) (lf 5704933395) (lf 132507192090799))) (node (node (node (lf 1417361) (lf 140754603065566) (lf 1417361) (lf 1417361)) (node (lf 128104984289445) (lf 12886089792) (lf 128104984289445) (lf 128104984289445)) (lf 35738356260913) (lf 122610245099727)) (node (node (lf 117110136283283) (lf 3162407) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819243183) (lf 14631256122) (lf 12819243183) (lf 12819243183)) (lf 8412670172896167501956) (lf 1612349146651181126)) (node (node (lf 2214830101) (lf 3211615) (lf 2214830101) (lf 2214830101)) (lf 846777897163571364) (lf 7315529805) (lf 62129722712165)) (node (node (lf 8338730055520019054755) (lf 12482723845) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 102816351084699) (lf 46734814781461) (lf 9372026984762365821102))) (node (node (node (lf 1433745) (lf 3162371) (lf 1433745) (lf 1433745)) (node (lf 10994520702001000833058) (lf 16107315312) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115557171377) (lf 2105505)) (node (node (lf 87421443301523) (lf 3309873) (lf 87421443301523) (lf 87421443301523)) (node (lf 62126769446953) (lf 139650862661696) (lf 62126769446953) (lf 62126769446953)) (lf 127008023044291) (lf 136904835916005)) (node (node (lf 6375612447) (lf 3391851) (lf 6375612447) (lf 6375612447)) (lf 3825639449) (lf 6375989323) (lf 132507057873101)) (node (node (lf 125905692565667) (lf 15704342533) (lf 125905692565667) (lf 125905692565667)) (lf 4362575925) (lf 122060220809414) (lf 132507192074417)))) (node (node (node (node (lf 73733) (lf 1728691) (lf 73733) (lf 73733)) (node (lf 96218610196643) (lf 13422878792) (lf 96218610196643) (lf 96218610196643)) (lf 35738356244511) (lf 14698569883)) (node (node (lf 1812127763) (lf 3244301) (lf 1812127763) (lf 1812127763)) (node (lf 4094042157) (lf 102265856147496) (lf 4094042157) (lf 4094042157)) (lf 13624713411) (lf 15772442819)) (node (node (lf 101715631349897) (lf 3350935) (lf 101715631349897) (lf 101715631349897)) (node (lf 1466419) (lf 126458199326806) (lf 1466419) (lf 1466419)) (lf 128107132035209) (lf 9150666052579048063144)) (node (node (lf 35736342732825) (lf 3408249) (lf 35736342732825) (lf 35736342732825)) (lf 136902151184565) (lf 14027448525) (lf 69826572574767))) (node (node (node (lf 40134926082057) (lf 25502253116) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920724719606218129416) (lf 16644104312) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 106115691405471) (lf 69825364418639)) (node (node (lf 29139004465171) (lf 3195163) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288719403) (lf 117659824472116) (lf 3288719403) (lf 3288719403)) (lf 117111478853827) (lf 130307766132933)) (node (node (lf 120407060603027) (lf 3293515) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538661834773) (lf 128658296356966) (lf 33538661834773) (lf 33538661834773)) (lf 120410416439491) (lf 130307900137643)) (node (node (lf 3422871587) (lf 3441023) (lf 3422871587) (lf 3422871587)) (lf 33539064487979) (lf 14698586323) (lf 140203907735759))) (node (node (node (lf 1679493) (lf 140203706269886) (lf 1679493) (lf 1679493)) (node (lf 128105521225897) (lf 14228267092) (lf 128105521225897) (lf 128105521225897)) (lf 11806208975238779568160) (lf 140202699612319)) (node (node (lf 117110136348821) (lf 3408169) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452267) (lf 131953878499386) (lf 16040452267) (lf 16040452267)) (lf 56630687899719) (lf 13208364209366475784230)) (node (node (lf 12684861595) (lf 3375461) (lf 12684861595) (lf 12684861595)) (lf 846777897163456660) (lf 15906480331) (lf 59930565189709)) (node (node (lf 55528088969251) (lf 13422362629) (lf 55528088969251) (lf 55528088969251)) (lf 846779546229620890) (lf 14295802005) (lf 62129856946225))) (node (node (node (lf 1695879) (lf 3227907) (lf 1695879) (lf 1695879)) (node (lf 102815948431523) (lf 17046839422) (lf 102815948431523) (lf 102815948431523)) (lf 106115288670369) (lf 6913040483)) (node (node (lf 711652314142883974) (lf 3424565) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 91882494649641645356941328) (lf 125357748158536) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 8486466154191170060422) (lf 132506789404873)) (node (node (lf 6375596055) (lf 3211631) (lf 6375596055) (lf 6375596055)) (lf 8120705081) (lf 14027448523) (lf 132507057823949)) (node (node (lf 125906229469349) (lf 16643981317) (lf 125906229469349) (lf 125906229469349)) (lf 4094074909) (lf 999917328870719638) (lf 132507057856689))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a043ab86ac90f726ac43d4b8f971e01ca6adc0ef06d5356619083689aaf1e84685489b9136014a5b2cb651341355625b86ac90f31924533487790f221da6a9c64514cd35461fb88389a9f031c1a24d4d8d5a352e5b2896298af171462b4d4980e61ebc457895b130524e64d489388827127c2ad84d48823104c03084109a8f20e44d68893912626e45ba4cbd8b5632f26a2c0b101fd350e2e285bd0c7535063de82250dd934fe42b885b088a2f4268ac4f91a2934f62b487889a7715942674d39803213dc37586ef0f7a089a69bc56509a934d63de880e9a67024c04b867a9a631a443654d2f830a06442454d2d874e34ae0d781289a5313bc3754d27903617825ecc7bd17b130c60d78c309a4b13043654d2390220b644034d218c06278a68fc30d04d934764cf8d1b86fe209268cc21f04d124de4c689369a2f193427685fc9a2b1eec375488991fa2224689c99f104934463c68c9a9a1f19c40944d0d93ee1d744f74d0b884e211a684cc8319e1341e1d2882a9a0b1a643754d0386e220b2680c5eb0db933fe67d883499fb0dc44174cfb984626b267cc797185933de3d98bce99eb26c446f4cf39376257a678c427109125464d18950929f26ec4a74cef874a20b2676c3a5105d33ae17b823e99d321c4416496597e6257a446c965108e22344e0491d915a260448e4ce783fe1c343644ce58d0e338e26f86d699c31a4c4104cdf83fe1c3434987750d9132862b88ca099bb0e6c6334cdb873630c266cc28b16be208266bc33108060d5a458c39b06261212443c073110e22c2440c8ad110225643214cd5903a1d2a669c1470c5532662e28c9899a327cc66089ee999f127427e4ccd86420d1a665c14707c133263bf806691cb22444724cc78f562112470c9a311c13316611895e998732ec41c4cc1804a008c60b4cbf89961b1a65ec77f102132ee5b188fe99731e5c65bc67f0dad32d633f86da996719fc3cb86d89963325c46f4caf8cc232b63e6885699571a44654c4f10dd5329e1708086994b1bf44144ca3993a248a650c5731089327e1cf882c993b26c447e4c9b9906211264cc6450bf1325e4d88960992b20943cb8c269817302c4234c938f2e211a648c64f10b5323e38a8828991b13c42fe46df8f421b7a645c90713762482644c95f182d222e44589a0990f320c42448bd935222f2642c847190726e4640c89318ff26744124c7d9342268c4924c7b924a31e644589a1104931de38d8c2a98eb06542284c73909215f44234c718cc2021a637c33107b522fe4d588be98db1d9c5f74c6b984a2122634c79d1089319e189848c98cb1efc2d2880c98c707fc38986c898c326945dc86d898bf13340334c5d87ce20e262dc9010476238e44688e298b3206447d89bb1321315e32b8c558a8618aa629c70518a30ea44154c4f8c7a2112626c7b910b1312e4cf8c49936226ba623c8711051311661188fa988719442fc4c35920e224c61a4c4196f623ea61fc44116ed30f6444896c987718f42fc4c398b7a30de32785f8982b30544714c3591ba08ea619c65b0bfd30c6189848e985f1e34376490591222412616c8931372211a4a6c88f129925264d8894898570e8c4174c29974e2402613c847184b2674611c9bb137130865f9899c983f1fa460ec9a11346262260dc6590bfd306626e86d6982f19fc3584c15931a269246cc99b11b1244e449891298270c8c608c02300420d1a607c70b099614aa606c6f71051302e4d189be98130e7c437882a980f194433d4c0589e21bba601c8ab126b266c49a4c0190d6193c33d4bc1978223f25ffc6fd17fb21b44144bfb89e21c0c377881b0bf523b6461898111d92fe619183ed06852fde1908375042e0d1c5fac6db11f62fce4dd896a97e312dc3584bef8cfe1aba5f6c86310592fae3b6876f00a52fa62de85f897cf0c844dc89bf1126222c47d892112160d1422f810906d12f9615f827697c71b2c36485670f02019a5f0c6cb0d92159c2674bd18b1e2f425efc28b0ea52f7634087570e692f6e11087050ddd2f663dd808697af1ec43a94bd58d021d743994bd38d021d745b8873312eb26b44dd897497a30b940434bcf90c2215a5e6c69d00352f2e2af82ad00cd2f2636c823712d626ec46e4bc78d3a20825e2c69710412f0e4b08bc19362267a5dfc0f301e22eda5dec3670db22eee4868bb9931a25c25dbc21904362da65b48006976b1c6c4144bb383b21b325d8c0b110412ebe224866310bd2eb62e18820975702ec1a34ba9887e0f6a5d3c88d12c92e9607783689747085c1b34ba18ad21d225cfc65f0cba021a5cec88911fa0d125cdc699104121f643e80c310f6001a5c0c00703d22e025ccc5cd0b96006a5cbc3370672006a5cac74b0ea60ae42af806697270b840eb4b918f961f240434b8f91522e360298b8b90fa22725c4c78f0db121de43b8006970f1a7c2a28750970b1a7c350801a9707001c5c0c05310ee26a444d4b7f86ce2df64ce8b7b9376241a5bcc8a71352250a5bbc33108060f6a5bac431108d2dce3b38b7187ee20da5b7c4f10bed2db62738b6b8a7e12aa5b4c07310f626ac4544b67915201ca5b2c83516c7222c4d94b618946127c3a44b5f8b8e172400d4b5d84421bba5adc4c70bc12d6606e85e096af07fc3654b5596a62d541c1837f03fe2a825aac37106ae2d4e1bc837f1571) (ReplayFast.packedGroup 6 0xdfc2fc85f71b960dfc7218a53107235441f18a4f1c560cc4525836d190332044834a4b94de02540488a0700f2083410b8a4b074209ac38c8db89c8b01544398a769c8731741948e419366369c1b449119256244271fcbb90dad38f602a8a7710f2025c04988670cf538ee00b80af1b0538e63cb879114de1a645394e37816a052271ac01709ee03fc2ff4e318cfe1d9c6aa4dd98f1a1d2a02aca670b8a21e4716805514de17dc2788a5b1c6220943068dd914bd38c62e285f709ee267c4ce89b1137626bc483897514e61a6471883791ace293a718c97514e61a6407489cb140e20e41f18d67149e37d41908a5306d22e5c20d83d91c560a2c07c801a9acf272c5038d671041015671680e914ce171443c85f71c6229fc71b8825133a38d44dd878d120e217c42b841b06d20ca402a8a529c6f21e404b809306fe295c435867a9c6b136436885c500ea281c4cf89a5136226344d7897112ea1b5c36e8a730cfa19fc1068217106a29ac52587551c6a35144104e358b8a02540488a0700f203e471a83a1074e293c6a88a569c6b09ac131871303fe07cc27e88211c020cea718c4d9012a024c3cb8e31133e26944d089b1131a268c4d78971137e20e436e884716ea0f8c10b841b084e294c5258e2b14ae38ce1d384849c631e5c26c80950122272c503882506e237641c1838506f2297c5258a47149e183407c8a5b09d2006c0f8826304da083438986dd14d625b4717c7671c2326c47084e2d94ce171443c85f89c5701d45038e2981fe3514713c0af07b5389620d84629c470cec4104e219c1a249a70fcda51089387611086ec9c3711b41ab4e198f1a211a70bc33119c138564d689bb137226cc4d1890b084e0db4423820d0f1a1e443cb8a7314de1a4c709c6f70dd938464d788349c1f13dc2fb4e0d931a262a705c335104138262de85f69c0b1a440ff86fb0d9537fe21088469bf7137c65b4d978eae36122e7c0150032173a6c8c70b10212f3640a8366915722ac0394b858f1a203202ac05514cd015e2de8b6e80ab015c2208a5710c6219c3168a7b14ee297c1bf80551b96207440d8879140e272c4ba8a73170a1a4c0a38a6b0c561d9c3a3883f07c60f7a4bac7591069015602c80551bf621e450389cb10422e5c1e9862b094a17dc6cb4745802e051c6c1405790c6219c02b474392ea1cd202bc74510f201dc03a805700aa217c6ff83d907b62f340a58d91002a1d0c4104bcd8c3e051c5e688209bff21e442f8a7714f61d1403c8077140e016402b89cb103a207c5cb83370662293c1bc886b14ae0fdc533862d14be38143ea8787051e0f746f7862114d637fc2608e078c1a296a702c331149e0de450389cb172e21e470087551c072094625883e9c03207c2a28b8707ae18aa6ffc6c70dc612aa3a2c05700aa1d14198886b08311d1643188670e8937f6533862d0c06297a3a2ca7b10f201e402c805510be354c31d874500b2015452f8dfb9a86365a6fcc7670d591d164108bcd002e051c31583e10e8a15225e6c07900ee281c4e58bcd170a1f523a1c743051d33d667a89ae9bef1d543644df587da20e26f9c38b1049223e2df882090f321e44474df18e2e20a26a9c62d14cd223e6a9888f00f201d431686649bdf20946f6c76716c937ae1f18dcc9bd319fc6b54de787ee37526f2cbf31359378e41c81e71bc326dc48283429bbf1f846eec9b91bb726ec4c24dd9812602441b88379070a293c5238dd781ba04aa6eaccfb1071374e41a8dd199f621126e7cb651049373641c8dcb98f226ca6e4c78f1b8f1a1c36b4dc586420d0a6c6c4d91b19370e05d8dbe9b830ec406e83b69b7f12b42f04dbd9b2620826ddc1e717dd36e641084a909f933ce67989069b6f1d543564c0389ca300c0394db589e21c0c2944db3818e0d1a6d8c2170db1223e6a9888e9b5f085c40c86d9187b30f44c94dad884e33c46d5c3671b5326fc6d3c9a3121536964df8da3934625ba6d0c1e7068630a45f84d9f8d321d226c9c015002e1a8a5e6ca0713961a6c5e6490f8d222082447ca5f14c6364c52f8091111e024c4878129148e18145314d9d87c620e2487c88f14c6297c049809100aa272c334890f0c0a291c09180e5002e20a452f8a63012e024403c8a0700b2272c6ce84d50c02296c38185030a453676387860114b5366e0f38c16921f0e944874d99884e0db26cac2f70479254e26c8522911f297c5318d9314be18f43348d9514c6223c487c605148d223e52780e914be298c2d980970126024403a8a0700b2272c0828321002a005c05380af016204ac1b883ad0756292c52b8d99121e223c4a985f30c02136452d85290e1e13542914d9980ee015c1b58369042e106c213841d14de29fc529885907c21f0c1474d958126024403a8a071b2a365c53d8103074a04aa6cbc60314c5365603a8a07014e04126c9c60314f5364603a8055016e052a6c7c2f70fc536363c686d69b171e444224d89874620aa6c3cbc30d5d361634086ae9b07152431549298d462082448c891125136063d086d69aff03bc6bec32906d135ee41e8b6396c6258a6bcc4df0db535de3d086d89aeb1e3436c4d73896a1ab26b8c5b910ed35be0778d6d883a0da26b5c2170db535a62da85b71705359e199833500351d7e340875f09721ab26b2c75d106d358e2138d6186ce357e605890a9abb)) (q (ReplayFast.packedGroup 6 0x268c4dd88fd131626fc483836906d610e421b820d04323a1c5458ed505d23b6476dc31316293b663cb87e30fd21dbc6508073115226ac76bc89d119e2fac0f680c5068d3b5624382651da70f8c0ec83429d0f1c4c07d804301f209ac134830703e6021c00d84ed1d0d3b46389882f162e3b3458c8ec1157a0c840748ed115160ddc412899f134a26744d8898d137623f44c5890706d608347618ea7144627943cb8e2912d6121407f82e903161f8c1ed8755103a3b2a768cec1157a1c4c767c043175720bc58b8379104a0c844cf899d136226ec47e890706d608341358269090607645d5812a9d9b21ac6484ecb972e13043634ec387c611ec7614ec78eb22c4a760c1ff19ad3aee3f186d905d20834135474d961e3a4458b8ebb16321d347608a8b070a20944cf89a5136226344d7898b1d8e2c541898719090e0f8c764c8370eaa16b44084ec78f2e3b163b387e3106e0ba41f184869d831d345878ebb16323a4458b89e500863b0458a83130e32121c136826b080610140e282089d831e5c3b38eb7104a0de40d78abd080612223a6cb0f1d223aec585874d1d823a9a761c34303b20992714c18508fa38a2760cb1716322a2c1c288251342268c4df89a5131a25c44cf89b1132619fc3cb8cb31972211c1b28e2789b2258a4b5c3391c4d258e40c88450b6218f42fb474d961e3aec58c867f0da22c2c51189e5008603e44b18b1506261c64136826b03b208340e2801b045a13a416d82e30a4e14a4256841309462004358874d12be2c4c4dd87a112d61b624b1cb0f1d76258a75fc4e90bed3af61bc882492c72c645858a2314be27943b389630b8a2c3275dcb0b10d639e673c885a9d6f19fc4cf89a5136226344b0898b12e21abc3f186d903b23ada75cc65910bd3ade174820d04c53a8e2e288209cf71e3473d4ea186f22af24b1c7970cfe03ec02180f912c6211431e85f709b213b42748cb9010e006c10f8ea092c71e5c33f89bf1382268c4c6896312de262c3568cb90fc212b426c8ea29d6b13240334eb3834e05140cb4d2b808634aa758cb171616182c5458eaf808634b2756c60715f13aae5858ea98c162a2a753c87316293a9633f8797162e2c2c303860b15f22a2c02187671d4232e426c85e7108a26fc4e089a3131a258c4c586ad0fc212b4751c5950a453a864b6896b136226ec4b089850d5e1f8c0ec82e904c53a7e38b882a9d3b1c444154e9b87c620da74cc767106d3a5e3b38e849bb7376c4b54e958cae2c32418c87110613a4e38d88309d231c6c4174e8f8806101c0724e8d90e616b44074e8b94be279424283e3080e101441b80670eaa16a44054e898eee1d22743c4c10a4d3a163f18e83906e3a0662489869cff0f841ec815f172939f61b88379157a100c2424e7b90be39e632c8b0c99931d543f547858f0233223c1c78300ca1e126dec0b71b7939de35786b50d0612ea73ac9a312de1b62227c32908620f0a226c44f01021132739c4391ce319044244ddf9bbe2dd2737c6dd1cdb302c4b74e6b85be0a3a5e0cbc1068539a64128c210db5399e1ad835702d2038a732cadd07ce2bc25f0cbe11cc700b43654e6186f6397e1948e5d883a0d9a72dc31f1041396638b8d889caf193c42b4e5593262062729c687177939460f986c89c9f06442fc4a57842e295c36b4ca78076329a726c7c1088e2162725c3090f82203a724c029005a1782723c7091051391651580869c7f1c243674e3d86ea385271cc3731c2b079c5378dba9bfb28fc0434c3d832217fa53fc67f0d022cfa53dccb1047529de26f8819187a1b5a453c9a9114d29be614834294d7127c2a440598dae2594356405580b229ec6fe805492fb26a44be4a5b86460d0a52bcbbb06cd281e1f6894b936620f243cc86110510d363ae883480b3299c316805880f30bdc3f540758cfe37e202cc879012e024c52f867b00aa016453785e3012e0244503807910c621b453f8a7700ea296c1a68a6b0cfe1d9c03b883509b226cc29189a3095a258c356434d8e1e14ac29484c10a0501d6300805480b338f403a869914ce015443c8097012602444e580590c5a297c2d98e3f14fe38e452d85290a5613ac33d84ad09aa21c44368a5714ee20bc1a683711366268c4a585db0c0a02ec523812301d2385271cc0551c72299a1a6c9cb140e20d46a88755149e0d343644e439346252a71fc86314e538f653380550e06296c71cc62d0c02297a539c7c310ad01d65398e390dee1bf43818a6b14ee296c3ab868114ce20d44d989a312c61ab425b80749c7320a44368a7314ee1d6441a886310e226b453f8a5713761e444dc8d0a9733268c4b1434d869a07e45cc88209c5b38fc4e04e2b90ca20b2703c4271a6536e64378ca49acf21bc64f4d5388be322c1b44a638e8e18aa529c2f708c5015643c8a6300aa29ec53385c50bf203a42fb8097012619ec436886310e229dc53f8a57084e34cc5278d53108e26f44d889af12ea20d462e8a730ece294c70b8a6a9aa729dc2e287971c7229bc27b8d669a670c846a883731c8101de3b38cb91bca20d202ac05514c501d63168a5e80ab015443c8d3280ab299c2e2887900aa354c52f85f709e2381a02ace3d14fe015453b8075084e01da525c6870f4236c203bc87314ad01d603a80e91c5901d671e805514ee299c2e2887900ee01d47228a5708a2) (ReplayFast.packedGroup 6 0x1e3473c8b1109e21c1c3788d0504923a3458a4e798f1a1e5c58a8d2b86261c647464cab8c1632aa43dc87b000d32ae73c8b0a8903124c1d48b17074e2a2c305849307522c5c1d38a8b07362af4240847906e23ac45878713161632ac190822f1a562c444358ea708aa2c6458b8825134a26344b88eb51342268c4df899f136223f44d7832114ba278c5108eb7108e0b0c41a876f1cf60be44d588f29daf26744dd8907134a26344b8836b0dba3b4e0748ecb89b217f2695c7131446279427886911db21bbc10682231a5539ee3b78ed699571e3473d8b191a0a2c547658cab16213b2e3c68a2314be27943d08b130d261dd43a5828310160a242d485a300ce021c09d8ecb07b52e2e17c8053171623ca758ceb11d4d335666a83d89263266c4984eb189260dc41d48def162d34163c687970f222c4458984f11a093a3e16182c106cd1d362438ed304d9124e3a68e8f1516124c771492f935624ba249c4931d253a3e249874d0bc63a4c7474b9f9446297c3c68b9f10b93a3e02189e51d1e3ac2771c60b162d3a3e0d7812b1d1e1222770c0a902ba039276fc04302413b3e0e781cd07b13b0e6ee87e29d53010c0944b9f973e2c32752c20d04c9124e249874d0bc63ac441784930e9a178c38d8eb08927124c7608abd0e2603a43a685e314463a9423d896b1d9e0402752c4931d822af4190871301d21d342f18a23105e2c5c1bc8825133e26744d889bb11fa241c1b5820d04d63b0c0218485030a040a5d5ccfb106d124e752847b14461d342f1896b020a062c5bb8abd0202010c587849301d22eaa752cb0f092620bc58b874d13ca3a947544ec5936226bc41b4ea5808606bc09584851d1f029c7474e9185520f62427c7c310bd124e3a687070e361c645888b150926092c748884e9d2b062c1ed4e918bc63a92249c493109f21ac58c44938e362c5c3a68ea90e362c5c38c8b150e0e2c4422a8a5d13c6010c0d78e7d092620923a6ca2313ca2c2c3a68b1109e21c1c76c884f0d223b0441786ef157a2c5c106822306420de4695c825133a26ec483836b01d23a52427c9e514462c2c3a68b1109e21c1c76c85fb161634ac7498b1714be288c3a68b110e0e324458c8b0f09e227944278313060e2c547488a8b070a20944cf89a5136226344d7898b1d8a3a2e3c687911dbd213e27887071db2121c246884f080610140c280ff002a08242fb82650c9a088c0434d2b93ca288c585874d162213c43838ed91d160c1c6958e959d2a17fa76fcd0516253b6640d8b5d16bd34ae745847b060e2c2c3a68b110e0e13c451180e91a562c5c7488a8b070a20944ce89bb120e25ac07f818b07b6207418f86ef1da308341b54e919446297c4f2804301f614a429380870ac2160c26a85c70bed3a2e5878b0b0e9a2c4438384f11446297c4f2884f15163a2c4178b17070a20944cf89b1135e3a9c3b388370bfa0f8c33884849d17279452f8a2316161d34588884f15161c1c6958b17070a20944cf89b1135e3a4458a8e291d1612143d883e31aca2c4a748ca230ece20dc1f18e29090934ae383882e909f1c1c278804304da09ac29481c504462d7c2fd85f701f6160c043474d961608bc52e89e31442297c4f2874d1a561a943898ec1105e2af458b832106f2213c6488b19104a267c4d289b1131a26bc47e898b18e2121c24482e906260c3458a87970fd216547488a8b1d6f0de441289a5131a25c43cb8eb51342268c4df898b133e26c447e8321108e10e421b8ed89d6b086434586d89d231c4c02181a91d6a14aa638ca5f13ca0f8c20384050686019c0ec84c9106e2de63aa86ce909f1c4c4178b171d822af41bc8505104a26944d0898d1346262c4df8e9105d20c4c58a884f16321e5c3f187e90aae2c6452e8a21108a211c650859b030210dc5bc484f86262c5423d83071446297c4f28edf0eb22c4c76e8c71109e17e2748c7131d822af44178b1706f220944cf89b11342268c4df89af10d63a9c58c8797108a18f46ce8485034e06b44f28a231d6e0f6c48ecc990bf217240a5443b8f321e6c039891d087534ae5858a5f13ca2c3c6958a8b1d223a4c58b838519222c647688825162a267c18987191362121c4d783e3080e101403385a9106e1d544084ed195160e143cb8825133e26944d8898d135e262c7624e919a562c2c7488b171da23b8458c8ee31d4d3b963d0884496f32de40394ee395160e1441289a5131a25c44c5899f13622584587867f0f2e32cc1068ee305d21d9c3f14ee3961e09940ec87670d5d3b8658b8a8b070a20944d2898d12e2262c4cf89b112c22c3c33f8a2314be21a458a87670d5e076476f8265041a39ec36c4edf85d20c1c3f1878d18e32ebc638885e9da32c5c5458385104a26944c68971161e19fc38c8b1510d62c643cb8cb3197213647684e959446297c74a80870cb62c3276ec81f16be3b5614583d89da32c6458b8a8b070a20944d089a3137e267c4d88993108e0d944b14eb7903e2e5c743c4e90bf534ae3a68d2a91eb0cc41ec44938f2e19fc282822f133e269475b89b1131a1da43b58961131625c46598cb9041a086c26c826303b21ac425684930976148c498859513361fa447a82f88e9b2c2c1178a2314ba278c5108a5f13ca03a43a686a50e263b0455e83211d9a2c644178b171da20de4412899f134a26844ce89b1131a))) (q (q (ReplayFast.packedGroup 6 0x1d544cf89a1133a2c3c4d889a3137619fc4b089bf120e1ab4424836706d212bc0bf80eb176d3b6e7718a2314be098421e843f010e169418984411632106c76d8edd19093b8e1bc8385157a2a2c20181af19b53b7652f89e50f1a1e84406848116253b6e20381ad091d3b661d48e9e9daf150c3a44d0590121614408447d962209842208b19162a1e5c4c5841b16be2c5c23e8371190911f65888b1504c2110458c87970836211c23e89bf134626844128379070a23fc55e8a8b161e100c0d78767091e32ae17487e296bf32ac4c5c87304c211c46828b171316110458c8a2314be10f421f808708362c545af86fb0d223b0447f8abd06423a2c76b8eb09d173a2c76bc4ef09f2120e2418af89d631bbc1068d6096bf2c5413084411632106c587876712f6098420d8a2314be10f421f808708822c644c58d05162e2c3c73e8af90ece1e343c88b130d3224765b28a2314be279441283850c0e2a2c585864d09f22474379822116bd3a0e4d988349cfb1d9c27787071d1625ea713c5430d321f143a44d0584c211c44c58cd98e0a20ba4c5c26108822c6420d8871162e262c58788ff10e62c4464a8b14931721cc4c54beb808614a25cbc5430b25262e4c58b10972313b44c6c5c50bed262e130844116322c543cb841b0ece25ee67f884692ef0ddc5d24971931a25ea4b5c043025523fe1b883791c4d23f61a188a9934623fa44ec1fd0d911d364d8897682b7056c24446a984f60b9a2cfc77b0e92156c36344818eee1de403342619a0a2c5c2408af91cfa09846828b170902288c52f89e50b3e2c541898487091a0f8c2018407080a06bc55e8067008e0c841bc88250b56267c4d289b1131a26bc47e8971106e0d0c3a6875503b21c34380880d04c62c3c588878d041a1aa436c459f9a0a2c5c5c8848115f229744f18a21172e2af41bc8825133e26944d089b1131a268c4d7898b137e167c4b582e90fd21f8c2cb8847086e10e403988a9135622744b78bea92d7341458b8b97157a0de4412899f136226bc1308d9d090d167e5cb8abd19b20c341838b910f2e2c446828b1706f220944cf89b1135e09842408af90b3e1d9c58786fb12d6120a2cfc7971446297c4f2883707c612240d681a700ce167c0434cd997221e5c588879116261a643c68d05162e0de4412899d1376241c4cf89b111fa098424084871d063364585459f9622167c3c687911626181c29b8b0b0c9a13e42c948a7914e01ca5cfc2ad051d2e4658c8d05162e120457c8e7d04c2341458b8481172e2af41bc8825133e26944ce89b1131a26ec47e898b120e32445858e8305d20c1c1868edb06422e7c3f187551446297c4f287670eb22c3c5898eb1034e021c5c8865310b93ac6349848907c6101c1a1806703b23a9e2b286cc9d070c845118a5f13ca121c24683e3035e0d0c545804703b203bc7688262972f341458b826109022be42018489035e2e5a130c2611d4d0b4616882cf06cd09866828b1709022be41308e7d874e2e5e3098a8a937303141ff834484c3341458b848115f20984241496f87fe20e223ec989130a268c4dd896f134226e4412884706f20d8c55e8cb31d822c3a130c26110d62c64682896b0bc62c5c2408af91446297451089e508fa1d643b38b13161e3b0455e8379104a267c4d289a1136226344d189af131626fc4238845086e10e46ce8e8305d21fa42cb8881910201ca23ec26110d62c64682896b162e288c52f89e508fa0ba4183847b0fc626244c289a3137625bc4d089b9104a211c4228379070a0d8c31e8abd15160cc47608b0f19662c4448e8b5f19ae071c1ec491d8bee17e427c80fb010d11f6511847d123925ae5118a5f13ca1e343cb879116222c4c34c86eb0dda13e427b82230442021c00d8651034e050c07e81969147014c4ad88a284c3341458b848115f20984241c607161511f61f1847d106e39f46e5426190d62c645cb8eb105d2120c23d826112d61bec58787670fc63ade708898692d7341458b87dd090208bc52e89e314422794588871d0d4a3b0455e8eb7151634b4095896b02d60392758cd05162e288c48e83e308fa39f46e64e95933e38a64d889af107124762428671035a06bc0d38e290bf2247440f83da972f288c52f89e50f1a1e5c3c88b1116261a6466c8e83060e092c37984f909ee021c5cb8e7f07b60a2c0a1801a99b3288c52f89e5080e2e541e68cd89d073b742428671035e38a42fc4e7b8eb220da713cec1157934164388cab875220b2638ce830fc1313e6c5896399f625d2249c711105d120624983a9074e2c5c545860b09260dc41d48b17074e2a2c2408cab163220944d089a3137e27945118b0b12c62c4438384f11db2341462785f692c72c2c682849306e20ea458b83a707362af42408c71162a0c4c38c8a8b19562c6419085ad12c620424c9c1ad0915258e3aa88251cf6267c4d289a1136226344d189af132625c44df8e9b14be27942458963035a1b5c3c28cb98cfe2c3a638cb0b09260dc41d48b1707362af419083a7151612046558b191a0a209473d89a1134626fc4d2898d12e2267c4d8899311fa26bc51189e519722c3c3898c7112c61b5c3438845162618f476e85f90bee25ac27480ff172e3a524b1c4d90daa258a65cc67f1c4e32e273dc9a1134626fc6278ed69a0b124c1d48b17074e2a2c2408cab1632) (ReplayFast.packedGroup 6 0x1c0c4144a6794ce391279ac2f714153cce19189149e630eac4164f2f917622aa796cef31e5724544de4f2990fe24f2793cf27072a0e2c54e4f2795420e3c55c4f25937e222c791c8251e430e0c1bc8a9c94470f945114f1f86520d9a78ec27d0e9d3c6e20e83e708b93c661458e7e9e2f037c20783589e2b0e141c18a809e27063c0a54f11873200fc11f4f0f85be0b8c0eb4f0d844a1bca785c28b09021d2a2c4c0850b123c263a98a1305193c1e37f86ea9e0b00f401c85fa9e07064c0814d778d0e35da780c0830b1a03fc2fd4ef79de63bda77dcefb1dff2d2c3ae8b3c9dfb1e3c3994efb96963bd459e4ef994fe1d743564ef799e22b3a77ac6810d593b6676c8b470eba2ce2731c02b1cc53bce21888489de32cf455a8de916893bbe015802906b53bb63508eeb86662082774c7f30ff61d22773c5c10d3e2082771c19302093b8634d86ea9dbb0ccc41081cb06ad02461ac835f06660812024c09100913b6e1bd837d15013b663ac8767166d3b060778a8e9d3f1a7c350801a9d1705ac2f04bad866a2eb273ec317056639e6153874a8987127c2618a3e9cd337d441a8e558ece2b0a71dc3ed0ece28bc65d88369a8b00ac014835e9a7300f401d86f29487245436d85ef8bde0daa51fc74914261e2a51dc74b146f1b34507c1c7141d28ce349874b0d92074c5074a2f83ce2fe2515c35b06b20ad41024a278e0620ba511c323070e287e0f38342943710741bd845c942f15142554a138e920ab43a94a0f8552080a505c329083a0dec10b836713db322c22e49c783ca2fba4ddc69b1a7126c62e38d44803727f400d49ab93d226aa4d4c9e51351268e4ee89a2933728044cd4999940a26624cbc9f9132d26564f08994932327544c84981939a26024adc9f512b524fe4f8893e9277274449d492d93b224b248fc9ed123d021e4e58086806f009c01b409585a60252024c027009101160138044808f009c023401f811200bc00f4087938e021a009c013010d00460088086801f003c043401b9476006a4d5ca27003526a6511801a9347286c00d499b947e006a4ccca430035265e51b801a932b287c00d49919426006a4c0ca0b0035256e519801a927f28bc00d493b941e006a496ca170035247e515801a80fb01f400d407b80f6006a01ec03d003500ee01d801a806f00dc00d407f80fe006a01cc0390035014e48f8052800f247c00348f9923e23e246ac91f11a901ce4ad80729107256c441492b92b624fa450c981114122164c0888490ff266c43f48d19336234245dc99b117522664cd8898923326ac49d48e9935623a2467c9ab119d239e4d488e691af26a446b48b3934622ca48ac9b11ca9126e4d8849a919726c448a48af937622ba0e1c9bb038522964dd88a4814b24ac05248b59256246240cc999103122ce4ca8818915f264440c48ad932e206224dc92d0935070e46581c2814b22d405248a591660292039c8af00e52286456807280a72294029489f913e014a442c8a100a5001e44280069107220c003487f90fe001a5efc6a117bd2f9e1bb8be688771e5c21d40598cfe016269cc0131a712efe0188bbe976f00cc5db4dbd816a36f271ac5cd1c7535160098e348e8b17343a24d3f807a34fa6a0c67f1cd1167e349859e9a771e3c67246df8d0e1b7a69bc3ad1d25333e3888c5098170eb47544bdb8d3a350207ac03101e90bf604682fc97af1a645eb42fb811a0bea17fc08d05fd068604581a0819b008406642f9811a0be20f5c02303d507b601181ec843b00cc10e44e5806a139225dc0250975166e047859a80831a745ed401f803e0102065c02101952f96387882e93170e7c66b4095812a262a5ecc39b1d812f4601e8cce96bf00b469d45af805a34da281c0391a89140601e850289f700f427d44ff807a13fa27ec03d0a01134e01e84fc863b00b42694049806e012204bc0970b5d038601480e081c700a407140e58052039218bc095062d0c5604a83148637025418d41b1812a0c72049c0930361011601b8044808f00dc0234a6b852a2f9252fc03d17a103fe01c80fe820700e4081410180720402115c03b0455089e01d8226820b00e408244cf805a133a073c02901cd0c6604a8318841700ac1054229807608a2116c03b0459135601684d489a300b426844d7805a135a104c02b041108160158204840f00ac10342038056080a4d7c0291dc126862ad8a6a882700b4209498b854e0c624b0c065083123fe2a1875088fb1674291426190de3a7a127c2611446297c21e843f010e262c23e824f06262f6438085a5101d093e58a847d131609842208b191446297c21e843f010e106c47f8371075211bc58b8c85162e1e343c88b130d323a2c12786f30b02163433d48ff962a2d7c47f490b89f21bca47fcb1704c2110458c841b1216211c4df89bd134626c44d089af123a2c3c47f8824923b1d9c41a490b84c2110458c8b1708fa288c52f843d087e021c4858abd06f23a2c37d8def161d242e23e826108822c643c88b130d321e3458b8a2314be10f421f808708363b0458787671cfa247457c49079bba211a23ec47d1622262c13084411632288c52f843d087e021c2b5841b0b4a3b6458b8ee31db60e9c237839b15162af419089071816242c1b480ef1616193433d490786420c4c5888a5d13c628843c68e79101e20344128af90e1a)) (q (ReplayFast.packedGroup 6 0x2032607c5ad181d28ce0ee8ab10862283452483ed064628cc7bc8ab31f7a2124219884718e61e343c88797155e2ab47df89b3135a22a448983c1078605ec7da4fbf8d320fb441b87550ece2aac3a586f71fd53de65198a0d14920fb41918f791bea26cc4d688a91226308c1e083c30866211c639817b0f223ed65b388bf11d20a5c1a483eb1f693e4e3018aa69ef33c944244a33941a29241f68323154a3de4559900f1f7626f4219884718e61e343c88797155e2ab451989b3135a22a448983c1078605ec4508073117223bc14b8bf906920dc404e8153019a20b41c4887115410a5e0db829704f128ce34c83ed106e1d543b38aa9155616fc37b8a329ef33eec4cf8f22985b410c4da41dd9ef2419c7c9843103b90fa661689ac83bb0dd40ee8e3b07da29a41f48a6d181a1bdc4388a55204a24944918691115231245fc88371bef07646fb43e98f2e241c7ff41dd87da0c8c7df8df5136626b44548da71226308c5fc83e907820f0c219884703ba05ec3c8827911de01cc0188368a0ef21c47984f93a0ce10c453a89fb147241dc1ba83ed064637d44d989ad1152244c6118bf9068a0fa41e083c3108e31cc0ee80c302f60b2c455807310fe23bc7c9506d922e26fc8365077a0be2c527d3c7670fd53de6833837508623e9c8388a79147a2cc46fa89ad1ef241d63168b169ef30fb4191891318460f0c2198c731ef121f67bf868f10f941ce3b387e0a0e30e3c837cfef104941b61e0872d108d3e9e65d8b4d086229d451c905f1f4e2c52835c5c5165d3e9e1c78c8307da180c1c78323068a030c804884718e637d44d98da71f4d41a63018b22a0cf10c480750658c062882831c8b5136d41864128b30a0bf18b45974d4f8712353a82ec5b315494096210902499f333e4595505b8bc2416631b90578a26415624e84d0a0a705fc4404d9783ce365a828c8711819413e4228d8b0f2e2cfa826c8711e91412e328864d1ee941266ae8cc51b15411e3018aa4877b0ef44235045974e22b2821ce0d0fc1410657f860d161d40fe41288939126267281ec1e704753ffe0478ffe886710cc81dc79f108d40e625b8d5ca06f3e640f38a68a06b180c57c50338c0e2bf2818c601162d40be3068afe9d5b180c756502d912a007a815c01f047e08ec16082fca0531a1c48a4fb78c062c521f5c32307d63eda7eec6911fb9409e3018ae6a04b0f947a850239e4e2092810c6fd105d407e1f7901d8ede20da167c2c5059e08f280dc23d04760a7417e50198dee1b2280bc2171e3d405634582110db139de24f855b09a124be4978b8d03ca39da7eac6f91fa9349e38784cb1a4e1b2a809c6931d4e404a7cac1d91f29404e34986cd0d921fcc3858b61099d404633f8b449fcb3f940d04f7982f63de2807cfbd109140366248908a0171b24366870f099d32ee65d8df4a0130e346a7500799760d12802c0bb0b621782716c7ab09ba38b46635003899617827fec76f0ece3ff45c65001989230ea179c2f30ede1f8a7ffc08d0fd13ff64f786f713e53fee37b882e9ff31c0c6544ff7926613927a3c42107ca3d1a7fac42110913fce2c385489fe31dd43634fef989637d27f6ca0f0ea13fae50786c89fd32d243408b3a990332041b4475b8b321d6c3f04fe78d4220827f2c8a111913f8e0ae80a901c13f8646589229fbf085c4128b7d1e3d3f7637c8ca89fb726945dc86dc9fb309bc3a5429b87de20dc14d83c09faf10d42198b66938f1dcc4e34f4186523d025bfc21716fe2092527ca4f001e004c0088990946728cc4104fd58d2232fa7e9c4cb1a613f462de85e09f9f33ec4244fcd96221e5c58a413782f2027c09b4fcb858608f2444c88906893f26008893a9f8f00444cd4fc58d261b327e1c31110213f063d08b429f7f31cc7dec9bd1f7731246fa4f7987da22844618df5064626cc4d688a912263de41e14fb98e6209e27dbc0c906913de61918f79068a3ed606181369f672ee44564fb18cfe36827d7cac90f2e2b127d6cac70f222b227d5c6ff19513ea6342868310f53e9e797817f06d13e962da85b710f53e8e3488f3b09ee2f827a5c2171e96211a7d0c1cd051930ee48489bd06d221240748c3a9f3f16cc5934f9d883a2bda7cdc4f10bf53e66044808d047d3e5e16282cf046d3cbe1b482d11e5e03d27cac4ad0d993e4e7bf82789f231a643a54f8f896e1ad27c6c79715dd23b609b88ed04f13e2e5768f5d0e121e5c5794f8996721e4459b4f8795e21e445794f858d022c827c1c0c71f033cc44e64f7f8b6a1a344594f7d8d420a043a54f7b8b6622ca7bcc32307d63dde0648344831306242454f758026003c01d4f73807e08f22a9c7350aa61ce27a9c6cb0d8e07147a94f71813a04da7b7c6930efa1b327b6c6910dea1b227b5c1e70d693da63d886ea9ecf1e445ba43e986460fa27b2c3470baf204c2eb86b09ec71e5c5ba4c419882288a7b0cc29068d3d7e2da85b710ed3d7657686f715dd3d6e0638a809eb318f40748be89eaf29b45188b8e9b87079c64b8c9d0d62370c1a34f558d961b1c7a9c2b704053d4617b845c87d30fa40f183429e9f089c00c81c517c13d3644889c29e9736a478f4f498e1e20a27a3c2f7070e11727a2c6f70e1e2c027a1c3ab10653d0621883689e7f26f44224f3d8b1e13ea79dc6910dee1baa79cc6910d8d3cde1c788249c8b) (ReplayFast.packedGroup 6 0x340058009083610c4502885910b61f043df9101010d282e50f89d50012002c0068a0b221a268a505ca1f13aa282c6a2833100ba016c22a84149e031bac37787bd044d282e8898827143e275419889d9073e2774006800b00120e8c49d83a506e23c04505801a9e0343cc40f800d191e1bf47804a0b87ce0bdc5058f1b13ea248c6068c491d3227c2889ca1f13aa0cc44ec839f13ba10741b890f3063e207c40e800d00160024731882913e2218c4368a0500360f9c3b3910b9d8a30ea883c6830d0a21da7f5c1e71fd543d617b8217212e1b627c1ce0d0fc53e061d6882c97ef0bdc11b4a1fa1ca279418f800d0016002450f8bf71f022654387871b0e061c544f8893b12b6006c0f380770ece2fbc5028e1512d20fdc48289a3068e21947c14f81943e441c4f88f81001a002c004887110c621b44ee8a05003601dc3b38b7113ea26cc38290b112753e0687289e5001a002c004882d21ea0fdc4d1860f1f0143d687289e5220e27c425b8bf7143e0c7c006800b001243d400d876722161c1449d81e714df29bc7b5510ba20e141450f91130e41441e2828a1f21e6439440e800d0016017c004802b20161bdc38887090eaa256c49d801b221620b488390f3103e00347988f019e0217e42fb85030106134a780c81f001a0024780865109a6140c2fd5107801a002c004893b067a207c4e589dd07ee0bdc8838a051922193c2fc85f710ae0ebc07d8a5ea21721c443189dd140a0fdc17b91078f2e3a125fbc371143e00340058009105a2fdc4e6837306ea268c4e8909310de1c443828a052212006a5fbc38d17ee274438889f097ef0034005800907120e344d189d110ca21bc3828a0517eb441c00d4a1f99fa207473189f121e643944f2831f005a009c006800b0012287c293882f09b213c44ad867f17ee031c4e683ad075624ec4ee81e707ee085c5fa834297ef19fc006800b0012442c49d81e717ed442e18f83a913ba0fdc1a288a9136643b250fc9e1143e24045d3910b13a220bc889d0e513ca00340058009075a183c4c0510b903a398c4f890e513ca278425b800d0016002411781e71ed6305c3aa87670eba27d44fe89970f621d2c882c6ed05b6089a50fc81d1cc627c487289e5063e00340058009220a031c4e6882f07560eb44ee893b07ee287a882c31f001a002c004834507ee311c4d150f3801a002c00489e921ca2794882800b00120034879899121ca2794885831f0052009c02f910f075627741fb91131052446400d91170332048c77181050cf6020c0c8809710b63d2438191091409446638490f513e1445e887800b001200348798991075627741fb83ad12764394885831f103a017c01582f708ca249449188a918920d0c0f389f1201644563aa8836a227002c004800d21e6264488783ab13ba0fdc1d6893b22162074431886d104e281400d8e63084e27c43b39102a21f002401480270256049c0d28104a1e700a4013910f139a43cc1d2907ea21f439488789e4a2230bdc50d510f8c0a27a2885c05d00b60dc488589d50662351420a910d90e2327a885c3710012002c0068029004e0ddc4e68bed02562814416882f035e21b44ee801b070e27443888705221327c4883c07712b544163028980a207079c17b90a7124a1172880c65f123d43fe32e891ea1fb1bb4379870309f543ee220886510b543e60c6862aa1ef1d9c00d50f5801a002c00486fd0e2e1c544ad893b1f622782879c05d00b60cc41d284151a8943c625c90ef89662e0a876c00d0016002462e892d066235444c850eb8eaa1d9c36689f0a1d322bc4d650e7831a112a872c81f1c91438e32c891ea1c3061c42d4d8583d2361286fc77d0ef6019a86ec0dd06b1436e03180610f11436638a852aa1af129c2c08500a1ab13842718b68a1a7244440c50c1856a4302868c6091535433e3028a9aa19b22cc4a550cb8b5a14a2864c49d0a01431e4d98b990d5943163168b32a1871e3440450c182be106285fc96d0db12e765ce8908a17b0f6c15583e0a1770c8433f8dbb1c2a085c4af83f717e62dec36c836b06ce05f421d50b987ce3cd2720c0ef1c8142de3f090b5983a2092163c2c7037a09da859c1ff0d9142c61fb838703ce429a857c427064239045b850ad8d021e443568d8f2157325c4c350458d0241146cb492f8b3624bc4a250a987f6067c232508986d2422421288a6a14f2e6445486af214b20541a150a3a08a1ab2850c1ff0efa1dec1ab835b02d2019a84fc685064a22ca5c0c1e117013da634c8f68a1370ff43b9883699671a14192891480ef01dc3b38eb71965426601a909899671e5c84f88450af2426c01a88471966060433f87671ffe1f8445389431a9a15e42aa859aa13f1d9c67f509b8f2e1d9c84d909d8a161f8284dc7671d6d42665c6908c99671e5c3b382cd058632cc84bcddb0fc542561ce8cd6a12721947985091831603fa847c69b0d3a265a846c579211706045b3508986d20b341b55087817a0c9c1a2508587ee0e244548b9906960d0c06280bd102a0c9435786b10ee21dcc2578b8298bf17840b68c5ea1071c4c021852697131a1c5c44f09903a3c22840c011002600e283fc1af025541f63078b06a0f71ec437650798c262cc2821c5fb0b1a2f42812c6130c122c92807c61315f13fae1a38c29182d3efe188848a9f6b029c0704f798622)))) (q (q (q (ReplayFast.packedGroup 6 0x141c08689d502f227e450041798a0e281489c8c7f08620ca4006800b0012308c5bd8ef306d218f42f480e9135617e402d805f1a850436502832907da3b8c0868cbb068904361f68431065227244e28df51a8e26cc4d68da71846244c1b48ef318e60f0c04d810d02f217a47974ee38052009c1b883772245141e006800b00123b8c87f850688cf0d6c233835ca25b1254298450790d6141c42c510192220daa87fc443088a43fc0434ee38a0e246e43588568803221448d84008a0f141c655c44510d62ef632a885a93f305cc014802b226d1a8e6ce835c8a0f2ef404287c105be1f2c3e785070d46003402f8549220216c4006800b001232ac77146a393f221ac899800d0012002c4ad801b0d461a1c89c90e3904a22bc4ce46a3a25a2802283cbbd0f820b7c3e782e3001a1f2c4fc800b0d46438c899878d13e20034004800b12b6006c89785071401438e0b985b1104132ae006800b001216cc8714c61842e0e0c6308824977b017400580870b22163c2c587cd0f920a3c655910113f221ac899800d0012002c4ad868710b61e34006800b0012106c5de89d1199e266c89c8819122a24444b683690dae03a42f585fd13552ef610b913b177944e60b9837106f244e289dc17306e20dd489cceef13a944b6667912ca26f0e7c1ad5133801a002c004832922661104496510190d6016c0049100a26b110442d4cab810e1f244fc800b0f9a08b4006800912b61efc00d858b0b221e3402d89f11956280443291352203216c8808441029144d6432885b0882276419485078eae1a1c013802b225622cc48a90a313a226244b683a90dae09a438d826313c20ba428387e49957021c3e489f9001a002c00487bf003627c43ab87cd045a1e34655513382e60034005800906520c8449689d52263100c1ec4cab804e00ac6f7883506e20e0c4da89d11c1a32ac13151018b6200340058009220144be3ab8687004e00ac45988af225626244ce89d10fc62094174837104c544b649d912b8f1e1a1c6d7512985b20c5a0acc46302b2117288ac81f0bf1438e87189aaa1cb11044358a0b8c92216a0b9ca0b02e626cc445911482e705cc41a4a0b8016003400490e51416268a892c029004e41fa88bc00d00160024876cc99123d05ce006800b001205cc00d881d21d700b401590ea9417282c4cd8029004e0dc41c2912282e7445c4cf8c4902e621cc87689dca22f05cc43989dd222a4396006800b0012282c1bf899a9cc710dc16888469aa70a243a541739cc605cc5028857001a002c0048649123d351636685d78eaa20d20b9cd4513ba445c4cf8c4902e6175c1988c5d13b1175e6a285d7001a002c0048a0b13360ec487287191aa505ce00680090016398c40e85d71a8a277488b899d16f64494376895b134e22446118371063e009c015842706d20d9c10b821b13a2099c174846308ba05cc1d083f7132105ce0b989dd084e00340058009141627244e28981076603bc1988ef7224f31cc440512586e20c7c106911d884e0d9a88bc5d706e24456006800b0012282c889c8251335398e2eb8371001a002c0048a0b133620946a289dd1cc628143c6899d21e7308c6854e638f1a175c1b8800d00160024505899b063e207c4e489c5003a1ee43e087bf0f66256c04389f90d0e05bc41289a5133a2ee45bd86d90dae1364879885b083606442ff8eb504360da44f480f121a9354e4f2860d13c13516006800b0012282c4cd881f005a00a401385e113ca18343088603132a27344d585ad0a4606bc0918a1f8bea19ea2ebc00d0016002440f8ee32226003400580091416266c50f899106f2002c004800d143e26446a9911d134a2ee44cf8c97103a009c0158d450bae1c3418987190e0227c413189e112b6083425b867f1aee1b6435689970f1a1d543a582db0459175e0058009001a287c4c8911d133e3274624831f103a00b4015893b0bae0f8c1a181e713e2445436645d7801600240068a0b1336445c6a9800b0012003450f8991223a267c4d288e31a8a24ec8908c9d192e003400580091416266c18f881d138a00b400e802b05d21ffc36689f103ce0d1c11f80c70186175c48a8fa9112e183400f4d45801600240068a1f1322354c88e899f193a0c7c40e8029004e398c4f88d451276079c1a380c7224741fc4e65121835e123a6a2c0270056351288ec00d00160024505899b223a209288fc5ad0a554476006800b0012282c1bc899a9aa700340058009143e26444ee83f71aa5446e0f38d879b0e20920c7c195031e0f7288cc1910241445e30889809aa7002c004800d143e26444ee8d5322272814006800b0012282c4cd89cb005a00a4013860d0c22180c4ca89cd135616b40958c910c9e148c0d28a5f10ad354e006800b0012282c4cd838b0c22273418f84270052009c0958127033203a46a94a1f801a002c004881f143e3b8e72489a89a8b0c4c1364a1f801a002c0048a0b13363b8c5028a1f066227646a283e31c5226f46398ef3108e0c7c4e489c5107226b4489844f078205ec16589599142256430186429dc73b8c3278ee3103e216c42b87c10f7e393c0434ee3801a002c004881f00be3b8c42d88570f821efc3d980870a920634880c62b123d3b8e4f48029004e00247719101024e2732880c00d00160024505860b133543ce006800b0012440250fc33113b2) (ReplayFast.packedGroup 6 0x20da013c02d13ba0bac5028427033e016c4ea89b3136e222c448882508ba280417b83a313a1007602d89d502e600a4015835d07c600b44ee82eb140a109c004800b001a009c195832d102a067c4e489c5003a20e44d989ad136e368c4458c231122209463988471092117c22e8a01058a18f40bb819910da32944e58b670cf6256c43d85ad0db6136c4f042eb80b627540b9802900561a8c0cf805b13aa00340058009136626dc6d3888b11222094500886305d633bc4e5898106da03a407789cc804f00b44ee8027084e2814004800d00160fd4433801b001a002c004857b13b31d643b390eb132e1a4c4f8457b801a002c00482eb1336067c412899f1892016c4ea8173005200ac74d835c87eb009c01689dd084e0fd450242eb805a27742138a0510c60fd2013c027033f016c4ea817306e23bba013c05b13aa00b44ee81730052003400580090056009c484890d1b4e244464b8949177224944d3882514020d6c1ae83a3074a0f8c49d898108be117417582f705e206740cf89fd139621b4652895b1c8e27c433f86db0af627644d4457b9392271400e86db0db215ec5b38b8d0972305c0ef8fa50222176a4ecc00d0012002c652895b13b227a426f88290e2a2652013c00d0016002401389251116444c1b3820d06d203a402d89d502e600a4006800b001200ac1ad83a3074a24ec4c0821701de27d44d58bfb13b2278430789e4804f0da4074805b13aa00b44ee81730052009c006800b001200ac1ae83e308be0664091898101de445c4d549cd8012003400590be9397016c4ea802d13ba05cc014800d00160024015835b06ba0e8c1f1893b08ba085c17b89f517fe27f21f9c3f30686247e14e845c810f030c052405f91a207b202ec5790dad016e02e805b067a00b420c910f140a0024006800b00be26ac3278c7f139a272c48f802d13ba05cc02e800d0016002420d841d125a0f64043885e939700a401381a501f6048a48fc009001a002c02f89ab221e2814327802d13ba31fc4e6832106e6272c48f85c5193217dc07480fb06d224444d3912f10ae297c648512f801a002c0048863222544968768922a21f00b44ee83f718fe273402f832106e627244e28029004e109c4c1836901d2048c0cc845f124a24844548c23068a211c639912301363cba876cc491aa142fe87689aa9e270a243a94e8f85ca11421fac02d13ba05cc02d800d0016002420d841d10b6216449686530caa192474740eb8512111c1f0405fa24a0fd45028863067a00b402e805b0832017c01689dd02e6016c006800b0012106c20e892d10b60f6c3248f1280bf00b44ee83f7224a0034005800918fe27342f1910f075a24ec07589e50b660c841b98029004e017c22f819902463ff60748d3280bf0fdc006805f0056249449188a9116631241a1867d16e2079c3aa900b13e10fd6897912501d62794190802d13ba0dcc19e805d00b6109c20c898307ea0d9a4c1c3f71c5224221fac00d0016002463f89cd0bc6443c1d6893b042e27d4107820d1392271401689dd084e44dc6398e7300e6260c5b388470f1a0fdc2d9832106e600a4013801d06d242fc078812310f6066422f8925124622a44598f7f18920fd433e87af16e21bb43b68ffca26f0fdc213832106e626fc4e191339152369c448834306ce08c4893512f801a002c0048c7f139a44942f1910f075a24ec190802d13ba0dcc21182eb04260d9c6d38925224f0fdc22e512581d62794006800b0012180c4cd4f7786420dcc21280f306d10fd61fa8f76810f0b7c04387c9051d43fe3c88846a17f178c190802d13ba0dcc0b9800d00160024074810503160da40c8841d07b624b2788d12710913a3e789808705be0f8263fc0090016003463f89e90c0a43fa63fc9d918fe27926a2c82d10521c441d74c7f805a27745fac3f706422de61b980c7143f0d14283c8a902f326cc6a8402d80160024006802d135203ae006800b00122de2016c0eb1402141c502802d13d218140bc402d801a00240058a1f132a00b4013904d13e235142938c7f09e22fd26a2c00d0016002438a870317e9287e307817982f227324fcc217217d24c62c385fe917b21bc38a8832821b401c41b40eb821a05cc014802b01d62754201835c826b089c37940eb821a141c502800d0016002450f893b01d604d44f844bb8f4e229a09ac379005a00ac412899f189204d44fa86911a8904d61bc8825134a2ee44cf8c49005a003400580090056085c6bb89970d263512075c1e706f20c841dc845513920074412899f134a26744d38c97189232744718c2316f6426c1a3834307fe44245c6889b113e23cc45e8931224627e406380bd026a03ac409911b0d621d9c24b84bb1e223a3c17e512388720da488fc17f109144263b8883493f30de46f789fd139a06bc43989f9001a002c00490ff93522de6316891e81d70c844e2801d122a32cc341887701d602f40524a1f8a0e28145bc89e1001a002c0048a1f0c262602771c3fd2039392621c80ed06d12de6006800b0012392400d8a1f13022de4383871322112de61bc802d004e00340058009005614ac29385950c1626ac278895b00ee1e5c4f88b79216d392638c8c7f805a009c88f4a1f874e44924fcc02d0052009c006800b0012180c3068123135626542d68a1f0a4527662de8e4882f30eac892410d93b2)) (q (ReplayFast.packedGroup 6 0x2b6454f8adb14a2285463f524395b2079c54f52418322112a91fc62b02c2052272ace55159148f656f876715b148ee06391f4a47302bc0a4521d80aa216c90e8856a46f2b2455e8ac51c622aea840c055001e420291ac67f0d5942ee56490bb158948ce07d85f8a4633ecc6e4522f8cc248b63e48856a4571f2c42c522987561222913c2e50fa92e765ce8ba4a44b316451152238a02488629385290ac2135290fc2d704d548760c88a5ea437218c42b4e39963a2ba45918aa707ee1d9c71c5219808609b28c2c04304d545961718f0b80aa3c2a856c757215914d634f85349f470df48c24ef98dee3e8a6c2c7291df11d863b08d848fa701540ae80668fa31f4404287d2925f023c4975103870e440a0f2c02303c9435601a90d494670cf451950138eea404a29ac53522c942be1b990aea2370e3c88d4fa39fba3e8a261c4a309853d5e4f98f56a2c31a048b049cb870e272a2c4c5910b1136063438d80a27b1ef489e49fd811e27f2846c03521193c3634e8f0ca2b31a848ac49e98f8627a27d0c2db1f4146ae2c391aa9707071c5c15091815e4242847c699211d485e29385810a55485602a8011001e004c4ad521380aa00440078013134534a6694921180aa003c00980111a71329e02a8ca69e170044785520f83b212b4367520d8f323fda905c4311e3d48261d28be49ccf00540fc8e66a40f0fdc902c3731b89480e1f18a04a4030cdc41051ff90ca327a8fec5bd104147ee50783d8a3f300540704c5b807e316c6d951f18f1a47c2604c709181147de5c689fca3eb0fb408651f3818e0ddc1a251f190ca215a8f7c3e7222147b638891e0a3d703748f4c3a106b5479e1f68836a3cb07fc8f1c39b06ad47861d6882ea3bf109c86b51dd839e089a617c20d185d44068808972a3b70f9c8c6802b222147661ba81e71ed630a452d51d7838e08128eac88b1d79474e145874aa3a303741ae4c1b8b8a306a8e7c3f72162252a8e6c01501c9472e20e8d7ca3930e8406e896a98ff1d9c63f51c7874620b28e2c32106d5470e3d68847059a46da61acc3506d525de1908976a383005c07051bf9e6203fa8dec86f191d46ee2d988aea3733754423429f853e0bea8dbc67f0db146d62e28a66a367071410251b1872a20923b5c76b113539b6213867f042e39b436c51af8f22241e4838d8ea35b085c73a51ab894a134a8d4c22d04c5469e1fb83210689469619888208987131c26151a38fb21d2a8d0c3fb1071467e0958129014e03928cec37f06d9466e3b782f50fc5466637b882aa32f11440e683e0a32b0df406383f706422e748c251938f3e464621b8846a31f07e41ae4ceb807e0e4c675518d87ce20da8c5c0e306b946261fc845c8ae315c42be87e0a30f1e446ff5185884e2e928c1c28d0ea5460646281a0a2ff0d6c0538e66a2fb12a4269517b89521402150c2a108b945e60a383dea2ef1d7435751758c8a299a6a6c7671a9945ce015845ea2e3128c26a516f86523eca5d8cecf044d02ce0598bb0a2db04ac09480a7020945ae3aa880aa2d314a4864852aa2cf109c42551658ef613143a4858f0955458e1898808a2271bec88951618eae1cca2f7c8170bdd457e571915d94962b728adc16b16be3f8600b80e2943710741948a1b1fc20f028acc28b0ea145461ad835702d245428abc33106ae4556204840b00cd454e199869706b60d5c36486cb02d2159c8a8c2b900cd2e4e350873b056e2e4c73f514f888e1f2c42f514d85120f64172874aa0770b0c81d514b8e0a30aa8a4c83510721db41f8889aa28f0e8c1d28044a28b0b9422980830fad450e34b86cca28315a40b68066a27f19342c9513d8e0244ee11186ec9ae71dc46b95139888a216a897c7cf088621624f8c333066a27c2162c84718e605d41628b66a22f0cd434c83331a720cc4784855f093e129437586f3044e3814889c7010f15443e01280230d6943ae4128bc31ab9437e06b80df0295291e52380110026003c4c050d786420dcc1b350bf8a56435c29350bb8f1e2b1a850d08b06ce0da410b80ef1525422e58f901715a9412e1ad80ad1ccd0026004904aa10300248404f758012437a78cc0092141317e0048c5e9e1700247ba4f0580123c2a777c0091e3101f6004807c80f7002403d4039801200e203fc00900fd00ee004803a9d370024782403d801200f269cc0091a711e1600487849cff002473f448180121202733c0091ccd2f2e0048bca97c700245f140678012019a5cac009172932ee0b6816107b931fe1ba90ba93e300244f84bfb8ab6151a5e0c2b106312e0e154828c93eb00244fa4a0586f20c84500cbc1104927f62b8908a93eb1e343cb8d3912b527c640f8f0493d31a6437949e5837a08724f0c2151f2e1b620f2c1e503be2e0a192c1e1064a0d1a4eeccbb17f1276634c87c71aa527560c5814a93a3196c2fc49cd89a617fa4e5c3e506463852062c3ff018a0d2a4e4c63f198d271603b801a8d471e84423457b85d2202a1fac5a5100d0bae2158b8e858316443a441bf8f92197442f417582ea05dc42441b590be1fcc42d419f9bb61fa20b9c2f707ee3a1202dc45d005b20dc015cc49124500a60d78484804f0c9c48a400d859a003200ec1bf036a0d0a006c2c108b9002e19685b712290026004800b001a016c4ea8173005200ac1ad835d07c6007400d802713b2) (ReplayFast.packedGroup 6 0x4aa9d2c6510c9a4d5a9acc39d035e21cc46b840d0b5619ec8a086510c9a4d5c185848d26b220329abc01126ad48c63439230a7470c4c380826aa743203440382d3054e1c3418a532180ce235c990539f83e2497a9ced3991aa14e6e1c58dcb16e54e661c58dca829b17142e481611a8605342b4855d22b14e5e2b288d6a72b16b433d53938e1a4b8a9c8c82106660cd401e538f903a0d6a9afc69104424d7a9c6c6910dd61bcc37d8226a71707cc5f0538983f60d7a9c3c5f70bf213e49c2c0fb21014e0e06e8fd0a7031bcc37886910e4d4dfe34886fb0dd94df61ca8f50a67313c499c537b85c2089a9bbc66326ed4de607c80b8a6ef198478553758eb205ca9b9c6910df24a9a9b8ca5f0bf94dbe1f691e726db418c1e140e18bc23a2c070536b860e098a9b4c5450e914d9e27b803ca6cb18443068a88a6c70fdc22f5359923e4d629b0d1650ddd4d7e37d86eea6bb13dc379535b85ae20329acc1950b220b949abc00f0026266248fc591032a0b94008423f923e0bc411f53558f8e1f1484053538f761ef48405351901e201c1598314a69f234444f534d91c608f29a5c545255d4d260ce8b8ea68f0bdc742534589ee13e4007803ca687004c007801113553e0e3ac8f82a53b4a7433d5341808a14a299fc26b04d20abc18c533d8d3a1a6c01c533b855e0c5a99cc7070de14cde0fc835aa66b1f343e79080a66738343f5533184024544366532f8b8a2caa996c30910154cae1d39329835e0492993c1cf0392099a992c33506662662991c3a9090e1224186816700cd12ee3d484baa64303641ac531f904a180c3068b1d15fe4c7c1c18aaaa63f0dc498f837f15d94c7e0218d2d035e03ec4b580d9263e0c1c186908100ce13b42d085650a454c7e0218d2d01f206bc4b580d9264203a44208263041a4c7c242840324e22b62990c1fb03e2019c49f85a709d212f4291531f808634b407d8ca705c213b42d084530a52091c84a48d7881e1034033400d87ee003422e834307e608c410e88d703d94c7621386d326293e8640d875314263e8298dc5cb0b9a256a651c45d19460d0a98cc38506fe2a1a98bc71510f14c566f38846a627365c6148a2ea62307cc365530f8f42387c6bb530d83e20d5a511ca230cfe316279ec6ed1e7a1bba985c1f90d994c264df89bd0e9a22cc1df8734977b21a498287c10f7e00442228bbca60f01142914287850e0042982c85710b2065432984430021438e34390e2a6071bcc37686f909f54c063e78858a5ff16f42df8b1aa5fb101c2028066a5f7206c5ef874b0572157c3c54dc186ae37041ae4d498d0235943ae8742854b211c6398d4885430a94150491f8546247a97cc37106b63c825c9c81b16dd015602a8b92a28301548a0514780aa451a8a8c05522a1455e02a9156a2a701548a9400980aa00227bac0551ee93c6602a8f1898bf015462f4f0580aa3c12777c0551ddd004602a8010801f0154007401380aa004a3c2c0550f0939fe02a8e7e890301542404d3f80aa34fa5e5c05517952f8e02a8be2808b0154022404780aa011a52fc05514bd019e02a8066972b01545ca4401854a100297bc5b50b6e2eda97ac60d0c222bec5468043035e0e9c8b652f38dfe1eec27786f0a5e30154785800f0026004401e86f08c67015431a863300cd4bbe40f85c10b864bb61ad81f1007145de3409176a5d70ad410452e982be052a973c6950d2e266a972c2b706b93f1e02a80131f8d37f602a865d0cbe37f2971c05503fe42cc365856722a14b863018b26a5bf2d3c2138af2a5bb17d478152db97e62dec6b592d9902a0daa96bc37f25a54b5633d8563012d4b4e9418824a5a337245dd8368a59f193c648885705ca112c92081870bfa145c33d52cd80aa193c64888570892297c2fb85fd0b9203fa965c86d191d455602a9154a5930ae415b835ea58f00ac8c6409181b20e7404852c58d361a7449d52c38e0614827e4c05500263f22960c58b257f17143158c1b02c248e295ed2bb0bf216f42e480e2a577029c07f52b9888e0f6416f885e94f729ec60b52b7903a1bbc77092b585c6089a959c0550c6e18e403352b19b4a46da957c7510e920b7c14652ad80aa0044007801312594aae3a4874f0d424aa616e828ca54f015426586c70d963a2c2b482b700cd09861d48260a54b161c2528546a54700642a0828e8263015429e863100cd030638286ec814b2e3443d80c102620292602c70718094a8619c833713214a7e3e7885ea473062c91c529d82c6024a94dc759158d4a6637a86eca52f1be4376529582820f7a949c2830e954a4632684ed1c114a3e3d08ac6a30b1c648c2528d8ba61ac2945c87322c5235e46b88cca513085c10c81eaa50f0fe417a845c907f267c62483fb107d4a160d7867aa507267c940cc4918b949fe329927d8f7e215a93dc719102149e60218522a4ef03f403d5275832202e2939c9bd16e949c6218832906dd49be07b807aa4db20d467d8cf0a4d701dc5645269854e0c52933c0550cde06b4240880ca4cb01dc5625263956e49866ff8cfb2319497e1108268a4bb12dc02c4dd19ba20d3292dc58d194d49663d08058a4af463492accfb1fe9494e3d08e6ca1b3015438a85ad117a0eac1d4804521b214a4928c49d0b5d493e25b924d89be0162925c329156d49261b98d6ca48f43a441a524595be))) (q (q (ReplayFast.packedGroup 6 0x26842c5808508d7246c22541d3907226cc4db8e431122176c58a8b17154a4df457340b58aca26343188067083602d42d8881f03a64be441294fb133a0f8c5bd835d2116180ca5b41d395c22d245598b43169a0ca489540b5a9c6106c05a844b10d619ec23781af08e611ac1af82bb0522074ca7e9421a8422c5aa7ed2f91e4626745bd908b0c16180c54540b5a9c6106c04282dd05ae110c4d082bb0c560f8c2088149016a53ec1b8835aa9f720e480b89b2a96f52dc1f68ad2a9bf0cd423354db8b22004a955d4db29be186495581950c5a15942d791710032162400954df8c5a537a47fc28100221a8447f54f987da0f9c55c54f7817201eaa7ac67f1a9953ce7938edb15e953c656c8c5d15d9405e6d3888b104a2b8455990171685536e31694daa9df235c1ac535b85ca4d6aa76c86f1ef153ae0428452a9d317f491c862aa9cf127ca6c54e59db23842a6cd4d90c55538e041818d134218aaa70cb3b1a9a2d32a6dc56509ae16bca1e8413095a536ca6f819528ca3f3c38a870329bb3b64a6e544f8652428a856caad215a2cd27e7c2d705ca18f420d86450cd2203476c93d9106a3f3ca2754df882616bc00b94d90b9618aaa6ec41b27cf29fc41a89b3135a2e646118efb0d5a4f9aa6dc01729b2172c324862aa9b305840c68148a9af45541ae54d595622bcc89b8ac8a9a731fc5a754d1801e3f1c32c94a6a8832cec5a894411685533e1c28a90a5570b9478e92aaa99b26644cb801b1276256ca65d45d2993369435154c7a8ba425e17b878f0eb2425aa50d4a1135553164cd94c39352180c4d554c1803a0032a15cae116922d34a158acaa97f2d44a398824a97b50042d9948e94af0dd452b54b9a97252eea5b8abea9730c845198add27f22b6c54f912b15bd52de5648ab7158e2af454e944b158952d6191936ea9673c8ca4d54b1933e26746248c23109252be5718acd290e479aa56cb07164a182454c54ab95b6457c54f54a995c60ca4a0854a78c8e004c00794a5a686180c4d454a38fae4842a50c6071329120ea2a8482a93f524458c4fad9f5a2b32a4ec55b093e133aa4dcae116a228cc565508ba1162a9aa4cc8d706b9525ea2a8ae6a92b2b545198abea9272c0c3008b20a9232c243008b26a91f1d64590548d96a22d245838b251686522e35184df1b4a3602a44cadd0eb22b7aa43cb4b0eb22d3aa42cb0b15f2520e3048a8aa9030f0c73283e728ff2ba45728aef1a762bcaa3ecb1715c22d245928b4315960c8c2d98f2b8d0e3cac3514c139826275aa3dcaf10d462bbaa3cc085089551de4d0849f00fd51d65938b090c0e2d42921d243156d4a3e9478ac4a8e70de456654718f223992a37cadf23ea2b22a36c49d09f551ae76c8b4715be2ce4579944322ed51a61fb9102a8cf081c15d54658c8e004a09ac7050269518e1e98820a8c30e547e4545f8c064d0aa2ec2171711516e5a9837315e951666d38d58a8af2d2c5a78efb164e2d14584895f17e634eaa2ac60328a7183457d54518b96173403f544f964e180c5a8544d81525022a25c3290b6644aaa24c6ad21462e9c9fc89b52319511e2e585cd00f9511676c8836a8872d8c8c6544180ee2d32a1fcb030c1a2c4aa1ec51b0ac2135aa1dd31f161d50e63018b12882b018c0328414863b144c24e831ca86f2bb41fb8ac2a86b2cf45668ab5168a2bdc77f832106ea0fdc70a5433904e3b72a18c37f190550be5a98824a85b0bdc576542b8eb2479aa14cb090c0e2c9aa13c33705c2509614281d6a847111c2248010a8432c943028a98a83f4c644124bc397865062a0ecaab166a2cdc351941b9b4a292a856cb41167e42b45775419956a46c457b541796fe2a02a0ac6111509504e17282dd0e95504655a8b51159a0e3c55a8b4516fe2d42a07cab5167a2d145718b4b15ee2d3c17b878f07ce3a5aa06c87310194eb69d68b18a81733145a8540982ba05226bccb27168a35e458451d987da4762a03cac5157e2b1c69d8abaa80b049c094816301c9500e34386d8a8032c542d98b22a7ff2c4c3438b10a7fb1e3c9fdc68718c14fe656a85b315a54fde28985f6a7eb2e646d193f127e729fc9f653f1966e2c7459a8aff27df137c6c053ed8d62361456381e7155d4fae34e9200a7d30e7486e4cc596922cec5a186a3198a36125e1cbc31df54f9e9f288469f833f045a453e5966e1e8459a52599db22d3c5a08b4716722c8c9f1925898ff29f45208ab5167a2d1463f8acca7c34f8459353e39682137c58253e1a1a22c229efc22b03ad29fe53f8b370d0e2cd29eec07715854f6e1ab835d0742038a9eccb0f16322c4c8248b149abb2c745918d5d16414f5e55f8acb27ab181c55d53d386422dfa9e8c32122554f3e5738611150d43ae5658ac9158e2b0c5a990eaa79b158426749f593ea1e5c3c8908f12b54f2e0a0816907bd4f2610b8d5aa78f2edc1b349c5938a24fa9e2c3310e961ddc2409295a2aa4a529e1c19103160f829e0c2e108a14efe0c580af02094ef63ab868121454eee0318065082d4ee62df8b32a76f04ac2498048a76b079c1c3823aa76721cc94253b1a36e308441253af86720f829d6c6030c8a2c9a9d5c42d085e2d9a9d4c1ff07360d7a9d3c81b0d2217ec2fc858d22f94e9610a87a50db14d6643981af073a4d642478cdb06160c449d2867b272a16ac024806702d6) (ReplayFast.packedGroup 6 0x1084a05553f95ba1084578553d8c9206d21eac30b10190f46007814887971074576433fa9e220e41a68e64816b159405a83d10b96127c25183d529c60cfc36183caaa772c145918609152d5376a6e87970f222cfaa6ecb410f422d1aa31d4df1bca542a52bca5715990cfe31680b507a20f542e594e30946127c19f8565095a135c38a870328c653727e7c6470b250f4619f80b50aca3f3ca9d95390d721b0c37b8711201616fc31983d1129154ee2b2833f1f9e02d420d95390d721b0c37b8711201616fc31983d12a76208252bcb4516122d3c5938b4b156a1a1c26f878f0642295aa9dc339066e5332a93c5bf1c12549c2fd55398aca18b426a54f7866253da7e7c7090e2a134219fc33f1f9e1b0c05a85cb07aa538c251849f0aca0f2e318806710420f4c1e5862b28ca54de16e82d7057554be3008b24a8c7172ca979462a9b71d645794fcf816a0cfc1ea862d1f9d0f56251849f0b961d44a098b6107aa18ac0ca94da9f9f02d419f85cb29c650f4251849f095a3f3ca9b54e196762d2434094e0aa6f172ca3155359db254c4a99cb0f163a180c59d55318d5a2e9c64b89b5130e1f8c1a68b469f9f3f3ca97c4470cba004aa96c379158554ae1418750a8c7518c31555298b26004a7e7c1950c8e3f3c009433f8c5a0cfa6fccb3d1bf22d3aa93c6572101549622894e3832a538aa91c82106720cdc74d4f859f0a2c72a90c6b91041547e59f93d3155d50465668321282154064cf8c9727e553de19b8206a9af207435094f6a9972d245838b43169a2c944ba8de51a75531632c919f14be215aa0bc65d0f922e5a1e8c441088e0c6c1e88820a33f19644c643b18662535a19fc0b50aca106c25685af16be1ae4361851d0a26146c37c87130e160ec4318806712921f4419f881f0b8a173430f861d0c2e164c8cf8851299a5314a13843f0021467e033915507be09fca664949a8260a0c3a587510b13150c3ec433f8c62106c8d288511e423c8c2c4899f133a25246248c232a1620e441a94ff290e212431e8471067e06bc8cf433f867e176c3088817282d0cfe19f80c7282f505c54954c59e4e20944cf899d1892308ca7f860315d2354455f54a983224202428cb5116922acc5a194cb169916269558f23133e26746248c232a1620d46a8947b290d0ec62d78b5f0e161c4c37c851b0a26147436186b9016a15942238441063616241d8863100ce0a0c1e887510c3a33821d8c44708820c6c22485650c9218c403383d11042173430e810529520ec4a0280930cf621442c992ab28465292a54d155057609fca6252ab96922acc5a18b4d15ea2b2c62ac7590f1e05ca1e8c3d107960aea2c4c659296502d62b292ab0d721b0c05a94130b12540462a4589803253642c481950025315662a80b525561ae4a098565295216fc30e8b5f0e921d4437c870b0fb251441409510a95318b462a80b525561ae4a09841b16be144c37c87130e1653cc22981910bfa543ca5492f92936180ca4a551da5f2526ca8dc6032a2b525459354f38c321d242c887d898ab02d495586b90d861594a7994d918aa5406316900aa9e7186442a874898ab02d495586c30d721594a8094d90c6218b40338b5f0a3a146c37c871318aa173430e87510502531262ac0672826106ca8a8c550322061c22283b1025253cc80b89b32a32074c5698df5157954665708df515953156a0988ff18aa2082a8bc00f148e18144d45515aa1e112c94288d708e20d5c1af833501c5315619d8e3718aa003aa6cc5cb29b1544e1c18b7eaa1f2084776833500f5540605a92ab0d72504c2e2882129b252cc31985f9032202c447f8038a9b3005c2a294d8a9672d7ca58c513131902d695586c30aca02d40ca94b10982131ca5995010e121c4432286470c62004c03382dd05ae0aeca8788d70899543655a8acd20122a6aa80d4b3255652c426384c1016a1594a869513032a106ca8a87252a021134229839b11ae0b5c334866b091d54560ca86470cd2199c9ad8012aa27191405a550da9664aaca5884c70982127405a86c30d72159437a86fb2a1a50a40ca844d08a6235c16e82d7057654463188066aa1b065432b8ca700260b9437954b38c9202d2a58c62d29615226a869489106952c605a92ab0d861ae42b28b5f20161be4389870b0c9218f420d9511296252caa88c6170836208419983352999539e19983351d35534603e94d0816b02d400b85cb29cd543e97c949f292a18045688a33157553fe58994ff16315406a4695012a0654366fa950b959225d45635429a93650a4a81949514662af4a84c6011575541e58b8b252a0b1804583446788ce235c071839d06ad540e5698ad10c022b52a80c9ad1846527ca1f945529ff1a8c58854fd82d605b41ae40b58c5a02d2a75c08329d553ee1b48ad501de2a12a6fd407159152de46b93a8a5a303bc968537d85ca215a05ad2ab0d861ae42b28b5f2016144c28d86f90e261c2c05a856508361134a5b898d08e2537c46b835701564df2238c46f08e219eaa5bc44d08362634a5b94dfa97252a2a5bc41b08ce537c9bec33329994be65698b1914662af20e9c6110c062a3205ac5652016106c2568631016a02ec97c85b1103e1734071928503a64df457083e715e94a164359284a6fb074c1f18e6516aa405c41289b3133e25d44a485db16294be6a71944d0c56)) (q (ReplayFast.packedGroup 6 0x137c1909230acdb091c173566b86422452b34c07d00fe01eca515667acce2d3cb2c8af6accf1e44b32c17915e5598e672965eacc3109c577565f9602355c572565d835e3aaab2dc9a9132a18044d5565987ee39ea748c28b07c12d7eb1080b506622d7c2b285df0c66455474883b0a83b2bb4213941cacaf0cc4a9056558662100c9f4565395da1d7457853fd8c0e4d0a5afd621016a15942d78b5f22aa1be4387870b18de051c9fe5651839a1bcab27cd8516c63592a99d5331786591cb2486032c9559368e18b8eac972c7c5538ae924a62c82b24cb11154a2b9c9298b12ac8f2bd42138cc497872f0c5a85645a84a087c4e25643962259063018b1eac7f2c3cb1ec603163939be5788b03167e2c8426f8e6eac772d145a78ab515ee58e65a594870f1e4d1aa12d425002158de5dc8a4aac6b2c043038b1eac672bd4213948ca3170cc42019095231558c68ac807f2c5f1d24ab587d8ac5b2c145a68607164558ae73d89b31b46222c5c48b431a362bba9fec6c306621c4c264915507620f6463787d3050609fc4cd893b132e256c9fe801aac5326fc6d194aaac4f01f403f807b138958963cb8e6cac4701dc56c562183a654e2b0fca331585272e55a8acd13962bdab0ed24b2c264912b0dc431283958664d989ad1b46308c5ba94aaac2f2b8c5a28b4f156a3cd457b41d38c5a074ab0acde512e9584e5198ac9158a2a7454182170f2e0e046d5c4311b562dd2b08c7970db9583e54f8adb159e085c737c4271cdd58366d88a9cac172b1454e8f35157158265788b3f1e6a2abab03cae3168a2d3c55a90b915ed074e0e9870f16bd49169228ab6a3b31d9c8ec560583ce2772b01c1c9104158063b391daabff2aacafed0b915d957ee55d8abf0c122a0aafccae515d2182454349cb8ece272aafbc2f71d2d57d61ae8357074a038a505c8631415074ea9c81d30df257c29efd4e71041074ea9c81d30e1657c292acd77169117ae92a8c5c83a74f7c2b2953903a657c45a18b51169a1e5c57086c30e262acca4d95f315ea235c10b843116ea26fc6d38da3202e49c436e83710bd60d5c4f88b24abe7317467d8dfe83a74f7ca9c81d32be318b45af55ef8f2e37fa0e9c5650d86147428984cb0e2650840e955ed907253e455b8d51159d074ea8d95e92506409c46b95ed03a603441ce8357066606bc03d916cabdb235c1af95eb873a3aaa941d2832bcd57a6ae48ad2abcf20941ca9046abcb180c574551baa364be2730c2171cc1578e0d183b4abc353e4aefd587156d560e19994b3866a266a9efd5390d861ae405a862d0c922d7ca59851d0a26146c389870b27be18b432495d52ae94f7e2b2863100ce19249ef885b0c5a21acac195daabbb26cc7938c78abb7574caecc839106a39943ac95d795be31745795583aac2505c18d82bb0502560c7938825133a2decabc86032af5560eac185cd2a1e003aac1c07b2b054f7e32493df10b557569428eaaaba726cc4459589904a0e0c82353df8aca18c403382ab07c6192433b886b08225624ae993df0c564efc41c89b31116507c412957786e204a29efc81f10be55dc3ea93df28a1411e8238aa6aba7268404188391366222ca0f882506e245b2ac4d4170ea21874ac455d196ea555442355cf9a36525aae6cad10c0e2b52ae5cff51f1a2112ae4c60315a9571e0778f40ab8b2b845a48ab316861e84ae1ca4b2b8336945ba55bf95ba55445574d7995c62d2c5a28ab51f3e0ca410b86871af222b2ad0d5a116a156f6402848caa8b5514812860b15f5528600794a0aa7f2124a9f87a12b3d56ee2c684d2ab731d643f155b791ae478aacbcef32b2e2b72ac5d58b15c556d60d7954aab672d3c5a88b4b168a4ff455a55b1963256be3068b08ab5b537464d55ab993656a61c59027a04e2ba2ad3cadf14662b22ad2cadd14662b1aad1c0af00714a6e94d8ac89f3b3e7457155a195c25684a464d79977235e2619c5c5186556862108af4ab3f2b6c2108aeeab3b2b8c57b94872319566e57a875923193e7e7cf8b18ab33559c42255979b162b7a13ec27d2b2b0c0c15d555186520e0caa85593850e075a160c54305813e367c68af2ab23484c9568ff526ad563e0af8e36ab135624410558d85ee286aac4c333066a543cac4558ba5ae2bdaac4c07d2b055086322898c9d5750840e9c1d31d550b261e383c3059209e2ac3c3f7159d56163d9885cab073f1c95692d72425560660889d282b7057c0ad557f89be26945dc8d6aaafb137c6b5557b95aa2ba420e908aaaf32b4c9418ae6aaef207c7879446aaeb2b845598b43169a42e457a54d18cba53429a7d34f03d550b6a168aaaaae748447868d38aae303c486a556f814e00e2ab6c39b06b555ae3a482df0ea155a65ba8ad8aacf40443cb8ef315bd40467798ada938b003c4e24df9967a40446fc49c5a42a00444e29356aacb09f403e821f03ad01d60079215002224fc03a801aaac707bc0eb55618f9609f43a554f596762d0ca7a8b4caabf1d9c8f3555d83f60d5aaadc07715e55566a2d90eaaaaf162c4d05555884e2b3aaa9c5fb014e3a6aaa8c43116fd553e35082870e95553635082810ea139de10b93b09b3f39dc39187b11b3d492e190924aaa970e740945549a75a2d42aa3c37118f1551654686071511550e59e8b4b1df62d8c1a655418f422dd2a05cae115ea) (ReplayFast.packedGroup 6 0x6042b585930b2a1fa43f0864320761d644ae8a35110d154e41c88352a1654a41fb94da8923131405a8709036a18b42b2870b099e172cb2b862d0aca1c2ca4e84c5099e172c31581610d72019ca958145093a006438686c3016a40d42f1822924aa1aa43c687f70aa620e41f182bb09222bbc6a88ac48aa726cc4d6888b1846408ca5f96a7108d1246b6e849104de09ec2a9856b00255b764b68bb9189226948118acb1aa22bd22a9c55316a22acc5258b488aa73c8c4cf8c490e9a54a434394030aa61b5c39c8531127a24d4b69860d09c95b4e10b8aa4aa532b1c6a88af08d53172c31581452a525b543548012a4ab21cc18892fd0916121c0d783b4a06b18b435c870b293a159426284cf0b9618ac0b080672a561c3436180b52da649543c69453206a2d0cb6dc603162140d681a8bb9134a408ca828b16a8a72c94a298b0aa06b5b646729035160d5b66a1c8b48adaf500c36e84df160549562b284c50b9618ac0b08067028a127405a95292daa004c13d82e7057608341f188391366368c4459023168649545a856d58b4a3f3aa94c805060a54a2b69c56500ce21cc18892fd2cbb5974245546587620cc41549464a1432ab45a296612141200e3df885d1006164ab68c6870db50f36a9582830c42150cb6390bd079a0f72b67c75d15d95b3601e80390bf95ab631596c7217a0ce4a3b56a986224bf415d56358dee1c0c26b55ad8e121c5426b54d185561d42262c645098951f65a28ab516962bdc571945d1776398232bd2fd07b9131632b80b514161312a14c48b104e1212262c4c52852195c30c863d0aca12b4a9c862d09465b0c26b956b0e06550cb4794e51379131632b870f0e221bdc35c94290c3218f42b280b50c5a18c4323864b0cd219ac26780672c5e004c00c949f0fa25a3c4de8c49098a5764181848b04520aac17344c58e225adc26254298cae159438487150c5a135a9eccad115462c047308ae4a3770b7cb5451a3823a1212824cb050c1a2c52793cb010c1a2c4232bc62d29a218f425686490c8a3c9c32b93d929c2550c3018b211646412458e46578c8a19243168f270aca18c4033866b0cd2468cb6194d10c7a02d426095070cae57a48dd86fb28524a0c813830311ae122a8ddd5e9293e1c94a6e8c9b0bd60c041b8848d204d195e79394d10c8a18b48d184c12a0e19242b2863100ce5b0c325861b0c7a02d413d83dd2d6e102432b8b532b5a527a793c5650c62019c33586670cd2468cb6194d1016a12b4182880d0f1a3c9c8dd86490c9618f4aa18845137a312419f883907c65ab28ddc62d0aca3c9c26b871923465b0c33486670c62019c182880d0f7a0b7ca6886490c8a186c05a84ad217a0f7420492fd2376550a793d1a32d8619a433385650c62019c182880d0f7a0b7ca6886490c8a19ac316863d016a1b0c26082bb1e4e51f4b1a89ad1b393c9e2b2863100ce468cb6183050cd2199c40682df0d860aec38684c10f7a1e34a6886490c8a18f4b5b84091e4e51d2b65cb6322ed5b265658ae107da5a32a68d1a309461864ab596c2a34758845af85650c2e18f431684d5099e548438586f906720cdc8d1807b29a15b1e19b827f07c15b162c887d6ad87191c3258012a8ff51fc57856c1ad6e00641038721097a5652b5fcb151646181454b56bb8662100c1cf96ba9cdf3b644df89bd17323124b5e8e6f16715af6b5e8ef5158d39be59b8ac32cb22bb2262c01909821bdc26287d1293e08a403396ab29ba09ec4e082e71c1a0ba415883d9066253543f18759167e2abc10b8e6ead7b3bd47b58aaead770f641698486ad732c84b248b12ad6f1b0c2629595a5fa565403356b58616122ab59c3cf29ee0aeab58d64915f65abe3078a8cac9318049f6c605151146ee53f831f283a4fb4b24964b2376257ab4ec8450f425a72a4bd5e7292d58d6611953f293d51f643986470c96004c18586450c7a5ab424688d706e2527ca3e8c9b287e1e84b1a547d95c210c4a3e4d5b9ab62a2a1e5c3cb15b15ab6439864709160c2c009553faa7e2112aa4cabd03ce2a92a32d15507b1362ea7b83d88caf172c36184c70df6131403396572a9218f432b8acb16922acc5a68d8b226e2bd4202959528c9195e31e8f23133a308cb558657294f1014aca46578026195ca5356ab90925a746c592dea94f0064a53559584f65652b54c2db0de55a9e2138af4ad4b33c457656a3a51e1e841fb8aeeacdb09ecb3682baad430dfc1c18aa0ad3f160c2c8880cad3b33c4578569b8c062c62793cf27108a2d245838b43164a26fc3438da319c55a666d88aaaad2f218472656959642181454a4ed5866e3b528d1c99b1322256c00d899906f21e5c64d43cd86720f3403e91a2ad270ce41e6899b13323c84688874a9d230cdc7485691862a2032b47d4dd10890f563e0886907a95a365a4964f1675380e76c8e02ad172c64b44c61115355a1e59086071605599e5a98825133e26944ce888b18922ee4611966729ba211cb3094032d0b109c5785667968a2b345a5966728053c9e7938c9aac572d24b158b4cad0705141f04d9f8dfe1c046cf568186722082b3fc38f193559f61ba803f01de30d2b3dcd8b0f223b0ab3cc58d0b221bcab3bc3370d3a5094b3ac225002159ce13f81d6930326044d48605135559c619b9668a7a32d3c9e88ab48e871d643a18e7aacdf))))) (q (q (q (q (ReplayFast.packedGroup 6 0x541c28ec86b12b90f1e37c95f10557172c00981450c55060e0e984c50aca02d41e390570d72588400b85cb093e18ac0b092390292019c0c18c330a3a2e1c6cf82ab054e18b4a1e84d70e0e19eca8e88752bd6121228ec56520ae172c24f862b02c248e400b81491866060c31684ad287a135c28e86ff0e0e19eca7088752a36552c75546b98c5a0f1c2b2905703a61314256841322e2135c26a86ff0b9617dc31880672a565384a3b8ed9106a26cc5cc8d5d1dea11663018b0e878f18b40e986f50df61be436186b9098a159405a949d099e005c00c85cb093a18ac0b08067078e48e40a480830102060c6198459170e0aac1538803090a57aca8e480392ba541a22cc7d727190f1e03385cb002e54ac2fb950708b2462c1e38f2288b3409caf383c7933e3124a1f89752c590c065a18ab31676366c56541d3816a0c0450583c70c5a15940e984d706021c6cad684d50b96005ca1e917108261314256862b0c62052404181832c5e19ec438954329ba586419f43c78c5a15940e984d706021c6cad684d50b9650f48b8841320ae131405a84ad0c5618c40a280672a561f442c9801304f60f1c43896bb2d810f1e3e88ed914fe550ca7294dd215a25b44c386d9041a0b9c17495310fc62ce2180c62d03a6159426a85cb002e135c28e943d0826415c26284ad0c5618c4180919f078e48e40a481830cf6219c43594f52bd2409c62e89b311162094abb8eaa878f02d42b2862d03a613542e584c520ae0c048cf863100ce104c3158017287a45c425681452a560f1c38f95d500ce11648aa81fb2b511166a7090eb2ab2409c1fb8e02878f200c43380130f822172180c5650c5a074c26a85cb098a18c4209862b002e135c28e943d22e2415c256830124720524a748083030619ec1e38ee92c5d0f1e1e3871f10ea34b475543c7aa861c64439895d28150c062b2862d03a613542e584c50c62019c209862b287a45c482b80b5095a0514a958a7f078e2f0ca20871f1db21f44a729543106a4f9c2c9899f29ba26cc00988252a6a2e64180966d08b21ab497e8aec97870f1c31681d3098a50f45e193b31d552f0e316856503a6135c38c83c722e2104c31880672a5612b4a9946a995ea0fdc56543c78aca18b40e99171082613542e584c50c62019ca95862b028a135ca1e9057016a12b42fe83c728821c7c3e894e50b26267c0098825060259b420492fd16a50f1e2e5862b212200649d98719178608a4b23941d0d521fcc9ca811328ca540479141d3878e02d450581d2879b061496a41d38aca131431686c3079a074c2e5849f093a13041e395ad0bee1c4400c80170d7218ac0b0814900ce020c04081832c5e0a44a65887125a9532e18d82bb07c6585caec94dd136626b46d18c2328fe37fca55501388623e72248cadd15c62b6c6ab8ace878f0f340e984c1093a127c2e580170c5a13142b280b50c5604b40b0814900ce020c040818309224afc80993d7170e09bc15582a7078e21ac24543c7aa0e409caf483e718ba26b4a908913063e0f1a625cc4b2b9d4f5e3ea885ea507312c68d5013879a074c24f84c50922172c315801702c205240c180b510ce4a0c42e4e23954e2c7c5908b5f842e500a248c3cd03a6127c2e584c50c56005c0b081490102020c2b280670c5a130424e80190d861ae45af87252c5e0a44248947529965374af495f3204e0c347114b5f879a074c24f85cb098a18ac00b81610292060c31684c1093a006436186b90e1a2d7c8098b6125071fd433d50e596a22b84af98af496bf18ac0b0814901021594033829109222d7c1888e238576235c7114b5fab422576af49283204d12460b092390bf90f3605a83cd1416124228dc81f0c3e42f2248c3cd09221ae431684c50aca02d49eb85130a361304389919f16be4394a0b914f0c62019ca9586212d8e42f419c895ca1cb439495590272046267c6248d512a154f5e1e684910d861ae431684c50aca02d4a4e84cf0e4a005c2e5849d0c560584033952b233e4f5c8aa95a986624f6a9ebd3d710d64bf4186965ca7af4f5ca6595a92996577681394db904a3a561fb8e94a8ef5b6459043cd89221b0c35c862d098a159405a83cd0e221c3c805949d002e172c24e862b02c20514033952b2962058400b80e50fa201242fb93bf28ee4bf4aca80130b26165433a8123285254ec17494db0fd21faca6e9486a9b7261c624897516062c843008b12a963455419895f4a8ef518c2a989b3135a368c611947f07ee58ec9ccd4dd1a150f3631684c50aca02d41e68067028205b465d83db103e0cdc19c862b28ee15142a182891d36257603d94da879b124435c84c5016a2574289851b09820f343e893990b26187431096aca73302d435c849112ba13041e68b5f0e26018431686c3098a15943a294b127325654a6d81452d8e01eaa6dcfc7294b0044a525399a55657742a9495d8c5a159424886b9098a02d4a4e84cf0e4a54ac2e587d12d5a595c0a294db12ba541c9eb90272732154a4aec0b5098a18b42b2949d099e124439286b92a561f442e596ad028a536c24e96570bc62572a6dc49d00c2159497e96b7061a004c2c98673206b19d4245495d8e4a154c4ae89b329ba222ca5f495d8fa2154c4d989b5135a222c7068c23297e5aac42392df12ba004c13d830105ce59b410683e32cce58aa4aecfff108e) (ReplayFast.packedGroup 6 0x1a4c09880b5133a308c7e294e50b961734b1885430c52480ca80c28b1d221d2ca0987d8a407172c2e696310c52207c0ec899112b6006c3cb88470836480c1ed54e5816a04c42628fc50d2652848c5963129ca14f42a1828b03ee1d2c03387d9282632ea8c5c339028e502c3158949282614f42a180672316003aa72c0b5294201fc03e87d90e960a0c9d054a18a8a12ac3a4858f2c5d3c968ac828b03ae150c3a582e30fb113162628f2528c32d44987c62d2759153e5a58b4f0a9e267a792c4c502622d4466b8acd1e4a206c34a86970d76258c4cc899f1b364b9e412806506e2455a792c4c502622d4466b94a11599335e5a58b45169e1e3c34394870a9e25b44c3899f0dae1f84412850b071e2c243898ab492c72d2c5a7854f989225d2262c13129ba1314a72867d12c618f4b4789bf137a27046d1874d1c1a335c4ff8a3d16862d345a492e7078e4c3c3ac80990e661cd43f0856d0a9e126429881bd1e51335e31e86bb29ba326c1b8915700ca4e824b1c33129ba258c35d86970d2a206c1988f2506e2335c8ab80651b364ff403f807b00fa268c38994609e4b53744128f25133a1c4c61193fd108e106ca054f25904a2674611884708363c92a72c4c5294302d4a3b54118b9616fc2e285cd2985366e19881471b35501e27484aa898b04c426287132822539431e968f137e368ca50862d280d539640e94dd29ca258e5a68b4925ce502c20d8963108d539640e881b29ba4ff40a3940b0c56106c8d58847137a31242fb862d28aa093c2a953fd8d2e1a5440d86c300fe00f403d807d132a17fc9fe54cb92ea2d22a50cb43160e2d345a48d3b0c8a2c92a03c63d2d1e26fc6d194dd20921914a0395ab28aa093aa08d3a1098a02d40fe86cc898b04c4a6e818f098a2074792d40b1e4a4b9aa05c147255742f49d04f258d2e1a5433e895b18c224ea262c131031e02d479281450d9a283c401833707c1063ea6e818f09893c9679280b502621c949d08a0f29ba1f4403282af056a07dc6e392ab098a195c1ec8147103e266c5b6822905ce004a6e3c18f07b2207c19c82291e460b9c4d28bb916da004c7e48dc724292db65b6807e9e4b02d43664617989239ea262c41b10a1063e20d8f25108d04c605a870d098a04c43498e1f1aa64d5ca0586931c3e354c9ab8145031e3a44a50418f88365042098c4c50d26354c70f870d016a04c40c7948d028a06547488617032a52863668803941e200c101418f82621314349870d016a063c30bc3310c2e208251bc39d2641063e3498d531c3e28dc31e8b870e961d443c68627294206540c78e912d260f82a50c63d0022003c527967f127504c626286931aa6387c38680b502625234a50940b86621b340fc940aa31706448c554a18d26387c6a9948d0d9a05143498a0f170e1d4429e8a0f2942080c033833702da0f7aa50c2b503ee0f7c19c899aa91b003c7e34131898a1a4c05a813128ef1b34a32c2012741502e67085cb0b9a01ea8c5c16b017104c626286931aa6387c385870d016a502c0984c278022004ca5041318d261b34316918b134a2ee45078b870e961d443c68c270836283c09892150022003c9a1893b132a137ca29c2170db9502e349870b0e1a02d451b85c51c3e2e1c9f3c4d30bed354e3db8d52a74318bca8850ad88360f724e6c0132102273270fc5430f6a1d22098c145100604c2262ce1f0e16131432294749c3f131431e870b215a495470f52bf887a5ad292ac62d0905387e5a18b0716922c943d08e1f19c9462e823882528aa0e3c55e50eb908a1e84a1f50ad8c8a1312774c201076139ae45388f105f9131631684c49b8f292c4cb453f8a7e004a6cfce6b27412576811899d1116308c4ae4d9b8c5615748aa8d5d98de0f7c16e828e99a721fc4754c5b86ea0c8410b8c5a98673de4033495da8f6211c0bc928e92631b0c41046b9856a1062262c62f0c62019c385870d098a1ae449883310402455c8c581470e8a42f42d28470926321cc92a841b087a10fca4694111e4220944ce8c23108e1e349478f792a3e169435192148d7318bc31880670b8a1ae419882012932462c0a38745014e24c431546b98b8a18bc31880670e161c342fb8c99235618ac0a386c310420f4c92a44c5816a1c34385862f0c62019c35c84c522aa08048ab86cd06e21a5434b895d08365234412899d184653fc3018b27163e1a8c590495d98de051ca3a94c32c651316a29895d136654a441c89bf28ea5b74b5184c52cc659824aec88b12ba408c5a184df160d1ae6385862f0c62019c2e286b922aa0cc4100882106ba1a5434b956f0bfe46ac669803c8d7302d4386870b0c5e18c4033898d09b246ac4ae89b3137e20e4a948c3308361ae2619cbc309b225744d9883907c654a44df85c50c56051c1ec881d066e1b3401e82292dba0abc27982ab05ce1e346198dc7168930ce6c0966109892f0e2e2862b028e09fc13d803d09e60aaa4aecda31116408c1e38b5090070ad41ee46c38d2a1a5c01c46b9898a2b3428ecd5115ed1316b518846878f2d0c6c08b4883070e7c51540b583a602d42b2862d2c6902d605a81d3098a060c427885f2aae1f34371885b036a4a7c2b283c70d724afc31684ad29c2135c383851c8d730aaca9c43c7816a074c2628183109e217caab87cd0dc6216c94f86f90df60f1cb1092bf098e)) (q (ReplayFast.packedGroup 6 0xdc434983832d42411c2e28fcb29ce4c84aa0c6c10ef64542990c6930d9a4c8410081f90a864abaa9ac82516ea559c4218329070654cc3cb8aacaa3f03641af53218b8a1a4c90186cd2c5e539c100853d2641224e92a899d1846224cab388430f1a267c62485d72a3d54ce55895131681547e194899d16f6267c465888b0d26480c366874b0e9222ec10081f904de2e0c29e83e30792511c03e8067025a0cd406a80b906b203a4a55c3711e81300e34486d68d6f2b6c56f8a9f0d6e1e5c6308825102a26944ce8bb918462dec6015255a9ba4fec92a8825295626f46248835299b0e0c5588759155d52aea6e8b7496b316fc5ac54a18ae215e44c48da31b014fee56d8a9f27f62b7280bcfd7012e026c35f872503fe405c0ff8f6f274151d63aa8b64a6372b443068ad2a02f405c98d87550d9a2074a6e8b75137e222c412837106ae0f8c6a3531ba02e537494eccff16e94956a6e8892a02f2b443038ad50c1a184c569938315093f5e04b809b1fae14143899016a0eb180c97c5017ab4e492c7908f23134a26745dc8c2316f6300c5198faf16e9300e50a8a5115b62a7c3cb8c61042e464c89188450d120dac36e85f10af2300a7ebc0971ee649525d9cc9d1892479c5fc875517653f2e2eb94a09ee71914792c5c5131a17e48d58dd98c5618c491c4a3b904a2804306862d1d4128061bc8aba81eb1844541409b812e1afc07a86930eea026c50086cd040207e49578545264a3c944cc4a0195c61c343ba86930d7e2b3419183ed0d9a2d4455a8acd071e0764500492da7662a6a04dc0f50eea1a4c04b86bf01361b3410081f9255e15144968a3b133524b635f809b01ea1dd434986cd0402025c0fc870d255e15144968c252aa228ec49d4c25a636382c4ad492d925a28ee2e68e0a8137025c07a87750e1a026c5658ae106460fb4349843111762acc1ba90169177245c4df83c1108e09bc6ec409b812e03d43ba870d0d7e026a43ac3ed06460f0217ec61315050a6e10a8fca81373c8c4ce8c230536026c56d429b8d260a6c5ba409ba4963c84791899f193a56044ce8b7b134a2ee43498a1514a22a7c55b821716fe0dac21b809b05371e3451d409b99361b6480a86dd211a1a2443d809b17660d1a0edcb250c0241d207ac0970e161c343ee829b01ea2b8a0e1c613153503d65a28b4b0d0e2c2455a8b511482280c53e94750bc60ca41c1821716fe2094217842d083a267c4d2899d2052238c5dc8b7b280635ac1b587a309b602849d58073115621ec47b88bb04ea070c0ed80f505fa3dca14dc0970e161c3414d485192323f5a14dd5c5053620941c18aa30c1a18b455246b787062a7a14dc99f134a26744458c491772308ca55885110ea2cfc1948431053641b441b429b933a308c194885107062dec4cf88cb189210c414d83f10d6e2d9243aca4b2b7d1afe35f81d290a32ab4aa08aae8d6f29b451889f3167e1d8c194912316ea12ec44d413187da351a04bc131012e119e3be93a0831f212442292df0f2e598204bc18f2a3e04c436086bf0d6e025c389846710ea54444284467aa62100c198806500c20ab46e382c10836119c21f843d0b7e08acb3994cd16da004a43ad531066201949988409055a0dc41ec841b2b6620946128cd6812f063ca8f81310d821afc35b87252a622f6419880652662102415683b107420f641ef814508a2021404b861b10ea4a7266bd4dd108d063ea8f81310d7e1adca998cd70e26063a6e3c405055a0f620c7c7d12b66063ca6e953100ca101415982ad05820f6432b881f066e05145b682291b8e0b9ca464cd7aa3e04c4a98951f0e4a54cc098875519ae2b2c190862d16862d245a68b5114f227fc12786870f1e25d46e99247136626d44d685b50b6e368c7068c231aee15c44238439176d335e3168131056654cca8f875519ae1c94127840529ba20d44d989ad1116308c412884726ca0dc420d8028aa67547ca994cd799ae2b32a99c553136626b44458c23297e5374423942f2a2154c62b487868a9f153c412551f826254763c093a0aa3731245b85511ad4e2d42a80c14108313f1e00992151f8e3f248409213132e265401e86871836346cabf89aaa823369c86b53d38cba49f26cfc13110ce367a8c5c609148d367e05a86cd0e1a04c48c59411040207e4a8091550806158c6cf93d3088e112418a948d2a171efc40653d3a7a604c2a08d3a10e1a283c09882af056a07dc63294110582111c2248fc6a31702d4366946523154f4e19893d307c154061988d5d0c3e20828c5d18b0261504640193d38c3606d28c5c70d141e19249d082af056a0b0479081b50836111c2248c651f9248549e98a4ea2f31a4c38687f3141e1d2a7e2c60d16313c962e688209323085c525832117764472262c33707c20b9c0a2801085830ce48bc4131816a04c426286931e4a3f144c8920313321734160918aa407172ca504fc585823f12792c693066e45641458f250a7a150c3a581f700ce1f640a094131d213f167e285cb0b9a266a7e2d4a12316266a4c8c4c50d2602d44c883310d9a07e4a088ce093231314349813113220b0616086192c5d264690184c50d2604c44128fc50b961734b1885430c5254044c84fc5826220942628693016a52848c596310a863f144c894e583ee4e824c8c99100f601f4b66838f184e1c4c49d5203898a) (ReplayFast.packedGroup 6 0x10f4933848a92ff29743018a60800b025c41289a511c6000c3918177297e34240028ae71a221392002c82519361e3427295e5133a308c424841b198e19fc4d28bb9004e18bc28285e3000a3bdc55c86d3a2aa0cc42f8c3db07b205046db42eb989224cc17541778da6025c001872302ee2ab42f8933085873e5c42382c3059a08da2f8c97f15de0e542f8497f933a308c4cf8c4910e613943c687f70f6a1edc42392150836069c6ce848a8be326745bd8c23133e312464b8b1113e628c453687290fba11548d095352c86178cb30884718e625fc03782d10c8620542f8895692ff26745bd8c23133e325c44087af224625fc40a85f1a0a62e320bbc6d3012e000c39185f1154a18f42d681770c222a049d996a082ef292450689cf0fba20944ce8c2302ee2a84272878d2a9725744234177904a267461189a51772470c4d38891133e24cc62491a12a6a25744518b8d18e623dc5b382fb02ee118aa9ac77307f220da50bc69f142d17c62f89330998316b443984e5276619ec3da87b7034e291a2f8c0970e461b4c31e8003134a238ca9a85f0842b08543d691b68be317c466055358b5a52fc1ca839914aa4ecc52254bf811a0224a29c217047917c64ce8c23134a2ee48e1895d18e60e0c33f89a51772009c4ce8b7b0be146263bc8f789b6f0a0c0334cc1933e24cc4ce8c23134a2ee48e18c97138e33042d6867f0c7a36dc8c4839507322b9c9d98a8aa313267461188470f1a31cc52e89a51772009c2d69189161619045b38b8d029e1204a1c8ae710e652faa1cc99f189246828c4c63d287136de33f89a51772210c6d8493398924422013c03500661b6a002c67f133e325c82989c7198226945dc8c4903ce25bc3588b8d1136227c2598933000a3d7c013887e92bb19fc4ce8c23134a2ee48e18843030246dc36b80331b6d1b4e04b8723166a2aac998899d184626944ce8bb916f646248c886d312ba514a8c8c7ad232125762be895c8da720540c0817f108e1b4c1b75453961e28b45348958a31318f42d69189072a0e6457693b3152146265348a2d161e514c22c953485e30bc48c455358c7a50e458e55198c222a42a29c9a51772210c0c086d90dae08546dbc57912b125762bc945289cb532c108c7792741000e04b872312ba000c108862d09c9074e2568db703a513965578b3f166e29fc27251d78552475a272d331133a308c5898849083621143d68cc713ee28d4538899f192e31244e3905305d62bc443984e506e20e6454a81af091218bc46b44e594e228d44fb8cc7109221143d68c49192e271c82982eb15e21394a9a42eba3420baa108c003167e025c59b8a7f2a3226746118210aa334cc45574211955e18b41085439933a2dec4d28bb9042e1b6c769836c84230e0c10844e59892175ca8c4211934a2ee48e1899d16f628d4538943918e617c2002c0050422139436d505389721dc435645f1842e1b6c1b685f120a550e651a8a7110865b64a1c4003812e000c5568b351cee4cc61c18824926b15dc89640038f42000c49a8dd10c7a4c244b68d8109b2179c4c68aa69cef4c244cf493587061e8473b4003812e2aac4ae87230c5a1414587800307322a4449a8a4a93c306bc9ca493592e62ee448889a5263d000e5168a6913de1e8453f8825193626944ce8bb9184636049d290150d4615e40c088ab126a000c86a888080072c3c001860309c90c966c085791aee20944cf899d192e327461187610ebe1a8c0c082cd21322d9c06483251f4a59aa4aec95d012e1c8c3168a7f266229c451a8b37167e2b1c5578b13071e446c0f388250eaa26944718bb913c25464a9ac603164154662f194cb0f1a50e2a65c8730b5a52fe7bc93a0a87320944ce8c23134a2ee464d86d7108e15e40c08880a6cb16b49d953319e46267c64b9331155a2b1459a934783ce45da998cf23134a2ee44cf8a7f0f425a64984cc490699257604b9023133e31244ae941d069a5a1230bc9bd2612185a7c1cf8313814c868f394dea01f4d948078a8aa4ab0194998509dad362c9a5bfcad31bfe2b9a35bc88b1b46537c6f9947e89235a84412442f96ea2b7a216cb750921026e4b889c0812f026c35b809715c62d4435f958b085a10bc3498b7f03fe1b343bd8f7502d652da5bfcb51159a51cca5f8bb3133d10be3898b09169e2d145a594870f1e25d44d989b51b46383484e8dc8885b025c35b8ae30652026c5a88b4f168a29045018a7d156a0e0c4128b7f133e10bc2168c49203e49543cc88a7229149565a2821707062b8c1948825133a2dec1b589a517722dfc216842f140629f475a86dd09b24954ab88b26a4ab03a47eb51a98c5605847ba501787ce4d1a35bc6b71686026c5a68797012e2b8453c89ff0d7e2dd44de89c11892383480b822f0e262c1ca8c81ff24aa1a4c36687551eea377c3f1814f0b320ba480f918d106e228c57a83e311ee0e6c9d482f91e32036415e8333008e46a292acae116861e5c5ba89bd1892532a80bc6b71686026c5a68797012e2b845ba89bf1b463ad44e08e0d137a31246d38a79147a27fc559821705e649c436c86dd01d21a2426c8fd7164a03c443b91489faf17142fd4f1983fe1a4c78c86cc9f6f3edc5914fcb94c228944404893a8722c8235bcfd7012e026c35f90170a0a1c4c92a86b71126209478a9535137a312435f8b59104a))) (q (q (ReplayFast.packedGroup 6 0x352633f89a517723524a6e86d709b226326a4c3310c6218bc9d0915503f60a0c16093da8007000ca30862d00062c646c98ae3012e2cf45a2867f16a249cc56683ed064635249ac4fc58eee502a6c9c0032b563f146c990eaa6b32ad438c95aea1d7000c8758fc4a4e73f140018b511632180c3088b2726b22a6a875c09721d62d420e5c2050396071caab50eb967a43acaa184b7125b2c242d6861112593f167e289b31b3a49caa0cc3372ce549ce04b80031f8a26cc57b927318ba43ac5714fc580062d4444594190e322c243168fc4a4e72d4493995ab8c5a2c62875c63127421204875828329961ed43db82c126ae26640a2928d866e0f7a939cb3d1dfe550c41a84b713662c244458719283143ae14194cb1efa0b044cc4c298d6230a49024189832a0622820c3210cfe079c1ba8a4b1ecb2d8c4b64e2d85ba0f6a6e8c323115d364e20293a09ae709ec1ec4d4983ce0e3c1a1890111f62e9c94688ae998b4bf421e848a96c7325c64e8f65122921461af822d0a6700540714507873607ec131438b9b265a02163c8e7058d097e3068a5c83b70f941c5845c8007025c0ed825f0006374459d400384be076c0018719012e18b48208f2721d656ac4de425f8c5a097a24dd2fd0be1097e39481db012e000c38c825f13fe28f453c8b4316762c1c58b867f1c5a2144565849b137a2114424878d0a0e3bcc5704507962e2c1c20d860f0c022a6459295590c8a544428387fd2765126e25b867f192e31245f89053213625bc0f0889b113e24e47af8533122a0c9c43f84db0935214658b95b315c21c64583860f15323bcc4de8c490bd6367457a81af2b510f1e1d08a98864b0c4c1cd887311ae121a0edc09700061c641928a3d14f22d0c59d8b070cfe076c5a4875d0f42331458b927315962d8c57096c923ce12d425789b3136a26b46d1897118460f1c39988470af221442984b6396921d845a187a10cfe2c1c53c8a3d13fe0ee4984896d137a0f1c6bb88470af20b340c08073114e23bc6a447618ec22d8c84d4d498eba0b1c6a4873507fe25e444d8b991ae549ce5a187a12b6e2b849849272ab6f2d0c3d09309137a211c319833100ca07ecadb9510998b2d0c5a487a116761d7453c8a3d096e49746628d85249a15e40c0895f11022fcc1668d76a6f3034c9bc41db8c5a076a140cdf515c1076e192828103b556fe8d585fc83b7000c38c863d160e3c940ed4281864a2c5c31e95bf04224e84a658acb00061c64583830f0502101457a8d511892180459285c515962c1c3008b252a22516c1908c3aab7f000cad9d3a106031de4180428185060b04140899a864b18b419255a1881207ec1988356a5cf2b1c1f68adc87df1dcc1f78836864b025c00187192082025cad080030e320c949d0495d95ca18345734325a5ce29fcad98a3b133e26944ae8c9718922ee4adf86af221e479c41b834115ba2b4c50a8a51064a2b6aad9c30f00ca56cc98d900f1a3610c4ad589bd28f621cc46b8f72a5cf4b9cad98a3aab7f1d74a1f495d933a308c5628ac7157a29344ae86a2a5cf07ec97395b3933e56ae624834d287d4d2e00c869f269556a64398cdaab4318b412f51219576183455e428183de0a0415d4f73874e448212fc25f00061c647b98482ab031a7c2a28a12aaff5b34a7380d123d155de0bd8880aae32b6c62e8aee84bf084412f540b8a7a456212fc62d04bd49d619c940b24ea003aaabd0ef0a7a1d42a65c69f0a8a387c6a982aaa52b050431550ef86624a54033425f80061c6412f93a10c5e0a0c1878b8721de0a0c5c394caa1df4bf4877824eaaa3206c30e952aa997532c573939d1579532e87783e3107226cc4458a3aa1df0aec16081ef0c1a265212fc62f21de095c12f9156860310241878300a1df45549d08301850607ec15d4003800643bc1088300a6d317641a3430180060c04877526792da292a6e8cb4316921e846e850ef812e2cec5598b4316923bbe525930912d9273e814896c860318b4180450789ca266c34f936889cb1a8419b8eee8603273c04b872300062d0caab8507162e2cec33f8ab324ce2c942d984e5137e2e644e3905315962cec5a1867f14f228f44ff89bf137a2e6484f88b318920c04193896f21dd1396422878d09c9499e43985ad0c8a532c93395508a0f025c0018ab30a0e2ceaaacc3392815555e31e8ab3167616b4283887309ca1ed4aa8c7b7291a501e0d3867a8a0f2b2c0f386a915ea141c9024cc18f56138c36b49cf8006025c59d8b430cfe2acc39189cf19814cc691c85f8a4cf1ed42d184ed172d273e4e78ae109ca1e34ae08db099832acc6608af4939f18bc4e74cc18c5e273c6604fc9921239826dbc9c716c654d2660cae107ce20e44d98da71cc1273e8aa833127420a0c5c382c107be266c310915882ef1a7c2a29406800718b400140058116023423140038006025c3918177000a2ab46608aef1622273cb214cc188aa46c44ce8c2318675984424456f801e3f22175c56f0dad00160bb809700061c8c0028aab05d630cc4ce933098672bb443985ad0c5e308c61942eb88aa0e54412899d18465a92002c177012e000c3918005154a0bac5509047139f18443228cc085d7292450689cf08aa5a844128c9b133e26743d587ad1892308ca9a82eb109100161c18004986721143c68631090230ca684c7b70616) (ReplayFast.packedGroup 6 0x18b4ad594e72ba60d32a73c003285e18b4ad594e6a36f000ca17862d2b5646dc44955cf8022004c49f55ab8cb21714ad555c595f22bec55d85b31ba157065888b0b1bf62be26c1c083010a1efc225885c87a30f440098d82ab6f0ca41e1557f8b8a55fc64855b395da463456c55ab836a55fea628e4f8cb2393aab3c3a70919559622384e500f9555ea7c8836aa331ecc42b54e78e32120a531c81b028e298c160543b8e9620741f0542f90ce000aa04c0610c654e5e5bd836ca6f3111432f885c942f172c50b536b8892508c009800f13514d6607c80389fbf2b3c7ef8aa0a63f1964906d6cd01f217e28dbc0030f66192443388569e7f0a0c6fc8b8713313af63088b18925744b449588f69d3f18445884df985060b026f6c2db039a08b26b4cf331e7d34b60a3807e937325646f9902692b32af445dc603157d116621083e5064622ea216c3a101b206ac4b541b9aaae2c5204bc5bf028e0ce49bc4075a59218ca001c003012e1c74a208075085a20943168b190c0611644b68b4f167a1d9c5a2867f1482280c282883513662e646fc8c6d0ba612cc45981b906c20cb436c8cb510f64832444c6032b5510b604b8075167a267c001842c88b3025c0018075167a10b67178b4e87234e0c1c884bf29cd0e469c1939727d101d603a809700061c7c38e9441085a0e4458e862d08b10e4659a8b390f2e0e444228c9b137e369c445952d0c5a50eca8c8b0e8723178c59a8b390f2e28b453489ef045e2564561888915220e44412899f134a26746248c9d1c1a2ee46118ee3064226e4696862d161d34b63cb884703020e441908eb5232636cc44081ed0ae2234c3b688a291132b0c2f18a2d14d20e9c0d78043025604a4a9680bb01f60c844128889133a0f8c6118b7b108e464c891841b110212142b58307210125663168b0f12b226fc6d3888b263e54624accb3516721e5c423841b12b255a41cd840324e631bcaac935906bd2566423818108360e6c2f18a2d14d206bc02181292ad203ec8c9840318de22044ac856b210101d604b80030e3e10b403a871d28822d043b38d2d1ad237b273bc62d2db535a66b48ac516cb2d9475e4d698c8a0e6c3168b110c222a4c6b48dd29a5b34b46f6c62d2c8534b65a087671a5a20941b88ded06f22b126f6c5e30c7a2d043168b110c222a4c0d78043025203ec6b48cff146229b48c9884716ea106c0c08adb1102100c2b58b7712b248526b4c043035e04a407d878d29ba17142c481af008604ac09480d101b239dcab781f10d4255fc91c8c57242a55949d04d2d9bda2d024acc307035e010c0958485087a5132289c21f26d501d6316807483a70de4564407580ee19fc2168003012e510438e871f21d6144c4ac88251f6e18441b885c50c8a2a5c0d78043025604a407480fb01f20de456485891a5a35a4422895f137e26f40e980749a5b1714322858901f203ec074878d29ba3a7c73b956f281207c46d3957f137e559a4acc67f133e267464b8c2303a62114b478849083650bc3c685c502ee559c27295592c4d144e00190eb00ee19fc216809728821c7438f863d0a2620947db861106e2171454b81af008634b409580e901f603e41bc8ac90b1225646b4895f03a656cc4df89bd00eb369c6d19309236e1b5c5a3836109b23a7c0bb88b30a4655bca0485d30b4207c47878074ab67211c217841b08061214aa5c30d274135a66118bf3108e0d8c8db495980ee43ac3088a97104a0dc402181af02563edc1bc8ac90b8a18f42c48d2d01f203ec0748a3913f629d433f878d29ba1eac3d68e9f12b205ec73b956f281206cc0f889092afe3124465893315be0fbc227832907e235a448a4e778b8a4fdc0bb4513800643ac03b8a3914ea19fc216809728821c7438f899f134a267473b8c971772308c5bd8b4703a6470caa587ab1086144c564895902fe55361bc8d58aa972674611954a8a2701dc3c687ab1086144c31e8a3914ea178c2e2858902ee22040b7817f2a9a5024ac9c385152d50261cd81af008634b409580f92ade3a7c0f8957f15be50249388c57041a564aabfcbdf0a865912aa6c17f2a9a555e3088a96aa9b0e6c0d780431a5a04ac07c956f1e820db474f81f115be0834a74c28b03ad10b63168003012e510421686452c8658fca17c51321d510b60018097288210b4a178b41166a2b149cd8aeea85f10b40018097288250bca30caed273a2b0aa17c09700065104a17899f189201dc41c8af307ee2b22216c003012e51042168b41166a2bbc6a4c37f1bdd10b600180971a9210b459c8aed15b23df63cb95f2885b000c8758097288210b4289c6031b2510b600190eb1a92025ca20871d0c62144c308842c8b133afca73442da742025c001871d0c5e19fca20871f2aae20941b88f7d137a51842c4842c8a271714289841329d151865428a872bde2a5a7bec82506e24e8464b8c4903a65184aec858983f617140bb94e72afe454400a86a12a9a3df4ab28588aaaf4e8404b80030e3a1c7c4cf899d192e312461181d328c2555c216d4dd0859555e1d081fb0b8a05dca738d9d06ad51865428c5d150d3526001809728821c7c6a48b0f24e618bc8ab83a12a31352604b80032882352438f53cba7b64f2c1ae53598282038a6a4d0eb1a9220941b8862f22ae49ce0fd93a0a1d701dc58a4d498c0635246c9c0771645)) (q (ReplayFast.packedGroup 6 0x207c2e585c50b9a573403d81f30d9a1d5435b93a10c620ae49ed46b78d6e26ccaab55f180060a3435f862d0e260f440da8e4f189557ae1468713000621acabc9481194e57ac40f844b05ba511c0f981d6abd70a34389800310d655e4a4086bf0c5a0f440da88211c6e312e62594c29c6f18c471b5481851a0f4440d869527fa45f471a85ff2b9a52040c695e3ab5618aaa40c695083606d419494812b5718bc2a454819036579c31589b3135a04b46d18913290155e6001886b28f3020ca3c48c7918e0682a4bc86b22710f4600183d10f960a3434981b52bd61c94af8862d0d7e578ca52869327423dbc15782011e463c844cf8c492b5620e4abc886b088a525aabccf230c0655e2a52c013001e5292a3bc69328ed0f46001828d0d7e217c31883d0abe31f24af7d0f727413b5e3e48ed6abd70a3435f953327414b062c792c09c6b02bcb0c8e34abcf206c40e86bb0c56513441c83e306ba522271bce370c5646ac8cf55e38d2617140bb85f9104242040c580fd007218ac0e4873b0d9956ae56a8bb3157d55fe1548b86a35315148d4934aaa7b18cca99c1fd1edd31966328b40a99b26745bd95f127f620d4a6683292c2e54cc4ba8b3ea7f74fec56d8adf0f1e2b72a77c4ed233d530e41a87550d9a07fca4451b78d2646da78cc39b1e3151ae0fc807a9dfb1a1c77e4c6596462d1c6328ab0867f3ae419f85f8a1ef150c50943d19eea579a146c003036a1c74146862d0e3e51ac28c83d121ee209475583710086216c172931f282e06bc22550f78a3218b44ce90f710b649ce1728445255a485400980112686003c4d4893f065216cc93943d18c5a1f242c2858f0f0602d41e8546b80060a3442b52738cfe22ba28cc51910b545e62a18a3e8a330b942e28e4f0bf2297c9609080851b18b414681b522f21e0c05a8003036a1c7c38e886b2a7a20941b88a7f29de49cc42f878d0faa0b6404082e30a32467c1e88eab0a3e50be33c916c8a33136428c86d704c625b40ec8c97189251ac636944515b20f9c5765273904a0dc4001886b24e650bc7555273904a0dc400185c51c9e467ca618ca70a320b5c131927316a554f64cf94f198925762a77caef29974b5c56d5179800621ac316828d036a45e43e590f72986346c81354c38b8a17e484080fb283d45e6001886b0c5a0a340da871f0e3a217c8bc90f7104a3aac1b8942f808619dca0bd16d263f061c0c88128a1ef267c87b927995b24b5c57650f7989243da8bcc1b50e3a1c7c00185c527ee05dc72785f9233e329c840851905ae45e4412941f06e22d4c98f81f104c545e64cf8c49229f53c487bc835107248f43b383e715e537f69c285f89b3f003c00890f7127d309e1cd81f106bd2e861cd94ee939f5004a7349cd8a7a2e824a9c30d09090cfe2218e4f21010a3600181b50e3a2e442d0886b0c5a0a343c180b5067e1c7a1e8d2791d550cfe19f89b31b463edc44996431d5637240218952851b000c2a187c9036a0a342b48a3f0c5a1c742d094170a3213b40418543103618ac3188677247251341e8428d836a18b42a180030f920214041871d0e921d3c40d86a1051a18ac0308673247251347e786770bf214641e8c1231d5506d60018649000637f40da83d1285e309c6cf86930f661dd48a794cb0e9652341458bae836b000c32483d1036a2c5c5708dfd0e162c1c3868ab31686000ca1795ab164a137c2d993d30652085c4e68af51f8e52349bc878d0f665b5c4e78b48939b0ca45a18bbd0fe6107433e868712122d243d995d28fe739845a141b587a22d0c0018dfd0d7e27345a4868715c21c2c583870d1566309c3f995ab164a137c5de8af51f8e523422281b49f8f1f04221885c8fe70f440018b431bfa1afc4e68b490d0e2b843858b070e1a2acc43487f315ea2c9441dc4df17791fce1e88ae1000621a457a83e70fe62d0c6fe86bf139a2d24343870d15663ae420d83291cc224244868c4911962ee441d83c10e5a36c25dece61177635aa4e6c6930f661dd4af586cd10ba2ef48bc43d1800619246fe83d100061c2c4e68c272986367e7e38d9f0fda215a7e3d4c300061c2c38686950d2e54f47268baf08823f1aa61c0030e161c343fd88691b3e1a5434b953d175e111c7e3c00f1f8d309eabf8002939b1a4c3d98775229e532c3a58e1f051627346138baf8892556403d49cd8b8a2ebc4e64e1f8d26387a1e8c0030c92000c1e881b4a92f0f8caf7848b2bc6121a5dec2010c650f460018dfd0d7e50bcaf5862d2b56525c222844307a2172c2e68bbd298531963438a4287a34e84318862f0f020c4463283d0a92f56ac20d870b0e1a525c4ce8b7b27b2181caf855b795de2b6c1f395b6ac2f26745bd899f1126585c2d99028ac331574315561795a65b4c78f55f1a1160e0c55355ef949e0fb495655eb8f661dd4af3c693282646de3a58b830d9937f60018649000606d48db80031bfa111c224948d2aff50bc9e94dfda36e000cabf88691bfa46dcabf8003088a110ca46886927a538f619483ed1c7957562408e1eaaff46dc5708b43167619fc0018af50c92219cabf8b250c5a2c5c2d983e7065222cc4d98d652a322d226fec1b51bfa1f0442c55d387ce3124465918d07821d547ec54e786522452521c99d16f626945dc899f0706085c1948a42a36f000ca1795ab0c5a58fc8db8003285e) (ReplayFast.packedGroup 6 0x1c5479295030cfe06d438a8f25221a4fecae28abb28ef26b46fa53fba8964feaa26caa52da62af4aa4967d1515512e43687150e2e01241d581af025219ec8b681912b7936861c68da0a85722bc4af8bf0a7fb18c407253fba7e65abc58553f38c02520a9edc1af025245b40c88488a6df071401d536d8c022b4282ed05d154d4c860ec9176a4ab2b9c5698b13161e2c64443875d24c1475625b93f2a2df2b4c5898b0f154a2af43ae8e3ca1ef005c07f50e388622b4a818caa316062be456885b322de292a77dcb270f422c82740c60116012efe53f8ce312da2ee464b89c1108e53fc25b8efa92374a3c56648ed96061e8458448d5a7ca2cf2443cb130f422c622b6cda71b4615b241dd3430022003c00989950c0226a23a1c1870cf515b667193d8892f2b9c57c883b1549125626f875d24b90efe3e48b90867f0abc15a848a814b0ca433f85b3115a20648518bb9097212cc36b86d91d6a138c10d8bbf014a2d9a14ec7d526f10a361ba8aca836b000c0da828d053a0cfc5a68ae1169212543898b07077e2d345a4875916861e3c343849710ae32449609226892f1714570886b15ea46344da89710e6614b46ec8c98877f1d645a1878f0d0e2c9467284df12da31243a687350c5a2c5c2d98e7b077e48c224ac1b5051a2d3419f8b490eb20a7435f8b43156612542e285f91bb214b477e89791b46517224acab3169a2d245a18ae1164a125424b8b59153203bc1c0821728ba0ca48804497969a2d243ac878f15c21a1ca158acb13660c8c1f688a91b463a1436c8231046a0d0a24acb2515662d245a18ae128962c5a22bc1fd05750cfe0da828d00060cfc22b87c90f965234a4b957488af0cfc001891b09290cfe14e833f051a1c4c58385c5164a16fc818433f851a0a7434986bf15c20cfc559846728ee1b3456581d906ea277219fc33f00060a3422b87c90f965234222829d0d7e1c4ca9e8b07162e54bc766800288af0cfc48d8002867f000c0da828d053a1afc19f87c90f96523424b856d08ae55d22b6c28d053a06d4001919f1932062caba862b0e2646aa24bd53d2ae90cfe14e86bf092a54f4146833f08ad125614681b52ae9115e3899506867f1a4c001845727421df487b956129190a761468ae1168606d438f822f092a115419f8b49169a25d4740829c867f125419f828d00061f243e59497291912560da871f045e0a345708b4d15ea1254146872915ea2d0c59d867f036a2b845a68767231a0f9c4d989ad05de2e644898c6d092e1ab219fc00312360cfa14ecb4d16921e3c59d87570fc61f84a7089750aaa26cc4da8b9912e231b477e8bdd053a23b219fc28d036a2d3419f8ae10e3e08bc57a849596762d243ab8b430f1e19fc53c8a3d13fe46341f38e97136626d4b46874305de0bd45cc8e0d12e209d463687e11dfa155424a856d225a250446a8053110e001c0f5841f025e0c9c9b7433f851a2d0c59d867f036a2d340018767067e16c442b886b15c22bd47fed18d1366386e19488b2939b206c30e89cd147d2e46221844529191c7619483e7231a10749b6433f851a2cec0da8b4d0ece2b8438f8b43000620d4a7a89b3135a2e644898c6d03b20cfc38e839b1722273451f88d70a8a560c1ab4b91903a215c70d885e8e3b2cec5a18b4d173231b457087290cfe2bd41f382ef092f28f44ff8329083a0f0c1e088b3036e0a5c24b80a319a50cfe59d8b43036a2d343b38835136619fc38e800315960c8c3168b171ef62e4419f8ffd15e93dee7bd8b249ffb000c75c85f908363ff2177c2ef0f363a5a7efcd8f1571393e56d8adf15ba1e3c632cadf153e363c5674c4b95ce2ae46d98a869767162c2a44b55968224c65798e61156124ae59f8af11cc22aba476c56d04e624ac17c46b786fe2bc228fcb1f0f1e2c8a22bce4f1d7105de2fc817701fa420215fc45d08be0afc0b888ec82ef05dc1e8c0390bf10eee561867f15890a3614681b50d6e1c9431683d10006312c3ea8bb3077621ac28c8457104a3aac1b89285035e147c8b64457800606d435b872518960a341e8862d17660eec435851910b6267c624841b29990eee31693fb0f1a24c42d8881f0b8a56244cf89a518ca3f7c6248e0d1c6e56e473d845707c60eec5778b5521c524c63168930a04710542a44bb3836a1adc1e88bb31e45312e14681b50d6e18b41e8800327f6312c40f85c510ae217c435841b2b123f7e4cf8c65189238dc3ac8e7b231a0f8c5778b551fbd312e001891b189538de73296089897000c0da828d07a21adc392862d189624c6aed8b910bf2162471a89309897215c43590231767267c624948894774f6c6e446b7836a0f4414687130d7e1adc40d881f24aa171440d94c328c647544d946b780060a3435f81b507a21adc3ea862d0e2628ec4108e372b9a2ecc199833523d2489c42d886b189547a62c7858b095601fa71bc003036a0f4435b87d51476208414687131c6d1f5604180810fa928ee0da83d1051a1c4c00186b727fa5204ae686950cfa18b44498a3b23d2162cad551e98d762074af3862b0c5e26cca26888b293247a4a0f4a3b9476267c4d28c49139e2ee43ac9320a9034b0471a917d0bfd4f6e26c919e976728ec4cf89a51772537c1bc8bb2a4ab4e84a6192552a8e26ca35bc28d0e260f4435f81b50006215c42f886b0c5a55e4a4095eb2be2)))) (q (q (q (ReplayFast.packedGroup 6 0x2a9aa24d05d15462a9c8f88aaea6eb2ba49ba8b20a49b16cc30284df24622a52763cec72a0d27b64f690d6a48b42040079404992706d464981530e1e3c92649c62d192548969258ab72c262b3290dc871035e0eac96a808322d9324e9ec8177036a324c0a951f18d0e29da649c70f0e224be4a8a950926da1c443878a33293d054e31681b51926054c7d9c5c51c7317e42fb89f990c648720a9c17719264f640a981b50e36492c4fc8b39161e2aac58e85b322562cdca738da493f306d438d9245249627e43b38e3910c6215c3c687670cfe1c6c7d985b3116624544d9896d23ce58327d9cabf1c7a2a9a71ccad3157a38f455249f98cfe2b7c91291f113f1054e9ec81772496324c0da815316722c3c57f8b1d09be16cc9188b3729ce282c431947910ae1f2c5c0c44b140f061c96a4153992606d40bb93d9140e3ecc3b3815315aa2b4c56884b71c7249320a9c67f28ae53e43b3924b13c629745108abd15ce2be45b983730e3a26cca2490a723ea02740a984af096a2e027d9cfb31c731e3490d4a07992606d40bb93d910ca215c3c68fb30ece281c56a957915a5281e9ec8177192606d443288570f1a3ecc3b3924b1c72281c55f8afb07da35ec7184a078cfe16cc30088b3140e2aea71ccabd2b820fb4762896c846338e42d994f90ece19fcaab8e8513662e646d188b318da1b6419182311539489633f8adf28022ac45648af306464892a35c00f127d3ece33f8adf164650045828ac91bf60c8c7d94e39957e0c8c71c54578ece19fcaab89b3135a2e6471895c4a887510c03b8183163249745845443969e2c5458294dd24b94f8e6c9807721d62c149f1925ca81f503ca615433a90219fc03b876716322c247cf84b721454fee9fd8afea81f587459e8ab51c772b341ba8e3a93974fdca618ce913962cf29fbd5a7169d3baea2b8b3c99d301dcb0f4c9382ee4f640da8eeb0e363c9464983a91dd64f640bb81b50e363c946748c92a46f0b841164c93a46e496433f94c328864b7c649525996721e5c59e5237a98657b44d68c231af22dd4a218b4ea407049433b882c9927530caf689b3135a2e646119023064622cca008c931f3d408e91b8ac29ddf15a43c54eeb82ee4f640da8eef06e23bac1d59022a36f1d9c71e5023a7b205dcb0e90231599457e58c9031a19e2c9a811d61d15c62cf4b028ab49ddf4f640bb8ce91dd7581cad380771b4933a667481b48adb368c2b68e229c9f1a5c7754e3790b6215ca3c92269b4b57fc56c4d79aad22cf20bbc62d02ed060ea6e878f169505de0c181b527b205dc505886310ae489c886947882ef060c0da81770e1e1afc3498f251416218c42b87cb0f9213f450b8d790896119ca8786cd0b9a51aa6bcd093292e00440079343148e18244ca43bda99a2b4a0c1c3bd0b8a060c0da81770e224f646bc8b4f221a51f26bcd4dd221a17dc26c8d791b4a1d646e48bb91b4627044c48b751c9d369671b8adc9af32d1c558941b085d0ef60c181b502ee1c4438793d91af20ef457d8b030d0e40c21ded4dd1f960ef456e8a9f22be1d646d1910d131231921ded4dd1f9646dc1de8b211c46369477743bd877a408a8dbc7592047443471b4fcb95be2d1c34389f89ddf21144238433294210d47e543bd8d0e34ec4b68bb918921d344e08e7b077a1cd20c1d3d902ee1afc23381829ccf0ccc7334e0b874a03640d593b68e83040c05c41838d261b34901820103f24abc2a18183288e382c03e41838fb246da0bbd2590e824f64a618183036a3bbc9ec8741167a05dcb0d4741836a1d04777c71b1e491d062e281b527b21c842fc85f70b12376427684e9243a208443288270e821a8481194328e8355bc5154183836a060c38d8f2524b106c625b8b08830749649ec81b502ee4434a078077168e2d3c7778ab082ef1c842e281b50bee13a427685890bf24fdc77688211bb205dc114956f0e821d1c0c1844d05ce06c4983c2af05620d7292cd3d9036a54bc3c180b5260e530c92c8b0f163a2cf4ac1961aa60f06d4505886310ae1f549138a5f0b0a471c3908cef260d4966a9793d9036a540c38d945700ee43ac58284b724b1515e58c8b09096e515aa97d52f161e2c740da95472b071c6c3008afeaa8f4f6459c8ad9036a2aac88695fcaa5f06d4a9783a317da551aabcd24f15a10bd617a8e96aac31d9c5698ae72b8237948c65273a92e49cc0098011001e257c00d89951c6226a2a21c76700ee2c64584944315ed551e9ec94c3036a54bc38d867f2a7a1d9c03b8b191f3e2c24a27c4b7289d54f65918b150c022c12a97c67f27b206d4a818a0b10c6443442b878d0f96112c0c3867b0b2a54bc56f923d153e43d4567552f8cfe27e43b38c2d985a20d2a83caa5202e2b9aa81c1b527b24434a7a94c3a9862b8aa7ac67f1f93581c03b8fc893f32ac44e789f8a9cf219442d8857088611143e494e1801e573aa21d4431c613f2655889cf1f922bcaa66cb15154a42e457354c3ac462b7a9ecc62d036a4f6438a8b0129132c44a41cf250c022c7a9ecc62d036a1c54792870927b2520657f8b0f27f7180458e53d9836a1c547929503036a1c5c38a8f2527f619fca408af915f64f642d994e71211520633f9481154e29845128b0b15d212dc1948bbd1cc2512426d89090ee2325c624800b17e246840f254818cfe180424b53fb836a) (ReplayFast.packedGroup 6 0x1d5419488b3235219f4859456d969656741949230892f57e4023892b27c23b6c72c8da72af6125c2d9856d06524282495c1ff0746454c1368269061208b22b6cedb1cb2369c8d4892b102a1e842b64e5988420f9c49289b3137e11748c6884705d21d5486144979622396424b4c41a9760f2c118924b18823bec56d93f9159e2b8c55b842728653beea7c8efb15ee3e346a34efba9f21a4c0a98f7d1df62c8c55f8b270f2e49840bc8755115252e636481d924093df6a7c869324962c445628b452a8e28cc1b98a9319d205e41d680e9115248141a281d901761b2409281ab1ee93bee77d8ac91efa2b3277dcefb0b66492c0a9908b8c0a422c210943382f2369c459931d21ad422eb0391e115353beea7c8b19162a1e5c6a34c41a4963bec56d93f9159e2adc6208adc9df7492ca5d83cb1df62bbc5738ae915ee3e3457885b328662dd277dd4bb079652e4a9c908b16462c9c77d94cd1641422e0a991e1211542ee5648acd217653345635539968a2cfc5a094dd2999539e5888b19162a2c4c44394cd8eb24982a5cd4b92c0d422ea7394cd158a551c5494fed8d261dd436386c9293a3fb25bcd24b16162b545748abf29f210745bc837302f22a346d38da52115125e9ff8496aa1352241be8a82a9cf492ca738ad315c62adca7ad1951509539ea7c94cd0b66539c6b78909193a40a46a78ac6a9cf2a0c54a8c41988205e2a66cabd151603bc6744fc98d263f22a4bc6930eea1b1c364949d040207e49575433a05226f2a07c6930eea1b1c364949d03fa07cc95752d1a93a1b1a939c8e5131d48c634390e8a353369c4598687125543ae0fc8be09f9307fc97190b317c2207c3be91a89e8b52746f4d56b17061d426d2c3ad1055310634388b2974b51e442f49f9875a2f921e5c1532a2d08c60a98c4704623ecca5d85c50bee17e44fc83cb166a2e9457649f995b627e4a6143cb84623c9411885e32976054c1e58b4115de1d9c8c689ad1846244c4148863168a567c5a08a6d1462063cadb843318e655da1e5c2310b8a17dc2fc80e909b252ec0a98f4510c60f2c62080770ece581c57b918d18560ca44d9924d159931065a78af318822a5c6748ced159133a619492d09883551c1be8ac91e8231dc4868ab1177237a21e5d0eb163108c6a5d81530462310459a8ad907962c7457f84df16722c3c2d98ad9065250cc91894e7166d0f2e59c8871079620cc59e839f075233a2620c23110e252ec0a98c4115b62b4c91e94c315aa215c1e5878d2af131066208b11297608c46d28b1f02a659247a1c8711e8536964388153079620cc5a2839f07520eacb0e4c41846221c4a5d8153188220cc1cf83ab249654eca198a0b10ae110c238858524e5310633f823110e252ec0a9883306e20e7c1d483ab24960f2ca9792251032503c4828a2f15610f2e438883307560ea40228a0b1a7e525c22184710a4e16840099538846308c458e8b3515b22bb4a5d83cb10c62e9659e92592be50f2ea5d8b39166a054c419837115da2b646d2832907960eb41d18a911586260c5d24231a976054c1188adb2a2e530a118d4bb02a63f241188b4115de1d9c8c689b7112247bc8f08aac84633f24a5d81530462218c8f094f4939719cca66852a84633f24a8494bb02a620cc1d683a51882272c42b878d04613f26a5d8fc916822bbc58f8a930ece0f9c41b89b31b4e35baaa3c3e706462de26b7c32906fa35baa97d40100ee3e7a7e4d4bb02a63f246c98b272a2f218c4144fc98cfe5424a5d81531e8a218ca8b8c2b1f91545e2d9924b116626ccaab8767169e2bcc54b919515915426a5d815315a62c445878b1521d62b9c33f876716320f9c4318857106e1e344d989b52ac22e646d18e0d0d5a1b5c3f084ad09b216542905507ac922c7aa81cad50c0a2a12a66c529093a54e2a5dc86d1e8936866d08aa6998319fc484890d1b4e24545dc89bf0b7216ec6608cb51ce62edaa44c37306ee2a1aa41cae90c0a2a1aa40cdb1153d51f68758b0ea7b322cc0bc52d182f249366d39248a3b712dcb275045865224544848fa29e673ccc4de4fdf815205740714fcb95a62c3c585867f092d3d160a988289c6f2af4a848abe98832ac456f8b4116722b245798c41126136f65618757158d2eee6de8bba99273f7c54e4bbb802e17345d9862a97032b0c28cca33167906d615b92c917760d5a0bbc2f70eae59ea0a9c62d02a606d40bb870f29123d120bbc15315b605dc56283ed170206d458893d9166a282c43188570a321c6c58084b719261f24b278b3e9927218c42b82e5140e485228ccb81036a282c431885705ca1e340a993d916822cd43b38adb02ee2b141918b11155a14640b98b1f15de16cca4b9215208a1f2459f4bbb8156038a5c0c153162205dc5628153168a054c56d93d9036a28cc38d9483160105de0a98b11036a05dc38794831e8905de0a98adb27b206d45c0871b02ee3c9458f417782a62c440da93d915b605dc5c0cb41166a1d9c556910d23b62bba0bbc71b1d01054e31693d9036a054c3878c931e4a05dc388924b1416218c42b878d08362e0471b8fcb2892424ca5d8375249a388c5dd908aa49b0dd49688605249a2a22968caf915162c4c26f92d0970306d43878f2510c6215c35f87c909fa285c505886310ae1f24172870f1702525c8499457a6860044a8b5375a6ea)) (q (ReplayFast.packedGroup 6 0x441578253040536861b8867f102a2bb472c8da718b34c7488e4c51a6ae2cf45a58c458eea348a1f5c3eb16222c7c2d98adb07da0c8c45789ad10710fae14086490c8e192c31e83eb15aa4fe457192ad188a2b4c56a936d27f2146456f8797108a26fc19088b2988b2b8c569936d067a314456f8797108a31144df4c51959e0cf4691875516e226cc622d24b11652a367308ab4917b16cc48a89bd0c02539a1f5c3eb0501146646087151b410fae19e864b0c8e192431e8f33036e21c445e83eb188a2a3428c8c51163a1c44a8a4c518b661804a4f8d691609146669b870f0a312a361f58a8d0e221c6cb248b1c988b21c47a18c51151b0fb4191833d14663e7c62c950c87d70c8ca9783ea917b0fb419e8f33036e230445e8a8d0c023114384871515fd31166d09648951b0c8c5938a8d1de631148f94da18b5a09846afc04522d123067a181af0756483c8b748bd87da0c8c4609343151a22f457d82611b4122f66918261117a1d54a848aa691830c8c46041b79d3a2c6458581b728fa4be43888f431abd06de5858e8d161e1c2470f8f43036d3a363528e8d290a3d0c0d783ab22df1c5c024916c9d1b0c2c38a8e8d04c21edc8b74f33a8ee3ccc59385eb15d154261b88e14a9732bdc6a78a9a9e6716cc191833d07da22bc48a89ad11f626f430095572b221d54a738d231e66521c5a78af70ece2cf438786932971348e43687150b5a348aa73cae51fea2c2219fc309067d51de57385eb163148ae221922aa41f0eac45e4e9d801e004c74e4f339e66572a76bc00f002600444ca4e9d802226a2475c7171b4921e61d68e9c867f1c5c40442c98e1221e2140c23102a62d0c164828111d62d34570867f16761a1c5a4867d067e3bec5a8433f9d5606bc435863127423dd476b8b91067e1b22475c67f16761a1c5a48873164a2c5c19e860515322784498428184622b841918b25162e16cc45789ad0501234618681fd243123062d983eb915e51da164c2311686539c3438b490cfe2cec345868915c22bd45928b170b66054c46082c9029e03248d08f751366390c45485db241e0faa460c29327410b261f28323147a27fc6a889b3135a22a46d3891311820b2492448c191a2542443f42c9918223ac09b82c897d716b45f555399136227c43b88d12a13030c1a28349070e07b2a73c23115c22bd41918b25162e16cc45789ad18b935a63cb8d688c2f1d6430b5149a03e4522a6bc757235d2e761908b9ca99b171c707545b8672516a048c40f0121015619b8054a7ef1a7c9fb4087864e021a0c1c7dd030552f63e1886310ae192434c865310b2065465386f324220b743a994130abe4a929e3c36901e603c49e3492fa21e24baa5dc8412d5549d60a39274858b023416249ed86e627b2a25d44b1e8539ae0468e6a93230e1c4c8545b903a59c26aec3311ab9271600989c4a5f70a2c97d53b797ca4eda97ac60325e94b6e10b92da812301840484055851601526cfc0131b3d515e21e96ba96db51445b6542580ca5aa2a07c5d129794fde40d94d6a74b0cdca1253418d0e4e9295bc019256d47d619191f4a4930c8492440878b6e021a2c4c81f0b110e462de8390a66f1f2cab24507861a141a0c1c6d103054c164359304a52f1a4494b4f058d423c12809c3b920253f1e22a95089f6719147d9493590d23f1a2a8c55112694c9619e945aa547208caa252a186664cda926c085254544b62a8912ca2b7177c8ad523b879e563a918c33125412fee24f8bfaa2830ae48a05219874e48628d4c08b011a11928a9c79916cd1e963d2821b28053d167a286c8a193206c2e58be0939f273c4de50bb96162b9c6b78a8a9b532c9c5718a9b15ee3e7c19490d31add0f2e574833b8c022b92118c15304620f2c2e285f71f66311c26c8829105e17e4436837101d20cec1d18da90d263c942c488209b53581ca6e960f1b522dd219dc3cb0b8a17e4074823102a620a4436882f188e3ecc85d8693104202c419d81c908ce1b2285dd24b06e243241d6960727ee569485d8759159e42bc55b50c9a496454c85d8acf156e2b7c56e8759215d42eea6e90c916ea42ec92689bea2a72c645668ae31536521c91d50c9886251ec6d4cda91e81430e84381ff04da09a4183822c92572b745718adb1256109cb1486a2a1430e7c4174d718b7635c2843c1f922a53f260ff92e30d96130499243cb9f920f2a6afcb1116322af458a90e315161e5c6af8976836f06dc58c4fc982a6311a70fcf430d261dd44988e1f0d8e16b4864826126813df66b58a80973b031c1bb8b9c836f492c58889e314ba288455e90e31626221c54583ed12ee0ddc4848da7193a232c81489bf210e2fe443a85b9109a06dc139863f0c822da277dc7970261310600994569263503c7f643cb846231041e594bb02a624c456d8acf15c62b7c3cb8427108e26fc6d38da31c323df454f8bcd842e0dec5e68db09c332b3c2138adf0f2e211ca7889bc9263054c1188c41079652ec4988aef15ce2ba457b8f8d0b660ca45ba89bf137a369c6d1902915e23df455082171a0249c2498c153046231041e594bb1df61a4c7be9607086224c45a08aad065247bc49189212ba6308c70c49318d260ca421895f30f1a1e5cae9890912613df61d18c771f913beea7395391df650047cf94bd0f2e498277dd5390ada53746ff9261137e) (ReplayFast.packedGroup 6 0x109ca6455658a4e128c91054c9a9923602ab0cb41155a1d5c6c75545967e39b4557552f86e60dec54e552595de2ae4550904115e136f66de8ac89ab30dcc6ac551583fa1b3aa86c16901cd4f169e29661278a3b94b42523186720cdc4cb9231127626644d1899112b554262e285f70bf21294a79d0910c55539e15a820a9bab37540c754c785721062a61c2b91ddd52ce2b384d6a92f401c41c547da3ae0f6229ad47d0d261dec29e853528a258baa40c3ab17c951f63bd940aa8ef0cb443f5225a44a2d12a35cae7161e2c5458c8b1329ae2a92a19d41d16794f16a6e884a9f8b0cc4350828b27924f143da8011028a0f7c7e29154a7f7051c40d8a6326d618aa9fcc0d101ee02e29e4c7b705124f125d7c0eb0022508c5d7536da3ae081415a82c0877b0ef4588536b8a7a455299bc6970d2a006c4cb893b1346531c4ad4f0380c63c0a98ec6c90d96159ca588f0380c21e1a612c5cd0b96006c4cb893b184a531c4d14d9b8d260cc40fc94e89abb0cc46cd81471e0635741a880b8a5a301841008be2a52b455403381411ab94956198915522ae0d641008fdf1ab9489657b8b4f16962ad4a43818322df51746ed8d8ea1170e947f845358d261dec29e956b2c5e53cc29a862b028e58c27fac71107464b8a7f8c33122aa455c1ac820101b2019a7e5d5250d9d3f2636680b50d913ef6b4b886127a63b249a14f2da17a0a3a601c4e118053bee0a083e098b30c841b98c5912a13b2632f8cd38892216a13bccd304ed3a4e55283872da60c8488e4e81ad2e21849e98bbf1d3a197c42d4d0788922eba075cd070672051c0754baf828a3a445d74e19888e508c224801328d52ebe040865f1a462eba6d0c4470892484a6c9c71b23c1348e2a282aa9a0f1f2c14493370d3e31462a28752977f111c9b54a8d89b214824a8c32127b124ae2a192952ba922f619092468dab4c244de456d96162c445738b0f110e2be42138bbe8a331c3c41944979b262c721ded47d16310cfe14088710462192455f8abd077a0cfc3008abb0e1e3a347a19224867f0a0455e8abf0462191c325833e877b08c43248acd158a0a04323864b158649ac55e8abf067f230428c9648850308c4324864b05022b6c55b93f915a62b3c57183bd067e18f456a8acf15be1e5c42289bf0c022b443878da71c321a4c3028a85074a341c338916d092e010c40a8a9f042e0dec88e44979b4622cc18f92e329010cfe1188649077a191c4368709067e341ca4b804712550ef6118864915a6191c56d8ad529864db419fc7150ad90a0611886490c7a3a4c1408da1077a125c118863d067e572c4de8c490daa317457446d58c7a572c4de8c49137e25446d392810d161a244ed8a1914aa2bcc36a80f110ee452236ac8130be61b5493843bd892e08c431e833f2b9626f462489bf1b4e0ef47408ae916460f9c92b8e7b1cc21d545908aa70d261c4485943bd92620ef224bc2310c92191c43687091a0e15b4a4b84968adb21b42d68833228e45a219fc2310c92191c325833f0cfa1a1c5a5856d2c0e0e8c3888de721663f240238e0b1ee915b65a586a50e123144a4b433f8462192458c8f9f164e18f419f856d2c0e1a4c19483a30e223f2445e433f90da1c2468390ce85030a0457782310c922d1431e85ea85033a4c11886490c8e192c31e8281164e2ba458e934324ae3fd46c987550eba26fc4368b211b4e1edc19f8e61154d0a0611886490c7a0a0433f8aed0bd62cf2140cd230b6608c4324863d151a0a026d4d55b15d90a061408e5915ee2cf41f3876706524332546cd230462192431e85b31d0221b457b8da90652341c48a871712122a32691c2310c96191c74e864916322b9c31e925528fa495c43687b70eaa0cfc6918fca9d2708c4324863d157217ac5664e818b6639661948f2c877f216c1df88569c3f07fc38986cb210e4b8c26094b29bcf07fc8438d369ad342fc4104d3784da09a416a822c988b1a4c7f849cf9b46388a498c3a309250faea2e8aa085032d3c4e7818e84a70a040db8b1716862b8432586470c9252345a8800304a60fac33f868716762d244988efb169924c6439830b0eea1edc40443eb8c92000c1918b2516863dec4d9864916a2192c323948d0b6618f41f58d6916990fae1f68601160e21cc1858ec884a706dc140864915c218f45a885eb15e906de140863d067a192c323864907d620540db8ad515b62b4c57192ad0cfe1a1c56c8add04a621c44988adf0f2e21144df8da70c022b443878e8d1e8620cc54f8a8506e24f22498c7091c3d094e56c8add15c62b4c19e8acf04a62b7c3cb8de71089094e6228d36836f1924323864b0c7a094c0db8b11163e3a047498b44836f19f419e867f0d0e06dc72c8e9312623ccc1f68a330e223d0cb5f96950f2e21144de8c49106e1d54968962e9e6719fc9fd4931867a23049fd870912625a52749c8710a3228cc746c3a91d25396633f8871167a3d24a4f42538c9218f41298da1968a17ac57742538c7a1924a3b833d0cfe1a1c1298d37293e3ef4ae54d37a7f61c24498949296f3180458142538cfe18f43249477102a204c323864b04a6368451986690e360cf469b901316f21814a198a869b432c9c57b8b3d0e1e422a129c6870cfe19f419e886d0e2a20cc6288da104a61d543ba925715e1094e4368715106616b469188110d92))) (q (q (ReplayFast.packedGroup 6 0xda49f296179212325c8ea4bd394fe5984b4287a126ea2f4aadbd5b715c9583e323864b107558365738aef15d22b949278aecac0b291c76b860f1d3957ee5fe80e2abf30c5415382b107b157ce2b7921329c239b490a54918106579c3ed547f9322265aa31c2b70411503e77f95f897a72c845748abf17a62c729ffc081010a0b7c8b283e107b2099c0a086b89be337c407153ed8cfe25426f8c86d1be14f8e00c8f54a7b7484c9a18e9d26ae291c8ca8a4ea3e3038c19fc70917f90a0625184ce81c7208c07181b7836e0a04886833e8c372b6456d8ae300ee2b7a071c0e30c8e192c30d88710cd618bc31893a10606271400793431d3a48549ab947f22f24f4453185b323e10c0e1818cc4a3174d0c8c58ed6a2f33d0c1d581af22da1c440244dd587562de60d7916c92b721c41d593da8c37038c32586470c7a186c4ad89c5077a52446ea8b7907c60cc4716495ba742038c318862f0c32186c32586472046527c4ad946306624554716800ea0471a4c1418f750ea13cce9f68afa9dd73e04390882896f30ef40c78497137e26f42d98b991892408c19088b31e662bbc59a8b731681295e5bc8b1281c7038c438917914ae0ef476c8eeb29ba18bc97e8835136626b46d18c2319ae106c991872127e23d0c9f19506a7a30ea4388830d03fa3d0c023826ca6532734363855f00cd49561d5932894af45e40718871199e0124317940f0836486c52b839f1cce495252bca5727a253741f493fea81f4e84318862f01c621c4667804922f25564531921b27a2204c7cf905d29ba4ffc4d98da31b62388c2d98b10a7ff500441a8975281e2c4a9e8d3ff168a2d2c9e88acca7ff47c458f9649162147c6a6e95fb064247c458593ff14ee2be28f8c321289257cc5918b4723e22c12af9c32122565a528bcc0e32be618bc9d092fd1bf2583421f843d138a45e440d86a12c0945e620d83bd129245e43aa878d12f657e2b06d3a11bf23b5428d9604ac1357f43028497892e2c7a8f9c32123e557f65498a9700ee2a42af9c0e328ff14d4349863127423dd414189492a56188432b54638c5e18c49d08a6312b6518c5a28b271f3e2c245a7966f1695298e10094b092b751fc66b92df2d0a57cc4ba43cb8a8a4e848a0952a81c7038c4ad95fd077a0f2c40d881f0b961734b13828b14c63a3c228875325f618a47164a638b9a172c40d8e9109ca3b54314878d07c658c43aa95f9106e26b46118847132b598496f842713290f2e1de8fe72c0a0ce40a395591042106c53193fb07c60f2c05d80b901d2524441c89b3135a2e646d38c23204635647c68846ac0b589c34f85450c5e135c51f8a1723d213f2afccb45164e2c249278b3caad3211c4df89bd173231248118b711b5336a4577499580ee2bb24adc0e3274255a4228895b1036511c0fb942692b718bcb0280e32ad21144042874508364e84900895b0d2a208418f833107a626543158711293a2732a3fc9bf137a368c624947f1aa2537aab4d3a12c0a556428d92012ad21a54410831f0662265438881fd0d921d54afc949ea6eb16cc53b4995a44a5374a3189952cc24b7cb4289ab28924dd43ac84df02e62b924cad4dd132a211ca6a95f31bcb1d64a9449abacc24b7cb428de512e92656a6e8847137e26f46d18c4928fe2dc4a6f495b932e26544ad89ab29162662ab4c997132a256c4d589a31332137cab456058d2618c49d08f752aa254ac14189492402150c31085452876556403e87d8abff05d422f49cd8d960adc36340e381c62734afeced91dd657e641a95f3936626b46d18c23273251fa4e6c0e3010602043ec8d232be62734317863127423f9c1419627058249d48aa80e6abe7348c071808301021f644e693a11fce0a0cb1382c124ea03441f180bb07970ef41e5883913662e6481195f186420dcca4b55eb86723382af3cd23028a5564748807a9a4702040418d2281c757ac04195e72be64f84a6e95f1083657e442389bf137a368c624862f0c624e846a888390e8a038ca6f83e3066208041ae55f1828a556499b8101032e57c4410867706623512af9c14501061c4441486770c5e4e843a281fd020243240cb862b29c6152434a86caabd7020c0d295e723da0124af5931f03220e94091816b01ca18bc3a255eba3da020c0d292d5028a556499b95eb2be3207c95555eba3da01243158821240218c4a4e833101ca3d54413812aabcf020c04087d9028a1a4c31893a11eea0a0c4a4943aabb72d3c3b38b3ca4d72b14566926b1585221e4438b109ecb2ad459e8ef106ea079c1908f649bcb37946c04b8f93ee28d45388b8eab9f27bc5168a69171d57362e285f70bf213b42748fe70b8a5b34ab79559087a49d26d9c3771b65572e1d48492ab8b085c55055c18e2e478296ec5c5066220847f3803d028e4fec32d92dd001e02e41a88e2ca4031a5c9004e2d9c5a0f7aadec5f90bee03e427486c324023a6a4c6c4a9131956deadb8afea6d74dac3a755b7960223b47368aa2ab5703e42fd559f8eba2b1a743ce9b01fe3a1aac8c32107ee109c1b98e2918753f9e19b8fe692cb25946bb558f906a3544a94875d158530ceb4e8c32aaef0fdc5f355098b8a17dc2fc950909da55daa79c5c50bee17e48d594f2ab131a8ca944b5596aa2b7aac1c3691e825552abdc5d5068955e638883a31bcd55de84895e2aad3) (ReplayFast.packedGroup 6 0x579a108c0e30e1e084414084ff1182556499b895b066e0a141ec83e10ada0504a6386c891830214349828911820b8c495895b12cb0ce4665492b92563b524adcf55098201f2460c2890d2639fc19c88c092570cdc2b693a491830a2434984e50ea63d5424f807c89ff08ac387828109fe55643f6883b8a8618c481193a08fdb4cdc41d88c11256130426486c50fda01fa495c6cb1eaa283c52b48c18d8e1b242608a0f24620f6241dc83b0d961b1c78186b890771304264923100fe15b436487eda8321e1a2b6ca0f1df61ae227fc0130022293c9ab9215001e15bc90983730036109c19084fd842e1e5c6b042818c960514af39559266e4e8428d96ad139908463878043075a08440409559020a5012108d33f045a07cc7678bc104d9038e41181b701c615b410883311316100c1cf835918120a047ef83df04c2475a140cf4312b61c5c02442118ada038c140843f087a13f413080491256581471f84ff0f6a08446f844ff94fe2e7c27f89652d2913f6436870922f2310441d951d1a090a06071856d05020204460833f04c238fc27e878d0f6e29fc5cf84ff94fe264c53b950723aa257c5f98ce31c4513f6071856d05020cfc13080850102230471f84fd061621b45fe905d14fe13fc3aa8b9f2d7225943f68979041a09bc17349658f42541a3f6c99314fe1fb453b950712ca47525cfcb45164e2c2456684df1ec91fb659f8b21249e2cda27fc30b281a16ac33a8cc48503038c2b682810f1a13fc130804912562e7ca4896050f6a57ec3f687f70c5e4bf4a1481ad00ce5ae46c5826f1c7e25e4a074e3f957a0c84820497994fe38fc4c989791d661cd26c5cd8b28493ace53f875d14ef2c7459a8ac30b660c8453b4e3fa7e2264a71bcb1d15fe2cd4abe8aaa932738fc55d44ff90da1c241308fed0fb620ec65e8d0525fa126e4c987848503038c2b6828104c2012424d8a7f12562e7caac81011d6658146f8875521b613fc31792fd07b20c7c19b807f0a7e5b5471b84d920823f147b2504196162c4457c944d161d3f1653f8e3f1f8a2c7459a88d526e93f16a8396b90f42497271fcb0116062bfc8208aa29be31694a7693a09257512c3258dd489370984024862f25fa126c4ad881d103e2e7c49595e72c0926462d28990973f191c3259604850321b43848261132216ac97e951d10120a041888a0f0406295e19b83d885031c2471f82810d912646407883b86224e822b6c0e323e237c441d8991066215b43db82df05ca0f641f18a568adb038c8f88df1132220ec5cf82dd1f8a527ca0e95b70ada1804b254fc5a7923f14317869f22aa0b0403e4b9f810a13f474983e3173e417452bca5716322c2459e91db1695295ea0e95b70ada12dcb25964f14ad2e7e74991550b562e7a749c33118de0f640a0814723ae57d25cfc86d101e0c149d04991907637c407191f11d261e343db8991173d4ebe1f18bab9756212282ec2890c5e4174ad6943b028e51f282ec7770902135c0a093af28f93a4e41d8df101c647c443695fb2916106c16e8b9f2b1e50f43fe8e932b6e15b4a0e93f127ea54943ae8179158d3a4e04284fd0102553c50b874b288e01f433e881d028e0b041f1905d16222b9c55e89831d25417682e9449017602e4074947f1c0e4f92ac7cb9f08364d6c3aa82112b6e4fd42b6548babf620ec04284fd1be2038c8f89559291650f4a3e8b9f2b6e15b4a0e93f11366563ca9253f19732368c8ea93f0a91721b49d0827b060a203417391411d9e08a29faca7f17a612dc9fa9525137e26cc5b8891b108d51f62728a1700f94aae0a094c6907737c48f880e32bf620ec19892ab29161144aac862f0c624554a3e94b0a9171fb405a808309fa1f6c7e2862f142e455403d8df927414aae07191f11be220ecb0792ab0b561694afc8451001e484c009801126863b5c90a93570da6109ca458996abf34554198814507be18c49d091d705061d14afa52ab866221b495584512ab257e4406862f0c624e84ac4c2b729614aae4368743028a0cc4955483b81c6583cafd886d107656243fa874308a157ce31880930cf5562641d80e32c1e21b422881870cf637c48f880e32c1e57ec5cf883b08a2061c0c881450106106c02485ab0ffa18c49d095f30e8a56dc2b6941d01ca12dc09193f52a0e26cc4df9588abe70a0c3a5867d103a4fdc1ef80bb07c6512457395f11579512682e944928ff18045745449abe24f963008abe97a72c745768bd31585417657d8ae515762f4e2d989509077038c8f88df12c1e20ec3c69491173e57cc3da8991ab6e15b4a0e91d512be2fcc3008e229077038c8f88df12ab22e7c5e9883b062a0acc15895f9054e0c7c19b8cd507ba56dc2b68991283a12dc3ae93f51f6326cca944bcbad0a109cb674b9f968a2c645848af7167a2b3455a83f72a5e0c847d8483b973e169441d4b9faab221b44068755042256dc2b690db298e13fc1ec83dd063e0cdc4c8ca7f0c4238dc5cf96d509b226445e593e523aa12dc4af90a317e641742d98d6b163d2f2e8dc83f72c192646b3096850f4251244c8960c973f15bc909801328fe485227fcb9f1796006400884ff2da92f4e6f891f101c6583c43695e7286a56dc2b68bd3075e20b25e9d5e7028a21b40d28197274203a428d90bd105a18ac18f83710a5a2f4cb0d94372c2e0da2b0dcbd32372)) (q (ReplayFast.packedGroup 6 0x26cc6c78975155d0e2e22484471dae508c5df801329c2003c90a934300361d9c92742c98c92215c224838b0b0a57ca140c0e309520b2414044a981c619241188a0b0892111c43188571f660f4c8c5858b079618bc31893a10b9a298a1e9c3a517d90a060718649050208c21e5c62b028e0f4c4c9882087171124223841b149e2efc6d0934314ee291a140c6491416111c87d886310ae20a438886bf04560a049d0838b103651440fb94188717162c900862b028e264c8f442818892111c20d8a4f28463684009800f242a15bc5cf801a8423160433d41d591da2c020e8c78d237106de4d98b7281c7038c3228231036e21c479894f32b9a54220dbc0e30c8a08c42e285f90bee07440db8331104212a40ea84ed18ee08441c592252866537414085350daa55121c5c33110423bb49fd9626842320846708e35266d07563228231066217142fb91ab0c5e18c49d0862b22aa051cafa81f50079074632285c50bf217dc43692cb105220b48d587090e2e4e843158bc329e6046433d85a50ffa20148be96b3104106de0718645046217142fc85f7036e0ef4935821109da13a41e587d1071600f419b882103aa07449e184c5083603fc6c9883b2449131619b84c507b20f841589500879703a42e28fe72c4e55bcaac8339028e03e493a94890642106c716836907c6242464e91f32bfa52e2108c0e30c8a08c42e285f709b206dc1088ed907962d14a218b3c879726542a9421181c6191411885c50bee46ac315814727422f0c0db83bd09b23f9cb13898d170e1d4c3aa878d04222d14584925d167908464ca9568836f171432285f7240206dcade84e92a1257ac01e41b78b8a480432285f709b217e48d586312742408c31581472d9a1b0c24e89cd0e2248944d5855281c7208c0db80e304220f2c82690d88797084443880e31d1a0f2c198898b08060e7ca2b933b0a32123c1ac91d7035e3f7c1ef44e790e23a347a18d5e8797038c10888711d1a0f2c1dc882d07560ef4b0494d2879708444388f4901c5084607192cb04220f2c273841b0fda15b4912943329ba335c14089c12a8a3834ab080771cda2ac22b6c21109ce1fb41e580e30ada3c0c31791550f0e298c15682c08adb1c3c198856d10361a5c99b920917ca051c6ae8409040238b47e547ed92561fb431791550f1601846fc95888fdb24ac19888c10d421a7cb13814727f6191c32589c51d1e0b749b58e2c89cf0f2c10884e71d261b4e31791548a6b4e6414044e78796084407184e70a6915b636486c703f2080426492948a7f1a1c39a45358e1e0cc49048be50a6a00542e68147217a357229ac331266e208461281f92639139e29a86d28797084463b80e284230ee407182110836252427383cb0a7e20eca69453f81c6084427383cb1292106c1dc83bd29a6125c2d9856d18122f4c3f68faf1f1a2dc419083f7136622a46d388b3240a14fc33f81e715592f4e3aa94130cfa2f4c140876712a22b22604c3b929a6106c2288083028a06443ec93a1050630243f68faf1f1a17a47034c098eaa1d2c33e881d27ee2f4c1ef80bb05021d9c1f195f11591139e4a4821108362db4273943705020fdc9328ac89293084420d8949178224ac2a94bc1968a2d3c57b8acd156a2e7e1fb82f7042e27b2495c69312552e5e10b8d609293038c108841b079625242a98b6d96322c9c57b8acd153629de1fb8b9c8aa7335c4de8c490aa525e671682c1066e01f24a4c693042224ae23388c192924e821e5c043075a4c7c2288085079520ee76c94dd0fdb211c4de89c11892383441b943705020fdc6498ac88503556c577421184220a041de96092061139e24b83bd2bfa26545ce8ac927ba2b12140c2810102021410883b901c60ef41e594d3132a125c2d9856d0c7a139c3f6456d932a063c4df94d51b4e14fc3b3807717562bbc1fb8ac48a7f2bb459a8c591585139e144955909ce3b541ec9627103a1514700875309ff1d543c6897a89cf556414493a12282146c5c384fe87971c6c0218da5075a50bc8b4428184220ee407188c1077a0a0438d822b29a657f44ca84970ada335c76c943329ba2704a6a95251c1a4654649428181c6230410882810fa220ec4e295590796589c19b84e707b209fc9d044e79db229fc1f184e71f3e22f456644e7a9ba26548dc43cb8b42139c29f8fce850323041088281138a150caac83cb2c4e3b5474892ab22b10f2e2a182110d3e0f2c31793a10be254ac18f8755105e0dc48af84972bfa26547208834918308441dc80e3077a364c11594d3132a125c2d9856d0fdb29fc76c94dd19ae26fc4e094d5116638341908c928adb0c6c14089c52ab21fb419b8ed505161a842b681d68fdb16843239627040e139c34f8b9707964e843c682830576211c3aa8cfe89ff3f9c03e421181c61c3c108892b008a20a427f80850ce645a227fc92b0422038c38784ff045623049ed95590fd913fe10884fe92570844071870f1256020408189790b9a0ce40a380b914af5434716497992f21a5434b807c92f30204042897900fa087c0f993a492f313044e693a09257038c108870f09fe23049ed9559132624ac4bc81f31e06256c3658ecf0992506403349938d2a1a5c03f49799ca224aa4adcf03298d24ae5b684c100fd2306387883b8c960514aac8101032e19dc41444ff850220ec9ed42818c96) (q (ReplayFast.packedGroup 6 0x12a4042945105020f2c37b8783016a29dcb3481470c56162c62043cba8a20214071838b092a18ac31793a1028e4bf403f84f509561bac2c286c309ae0f2c9e88bb08d873d0c43885291d1a0112140c0e30396514425486c30dee1e0c05a8a7705011fb628c8af68d87038c0e59451234a0214041838b092a18ac31793a1028e26bc03f899509ea12ac3758585044e1bac3c6820d020a20846e2831f0aa6011c26b81fd0d921d54159883504da26cc1b88da70d865924593899315d11b0e6ad8b0a8aa714a4126882e8a332d3c6c78ab489531f14af741cb81c62ffc0e543cf85061de43a541cb81c6072c1e780190d861714254887118a620a437b870309f61464008967728ae539c2a94519866e006400a8081087e1f5c28c44a98d8617141e783370032072c07184a90e0613ec3f685532cee02040a287d72ca20f7a2a9c337038a071c2a986f28fdb1b0c2e283cf0032038c254870309f6072c37b8ed90e0a0cdc00a83e30fda59dc04087d70a321bcc20d820d28d620dc4d98b991b4e1b4c6058fad0c3a25240d896bc8fdb0ad49d044a9879e0cdc0e580e309521fb4b3b8081028a1f5c1ef81cd0dd91fb619b81c5038e1bb42a9cbbb07b112a607183cf039620bc25486d31db20f8c1b883370fda539cb3b80810fae154c376841b041a302c41b8fad136626dc6d38891129230945a74949931a1e4486b8af28fdb0cdc11080c10fae0b647878bbb04b24ffa254c019002a038c254895b29ca1b22361cce3079d0f5e8bb8948879f072c0718c090396038c6af86f70f061c148d28745040e26541e793a1294e1014a5181450d850f3e07181cb1abe1c1437b91a5040e1e0c76c8703079e208436183d7274220d415d89b705d222443f692df15922bcc558837b224d1fb641a89ad184626d470689b317321f8c30e96bd0fda51ac25b8a3f16111b0e3a296690e0a1bdc8d282070f0618ac25293a10d8609eca9b83dc879f038c8d281cb0dee3b64381870507c620841e7862b0a5a20e44d989b5135a2e6470689711846348c60592df0fc650b45ea96851695357e0e580e317a623048d2874526ce00f424e84a509d618bc31893a1055618ac0728081178636944e687831abe21c4a5392fd2646081a6afc7831db2038c37682d90f1a4e8413d8bd3234a357c1ec82bb063e076410393bf1b8a011c13583711be250dc41a89b3173222a462583f715922af45639039157537c68af8839237226cc4548427189537161d692029abf02046af4da584f602048d282d504463d543c182070576357e91d88209a471874b5e87ed28d612dc5848b6d960a28fe3c88b028fdb527c42194ba8c3b3e2459e41cb81c61fb400a80190c3a1c0c9f585c509f6072c00887c72ae5072e07187ed0c3a4fac2e287030dee1c14691828b066e006400a8145087e0f7c1f192fb0f1a1b946f881d7228210240e5461d81c61fb4691828b066e28fc2e28bc3087e05141ef83e31b4a1e3430e8b6d2282502c8aa4b6d81c62f0c0c381910836006400a8df1105e0dc45b68c0b98162b346e28ac29817302c6e28b4f15ee357c55a4dc5908e26f4a6a8c491d31302e5768b3d19ee2aaa5b6c2211816075c0ec8b6d108e26fc4de88a9189220dc6e28e549be3061c0c8841b01c601040248df127fa048a6f8cb6d108e26f4a6a8c49106e1d9c5878b1d15862e74548461d88ce18748ac4da58c3a2f7a691d5e70ff928fe67187ed81c61fb43818a3f0b9617342e2965a9277172c2e6807b127624fca2385c50092348c4d18d8b9baa5812691c76702e60bdc5278e9707c63a4a51fc0e30fda1c0c37b87050c5e4e848d280611a4636940728a3f1b161f1c9aa92552c0936966fc800f228227626c5ca3f0f1a1f1c5279213002615bc6cf8173003528fe69c8545147d1fb6071862f2742362c5e195590fda2e7c3be854500261f1c51f4d8b81c62f4c691cd232d0201ea6afc76722051d160a387449abb1ba4405496180c6258267bd137108d338e19b8bc701c5332e13f83de9883161c09a4745ac321d12612caf71ea22ad2604c5cb0b9a59a25e9c5cb0b9a2e7a5e1c231194e297c3764bbb85ca1f5a04dc7330136211a5cfc03b007a1bba5b5c4ef258529de27a8b6a94c7004c00883d0938b13e42fb49ab8d361a741e84995a6ce17da4c9cfc71ac526365638af1168e5a1455782f713d925267c78b0292570c8456148ed8c1e2a6a3f6d5592bce27640098011007a1fb2460c6ef0dd60b8c3eb483b8e0a088c37747fd89ca1f1c00847eda6c255ca36ac4eb256d1b0e3eb81348d7f2c5458c856d8f222c4a2a9c6ed044a0734b4192f08a331bccab981cd2d051316a418ae684631bbc8b286ea80831c1427d8041046112a637b8691263a07e4b3444958b16161c375438b8dda163c3774281a8b62082118c4fb00761bba071c0e30c9208c4505844910c6215c52f878d21f60a04414882d0e1e1c6c38a82c90b421f2433d87830c6202d4049811f0a450b2622484472846368400994e1001e48542b7801b0cfe1d9c87a428181c61924118886310ae1e345058449088e3ecc14082c91d024f4c67b8fbd1dae508c00994e1001e485424a89968593038c32482310502218c42b878d141643ec7d98eeb05920e2c3e48a7f1db258343178631274254f45dd94b103b207ec2548b991b461abc71b44a99312) (ReplayFast.packedGroup 6 0x4844301921b95aa4b5c574521195a64b5c57352038346559a0a4c00f2bc648fc00781490a9147c63c0880aa3d317140c8818d200e306a531c00f14c547764349584a3b7073411351d5a43207141164dd186f22afa006c32315ea4c946e88e5d083a1a04347800ca32f1a7451551958d2218b48d28be103f22f4a8c5d2d715e145e60ff83a106ad457e3018a24a207440c57851438d3a08841c5513b960e12dc59d4ec58c563b142fb51398d224a62881cae520722bb287ecad120722b6287dc0431bcd436600b869b0de6172c252923ea11f1a44981505d8dee1a441184417a222574c4914165890e123497e88d70572059420b41e5896607948bb4bb78b76205c1bf8bb7278d41060c8885ea0630204042884f0d322f0a1e3cae1078e2bd2803cec50c553fb602182669f9f293481b8a489f97010c8b44fc58ece2ac27ded14125c90ece1d982649edf4c945a98aca9ecb1c4c9884f3386f20e145414f2d866a0d6277dc1fd04c93b3e37c869113993b162c384a52bc53ace3ea818d10bd3aa61d38ea88293018c29c807b02913a5e0fc91429d272b241f68ade9d0313ac2554e6f8d361a7403e4e55958e39ec5644e5188861f2c42e4e419a0e523271fc2011edd38666248c9d1c3138de577871d15b538ce80f802b250d2ede2128bb6878f1fcc6b783c71565388e18781fb04d93866aab8df717f1380634b81f70d9137e606e835e974b0e8497146598cb22e926f8cccb0bf12686348849513421b1c78193289b8b0c3424282430575369634d869d00f5368676c8c490e9a51147328bd52b65367e57291111545362e34d8a77002505de34d81769abf068c7194d5b96921d7459d4d2384464dfa671c4eb0a41332e6ec85492bc6018c91c4c8b86620ec420482a907bd31c62528ee0974b1f345d24bcf8f722f3a620c32107ee401c5b84c0b8d264a9a5acd4790896329c90f407581ba0e9403a83a516b202d44174c099d8a24225edcc77008e55e25dfc76718e12dae1d195a094af0da46459362947f2bbc5438ae915ca27d4550465d8cba32b24fac4df042e0e0407791011ad5197e432865f227126ae49d84950c55268e3e3913a932f13ec118420397c23d541018065099d154e1c584ef0b42154a4cacab715a653d456749938f22524a4c6c495094a08c23a0c0e30e8202d24c0cf1f15bd040e07381030892282a081c0e701c6040c37e88612d2e4f4c3dc92f08207040c0738441141525e61d28a2692cb111c9804625888e4a7a30fd42d08b905de3e684f50dd5040e07380e3297a218c3248a0b10ae32b4223878d28462efc6d08013001e265c00d875902061c1437b87030ade386476b8d8f215640e2081d51701cf038c07386250d361a7434c8103028a06543fe411b8d22206c27895650bf620bc08d80448207038c5ff817701c61894348869d103a206c07386450c8e21c4629861f0e0601246ea810312ca051c9b6800f0172262c52b49658d3a1a6c4c0461f988e05de073864701c6187c38187050c4a207431e8177028e003c71680e701c6189434886990c7a0f8c76c89f482ef1a4434e869b211e4b1400d8999127e05dc4d1462581c6072c6dc86248ffb020403d833913551d165ed80108c4b039c32586248c4f159426b46258396189407380e30c8a191c3a287050dee1c0c31380491b151d163238bc304621ff432389951325189607380e30e8a207c2e585cd0b8a1894b34864712f11d1607193eb01c61d1438286f7234a081c3c181cb01ce191ca5194a727411d1662381cb81ce038c0e586fd12761d145ed864b00211d1607181cb01ce192c37e893b17861d145cf800f0d8625923a2c6fd1276004c3de894910da1d14407493b8b1a164437547418ace58d20e5c1cb01ce038c3a0881f0b961714312893b12f202040ca83e11d2207343eb90fc92f3004414283e117860b9438184fb1e1924ee3a085cd0b96072c071944717a634e403d801b0e0a1bdc381878d08a224ea3a0c0e327d6038c30f86f70e0a46940e580e70e822634313c9d90f8e0a243a986270a8a530c4bc498d8c965b0c0079213149e48442b7801b0f1a367c0b9474181ce038c30f87030dee1c148d2863d0e825114a1b898d15922b345638ab9153a109ca6b498d8e825114a1b8ed916e22b9c57b898d297527d63a0883693573cb41f049958f8e0a243a989650a8a00f24c9c64b2d86003c5cf494985b20b5437647458cda20a23a0c9b3135a2e6461194bb16322d3c5a58b3d20722c22361c2db05be1bb230fc0e7050319a441441cb81ce038c04296790b1a164437587050396477441041cb810a020c40f94510c4a465a073c0e317fe038c0e586990d221a7434d881d10360a044388c5301ce1d144d5807d00f626a49a187d725e21c0c3008ed681cf038c04189c500fe051c9b686310b5e262c1e580492436039c3a0428181c6072c34c86911db21a7434d881b05021d14847807d00f6006c4cc893f13461f5c4fa92f126121c144c38d8f0add0a0607181cb0d3a1a6c041808500fe1144aac41cb81c6072c14086fd10da1eec2d2880f100e0acc9d0428185021b0c4a483370c5e4e8430f92fd1995146e28d93a092931b0c0e58085010625224c6ced9137a39bc62484b716e22b924a4d3a108a2146a361cce3050115b62b68b14895312dc79943cb8b422daa140c0e30396))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xa76006817710d619243e6885f28f219643168867169a2d2458b8a3b28a2266c9d0814700ca19cc80389ab12ea4e348b889b3167614845cc885083cb1964324800d0f9a217c20d862d162e2c944358af510ce2d345a48a79147a0a74559837b05ee146c1968991136626dc5cc889102b226843ac875f03ca3bd228dc6591692219c5a687590c5a2c5c28d868113432cec37c9504932319645a4886712ea2d3228dc5b3248d0a7632c812d8c5a2c5c59287072a09003632c8a3b0c925234096800d23d23242006c659147652340968ec915c20ca43168b49162e2c942d9800d1686094c3439029159625b414e851b15ea2e440d3937919ba1e346d88ab28a370a7432c8a3b291a04b47648ae1065218b458b8b250b662d240068b43205224243248d6f153206949ca9504853b196451d948d025a3b2457083290c5a2c5c59285b3169200345a18687116626cc5a6829d2b3500363168659162e2c942d98a3b291a04b47648ae106522d2432486d110ae216c655878d0f722bd45a683e70eb220dc4d989ad136e26444548da7116622446b7867d0d0200348888a9916762b2c5598ba51c0a207ca71412d94761964a468b4910ce21ac5a68af50eb2146c762812d028a436228dc6591692219c5a687590c5a21ac57a8b17164a16cc28d8ae1231a26cc4d08b430d0e386a4d0c6590a362b84368865910d62bd45a48867169a1d64316918d136e22444d689131366369c45483e7162e2c942d98649001a0ca420e8d6f23de1c7456588b307822a64559812d074219f434087311676264470f81ff13424324315451b8c5a196458b8b250b66146c51d8659291a1124433864927ad146e32c862d147652344338b4d169225d44da89711366192422481450eb221ac57a8b1710be1e344c8851b16761a045ee88b304de0c7c1f04991936a38344d98b991b1e2acc37d87071676214681c8b068cb3192432c8e3124762144960885690a33acc71886490cb248ec32e81531372264442889b90cb248ec32e8b1f0d0e18b458580830a3e318497a8aa69373196491d865d10a22c7c7188ad50c92054c3168ae907ce4f4c591851f0eb226e473d93a1202e3a144d98dcf154e0ba46d1837103f63a945c448519c62192432c923b0cba054c6c1885113231efc4c848519b06196491d865d1c6228ec73b86030d0e192432e81530c5e18b458a87590f1e462c63088d7154a0e6c3188067061a07ec7b9885104c9360e71886490cb248ec3168d83243548ee32c8a3b0c9248ec2e28c9123d2298a97dc63127424b160fe8be2829319240098011029148ee51d923b258a4b969a18cab15d14b163168a3b2557180c74e8cab15cd48ee718923b249f4b5c56a523b9c62180c31692649c6319647648e31246353146484e319c623ace31688929c6328ec31686591c623b2495593d31f6d38c6324862d246244d43ee95e52475196651d864910ce493c2e28ec50cb238c475985c50c9218b45b7943e9c63219c5a3862d16263b142e2886b0c92051c0a28a6325322cfc8cf86b70b1e13cc276803d104a3ae4581899f133a106c64b8b7b0bf238c40748b372a9a393c5634659a49e28ec9628ec50b8a219c32486591d673acc531864929de3c9232ccec50b8a21ac324865914c6062c64c52c5a49e3b142e2886b14761924316814514c6467c276895d249e192451d85c51d8a0514531919f09da219c316923120914b0e3b68834a573068423152ab8c5a529294cc4f9233d146e32488671342146c3154df185ee084c7f284629477192451d8ffd253e18b46f89299162e2d245928b4304a62b842d9868715960ca445789ad25562d343e08856a5570ca43ac912b1cf6463455983e315ea0c1c1cd8443090d4a7e9be8c90a53318b43248a3b1be23ff40a99299253e4aac49a9068a557486c3e0885d05ae203c2d69454a53f2c2c58a87c110ba0b5c303880f0b5a2be294cca3b0c9218b46f887dd2436110c42d518b95a62af47508dcb23cd3ff63e788569be328ec324844710b528ee433886b1ffa37c45a48b4d15ea1d64762812d1476436638e8ae094773ff46f88867169a2d24324862512ea2d0c4d98da314753b162e286491d8938de6d18dc89be33ff4435886721b237c493a8e3723162b7293acadf15e60ca41bf9275121235b494ac0e9193149d662495d69c6f1d6471b94f112da28ea71bc5c50c9238dc0969007233d499696b8ad29be317140428649299a37c292ed4f9156d49563489390a1b33ff42e2886b0c92111c3128eb90f1a467c26c90d915e21adc59f8825133e3084624867d234a354456350d990ce21ac32486251ffa111c8cf84d91d721e3486c8af316821a1c610c6d71842346a86ccffd233e136486c923fac2a372286cc86b0c9218949188aee93731d644dc899f1892555caef8e7a9ffb4364316886b10ce493c58b8b49164a2d0c5a68af50b661a1c3ac923f1ffa2b8291fd0d9249e2d0c5a48867169a1a1c4358af50c5a2c5c324923f12ea4ae44d98f7b06421b4c565523f96861a1c18f83311ef62b2c4d99658a43748fc90d524f90d6219c9278b23164248c4574524f90ce18b4435923f8c0648ee5898ae7162a48c63ac90e986fe373a86cc62d10d6219c04080850c9218943e7929f05c243648478ed9243e2c5c5a48b2515c22bd459d85b30652463434090e8a43f) (ReplayFast.packedGroup 6 0x2f2232cc3e50c93336407143e587522ccc0738f9d15ee0e8c5668b19075a2a6c57183e5173a2c9c566832115ee2a6c58c80e715c60f946a788fb16f64a54924451b82062cca270c6910dee0e2c847446b9dee33ecaf643d181c62b5a1e3c81f0c9e38e21dfcc37243a17da17ac3f7084e35440bc9133136d09de22a833d2bd9094e0068ad68363260c7d141778f921f0c26941718d263dd4366820103f24abc2ae806682a755fc9a5414986fe409a07ec00d275903ae58c81b11679029689d8b16801b0294006864910c6215c31680e30cba3ff4a5e81030cbe34fc0a4916510361bbc84987032c090296052951700190296006862d0c92218c07180a510ae1e34a5e8bcf1f661c1437b87031db203ac07e8b4728022ce40a98b0481fb18b400680e3297a040c3248bcf10c6215c3c68a0b1ffa439c05287050dee03ac76c87030da203f42d8812d15e23d7457281538d02513a096d18d202e26cc5578aab15462e6481c40fd8c5a003407194bd020619245e7886310ae1e3438286f701d63b64381862b0a5a3684aec8987136626d43f18b9912e250b48819161202e2aba075cec716290296006862d01c6040c3248bcf10c6215c3c68ad3297a2b7456f875910522b7c38286f70e06319485590fc801b192400680a5010602143e4817708d6217a052c0fd01d619240068a7304ee2c943168b17077e215c42d8af50f961ecca46844915c2054c1298acb014a55d2075c0fd01d62b844358af5065205c4a46812d19324a0407480fb121235b40ddc37d153104b643380fd01d621ac09695750c92054c0b8948d15c22bd43168b17001a2c941298acb014a217c9408187121235bc1e38a99164a06eca0b40a582de0f9c5a6878d07a22cec17a80a487a3119c160c693216502965a18b4d14f228f44ff8b3b0ece0292096c17101d621ac0068649109e490464c80fd01d62b844358af510ce2d34006841d0f864a0449191ef156624240b88649109e439ca6c8699291a2c946b78a99025a1bb4106822121ae2f4c69c8acb066a4fe2096c0fd025905c607e80eb15c20ca44358af50c5a219c5a6800d0c9202043e5885f2502242449191ef156605c40a982c1193203a46b6837106fa2d6454c80431e490b065708af5162e2c941298d6f15962a641e38b590377010ca82417181fa03ac570886b15ea219c5a6800d0c5a0ca420e87cb2502248c8f78ab30c92217c0408ca7057a0f9c58b8a3d13fe1ca434c903126fe504c3838b3b22761d5438e8837136626b45cc8e4312261ad435683c10376204c34182970bb623bc04e888281d703f400680eb1c8103f6006864901fa48b400680fd02e2192413b862d2a323eda14ec7791cf220220b8c00d01fa05c20dfc2010d9105c6316817104ee06fc14e922b25564b9213bc6490b8a324494f8a63032232620dfc17108aa18b414e40fd801a03f4435808502ee020c22581be82ef150c3e4864917be51449d0862b2b0234b207ec62d10d6219c006817102ee09dc316864910d605c40a9829d0b8a32646ec854501d20b045678aef065203f484087cb1d72106c65382d72a262a84640837116a64c64135826501f207c401b40fd8b8a192407d80fd283e4c641e8899f189237d46f78ab91c9e2bb2160c62d10d605c414e8c9901d20dfc16083291ada0c6e9408908858318b44358171053a3264074926506fe17144eb8a5115b620944cf89a5133a269c64b8c4917722dec44882c1063e0c8419592c323420c6c1b69287042e4d3c6368ce124f10c6e40a841b06ca35d475c42c186fe03a41b4841b1d721f2c95680fb28290a76394902724ca0a7419495c8853b0dfc41289a7112226745bd899f11960a741f3841d1c6639746b6943907820f0c0de809f057d0a76ae4926484ef2c5493a906882ef00340bb886b02e219242e2862d16de25742e286991cb61924427841b0d321f0c13b95d31a3909de31686490b8a2dbc98d41778c5a0034435817102ee409a0f2c6fb216505de0bb8603249d05de316921082e318b40758baf1a0e3a740099081001e00f460d945e801b05dc006865902e24f4c5a64171801a05dc04192310c5a196458b8b250b6600340bb865d16921d645a1868702e22b84194924682e319640bb864902e244d457a41718cb227fc3168b17169200340bb865d164a2d0c0b8832b065a0ee451e8277001a05dc32c8b490cba0ee45928b4314f228f44ff81e482ef05dc32c8b4910ce2d34006919f2532136491f8b4282ef19644338b4d169205dc5a1878f0eb221ac57a829d22de2aca14ec65913fe18b458b8b49001a219c5a68b2502ee2d0c0b8832115960ca4570832b065a0c7c3c787590ad628f414e89b3136a2e646d189711dfa14fc137831b167607fc369862d05824f2a13bc7590f1e26d44b8853f1c1a26cc6d18c030f4a466c13b431ba46a300c794912c853b19644ff8a790c5a2c5c5a48867169a21ac57a8b2502ee2d0c0b8832906560cb451e81e59cf64b0c8d083f91136239c43b84e10f1e1d646e4896d1b461d344c4853f14d656e20b8c6870b661d64923415182e205447f241778c9200343e6885f0cb2219c4358083147651e40f28177053a1a748a18d290dda0c6c10681c5039a146c1908acb232a1e0c31790ef22aa0aea28dc65910d62bd4559837b0c9200343e6885f08360d9c4848c491321)) (q (ReplayFast.packedGroup 6 0x21dc816829a86330acc18c49a9854e099a49fc5ad0e3214a22b7c217108e35844df8815235906c61918a22807b2f943878ea5105100de19081b080370dcc190846c8027079c4a5400f9d3a003a008c00d14cd003e74d80110026003c01b89a91d1e4d0c30086051dae291c00d924512f23afa00dc011001e004c01b803d1d3626a474793430c023b5c75c801b0c0a291c1b883ab074a0eb49098a4f0ade0c8417b8ec50e1e1c0c49f921503ce085c33f823716c6237a762ce9b0022004c00789a91d1e4d0c3028a47075a00dc01e86011dae48847198ebf81c6299a75cc71521953a96413866d0a513a3e009800f00223a3a74dce9b236a3a92759c0db0356048a74dc011001e004c74d8ea5a91a004400780132686180c4d48e9d8c5a299a747d1752d9939e63be92928c3318642554c51a6aa314273bc2b104cd16362c684ed29e539762b285e082db05b431d44a189e24884ab2801909423b843778b6f05c600224cdc043074203ec07c899b007900e607d80f90e8a00e22fac5f5032608c272dd33b090928ee199850326ce28ea720c4f11b6a3fe42c288c09c734b1c78d4e338d223cec718d2b50ddd387e0ff86c5008a14aa70dcf9b1f5603ec9a94df58cf637760b380929bb3226c844842306420cac1b68213269d37164388e8c9b4b45040b6869f0aca127ca6880669b43131c8a086cc9b0729940068a7c82e316f45d68e4f234a3a6c26381709297429c4a54d758ece51a26b6cf3b09ee3f7434886f71df2071412182029abb00345754d3f9dfe34e60068bce9a5b1a648d24d1d8d3a3694737807f25e1341e34d849d1e0129ae7cf800d14d532061ef83d9031a3a3a60dc41b07b2300e7ce90132aa92f4e6d389bf2ba12f3e594875d165929ae5358b0c97932c6c5d7cafd0c122a3a5ced0131e3d2e46ae889bf1b4e0db4938955496f31dac5e8808325752d6610b84dd0f321b72539d1f52b0e043251dc1930bed287e57b91a7159927c64908c23124a369c77b8f592b0526e696f8af31ab22b22476c8471107109c57547d1aaba019a3b5c5bd20862fa2070c5bd0bc20384053801717d256ec2fd45a9963216a43068b508ed31da43b545a99732220c58c860f15361f442d48af7168a1bf47a148838a0a03ac59e8b4f0ece3dac55a88018cb22cca3e8c3f716322cf44548b9911da570455a838703ce42945f845a98da216760718b328b0708348e24561968a085c8e2454b83ce1d9c85345258e061c3c5a28b3d03ce31b228bc8a91632353c19184978a362b8a23ec4db09ba2da2236c3f7143d0c76382882a8553363c6ee8b74841318746bc4121892a1522067c043074e28ec18993a324323c2c0d180cf056e0aa415a931f1b89033e02180f706260e9c9d1921904420c740d180670412033c9b784eb098214942369203091e06440b4812088db200442840cf874e033c441431d80c601942d4820909921e146ae85248227207440f84aa820b0e9c02191d504d503de7578113063a041407d80f901ee158438d80030b06052c1d3804308da145c23e830705c2098c28381f100ce00e425e853b09d2125c255447da102114c276840306620f7c141828b00ce00e425e847c8a2f03ec07c83a70b8e00e40f88513212a114a236c443210213b4330859d245e16242e3846d261a00e218ec1130ac203dc0828713072203ec07c8719074e010c3c1854b0072145c0f8943d063a104c28990810fa2198494247d18fa244fa2cec6610bed152e2c18105072203dc2b0871b00061c4c021801909d2171c24b854b0a4612f446b806703f6141ca9b822c8b070e9c06c857f835225aa2a5d43d095615642bf854a892f04142e384e901f6010c40e84a31d7e148c2c18ca70a0e169c51b4113820a03ec07c83a70086125c28b84e90a46169c1d3811312d606a44cc4113874e03640898a628a2f27c401c81f10a26420427685230b3a235c1ab4497820a03ec07c80f7074e010c24b81130352145c8408999097a00e40f885128a2f021428b8019097a08b428380668a2f27c49764497820a0e442b08713063a0e9c021896b01b2298c25e89aa820b0e9c24b91c901ba4bbc0d185e1020a15944dc4497874e010c24b8b788007003400144978ac21c6c389871901ee0e9c02181a3032625ac06c8a730a2e4a141de94410c06125a539c19114c629ccab784bd0b4e148a539c19114c61c4c00c89aa94d716cc58d49ab8b4e16bc291456181ee0e9c0218561010603ec0d190c3239226ac00c922293570e9c2b081a312d6036407d80f70086020c8b48d3703f6169c0334561874e15840d7896a8ac303dc1d3804301ba034406c8113133655bc2b0852709d204124cdc01903e2421c68c8011020a13b49104561aade12f446b8067061a26aa07bc3a700861c1c9cf8a3b01ee4204277899b0a52149c06e80d12ade161426095651952041207bc707074e010c9cf80f70322068c03d896b09d6036429485270ac2298e46b895300cd28ee111830704d5282e12086ee93730cd45d049ab934208b413549a1810a0204183826b194e12124cdc3a7008625ac2948527035215844ccc8d72712019a24bc497164d264600b8104910703dc0d18ede90a31a4437c86c6909f16142c8867a8f87018495947a58b82170c4cc475fa8122cca369c609164d197e18a82d305ae0f6232ec37b042e) (ReplayFast.packedGroup 6 0x171c2e4807b04b2073437c81f91cce4d7c7ee86c906e201143c687550a5216543f890b703710736755834f04ba029c12c85c90b8e01ec2e2881b048a1c1c12681cd0bfa345c31e86512ae61e3478a8208839b3aac1a7825d014e096440d85c70b9201ec12286ff0372093438380450b8a09540e686e501fe3c5404189ab09aa151c29187530b2a3b6485b83b70c221afa1dbca9b0f222a5212ac0a71d560d3c12e82591036171c2e4807b048a1bfc12687070de603fc3c6804500f6097404180810322062c3eb8f1513563a4426a85230b2a20944ce8c231af209543b390b6849b09741a78eab014e206c2e385c900f6091438380450dfe096440f864f191a09344f486f30f1a4cd46558f15076e26ac8bf84d51db2071c29193c30b2a2f0c85b8a9684b31714598424d8dca410407f4245a4421bbc1108044814f3aac1a785fb0bee064c32280a701fd0826412899d18462a3c30888451631029e0538b30815f16bc12240a784ba02bc3838eab069e17ec78a85f70326005c0538a17066a20944cf8c49041217ec02285f70326005c0538335002a282c1ae820500ca1354122c6670a4508262fb85fb0326282c1f188210d325112057c34f1d5609742fb85fb0326005c0538a17015e0cd4505863d0462488433e8699008a09340ec8259048a0d6499c8591266a003c5dd82df07c20f8c76c8209137a3124a22424d802e0d3c755825d0bee17ec0c98a0b244201141188699014e285c05783350c7a45fc1ae956d049a0f8c99c8591266a003c5dd82df07c2300c76c8a3b16622f0e308921094772eac54d4a1794161bfc816823124421bc4022824d048a4e3a505c6910df208c239dc2b7040908c649d82308dd31bec50b44f5947630f2217c81f20950d3e75584f104bb403c54c907d162d09562178b4e84a31a6404287c52305092e9b384f9001e100c21f814318dd091e3068afc80770e6c12a80d1007601ec199930c807700ec12a84a7048e0d3c5cd424780762f0c7ba839b048e1b8c3748265061a3bba123c39b0076095434c82470dda0d5c25284f500321a641cd83310ea6284c7848d8720d20c1c8d142478076129400c822323c60cc4784403b84aa03440b280f717863dd4a5986990736092c3e282470de6088401d854102260d5a125c6990736097437586f304460944125931f001d09760b280f717863dd4a59873b0f8e003c34c839b04ba0d5c40f81132a1d09760d186990736282c242825d0dde091498f425d84ba4c7a505c2571415297e21f83d884ab06bc1cd8bc31332157c1af8f752592059407b94b314be09540954a5f87363cb452f42478dd6091c3794a5f873612146138a5f06b1361e95482dd1abf10fc0074a5f80f61a64198811325521d4c52f819102492f0e0318061081e03649d4878a8497088c1258d5f001d09066c38bc3090e0c1c1208e058dda0e2c3eb4bc3830e53ac5e14d87891e122412091450dd9347e1c28a9a987b207c19993670bf52e862e685cb00f50826104959716a22a6c1c28d86973f065461e4a178d224b8a0b2c1650ad2130a3f7c79116991f46380831304c9130e1cd8f1711ae1f420b2c39b103a0ccc19a84c3173e40340b284c70ace436c4cc80dd069e347a0b2c5690986403470287830626436c19a8333103a2e7c40f839b11ae266403380dd1c46011c2758e810dd626343f781648987285c38386fb0ace134438087832226130c5d086e501ba011c2834a178ad2285a834c6fb0e021e0c1cd86e70dc6098c1839116942f1bec380878311ae1c14383833506660e6c5d080df01ba019c023830d0a0e088c373803b142e044c2a09069001d0596247818702c941a60d38485032a38249518b30a01b2e841a78333103e037c06e80d70d320e6c5cf8d1f201a019c186826d008e13ac740873b0dd5347e2b384bf00ce011c68f500d8d32268c40f80650abe445c2558e810dd2011c1344ba18d3240344d1856907364b24a5b8ba10f161ec488b500d8df61c041cd92c91ddd15663d886990eee202c2ac8748973b2e74806918ca0871ddc2d58806a0634bf421f848aa05b1ef43dd800e9c4f085c6a04c5798ae150c0b087c50d32389c50995d51ddd3c1e2778f06a02b1a6483d5013801a2cba803c86b225d0ece7f683b28947128c00c80650ace4aba7fcc32915a93ac63c68eb09fcb219c327885c9f67308c5bd8ef30bda3d0249fc043127d266e274899a9bcf0e84021871303fe2e948438de71a620cd42608b9e8cc7198c330800e9c331c4424983a315720dc418f881f103a545c57b8fe515d23ecc5678c031c3230ea7d9d5171f653f9624983a30e22545c57b91ed150e0dc40778fb315720c7c40e8acf2b0638644844fb395d618b40734f9f806200cc8e24f9d8dfa1c145194c67874e319a794ccab10c648ac792c00f0ca648b2785c65101fd3c063878be509963d248a386730a553b7e3ef84649daf183c57e4ec98c1e2b42763d47910b2164442d4ec5810a114257dc84b15f31e5c597407f810a151a03ec331029638b42288c6e80f701fc03e807b001d2a2657d8a890c0a2be275fcb451d4b00345954e9d8c9e4a7a747c76507fa20da533c7631069293e9618b8c948f0e0c10b920a9447331c3d585790db90a6e4ce8b7b042e0e0c4d28bb90db220541b5836702fa1a2436e901511c6181c07780f121aa))) (q (q (ReplayFast.packedGroup 6 0x206c190891f0f2e28cc4ea8aa1159e085c1ba912b1ac22bc420d8e911daa057c4b086b9298e402c6d449d586420dcc2138d61042e2aa248fc7dd1e122ad457b92252c0e0dd42a5828b167a41044ea858d0ca2247a0dbc7dd0da23e042e4886324d644dc5848af70b5206dc59e51378fba1b446d48797195f109c98a49eda34617144f68c3d165527b68df85c51582171455491a3242641ac2e28caf1656171457591a3020e16f421382f706ea0c842f183f70a9644dc89391e913da31cc423892503b200cc3c688e11152369c77c9037068a448c79780c3161d32be2e2932f195e2cca909c5c524232ffc5954caf97fe545c327886317da4514657811925a90bd6190838705e947a619084271945315e7628c568a970e1c5b983f70a9626ca8dfd077234534be1d48cd88b931c448cf418590e2311c2de85c50b9217f48df81850cf616ac402816d1a5d247e2e285c91e1246b448f8e9125d23b528f1cf09103e206c66b884705161e3462b8ec51cfd004e7c38fad07ee004a049c0931bbb377442751d5940e024a8dad5fd153527562e285c90b8e3c2440f881b051645643a5858d2356151c3ec82e513aa17f2049d2d502ce024a330c66124f946b6784828718ad468e2e285bd22d1316e5478b2b161a2bf45608c5b15514546564915115853b3643285c91e1232ac766864f260a46fc9b84e878b8e006400b84e90bee17ec0c98e86a33f1a5c9c5519b9f8e522455c4bdb8e2247845ed4c05844230124d8d19b0fae020c4d8519ba6ee5b1219ac33526ce38c28cacf1f15ad27d64fa8abea317107467d5187902e204c57e8aa9151e27d459550e3a1c62c626b5c90d1772238c4848c970cfe085c6b581e7276a142460b41b195fe2aec5688aa315ca06c4580518395d6108456b5175955e2a8c9f78aa6817302e403d5171888a122a8b7cae306462b328b4cb0d1dae2a3a2c8c2e305aa202212ac70309e22dbc2c88254a2a32aec81c8abca28b218c32788570dc617f20b3c16725a944fe222800ea26706bc439848ea25f003455451178616110c2465113955e1d745555111898e1b320b0c56922820582881cab515622a7c8c38aae9bbf1e446ef4e319c621baa87ec3a12a3d43be3c68b94a1d71e346ff50e7801a2ca286dc1031581436656690d3801a2b02865c4f724a9432600c869721d536263888d88a1870ccc855c33500f5197617b865c81ab035403d45118a224f326e3c6531b8d41f683e8b18a12b173c900508f874a3fea844c49d1c6541f60068b0ca0f73c248d2504b8912123c16b83169b8f19540074339867201ea3afc75f0f4b1df4959475f8d261b240ec875f156a2b8c3d28a9b1e862bdc480c38713b91e9657183ed0d261b240ec875f156a20a43d28c0b16120c8c1c683431202238c4368871169e33ac57b475f8d2617443af86c70d9213340fe8dc700cd1e9657186930b7a1e94593904b23da07cc54d86c90eaa0fb441b882f13660ea46d38d6f15ed412e57185bf067a412c3ba8b4f0eaa2ad4414882f06e221c457b906985ee38e2825c6930d8e1b246f48a0f17f6162c3a54c09967a302419e93b92019410657b83f70eaa1dd47ba8b4f16e226dc4488c2508363b54807c15f1d2130261b88b3d0d2647b41d48a9b18123f9c670833900f6131c363875f8ebe3dd2604caf70d26207c2de87a5164e0a2c0f980ef0d92075c3aa820d07ee30248e2500d8d263f9c6708f550672131c03d4f3d87161bbc79e946d27c51b9600c801526de1b943644fd38f6a1edc0074f659e12243a175c79905d61f82796c67f0d0a087228cc7dd0a322ad42b98078949f24944d992872342293a74cc847137a31245978e9916513b160418ec49e3b3b048578aea9b773c242fc4cf386ea33ca258c87b09622e32679c3211b7633cc5d14f1786620f7a67dc32921a63c7a485d51b13791cee4238cfb2aad163640d874b0b161d420c6c7c5121501f60c6858d066202141448e2d07b20b94848807d06ba0d6439d8c579036171c2e2855f8e961d4c2af85468e7702141988fe7104217ec102873b0d3e4b7403285471e3901f61988e2d05120f648488447010202a40ae8fdf00fa19145f4418d8b1a0cc40c691d705160d7478488210d3e01ecab780a907b6315c00781950bf1315e04184510cc217e20c6c3d907be35e40c69091001e19843e485f90bfa206c2c387528b1b0cc44c58403073e475c1ac83d914be0f7c21e800f015205747ef9091029616f42fd8c570b193c262e485c700f52fde6368cb117ed397640d8dc9a2aa0d4472e4dc78f862c626d9d5810c65361e5828aff00ee2c026bcc3df07b206342284c3d875a33625e1cafd0c022c6a51dcdc91659285e2e78bc682c30f6c6e3816100cd27a61908db293ab018c4b089d507b526ae5a28af7156a398457149a98d2234c4364856722a11fc6145928c8d7f219c93f45f58b86170403d881b09963d920f7c1ef1352558a27ac09504cd0d3e34d84f704b317dc32682558bf617d42fb4209a54652b20e6c0a7039a2a6410485c30b8216f403d902503f22c1c37c8fd28413073454c80a726e62c1c1049024839b029c0e686f9254616f410441cd814e07349b98209254509367de9530848b1b243638201099a019a104c691121e2eb427a41cd8b8617042de807b254607e47e940a79d560d3c12e80a71036) (ReplayFast.packedGroup 6 0x2c8a6c5cedb150e0e045504d7b963e2b5455390b915d1358e34981f91b361394a13822a8fa7218c5d68449088e3c92360cf750fa61b04a7e4d299b3e2b425d6c86310b621643e58dc68fa7545c0b142a9975a3b9c03d416385521a4c0b183311fea1dec845804522aa119c3be8f750eea1d54671907b1a52106c60d8c6f05121f4c09d800f07621b14360921711064f82694cb2f16662cac3cb8847138238345548d8f15d5338e1988693051607e476a94271af10aa60b18331073e338a0b1c4670eea1d540b189310551058e3bd88d7073e1df47ba877521421c44360835f02c621c4825410b9b4e23841c0823b02160daa671d541105d0aa6b038b2b165e2aa456b8aeb0f2e0aa2661c7971655247e247891f091132263498ea31c9e42aa628cae316322a6c55a8acd071a031c8fa4c4b934626c253bc43305da3b0a09fc13f00f527b63cb903e89c3006411284e08ebf1d7c56649d183b2281219cc337067126e62608ce29363003c3e28d28932b0acc0334983a6be4e3248fc2d72675173604b905f0b990926024824919dd1f5e190867f06ea370a10ac21711be24244b689bd046e448c10a8a231cd5196610b8375207918664c190d688b30dec30c40e7a0262d3a04bd013169e417c22c809716462c543008b050cb20cf40738da71b264b7ca6a89b90bd2212232cc97915911166438865881cf2bcc4d99013169e2b245b88755165e039c3eb8adf1db21a6422c47d7a0262d3c07391ed2b4d19667988c0d16721f5c1b883ad074a2bcc56483210cb11f5e7988c0d16722bcc677883315921c1419083730cb31964558473b8882122230cc3f70642378a04bd06b0396404c04b41cb8e063e6c12080f981f24cf204bc09719de452c02481cb04930e9433b8dd68397025c67686f722962ac4835871b169e092457992df06f62cbc32281cb0bee2b7c371832907ce30ec62495d32889092688680978e7630f45a7906b2b4e1f5c59783ab105e1c6c7fd8249012e4faca9193671c1e17eca938619237602d462887829077330c1a147d781ce2cba39dcac9169e41acac88af28e3727b437095aa8cb3079c324c17907ee23f2313c70309e23ac465445cd81c62cba292c71b169e49ac2928ab48b9718b407145538c5a00aa29ccd7b0d690a465a58b3d2d96359212acab9084e2b32124c5c501f62742015c02b075a1922120c255195101063028b26805700ac5ff80e28057247c00680e7008200ac32c8ed904920a449258241132a031c7c3838914e509261248a9685232b9c58c8ad30ada108439d424995360edc5429261150d090655c8fad24c62b32015c02b0b9a038c3228c99138a38d2020c3a90c9100ae00680e70082006407189ed0aa60304111829113625b0c3828ee109d632242e5849d1b1614e43c18ed9123e0924015899510e2069caa590f9091900ae48f8ed90f06038c3828041001a26c400c89ed0aa603040738ee109d6322411182910492011c7d6824104da0ba4aa58c031f0e2dc47e3802b224d09067d6924b0e0a076497584111f0e21c4120441196e20fdc7e38de08493003407383a90486092420882bb2741154e00680e3008226c4073891f249627b476c87050f1a154c41d8223129213ac0238c8904d6099c1b883a903b257444df89bd11523124625944516e249722a9c0e30e0a172c4f6800d0fae29dc2a98626936300644f6870526ce263441d89b10ddd010607189ed1db2247c382800d00f6450c11086ed0fae020402080ff19310106071870513da01ec11086ed0f1a450c00680e70082371432c89959806211c4de8c492aae265456a491fa296038a29cc00d0a72247a68ec81d066b0ccc19a4cad801a1962644cb4b15c629ac1948b4f167a03ac9de4c7195e62d3c56f8b23152e50048224bdf9292099a4f6c69b0d3a01ea48fc91f18e23474090498d89ee3b8248fc58b0fae2ecc0408e6f13190c761d6831c8d7f111c6e345c990b632b47fe8449001d0eee3028b1a851f364c77541b787be38b4147417795720c840bb41b185c208aa0a6d1a320ee27b48d185bd0b8e3c242d8814d036257042e48ac915e64fb459c41b193da05342e28b2f234616c45fe886d0e1220b40d88a9d15424fb455541b18b7a16c40d88ae715ca2ae45768321096e19fc0f388af191106c610b85c50da206dc1b885c71e1216c40d88acd15860eec2138e6d19f61e349478ab71e0a13945ef80631d8a151a0d8c6d1036e0dc42d88321123e06c47e987f5034a301a0d8c5b106e21b440db8321123e171c0d884d3235a03ec32885fc836316c41b886d1036e0c8448f8f090c9a3b1435f84e50361247e10b86d114fe2454484911d28691afe36881b70b7a17142e386bf0bfa134c2c080850b1e19ec0d5863b00ca15a4b4846bf842e0dc407491c51ad60bd459e41b78b8e1afc3278e9d09a6003c07d85fc82ef2a848958af082bf1e5c6b1414d93da1f7436891a30b7a171c78481b702be20b41b8814d0c9e216c42b8177244e213c2c7891e82ef193c917817725aa247e08c85fc829b3c243ee86d10b8a16c42b78321123e1e5c51989d515422b3c10b912b1ac22bc420d814d1d2115be3688ab9153a2b347d7856e82bf3c242e385bd234606dc3ee86d110c6057c55c8a9d159a3ebca97856f884e15ba0afc5c510c616c478485c70b7a468c0db87dd0da2)) (q (ReplayFast.packedGroup 6 0x1bec00144ff86f20c84891446b86f20f461ff8dcc85eb06bc4398c6684a718f433d424183b220ea03cc2f504a6300c571827715be0f441208705153e2b3c17b837b00f22b4c3818ad10dee2b6425b8a51142a453c6a6923d136626d44d689b7102a49b46d38e0d184622448918571223a05643078de085eb090443883d10e062b4403c8ad30c1e3cc45424241988e0bd41e88acf08d6094c5718c0309fe1a4449784f11fba0904377878d1e1225ec3aa86e4925f0bd454280791d922b4a27fca8504ee01e456983d1247a306c55b84a11d9111ae03c8ad32a060bd617a8ced156d0bd613b8adf05ea2b647a18acf0a962a7c1d6892e85eb3d0c56791ed05ea2a7a13bcbff07a1042e2fa92a680f301e455b83d104ee1bdc0858acf09fe11ac542427782162b3c27f8a8500f22adc1e882770e0a11aea8b8ae3006e11ac7038f5915a924be66c83d084ef2b6427f807902160f4492183af144e042c56784ff150a01e455b82771366275c5288a15210a2b4213bc10b159e01e413b8ab682170f4482883d1021636e456f410b87a234bc56c8079153e490c92584ff150a01e455b838d0ece0f444eb8a51142a20d441d89b307fa0ffc5cc88a90d6a1abc1a3867d017a042c883820d1136155425a8c2d15a21e3438186ec8ae7076469344ffa0ee2b3c1e88c3d153e01e455b82f587a2116417a8ad915c6218c606407987a201e461e823f92f2092203cc3d117fe2b7c11f839f159e0e8c54f914706e201e437b86912a2e2b8c60182450eaa13fc3be91af15b913fe3198ad6848b18e412242f1807e1a4437b8ceb1b2a076410686c909fe384a03cca9f159e2b7c17b8a850ba2275c5288a1515b248f48a789b3136a26dc5cc88e11b4e38344488c6500f242a42b98bed1d620bc46da892f171a00fc5b382131b2936d62ca83d10b3215545688d4d1b6a2054a7d4eb184a6300a5f6c425033a118a11fc3d1144e2b448108adf150a275c5288a1517da44348a58ffb15c6300c5678d8b153e0bdc01f923d12f63ac43ce879f136626d44db88e11c1a224411f807908c605642cc9348a07b430c410501390e23912634c63f18d1403e27894209ffb2e8c40a8db09feb136436e41718d2605c25cbc797172d3f1e34a807a87a32b5c31683d09dd7218c7754f819bd23f225cbc3870642109c5cb4e8790c62ed2659c1e11d0e32ca685c7191c9519b63cb8d0a894331dc0228e451b6a1c0c2788527094219b47044f3f8ca203ec6464ec38f5a3b0a792c9332c9939c62158e709e171e7c761c429108d3ac691e8834864f0c9c06183469d0f204c40b8b629cdf371c42d44b19f521abc35681e10961393e34d869d2add38d6370917c9c333dd41224875a3ce418c43a416582ca42ca6f8c19326a9378e06b88209bc30dec6f84bb78b722eda6bdc4551af5295e1908a5685d719fc1754d078cfe43d2620c00d1e7d1ff600c8d06830b06142fb45c38032467a2e0c1430ff90d3e784955281cb171c1a740d78b82039203dc0d700f504f609e807a8287050c03d40d381a601ea068c0d100f5051e0a3807a815702ac03d40b7816e01ea058c0b100f502b6056807a81cb170c03d40a9815201ea04cc09900f5005e00b80e48297005c0a54101802e040200ac015029503fe00a80fe8b1b3dd42c64c1b86fa031c620490b8f961f2474d48cf8b4213b429043f39b363c220b1c4670eea1d540b181670f4a06cc162871107e617347a188ce87e70fcc6e28bf5119f2b045998b2b0f2e2bac5b890f31359104658683bb151d0fceb588b0c858b059c38895168367059c38891e10f4a08bc0b184671eea1dd43aa86a52a2e311c417837107ca378440f8f0903662b04162828b18362bac48591e2858b2b049258c032bc22bac41b8411136626b44db88a91b4e308c44883f31f3e117c22e81ed119e0b126f0c16302ce1c448f08de11d0e383c92587a52a2e311c41783e506e21d546f14e0f867233826f1cc032bc2442a6f0c1670e221e94623846723c2058c3bd87550d26378436581d91582338418f84111c3137862678017093a17dc78585fa8ebf30243af4c0b8bea302a628cac114662b5a57cc5cd152d06ae23381ab166513f655484fd1655059e0b381ab08ce1dd43aa8b3316562be44bd416782ce383c6f087a50836370c0d5816308ce3dd43ba875510e206b471a8de318a138d63be877b0eea1a4c97e8ed509163d5418b912905a652743a941679c1e37843d2841b1b8606ac0b184670efa3dd43bd87750eaa059c97e81ad28520c5c1698cba82cf106c438816d035a50a418b808502ce18f46288cff2b31383e6f080490836370c7ba81a9075621c4244816920fd378e925961315ad37868268dc388ce06ac0b18f750eea18e44ea4d9f9106334e5e08cd31f1a2bbc55c8aa106420dd45cb4cd399a62d045648ab11a8b085c30c4cd3978254bc6698cf98ade2b12669cb7119f226b24eacbf51666330c575952f165627542b74bf58b9a2b2454b8af317ea2c5260dc41b201e306a544c6630d83334c00743c790ca48ac42b885b0f9244fa059c0b3020106ae3e98bad1e52218c2338f750ef61dd43498ec7078e06ac7a4804902ce193c6e3865510aa05ac16e8753024626442a343c782c63ca44318d4482c73dd43ba81630d820cc44988f2907a60f1c31c95170e1e2a249f98d7b9af6) (ReplayFast.packedGroup 6 0x259443186bf00f2003457e8aa915d635ac73049659d0e545c38a8863105a0dc482f85c90d7e01e4873800d20fe2eb442b8f291b8e0ebc2e6896515523ca443186bf00f21d9c1f6854b1c2a2bba4b2ca9d0ece259283fc8630d7e417674395170e2a218c416837100f2439c0068ac120ba2aa282fc86324961afe42c86bf10ad17262e495170e0a44ba2e4c863105a2ffc1b890d3001a439ca5e85c900f241765979313165941160d3800e9c57110c222800f1b8e16942388e2aa0830ccc50b503f801a2eba79ec37507022a0a4cbcf3d1e9e02140408225132e41747f1c49d1ea93d3e7a78f3c9cd3218c7344f59951e031c5864f23842e462a74dc8632d2e39ba734d3011cdd2596564844320d22ae22e4c8630b9225946e34de18c5a2b0269fc3e31af134665648d191cd134e63068aba9a3326cc4458d191e462b2a68cc9b7112231241dc884124d62b2454e924b23de10c455c88711c8a20b40a68371187534365198ab897972b0c6159432966f21b4419457b95fe2a8c57291cf15750bee76c82a11ab621b417d44e79fc6178217dc2a11ab63b6469c8c8f20810a8669f8823215640fc69c90411db216b468c89a71122267461189a51772267c0c2965309ce42ac53f87550542444c6f082fb00ba2cdc2158175108e118c3c6857a85f734644cf8c49030a4684b2942a19eb208bc2738d19133a308c4d28bb9215629fc02e8bcb09ce0614b298d19133a308c76189a7112234348958ed90fba0014a1c82a1171a41fc479817505f52f2e0c28bca9a333d64412499b89d213b4021899b024e04a406881a503e2346474d4f59830a0dfcb294eff8742388c9594d399a7245c46ad4ec9885657fa69ccd39179d3ace8b9883890c32184b4b8661151134e685585ca830b319c6ad90ab1d9234e477f8ed918ce356c22a84e7215629fc3ee81850eba1dcc1308a352226378488c832103ce085448a85b10fad3ac60068b2c86cb0d9448a4db590e60c4c7ac4c679db221cc41190ab0eaa3acc82085ad18ce0c447584c6798ce36d4959861120893b963b28ee50d4642646c04b37a15629fc27380271a1a44ac83f905f26822cda7acc5ad24f53ace63390f489cf42ac2734eb1a07e2042633ced910e606bc7ac90451d66278495980650622319c8be8f7307c6235c7588dcca2fb42ac4118ed90eaa37843918dcd10123ae41f182e50915319e7ac90451db221cc75993b30b4a4acc18881af126a003c2228c1b18ce0f8c6f08dcc9d6706bc76c8873104642ac3aa8eb31b8e0c2c2218c6722f93ace3aa8ed9215621cc31e8f59208a208c77f919f1bc2326c3c68eb31ef24aca759c8730b5616b42d2872300922024188830b00ce003c0c98eb2a33f3bfc3aa8ed910e606bc31e831318ce5a7c7b9841b032a212400789bf26b6222c2d5882511ae3ac61bc8eb09eb3467c5e786450c063d628cfced910e627843069040a2fb0f543e085ad0e46202286bc5a521ad44668868eb0a15742ac88c8d5aa15742ac69f513f90ce3934880cdc710ad42ae8559653220250e468d5101a156594ca18910085f70bec2315101a1562f2c423878d2ca633c431e8c7322563b64880907f1ce23d645e78fab227e4102880d0ab1796211c3c6965319e218f476c82bd0f5244048208fab1eb2180c822862d179d3eae5c98faaa203208c28291010c0e50fc74d8f59226f4bfc4e250ab9db2467c8be875510e642ac18988110b5a4104880c6070c1a184c7ac90451b6a194497f9232a15745f48cf90ab1db21ee477f91011bc22092880ced910e61e343aa899d18462dd489b91010ff3069c43987f90b5640c2855d17d1db21d5443990ab100d467e3aa8ed907ea45f676c86ff208245c65e7913f8c1a18b4822513795ba1d7456c512b8ee21d8c59b511997fe3b62885c64d0ca2003a880c81106224e845e745a38b4614a286bc8692a153ae64048d050fb5139e59a875d167d061676c8db91d9244340c28eff21ae3b641308045222637846da8b3510de2cdc3aa892b22023d6430490410e2a16b475c84e70b1e201a880c217259603843b58a4b01d244020c2ced921ae36d48ff93172a2e41043048b1d0c9e061482c80e0a1f3435c8108ed8a1af208c87c83ad21ad43e68898d5b166a43e410b83ab074a3ac469f8aed1796186287ccd5b21af3b6485cc86d105942ae8558f591db2311c6ad85ad0c0e4102842c39d11ae036488c848887eb21cc81683f5210942ae76c8873215620a46ad50ab9db21d5443990d709f2421485c84f1208242ac2fc80fb21eb184c6da50d7a1561d5476c85f7217321cc3268651210942ae2e28bcea10b40b4007830b101103e65ae85fb0bee03ec07c823096bb206c5ae8f08807313dc27c8038a0ff41ac59b8773171d41ae3b2875d2b9d37868898de10706356a831c40d2565417e3ae877314e23c9459f4f5996421d7458e4de1a0be3d646f083711db2483c81082491d91417e7ac8ed922263ac41c78d5b10de340a822cb130eba2c3a820cb030eba2bfa81fc003179d3d668898f5906f62bb27acd1130eba0dec5784ec981c62f3a758d59f1585378688983811b6b2a543ae8a9099d721cc46b8489090e06b4663c31100cd31966e3885c831731940c5801498cb568c0c5814a9837069c8b8492fa7660f546e3476991361da40f486b480bb331c3d5805c9077)))) (q (q (q (ReplayFast.packedGroup 6 0x224461d8c24815f05342e6809323da04646238829015e1a4412c80e509f2063c33492b30bf203a407d9359001e38040fb82250eaa59dc709807918061e34120827b12f62bda13dcce900f1090655c90171539063e08c85cd23da02bc34880e5029a080cb018be0815f20bc1b88c47029a024c05785cb13aa4034912828f1b3d04668f68049029a173404986f7023221c4413821101d20b140c7862d0eaa370c8a08f0319a6062c959841b18060ab41ee418f8dee053404982c5059209ec0c7922515ee1a4c70783f706e60c842638240831f024c37b82c90d4a381c7c68f5d1542085c1ba8321031d090612086cc85932ae4562952f0add0b1604986f701c627520c7c36b031e243431e8bb91fea17da147d22525361d645578b3f172e2bc213dc0792c0e28cca7c960a8423343c2fc41198dee47b4024814d105a3cc41b88119193217e462185fb274e18f432691ab17a2134c007866b0dee1734049812302d6052c00b92b3015e09ec10887551b86256c8568cd284231bdc36686b92a560f7491293c5083626f46698c491bc90466416814d02320a3c31e8210851f20b41b88f310dee47b40498cf901263cc42e691ed0dee03a44168371020e0c840c78af7168a290453e8b09156a15841fb8bc105ee24244868da7084a108c64e8bb9124a287c5ac8465114e055c8c0418f831e26fc6d3836b06d2109cae29660815f01e4b038a3319f1024e43180af067e545c416870f012633bc147814d186e04641df428f815e218c049833f0b9a33bca8b870f0e22303400682c9058a0f1c595800d051e315455443c790c6024c41683ab1ab90a3e55d828f15390b161628eb085930b141e38b20858b02bc4318093105a0eaca8b870f181a0cfc3e98bad058a1a4c763941305910f1e0578863012633bc55f95170e222a9c6068b1f105a0eac574833f18aa17321dfc64f042317dc10892d48127024c1df80af0c9e545c387800d207e2c6a1dfcf2910c602bc4168c0d067e215c42d922708de213a049c0af2a2e1c3c4318c0d067e024c3e98bad058a1a4ca3c94131b8e4752049c0af2a2e1c3c4318c0d067e0efc32783c720fe1f5404943c790c64b321dfc863015e30340068b2b001a2bac05795170e22003455480af2a2e1c444318c0d067e0efc5908b230a3e0bdcadc89cf13110efe05795170e1e003457e8eb1015e545c387833f2a760a3e84b8d3a823f1e6c8a940af90c60a3c057811f221a0f4c1df8bff0f9e1f346e391d510b50efe08f8863105a0e8c1b8951707a6443405783bf051e439c00687210f821efc3fa8dc7001e19ec0c38e9b16aa3a9208fc0af051e218c08f87b90f9e1f3473482c99b8e003c0418a06823f0a3c4319517023e216c17282c90f7e1fd43a1800e8593218c4169517015e0a3c7758721075247540418ddc823f02bc1478dc70f823bac1df8863105a545c390825b0f9629fc16f82d906e2439c76c8783023e4acc15d83e3107a26cc5cc88a91b461ab4a6f84ad064222cc8028344823f29fca42953d09523532057c00d078e2b040578863105a0dc474382c9051e047c6e387cf0f820efc87383d30b9102be431882d051e047c6e382df0f9e21543298655077e00342258449228e0cc41ec83e10816052c28080ae88930a3c08f8dc70f9e0f1c74382c90f961f043c690e7001a2a746de844888970f1c147811f1b8e0b7c42a8de106620f6420492b288932cac5978d0715d50f1e87383c703ce0b24147811f1b8e1f2c3e78a7f0f821e340068b2b165e197457543c79d0e44ba164c3bf051e047c6e387cf10c6424c746910d0f960b7c16c87c110aa195400688411db21e0c82e8a7f0592207c18f833929ee0f1c03181ad19890f1e0a591c12b2a0f7425e83e30bc229ac86642c987b20f84203814b002a02dc494411f851e218c08f83c7105a323c722885b08e21684913411f9d0e218c7228c8f105a1afc147878d21ce112c3e982c9089229fc2d0884f0b1e37d408f85cd0a4612b46a6444b90c620b41b88e871c8a323c14786bf05ca0efc3c690e70896061c33d85950b9233bc2e695e1177d1afe431885a879b0b94a5443bf851e218c327882d077e0f3404184ed0b42345c42785f702323b346fa43cd877e193ca8b8863079a30dc6dd885b1d9a508c96743cd877e545c3818863051e1afc1e68e9d001d0f363ea819117590efe431828f2a2e1afc32783bf0f9e1f348a283cd001d0efe431828f2a2e1afc416864f0e420e8c0a683be8d7f193c3e087bf0fea003c33d818719210a3e4318e57051e44340068aeb10c61afc1478965221a0f4c873882d074600341b88b551d4a2ffca5e807921562cbc8348aa896ab01e419486d10cfe28fc554867f0da23c8c8c38b1a92cb0a3c431882d07460dc4a8b83d3221a1afc8738c8f0e0625942e449f5921a2ee4a2e8b2c92cb218c35f92ce8b93003403c85c9083a2baa2e4caeb1af6172459788ad8ece46322e4c3e7136626dc6d3889116aa117417b8d7f15010a3e00685c916562594431882d06e2545c82f85c90d7e01e4873800d0cfe0a3c84983a90e4238ac5d68fe513ea22b455381851c7922b633f9187115a22bc5dc88fb179228bc5514bc989be18247be49f595762a0c4fa8a9c851f0034560896510c6545c2e486bf001a35ac38b828f20fe193c5e4507f90ba51e48ea4d6ba1ce) (ReplayFast.packedGroup 6 0x2b34a9795d318750b260818078858b2a0c5138609157502d605a80e3158102d654e8ac5075e2ae4a9782c5016a2b0c41787151592589486c40b5953a2ae4a9783af058a2a0c55d8609157e0384417882d0e421fec05a8ac0858b2b1410b8a83149a274c5088be5157600fc3048abf01c220bc3b5870901d22b2417b8d9511ba238c5bd92db124e0db41b58bed08460cb4195847c83ef07dc1d7884104aa0b140f78ac9108e27047068ffb15861d9c64942c5875e2ae4a97884104aa2a7456282171cda3584561831f17ca468c67041f79082095454e8ac703ee2b14a0d884684cf210416441f7958e0ebc420825515722a740f78ac929ae3fec56141ef875e408207fc1f70d2e011c07f808317a21bdc7fd86c9075e0acc993822103dd025626c804724ee02c48cd8267012a2bdc5668b4f168a354467089b31c6e2d2a04ac18b01d2338426c809504aa2b1ca648ac484cf1bdc3488ffb268a25241d7822303fa099a04acbd1010a3b14116809518064b7c1628711089207f427a83dc88931ae473b409599ae51644df40638b7a046404a80630cd218dc31c8be91c123ed482a85e0851f2bdc59e828f169d018e08c8063069f18dc18c4163a38247e41a740639052018c055c5bd20b5018e41480950b7a04640b1849d20ae2de403186e101550f4e59e8acd23b22d3a0b1c829012a16f408c80e11d161b8427b80aba3f202ac41040958b7a046404a8829105a0e8c31b872106321b840b143198b7a17dc2fd8651257643dc26885e0812b16f404a86690bed02568868119012602544178c2b06e20c6431b83d30892455403e4449812630ac886833d1db22f2c9128cff0a690f4e2de80791806581c1948da9250230ea18cc09501ca430c2de863709a217845e3807a842304d45a740958b7a046482c86690bc218b431b92a50c722fa407492b30126209c8868047257a020c0408e3504221c848da84d316d607ec00c8079045a098c17483d30fb20c6404a874e87a73b641e98af706fa38e21e9d4dd1b520df45e98f40842316f40b1c4f7207904660098cef074a33b408c938301ba19dc3348637276e415c7044119802633b467783a520ee173404981190d4a47b48478e0b0092038c1e980792c0e0f1c0b186930892084422581f904024d64033853b08de1e343cb8f8b0e9e2ab41f3826f2b1911beae889c311222aa48f78aea8897173483b8013023247b48478e0b01c60f4c03c8093078e058c22583a50d2611241ab86cd218652745b0849d2ad617dc32687d888970f8c5548aeb1e6a2caa224c81f0b8e3c240fc8357082a402a1e9d08f23da173404983d287d72bdc55a963916890f4e07183c706621a4c6708f0903f20a2c6b18f0f0b1a1f621e3d22529ba2aa45758b2b05ee2cb4adc8ddb14950b161629661084e5a14b0a83ea858b537466b897b137e1d646d38da315e22cfc5e68aae8233024c08c810316660b140098ced0e0a046483b85cd078e1d9c049810315522bac44194d7165a0f4c3c6890687a71a648d28f090516315c27243c782062ca2162c1190206024c5998b2902061734148c07716550466049811901c62ccc03c811901c641dc2e68da908420f9c6618e98823301e40098ced20ee17340498705026a046440d871a826b2bdc59e9601156904660098ced0e0a33bc03c83a520ee173408c8aed15ca2a843b38e831b4e0a4409a8f4085232b9c5cc8da71f1e08cc938813581d2326457541198e0a012403c85cd0bc604641bd8aab149228347e2871d24ae49840bd879d0f3e220208cc70500f217340498119285a3c6c71c892521f2369c09a411982320bdc45689b3135a369c61181352205046660183e7023104d6194911d1e820834074818d042204a433881a50bfa1b8c8d6411988ba248c62488ac8027004c05790770b9a024c08c870524d60c841488af7167a2c245a283f706e61d9c09a8b70852302bc049801320ee0464382926b029a0c846d48373084e30ec83b80af00260464382809324d643b46d44241a1da30ea09ac67f136604345cc85a901761ab42568fd0823302bc2e68093023201e4601813515ee2cf45668d75156904d65198d188233024c00980af0e42053438d80490b9a0b1408c882d042203ec1488aed15ca2a8455c876703ce0dd4120894b2a464d541f18fe709ee533409a86f30c8a19c48dd93c102560f740ae818a852354bc21383c71db209ec1488ac2878f548c9aa882109ee5334379831f0c7a08346d6411982320b1604980af0b9a2bdc59e8acd051f152c55a411986e2024c0a680af00261c8438d85cd02323b64147857b0482109c13d8291878e2a72120ca5513b628645508ab91f0e2bc40f383210ec2365c162894a82330dc4a91882109ee0c7c2fb85fb0c7a191432893550de608346d68aea8027024c0a680af188e20bc2e691e102320904147837100260ee457b8acd156a31fc1fb81e7031e0a42009c24100ee15ec0098ab9158a2a7412a818f078f535c563401384820c8413d8da914aa276c50c8aa1031e079c0098af1129645dc3b082c587fe257c64b8c23130e30eca5d87e10eb610dc8fb427b864209ea147c371167a2b0c576892b04f7109c8008b7084830ee476c818f24d61d9ca698aed15562e5c59a418f81ca1a64a91411986e2173403c924b1806578408c95570ece2e0208cc9b71892)) (q (ReplayFast.packedGroup 6 0x14920e5cb4f159a072c54d85bd0eb22bdc1fb83890a462ed450f9205017607642f08d270cd212b459e8057246a2d12291caf7169e2ad41478c5526e62d120e5c5bd20ee364c0e58af7156a31545a240af858a060c4d98b3316322b3445480e30206403c03c916f16120fb42d480af0dee311ca5c42c5830626d47068b4b169e03ac1628ab50a462cf43ab910d092d148e0758b4b030626cc6d189b51c1a0b1455a8b4f0eb2125c8508b5f0dee2d1224bcb4f1b1e2bda162c9310589060e0c182f1a18a2c620c1c5d11666040cace910d295d03ae0ce809301d615ec2918093033a0bc40c180b116961e543c980eb15ee15bc566849722962ad224bc9b71122024c0ce857b05e203ac57b91ef092d15ee0ce8093218915be0498b270eb229f4520965907ee0c841b989b3021a369c7bb8b67218a14d65018a4114d62c6443e88b28a47146cace43d3a52e4dcc26580d7038a34c2162c5531665093634890b2823701ec1ac40ffa25e2ad2058c0b101d70f4c62340b187a620bc04982c503060f4c3c6898d01d620a42de811b00c61a4479d86ed0cd22fa4291862d256603fc04a80b1049a091207fc5e1039e380412680fe8a4755bc0e285df1a61046e334805681d70f4c0ce81830f1a0f9408d83d303061e344c680eb0d223cec77c86ed038a35b4784925481d706740758b32858b0e941d6878d030613440ce8093159a0b14147418385e206740c1800d16560bc40ce8183001a148a1fcc81b1e121bac37684f92ce90bc60ce80e68237046c654419d85e215b40ce884107f23eb45a3853515f20ddc19080c700f23a4ca378419086222a483643f985e206745a394dd0f1a0fe43488e13041a15bc7c3853515f20df442092df00f226041948b9d07ce369c836456f87a642821fcc19d07f20bc4420861d07a614d428fcb470d02173442090a118e10fe6178856d033a1734a6e84a116da183c57c42f18c5a12da0ced4dd07a61e440ce882f187a0eac55783f91f0e152c1788f8887f321041e98ced1f590bc60ce83d31e863e1c3c894dd10821e34348908f1c263eb410696850c3106763c894dd033a0bc48a58aae85e30f4c3c8819d21423e1c42083b707260bc453889f7146a1e743cf96850a3e369c2b7892318924684961857b07f22e3a2bdc0ed165a3d04164456f87a606748508f8705e247bc03c8535820612da28fc39305ee24945278bed16cd0676178856d0f2221041db879d0f3e3eb40638b2d020601e4973819d1f0e147c76c855323ea0e34557451f90e2333cad2419d8646031c1c48d4f23ea3274491819c85e31e4442083b707a6311c7c3882f06e20bc47d69529136e2244213801b1a6604249b142f1a9ba2104178867d10361a4434d869d0c3a01ec6df8d4c85e30f4ca6e8791188e3e1c41783a3155e0bdcb42837110820edc3c686ed041a0bc476c8835136626dc4708da7112236541b6810f08c50bc63c883d329ba20bc1d18aaf188e5a141b88f8710820edc780824516da1d541788cf510690fe61fc901c833b1f7c3b6876f1dbe42a40ce8b8e896f2cbc3c88b2c87a7147c37b8535096e14d42b7879107a62c1457c862d0c1e15b22b7c535001a0f4c5a38b4b0c5a15b42b78a950232264a2b7c60f160514d65978093165a1e44599451fa9ba147c0c1800d0a69060e0c18b448a6b2cac291c78f1659147ea6e80e687a71c0ca6e80e70e0653741e98eb116950f4e38194dd0f1e3afa075c00d0aa62ad408180eb00f20f4c8868210896f00345a78183168a1c0c31680eb2a8511f62e385f70bf6194487b441987da47ca1d9c4b71de90ab637b8f3882271a6475190c3066a151427b874102250a063d8874a836f021410f93a482c71e448b04095812a16f42fc816309961dac37b828082c716f42fc82810dee1c3c07040958b7a02542f08e8b238255ba04ac5bd098e02c4a9084c7099616f404992b30c720a0404a8e0881532ae4190816315ea1a5c34a8691103619f42f08e8b0176034cab780a9233606dc15686cf0e221c3c9d38a3e855b20743aa91410ad2019c15683df14e506de0b18af50d2a1a5c40d85e101a6466c0548e8b15721a4c40e81d90d7620bc1d781fd083227740db807882c7208c23e869115de1a5c34a881d103619f428f85230bc23a2c069956f01524e9c0b1820d042e2a841d981fd25650ece38983b30d9e15a44ca45238d2e1a542658ae5274e4d643098a8688fb207440d846f0a0217841b886bd08fa0d7228fcae90a3e132c3038ae48a3f1a5c34a881b0bc2034c3058a8682c72a1c0b1860b15d1058e55c8321233602ec0b184d90db625b44b98c9d12220d141b383e308360f6c61c8c028a0311c41008c5f0bc20d6426390c288e30d6c238835e89eb223c08144d18e0632a440d81ca89531b0c934880a88fb37ac57a4471903a3684861446f8d2e3f1a225c81d2222430a224c4f10d221be43778e31039e2f12211cf9b01f6282c2fb42c597fe02ba0f7cac103de2b1405a8acb157254bc54e800d159a2ae412a82171506507ca8989a5133a20545dc8c2316f633c436d836d0c7a136407480ef157e17142ff41f79b8e1b020f7c0b515962a0c3058ac1157e02d45658a83201e184c55d40b5875e2ae405a8a27058a2afc8d190d3159a09540fb878d158207bc7d686991d46108c03c81031b660ce2211cea3063e) (ReplayFast.packedGroup 6 0x42545fd8f13044d055e0d5870f012a072c0e784eb144e0dc434985cd0f1a1f1c00781a502ae040c0eb8e0e82af00fc03c8d0d29f2055a0ebc5cf015a3d5493785150245073e3498e330dde3cec0e786e508ce285a0e5c0950d261c3c26884f1038f3cfc3e2936083570254349870f02ce038c36486c7141e1324260817683372e844104183867220820a9c6d5218504d62de8dc900f902ae06e850080830b54242403f956a01045848135169e21b40a98bff168a00fc1248a9b0da6359c414833f105a2bdc59e867f0c6e0c6426c80ab1de22ef41a8896d04ee01f40b9c2fb1c2100fe0208b09156a04d45a78bff168a21b45668bfd0e122cf40f3803f164e137c0e38ef115ee25b464e9206807f2ad45668135169e054c5fe8709167a079c5ff8b4510da0104584882d06e205cc54d80e1007e12b410b8a7a82e7054c2de8135169e2ffc5a28bfd0e122cf433f8ab503ce0104584886d1e622bdc1fb87d71852237c4b686590a123bc20a9c135169e21b4652859c826b066c4388af70fba004c0c18b3d0d26010455a81350032054c56681cb03ae1d540d5877b0dee133c7a981730f1a384a0ebc1cb02a604d400c819b10e21f740098183167a1a4c02081d702060cdc14591590e9605dca4e858b12c20ab48a687d883af072c3ee801303062cf4349804103ae1bdc7a282ac83af16740e5c7dd0026060c59e819b10e2054c09a869303ae06ac0e58a0f2c0e07248ac874b0b161f64172914d21823a420ebcacd167a1bdc3af8ffa839704d400c87dd0026060c59e86931f921b3426681cb051605da0e5c183167a1f74009869303361b2437b88712c0d054e09a8019033621c43ee801303062cf43498041039607e419986c90d9a1bdc41392a106ae054c2ee8e0f2c0d054e34986cd0032402ca4e9159082904d60cd87dd0026060c59e8693026a072c0eb8b3302063f245d081532079075e06b82452566209c10085010d9a131c03d41cb8fba004c0c18b3d08ce2cca09acab5033621c457b82f70fba004c0c18b3d0d26010456683f7026a1d540d58f750dee18e41018f551d0a12743c68ee0826b066c4388af7156a2b341c382f70fba004c0c18b3d0d2604d44388af7159a0fdc8b781cb1f922cca0e5c1d91806328a0cdd0c50335071e5848f3121a1066e0c18b3d181a16720c1c13500f21f743528211026a01e455a910d1c7504d6862851a825f069c8184041830621b45a78135167a1d9c6a58041168a04d40c1886d10e20a3c5668a41140629f455a8505167a2bdc5a780130e5204bc19887670cfe31b44e386ad03b212b40cd883707c60d5c41383a5228e485c293807d22f635a20cdcab5169e2bdc17b8767168a29f45018a41136a26dc7068891092e1fac28c879b0aaa166c4a18945114e2e340cd83fb06f61192097c2f70ece19fc03c83e7231a405c17789b3136a26b43cc8b991c1a244c63689c70d5a1fac0ef85550b36250c4a288e7114e2e3413c841f025e0f120c1c183159a327c4148715026a060c5668041156a2d1410b8b3d169e2bdc1bd8bf703b21d9c683878d2c0e004c416859d06623b9c0e382a9051613940d881d6838f0cc43508e5d00f60d720c1c8290e2a2d3c09a8b3d00822d1455a91b7038d04d63878829008221b40c18012808304d40208c0c826b04d45ff8703188e0a3a09acbff169e1c0c0098699159a428409a8079066213d45994041956a2ffc5a7887115ee0bdc00986990e063fec1b881cb159a3c0402087550ef638e403c91550662338c057873d2209010658c920915361c0c36481f91c6613c402041cb8e0621c457b83f71ff60dc455a8bff169e0bdc009869903960c8403c8c031c7237dc65141cb97fe004c3818e4510e20a3c3528ffb1812146a0e3c33d0026534c0c1c1ab0d261c3c65f859c82ef1d2c3a8858b0a8d055e2108dff1466270c54e88911ea102be1ec8c811af20b8437640a9810a02043324095a902004c2e680950ba203ac4fc80a912f202bc3ac8157020601e49308d0c82af2bac0ab8ac08153038c1e340958e1e3d0c00980eb012a3c045f283ad015202be5789685158e33dc55740a997ca0eb42e6870f1e861d642658f01002603ac38780af146601e40ab80a9254e32fc7aa86cb0b62207c2de895b038e05dc6bc8c8109c22bba0abc42707d25962057c4cb1e02004c075870f1572099c9308fd526e60f4c69883cb00f2256c40f8bbb23f502562e680eb16262b9c3ac842724c2211c03c89bd18922dc490490da80270b145668183136a38344d98da316962d3c075875900262c9c8628b19012a16a469d8b45015e0f947fd40af8dee2c9c55a84971e86433a04ac2c5159a060c4d98b9916962d3c58480951b8a21c455a8f491b2e2cf204ad0c500262c9c1628acd030626dc44889b31b4e22a45a58b4f15ee0fdc28b8095156a0bdc1c38465143e0c847bb81570a6a231a04ad0c51001004e5a58b4f0eb20b140c189b51c1a26cc6d188a9173203ac05781cb00c6004c023852307d61fb434886f70c5a025411081f317be38121f5c2c5015e2d2c0c189b3173222a40e5801315362b340758da300c6148c57b838907ee011c5a78759136a25c46d38b4501c214fc3b58e8507d609bc07482e90e2218b404a869703e64c9c2c181d68a4721c46678c0d156a2d7c5a241cb839621c46238e451e92))) (q (q (ReplayFast.packedGroup 6 0x14f497e83de807f4314400803e87a71e0495943cba266450468243c790d648ac1e343c58c9e21ac72883c4878f21ac1778cab0f92003a1e2c86b245e32ac007435f8c062c6a1a9cb150ece2c3a1a8d1171b8d0cbe43387c11cdd0c6651e89ff16d10bbe42c8443220109863038b1a844b089404b809316650896112809784c221c404b882d075228ca130c09721da327462483ed15e6479c73d87670eaa2bc4576869304c20dc42498a3284c30cf45fc81d90d921c446864097812e43b4130862d15d5098604b886d193a098479882ef0c5a2aa4517833f16510bbe19e8f3d06ee2a0204bc09705de038c197831920a22c3a18cc32f012e0bbc0718c9d1892557c58a86fd1e8609845458319071a2a92197c09705de038c62483512abe3274197887106460fb441586fd0e0a2be48048ab086a3025c43882ef01c632741979199067a20c437e87052c3d0cbe1f6832306e20ea41d58bf9068a0c640ec80c715221bdc3488d3120260cba04bc2ef01c643b464e8c4907da0c8c19e8ae706a2557c57986fd10da20cc1b88345145e031c5508097150d0d4607186d1193a31241f683b915da3d743488bff15e6479c73d875515e20ab436481d91bd2296ca4e837117c90cbe5f0801921110c661f68323068a2fe419e8a2f1eb65522177d0ed193a2c34575907708322a3a16ac69905010b163038a60812f1c14ae08f43012e1d9caab428f801a28a213bc30b10e606bc899848d22824d6a133c06500c218ea122c00d048a2c9c5a78013167a08945a88003274218b458c86110c1a2a6c584826728e637ba133c04303f60e844cd8d3700324882122c00d044a22245a842258c5a0034656803e802709dc009800d0006091401f401384ee172c006822516a220944cf93a118920034009869310720f8c1128b4b051e2d4434b8695103a3124006862d1632099c100835d01a25a22133c00d159a099c28e428f96a22d3c0cdcdcb12e9004e147800d04ee066c16280e3002618cc23381fd1f910b16006822516a220949d0899f03fa31242eb8fc8833700345a78225007e2d4441293a1133e31244ba85d716963f2470081d904020ad4620819a851f00341478acd25a24e82147c00d04ee0a3c1628b50851f003401f828f01c50b161628267801a099a162c00d04ee2bdc1fb82c501c62d4431889d117c50b160068635051e2f8c01f81d9140a2d4213bc00d0c5a2c6413b8691001a00fc38893a125f607f400984671f910a3e3198635258909de5a886030c1a2c9c8078b0884cf18b458c800d274221cc1888781102216b4ad7424993b2003a122c711000508960068245159a09241b8822509262d42112c00d048a08945664249807e2ad41c78b50848b0dc41229465271e0d7c8a08fc8848b00341228b51126200fa122d465104605ac1b8800d048a0d5c40e8fc908ce1e14a98838306fe0e1455a8af7153618b441d88d12b610916411800d22823f2434886950d2e000c06886cf153615941cb88d715ed089e1c18ab4844b003419e9472842305145d44203983a1faa0ebc6c7139a1e1a0e7c6f90005072e342832f115d06ae46981ec83372ad401f8ae3159a526c1c789dc82ef034c2f0416d80321a840bb41578ec63b92059c2b502d2019a04ad10d007a00fc04a870312f212840598b3915e62cbc96f810300f231c428f8167065219f44848da72ba626fc87540b3812a00f44bc84a1008a44343818e4502a600fc0ab878d033a1a64376816d0206066c2268821016608947d089b1082618a4311852b0cf2065a0b6c095007a25e4250841082af025401e89790942443401f815711da2bac4e08e0d16521d9c6c78aa882af00fc6c5810300f2300cae889bd1386312444884c5115a0f9c30f40cb81c6032a04ac0e3165e00f404a803e81972cbc04ac0e31652038c148403da09a00f404a83af17c900f604a8045007e362c01e819d0196038c081815700f2300c5ba89bf137a270c6d38c491122059c26283e71cf6117417b8aae82cf2a5c5798d6f1645055e38786911c81032e597803f007a06744418847137a312405bc975165900f638781570d2602546c58045007e02dc06581670dde3cec0e7803d0bfa08343c680e91721059e387869303f21b2423384f12081032e38780b7012a0114088815717ca20a40a98693033638cc27592a502da032c349835301aa3dd436440cb82a61a4c1ae8de90ce6387a05bc70f012a011408881570d2600fc08191a50b6245546718e3320f613ac04c80ad016e032a088c5a7099214aa065c3b902a61a4c6c5833d22aa322c0578e2d07b6019c113841b029e4a5c597878d0e7a2144256897b2372032c3b68a5513b61002065c8471386224400289bf1c8625ec943876d161a176c01088851172032c302811114a62a9a0abc69302ce1c3c36486c7040207e40d584c900ce1304762815722aa04f46374157812a1a4c0b3870f0d8e06ac02281570e96163c2c285288357038c5fd962e82af01e4071803f04de362c60181ab02ae2cba0d5caa115de3e347a5415787ce563455440958e1e0254349815712f2059c07186c90d8e1324260908b02ee37a45c1808517f5055e04a86930e1e06ac0ab85a11276125427787c50b25055e0d581cb012a1a4c2e6870f02ae384c7a98693007e075c03c924b180628cc68694f9082e2a720ebc6930206) (ReplayFast.packedGroup 6 0x1ac0258069171e3e6446f8c9722ed116e026806d009e01ac025806901fa2e3c16a95cf04060764046808f19fa1bf453a80eb0eae1f944c48b9922ed0b5610181d901fa116c53c86f7094e29d407582d519fa3e62253c45b14f21bdc5fe445b840607641c184ce85ab49cc7ff4203809a01b4027806b009601a407e8b8f0406293416a8a7908ca116c5344465871e079c9a38cb11f31116e026806d009e01ac025806901fa2e3c16a8a79040629341c7841f14ea3db43aa82d514f2080c526838f1b9d110e30683d314b9107e046808f0eb207221c5c06d00d601a4027804b009a573c81b8cb11b2d0b5607e8203149a0134036804f00d6012c0348b8f04a20a0452a8db901fa0134036804f00d6012c0348b8f011a023c53a80eb0fce26244c38b991f76365c5288a6914ca1a4427a428187ee0e1c016c02d23510946036806b00d2013c025875520d61a4480c420381fa080c53c825106b60d741b8839f07c629548d489271c1a2ffc1408a7484a3080c53c8251148a443407e8bff14ea0a044c7889114aa0e4c162c005084e024c53e42b797fe29d2140c7dd01d63ffa128c0fd040629e4026806d009e01ac0258069171e023404783a5144e03748108a5914ba29d407587e913122e6481c8a690dee26a2101c3830406107c530823914b2403c53242398c1a184c162420381fa0134036804f00d6012c0348b8f104a267c624835d07c6359441b8e7b14d21d547b68a74838f0bec6e740fd845e094407e82032142071a105c08d011e1e343d887e914e9071e53c81c714b20124306861314ba29141ce8207835e375a0e3ca7902a6071c1038a610c1629141ce906321b9081e34c80e509e216f402b950f0461071e53c869914ba029c3018a6109e2071c654420384a21a6452a820314f20e541038a69041629d43ba8f6d03b2133a105c08d011e133c41281d9134a1b247068cc8840f080c53c8a55011a023c8d889a51c1a081c7d38a74840f023452a820314f20e540448251094e46c2101c25119fa2ffc53a809314fa295426281c5884e001207ec08d00da01ac034804f0096023c02681c514ea03f4ae787670fd6293407e898911c20dd481b41c98406209207ec0fd04a21a64364846714c907160e282510d3208bc80a86c323b507163d88a4d04a21a64036806b00d2013c025804d05aa573c10381c50416110c0e4420b87c6023404588df11c63eec4938a511cfe2e5420d840714aa0e1c22d4207809a013c034806b00da012c12882d52b9e3da480a8bd7094a083419c81c914a23eec46f41c5809a013c034806b00da012c16a95cf0f62293434c81c5041a072446f8fbb14a20f7c3a58481028229920e4c1e7011a022411c41c584a2405207eca4d0d3208bc036806b00d2013c025804d03b2283c07e95cf040e082ca7381c9038a0adc1c5828114e90e2e1288699011a023c3b384d114f21bb41c5878d0f8e1f940078989130e42c41128a5514be294207ec1d9149a023404580fd14aa0fdc1c38465124a22a490342d58eea0b5207ec22f141e293412880fd09c2311453a44e1949a08bc50780fd03b2094434c808d011e134453c8f55055a3d4c0e487550dda0e2c3c687c7001e1f9c4c38c49044a20dc52883e314bd03f60ec86c505aa134453c8699045e299400680fd170e1d4427085bf007a5272270c18314662942268c38f099f209460a8f98898b094434c808d0112249449388e11c1a3ffc617823c894f2694471823d0887083480a425184a2110c1c18a78888709441b8882d088621c4526838714a9110e886837b14a90946026804f00d201ac036804b04a2573c046808b011e110c53c86fd14ea129c3b3910d0126295401f87eb131e22442138462894f08bc2218a790dfa29d4026804f00d201ac036804b04a2573c7e788e11312125e046808f1f4d110e41289a511c60944117808d01123f3c11e8f99041a07642218823092e0d741ad83e31736129c52a839d148a029c30592fe894f209463e91a8892f207c861849714c2181c3018a5914ba128625f85e0892f1a6424b4443811a022411e820d04a208bc7e786990886207c861841f14c2125e27b86f30bee37c42fd444384a208bc7e78699083e29847518a64883f180c30582c594ba0374522425184a21be437a86f714f20b14526838f14b229e4117808d0112181c2498a610bee17ec3289355104a4e044d2820d26990b1612886f714f21be452c8699039a1834303849314ba29848d280dd0bee2944280863d0c9e0e7453e85eb14a9094637c8a590dee29e437a86990dce0944221841f1499094637186f914b21bd437b8a790d32110c526849704a2430c27b82c4892f29e419984968887136453c8699071e110a24bc8210927183430392ff14b9110e53a8a79011a02240478825134a383447189370fd63e6428787551f2909464108f09094e13ec2c38a1304a1107e6cd8331234a0aa4784897e88333f8c95b4417908e21140c08417145229945b344178c7e2c6a20ad03b05f1104654d803f1d7a2d420dfc693037d03f631680fc8803430c26140fd81fa004a1f5c1a70cea3f4ca064245873a44ca07ecb19007e2d4407e860d1259004e0098b3d007e2d445a78def0c5a2c64301860d164e2c248078245044d0f962a183e51aa6003a1f4c69f0a8a54ac9d043e58d3e1a840a3881d0e8e)) (q (ReplayFast.packedGroup 6 0x1bec53a95cf104a26947068fa6800b0adc12f92ff14c20efc16280fd1492039423e899f000a29a43488165149a3eeca918a50800b11f44d28937058a0adc5308465148a03f452480f909b2039412f92ff000a2964044808f0a1e12b40bb820b0dd905de34e817684172694706899f192e03f452483bf08ca29141d382c500da01ac034804f009601343c6820b05022e3c53a917703b21f4212fc00504be2962232c005094d0efe0028a5914aa0efc3098a44877f0b1415b800514b2097c53092ff077e109c20e8a7d14a2193c3129386877f080c07e8a49011a022c23189251b4e0efc074954d06d2293418f81fa877f13ec2fc42c588ca1384232800514b2184c522860d14ba124c034806b009a01b4025804f1eae0adc53081af058a193c61c83bf250a24d407d84c58b4a003a162c0fd14920e9c1018a7d058a29d418991330c6e4bf446b8a51149a492c7dd8c3a88cb001452c8613148a183452e849300d201ac026806d0096013c7ab82b714c2080c046808f0a2a29d42328a55035e0efc2628a7c877f21ac1df44658a2a29d420d8203104601b40358069009e012c047804d084e29f43278c3910be03ec3c6890b08ca42da28ac41b01fa292417a8a55084e107453e81f783ee294227dc64514c9071610181c4856f001427d42a181fa29243018a5d0bea4dca002c00514ea0a843c6828184060a02150c0fd14920adc536870704060234036806b00d2013c025808f009a4a5c37695cf0d3220945c789a50eae4cca002c0fd14920adc536870725e616b40028745205a003c94b933906122984405860b148a180c0218fed14ba3bfca31400581fa292415b8a6d0e0e405428c8a7d0a3621cc52a80050a2a1e3449192970dda4ce462482a1103a29843018b710c16297452681fb1489146e07e8a49056e29b428c8a7d0b5a146c3c6800514aa13440d3851d1489147e0748c8c8a3b182c33d865114c100161018427000a3d34423451b81fa292415b8a6d0b5a1c1c80a9297101e201c1598d3c8a3316b438388670f72392c88045178e3216b47258d2b1b6a0c4c3df800f2282306a15bc2b714aa360c21384ce85832954160820318f614520fbc867227e39343df81f68a2b080c046808b08c63c6c20d842714a229f44338e4d1cdd0b0652a820301fa2924046808f14ea20944d289a71c1a22443f487eb04a21e3c3aa87670582293215bc203011a023c28a8a75104a269470682b68a2b080c41280fd1492267c62485d71b69134618984d0858329c453487130581142638981ff06ae207469290c28a03010c1d381af1d5e45b40c892b3061a480a27dc60714b1138652a84cf8406133a268c3a723090b1610182c4899f346c63e8004898b1e5c60f8824827b04f4033447d84062092232c759171d107e2b48b85237106164398313133e26746248c23108e106c66e8ceb090e069c1f18fd3106e06141c5c70d197908e68f581f101ad07ee8f581fb2565080e101837f14a9080e1b880fd1492080c52c860d14ba0de452682390c7218dc4cc420381fa29241bc8385149a03dc52240fd840629e41c1806900d60134036804b009e03f47ab820314f202340448825134a238ca2942d58c222912162c797050342d47ff4203850229341018a7500d201ac026806d0096013c07e8f570126443453e8a550f2e3ffc87989848503080c53a806900d60134036804b009e03f47ab808d011e0a044c482b78fd21e5c6c1428191c20ada128c3f72351080e1018a5504a20a0215bc06900d60134036804b009e03f47ab808d01120dd4a294281a37a01a4035804d00da012c02780fd1eae085c526832106ea21bc046808914b208f446e8bf316f60dac074828114c23cc48d185fb105213643848cb52b9d0a0643786091e622912128c2031ace2952101c37b058a2494470806900d60134036804b009e03f4a5f8f5681fb01b40358069009e012c02680fd171e080c18f82d5056e29341c58a5508fa29e41fb82812352094449281d911f90e2e15b8a4d009a01b4027806b009601a407e8b8f071629e420f84652b9d107e20f8a750dea0adc526838b14f20b54101822f20e2133c52881d906721ff4698441f871629e416a804d00da013c035804b00d203f420f8b8e87170adc52682d5009a01b4027806b009601a407e8b8f1b7229d4828838a856f0b5410180fd0662294415b847d14f20e948108a7501d613148868a54898b0234045841d1ffe3884231447d81fa0b54026806d009e01ac0258069171e107c2678a7503b2116c7b681c688b71d546e742b7856e080c1988a51009a01b4027806b009601a407e8b8f011a023c23e8bff14ea03ac3ac87e7130a116c6118a5516ea219453e447d948a0b54026806d009e01ac025806901fa2e3c53c847d09a10ade16a804d00da013c035804b00d203f45c782b714f21314268c41f14e9131615b8a4508fb29e4101822f08fa1bfc253c61314b111f640e8153066a409452c42b7856e0134036804f00d6012c03480fd171e023404787dd01d6327c52a87590fca116e101833114a2291486189891b4e35bc53084f708f90b561ba8a4d06f629541c1910d14f1080e026804f00d201ac036804b05aa573c22d8a790406076407e8b8f22ee25a447283831f31116e07e804d009e01a4035806d00960b54ae7820303b2116c026806d009e) (q (ReplayFast.packedGroup 6 0x49c019802f006207145088d89141a07240fbc23b03b20dac1b6832900f2262c50c8d95084e28e44308a408393049c681819e838b25cc488819f024e20b41b88f9e833f28f40cf80330062071451c8203039225cc1bc837f07060e144888a1114322834504927101ee285450e96550c1a28820e2c1c514120e1412541c5838a049c019803103ee24344d29271142a20941b8837906fe0e0c5088a19141a100c61841f7824e00cc017803511c62ee436f8cb50dba28d4516878d0eea203440382e90e1a28341c1823c838b023c5128127006600bc01a85950b5616b450e81c511c624dc5dc850f0dbe32d436d860d095a28d4516867d14421dd49c192b30d9a2844a9981d906f208ec50641c5806600c448689a524e2285468d882514320de41c181af25fa284466d8a0c824f00cc0188127147a0714508824d04160944516886b1482080c0fb897312220e0c5068bd924e22852128c20b049a21ac03b8a408417082c126411d83fe0e6c189870d210e09b413282512752142491b8047023a22c2128c39b0e1a07fc189826d210e235c207877f17c61b3c34a938f09920344023424d9432049c51e837f024e28f4125c033006220944d2899d17722dec96c8026838b049c51e83790389082e4398a38840700cc01a9610838b07144ce8b7b1f3d07de0938a3d039300cc01a87971fb620920e2c127104a28f2093c127145a0a3c520886d00ee28e20cfc28f1481049e09380931481049e0938a0d006600bc01a886d10e228e450c87970dba25cc472818f86f63652093c6d1024e2f6c5084127851e290407ec0312b96381c50c408f9452023c51e862d20c9023e36885ca811b18b4514408b81ba47240fd8043074206948618991024d0226195947680db1bfc69a82d7189901ae3d094c90932026a034c28b0506050c09d853b00cd013e0408d78809b11ec135826d04424baa025c02d137a312411282c915d62dcc594402d91da040cae840098d9612745f040058012001453c85cb14c9002607e8a49000a29e4382800918562932004c0fd1492001453c80091b06012c530800514f203f4524808b084e00b40778c3d1489012e6c180fd1492001453c870518562934190804b14ba30f45ff8c470b7a466c53a8a5504f609444f88759031e29c2025cd83000a29e407e8a490e0a30ac5268841011617445328c99020603a46238c0314aa00b61b98a56801334bc52a4005800a03f4524820d04060134027806900d601b40258825134a2ee40448b8f1b0635dc5368221044600b453a89a71122071452a8313133a2dec0468c230012106c1b3836d10920c84074863d149a100c0478a6101de0914522408f9e12092c2ff4009800a03f4524820d04060134027806900d601b402580092b9e20944d28bb901122e3c6c18d7714da088411189a71122071452a899f133a2dec0168a75011a308c3a68c49011e1e343dd902d108a2f542e0863d0a5a0aac532408f809a013c034806b00da012c00495cf1aca0f8c07e8a490e020014111831310e6122c40781a709890236002820d04060232044c203104a26745bd8005041a0224046ca512416360a044c08d14aa0134027806900d601b402580092b9e080c002820d01123d5c9d8878d1bda00b453a8825133a2dec07e8a49011e106c91b83671e0a0c842038a4d1e2e0574613408f809a013c034806b00da012c00495cf0406001410680891eae4ec43c684e5045a02040468a551bda00b453a808f25fa1ddc3a783e514c9023e026804f00d201ac036804b0012573c1018005041a02247ab93b10f1a37b40168a7519aa32ec240408d8406001410680891bda20944d38891133a2dec72f91a9099e29441f1841b07b20cc41288a4c811300b453a8203104a269c448899d16f6022452a81c51b050226002820d04060224528920b1e3e29f420d88691899022607e8a490e020c4c2ac87b10d32001411183cf00ce21cc0d6880f20621312016c203009a013c034806b00da012c00495cf104a2694706849680130014101802d14ea0224004808d14e21a4c41289a51c1a3ffc3c68ded0e9502360168a7500d201ac026806d0096013c0048f57000a0834046808f0f1e067c5c4400981120014106820301fa292411182210d220794526832103922964412899d16f60dac07484930c0e298400485f8839302247ea8a5d05aa03f45248005044207241508a6083933c240bbc4f1084502263aa802d14ea080c046808f039100b610180fd149202340448a5d041629540bb87550efe1e140168e3907ee294452681ff01be0ec20bbc20b14aa03f4524870d000a0834101808d011605dc53e825f0836118c4928da71cbe07da0bbc20b14aa03f4524870d00da01ac034804f009601340bb81c5149a2484859824d18461a4c7ab8d57171d097e43385911cdd082e07e8a490e1a00141898873041629f412f90d722c64594222832e84bf03f45248873041629f428b825e8417022452e80fd14921c341e9820a84bf110c52c420b90e603f45248313000a083410191631a0a20443c691650ff229441948daa811303f4524870d000a01b40358069009e012c026860314c218343088a59148a2fac2788f5701120b020bbc005041a07142139411124902261898d2b05c60412002c20301fa2924046806d00d601a4027804b011e013416280050e02) (ReplayFast.packedGroup 6 0x226a07ec027000a10ea058c7ff05cd02461948ae0808340445a240358e321482019cb5115c22d0c59d867f1cb100c638386991895004e1cd85088003004c0008f3f0006193c4358c8d266a215a001c0311bd6004c000900f09e23cfc01880030c7a19340078b33006a17ec0748033103a0c7c4128c9b133a1e345bd8ed10de500ce000801309e217ec1ce80f7006206bc1ac8e4f006500d631e8f091a223c32019cc9b0f1a1bcc786937b0081000e2788f3f201e0e7404681af01ee16242fb8c8d172600d47848357012207d400a91d723660f7c379815b22524d540194001873a004c04681af01ee208c0008645000618bc2c488d7006a063c7eb835906ae04544e5891e80030e74009808d035e0e4401880f710460004201833101fa21ac1338669006a02c438f8b331dde20944ce8c230366453418b8485083610fc423800f0f1a233c20987488003004c2f1803101ee041c0e288d7039220944ce8b7b0cce00d407e886b1666186c0008ed31e8103f60d7839101ee0e7407e40358b1200d20e4c031002606bc6008b2f15ae2ccc4f68b2a838b00c400981af0b4e300403288230bc603dc1ce81070aca37341f1904b0cd2162401a871f151a00020d1c1a301f604920d9ced91b9d062e0c585fa831f003400985e3006203dc1ce81071046136427884e90006430c0d99087000208440c741b381a24d6409240a19c3613c44dd85fb0d3a4d62000c005004e20944cf89a5133a2ee46118b7b1de202841948b751de610c404f91230afa000479740a195b62b647138a9e813f001401388cb06522dd477984311e82398c891857d1e5e01cc050809f11de245422783c905323ee20c7c331080613a4276800f087a38b447a8285028d056e04294eb1cb500ce5dd8484802700c4019801281b321a4006839d08060cc461f8441031e056c0d1814b002a03441ac403381b203dc1ce81af10d600cc41281b3133e0f8c71441b3801a03f20c7c4030e7503666f581888027063c009863701b1067e64d8b32831f235c0c4801301b32c6c3018b0c802706bc0c7862f26ca18b40188825133a308c5bd819f01b2004c7398ff92245067e0d7818f033e00c4316862f036620944cf8c49073a3fc49d0800f106a1d54633854311fe0fa4aa881470c5506ce46b816f01b20cc410840d9904a26744cf95e9000a009c5bd8c2311960e74194909d1e82398c218920b01b22dd20cfc031035e18bc316909d000a009c1ce88d7033e0af4412899d16f6308c4cf88cb2bd20ca47a0920b08622dd489180d981d231cc7888125114201cc7d980d9118623bc457806703820a4c7dc813787820f240aa8136831f0e74323864b001e063c0d7863d0c5a00c4411930f104a267c4ce8c4918463bcc422878d03660f8c46b8403106e48f4acb81cf0b3d06ceaf4819f887a23d41698484831f16b413b4189824e4fa201ac39d06ae0d6410081f901a228dc7848695097a13a42ae84aa806721ac0d7835113c100c61c1803101ee00cc46b862f155100ce0198034824f430c40f80dd094103f6133904a8067430c07b88230c5a00cc55881270c5e03f2093c127155503f626080fc824f2a940068ab500ee2ab48078f9281fb20740e786c708ce075a018c0f700622a940d78603154e0e7404680fd156a0034600886b04ce169c46b904a81fb03dc1ce8031154a180c553808d156200d4807862f27422ab446b8077155608041ab40b190360d5cade8edd040902362d693b304ee442a01ac0f7155100ce12285ad27660c2cb61403181ee0e7406e93e906b60ad43198aa8804f0234013402f831219ea014c64d1389009e01a8a3d1442009c3088a08804f00a45068a21006a28f40138a310c1a287403a915e805300d451e8383006a28f4412802f00662694471823d05d226745bd828f148200d40138a31006249c48e2836d142a284420d84271432100c053839d0051023e278870716ba2dba03ac70709e203e201ac07516f6009c5188035143a1c0c0198031012629045138c4706e2366450c4075804e28c401a8a1d0e0601d46238a1880eb23740138a31006a2874019802f00ea28444bc8bff18ee3b6c07e8a3880eb26b46a84035806a28940138a31006600bc0588609141241dc61e8a19141a01d446e818e80eb00d451286091412023c83b8a19051e29040198b7b145201d48ef8a1081fb3654506408f806a28943008a20806b009c518808f1c8a287407e8a09024e009c518808f1c8a00d46528062824f183c51040fd804e28c40478035145a00cc017803119de2844190831d141a0dd40f38c34816328e40138bff1461023e01a8a2d012621b44388a41147228643b380b1011e2832058c027146200c48a590af1421023e019802f00620dec6ca8427272e237201aca29006a0dc40138a310dee1a440198031001a2904058839f0746023c19a84f5172102c60138a310dee1a440068a41006a0dc45088f9f1212089403c84f506720cdc07e8418811f1bdc3c6898d0b8a2ffc64480b0806b009c7fd8a30804f023c512819f024e1b440198035004e19f4343867f146a28b40d981c90dba1e340e28a410f2e391c51c41c590b2215ca098662804f07dc0e2802683ef067c0938a11238e28440138973141a049c0478a25033e33bc504891111ca00cc0178031070207da0e4c973122223940478a25033e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b04597854b15d621c401f80771656013c20d807d1c8a2a3c01b8afd22d2018c3048b1a80fb21c40d79228809f00545608241155200dc594803f165e1d9c1ba8321065e01dc5958699009e189c0a68e111875013e00a8ac104822aa401b8b2903ce00fc597876706ea252c1fe83ff0a962bac4388077165627ac58d804f151e3d0c0d783ab0e061224024843f1ba9013e0f389771212325c3578683011100561978037048200541d28a8f009e2c34057807d077502be01f8015006e0904197910d11060dc45758b2915520f8c204840b22aa016c597886d17fe12042d58b2b1cda107c2ae878d062a0a243a7405b8ece0bdc02d404f802a0e9401b8241065e44345758b29155204d40548b2f009e1d9c17b8e5d09760572054cb1b25962eba027c015006e090419783a5026a0dc401f910d06622cbc27e8699097602bc6bc83d9104e1c0c04280a923a9005601b8241065e44345758331165200fc5548015105a21b4597876700ee0bdc5958699097605741ac8f17009e437a0aec3e3081643bc7424015806e0904197910d15d60cc45548b29002a0f8c205815d14561a841458b950f1a20b443695f7165d057601b8241065e443400a840b007e2ca41aa814b1fc210bc0c18699165601dc85c8b2e82972c341208cef10da025408c8bc2802b0cc41ac835723ae3c5c0278fdf02ba00540a580d0865f0e34560832f221a2baa197c037165a2f3c01f824115520cbc5958bff165e03ac75b8d8e871b2cb401b8b2904822aa41c68b2f268e257c5f9803f17fe292c595438d806e2ca41208aa91b2e2e9c4da897481130e3440a868501110e8e57580371652090422c8aa8865f0904554803724a62ca215ec79d03ed090615e824116190af601b8b29057a2a3c61e91e116561c5c597809300ee00fa15ec107006e2ca4049803f057a21b44388b2f15d61d9c03b8b2b22962b0444183f71e3a42bc5f380ed1e160c7215ec093007e00dc59489eb176a20b44148afd07520e8c38b870515d62b040318b2b06422c6c7d184df057909061208a8f2b822cbc049803f075a00dc594807719b22caa120c32f04822b021c3d2b1108d09063078240865f031c3078afd1b8a006c57540e1894a13ca01bc0e1006e21c45754037806e024c01f424198ee2bf201bc32f165e2ffc1978b2f0e1213ec01b8aa9165633b41208ac0865f13ec01b8aa90fba14242818371070e2f945608afd0232129c1978b1a8a1311543ee84fb0f1a03ac3cb869316561bdc84786ed1582083444186188a07115401b84fd09f600dc5548455211e2b044418cf689f7038422a803715522a3c1c9886d165e13ec27ecb2b0f2e2aa4441821709fa02f605e884689f700dc070886d151e210427d8b0d007a3b5a27dcffb0dee1a4401b8aa901c221b459782f708aa220c1d784fb0c72386227dcb2f165a03ac7c190fe848311544418d44806f13ec8f68047006e2b048a59578806f2a3c1be845511060c8401b8b1b2346090227dcd93151e24c456083890642006c32480bb0ae63d62070c4fb012600fc0708aeb181a2cac2818a8f06fa109c3cb8847137e369c6d18ffd15523624abb8ac08a07140c6068b2a8a0721e455480e115d6024c01f8427042e18646778ac081c3024c07084fb9c8e2cba070cc9f1582333c7a48f3109f600fc55483750a062b046678aa9151e0e3427d8b2b042e208c57e85090c122c6c07091a30ed6131c0748e0f13ea471227dc82309f514265988f3122d1140e03c8329086213f2279c4f32c5d13ee6068b3082b3269c448883f0fbe056227ac331226106960d2926f0245138678c84cd0985134e1c08ba2899f020c04084d3003208b2262c19524b512f626585270a5616048bd90bf254d12ee198828b1bc512c61f38a1a894f0e9405544a188ce3e0224cc3a1271102ae06e80ab2542035a24bd5371ae5124e34d8e808473207c11c447d923207da23dc0dd074207fc238446590364c2c06b444581d23d020c9c1930a05110e3438797294221144df89bd1b461d3436b85751df910ee21d88351366368c4458d7706c6209221dc79712f5108e3c68f91077f03ac1df44198d2a1a5c06841e383c60ff450243e996920de456343e585f620d21dfc7ef16910e7e04888ae87231d943b1815a86e725041f88052851b3c841468ab286b732e4588435182f2369c62c43358406056a197c60116190c660eb815a817b26fc40a8e748113079c6248c9d22120d1c0d980bd0409009e0138088800b001418c4157800a055a18fc0050ed10c7601380051e21047e0138005023d0c5e002802709610856013821485cf00140138f2485ab0014527429b804e001414d42d3804e00146ec42c9804e00148784151804e00140a842c5800a2eda160c00522910af60028cc0856f009c6b842b5804e0014a9c42ab800a2e2a152c0271cd50a86002802711010a66002802705490a3e002802727550a1601391068503009c00284ba84f7001497b426d804e27f2133c0052119097e00290d484a3001484c424d804e3e92125c0271ebd08ee0138fa88423009c0028f2e800f009c003420b804e21ea102c02710fd080e013887683ef009c0028b6683eb009c00288aa83af001401388a6839f009c00288a080e7009c00280728393001444241c5800a228a029c00500a506ce002889e831f00145c6415b800a) (ReplayFast.packedGroup 6 0x32e439870d0626126c8b140c196b6383a01ec4270c3100b615680368057081449e40298ba200b406080290d320cca014c02b00520e94016881d0ba200dc07185530d3a1a6c0689196805300f40168355006e1744081869b0d32206cb5880291932191466540c1805a17443488332805b00b4886802a805b03ac015803d0ba2024c01f80c1005a046401b80e30206326432285c5229601e42fb811309ee067486180cb021a26fc5ba410d85f603a4015803d012600fc2e88b991b4e0f5c0ec94ab22fd032e17d8aed025a2ce2016c0c100561744065810d020e0e9401b80e319b21744049810300f2300c0f780e301d600ac19e803d007e208c0f58aed155650b41bd91ef096238e4490826f0eaa308c211802c83d70cec3b383290b660f9c456925724c21c744d989ad136e18fc320879f02a22e6448981cb1122075c1e091ef08c234a4466829503d63e3a0f7cae9163a2a9c1f3837b00b5043601e96b08197024c06080eb0ba200fc2e68b39152e2bcc96f8b2f16460df408180ef00f231c47a083290d0224246d38b472ba626fc3c6802c818300ac01e83550dee174449890c91c66002410093a1006d02d600785a50c9a4eca04ac01726b1012e1a388fb120622bc4a686a70bb500ae01588711e6200ac43885d10096314c199404b81d61744049803f009628cc1ac404b950600f43078aba805703ac2e88335012a00ac02580b50ba2024c01f822b075a336406540b58126174401f919b006e038c081869900f2492c6018225121226f41b38b75018228ca025c02b012a17440498ac3157203ac5fa926b0ece1a64025919b016a0d64049803f24c22e74060c78d041a0302025c0eb007a2aec08c93e480570254049803f0056012c5618ab904aa04344368bff11d62b1448d8e6d1539043601e8093007e17440ce834e809702542e88093007e03ac5fa819d009503ae2e88bff066500ae04a85d1012600fc01b80e3020600ac03c81ef075e28cc7ce8b36812b00dc01e85d101c6414404a810300f21bdc049803f01d62ff408c8a33016903ae34886f7132d02562e880e30dee2ff42e881032b96578403c803d055a024c01f80eb012a26f4ae840959892089472a403d8ba2024c01f810d17ca0cfc01e904d1b26025401b80e302060c5403c8229005a26fc4de8da7044a2ae455f8d6f150508a6348878d033a4dfc23382431f91043696585d1012602541c68079007e08a4086926b15862b2455c87030ece22b4417926113660dc43c6819d1b4e1a64376820d241504362e88093012a0e3411495e100f208ac6c982e3044a26f44918093007e04345488a870ece10848cd84330e3a31cc0a89362821b0b8c19180c72a8e2bb43b3919b02190b8e2e68a972a8e2bca114c5d1012602541c688711b8a08a4115c079146600fa114c0931c8a49aa04acc77012906c6114822b03620b8c27243a3812631dc9658094871b174419a42ad81c61a441564375941e0f721acc33500f10ab608184670942527415643558ba20cca1a7cac7111a45421a1cbff00290cd608180368287050c1ed432f866a0682109c79f0426358200ac093065e0052142c2850d610cd60e788c880a7166c02989468667024c00ac0e300290cbe049862d00290c5680780e285d725b44c38cb71d6a0bac1058ff685b70b6c8ed42af8d2a127c363426b8666463a134c8e903ed090606180c9066908fe1bf8af283870e746fc416d83862c2206dc0db02d908b63058a8e842b07140c788f7112e40aa0b6c3a70afd05763c68cb6829708b46f687b70e9504d60e288f6825f13bc2d140a984d20abc13540638dfe1ee40369350806f024c00ac01500f209045548037165204bc57580631582079c48040638482018c597812f25962bac436801500f22aa401b8b2919de2ffc595867f026a2c340548bbd09b20d3a09ac063165e21b46778a8f25963b5a097c06308aa2cbc00a8079007e0904554803716522ffc8868b2b15820fb40ae40638fba04d4031910d025d04d600a803f04823142097c135151e005403c803f04822aa401b8b2915d6460c1c9812e826b1f7400a803f048200dc594807718a208fc59540638fba005401f824118a2018c0a58a8e80c70054120803f0fba314403187dd04820252097c3e700b5018e76b8b0c809f1e7c53b4015802a2b041d1804f07c6090455480371652005456081e700c62cbc3b383751295018e02792fd10e211541f1801515820cbc01f8241155200dc59487dd025e018c23b813520861bf4595815d83ce0c841ba83431c2a32743b98214826b21c43fb883280c71ddc2d5887104822aa401b8b291582079ca06806310223f4c38a81a7091a0eac31b8c5a825f4bf43bb843f087a11a47e98088809f00545608241155200dc594804f026a1d54097841b19e64842097c01515820e8c027886d065e04d424081ad257e1de41208bb109160ba43ff812f029b40545954135802a2b041d1804f065e090401b807d029a04d421e828919a9053600a8ac10746013c436832f1fa61ec421f81a71656122c174812e826b00dc120832f002a013c56083a300fa21b404482e9242204be00a8ac104822aa41ba8321006e2ca40f3867f042e08dc46f8b63015f4acc5864089a81a16942d5812f001d01f60328311050605b4a3340638dfa1ec4404404f84822aa401b8b29002a)) (q (ReplayFast.packedGroup 6 0x2a3a0cec36707ad02be01b8b31030a2b041bc841b030a2b0401b8b31033a2ccc05782a9165e16942d681ad15fa2b5c1908fbb121226f427f8e6304a50aa6057803716620674599841b030a2b041eb899d03aa308c5bd8ad7108e06b43cf85a10642448c57e82538c0e0c72057c2a9033a2ccc0578b2f04a60f5a154c03716620674599841b030a2b044398b2f07ae26746118b7b108e21243cf8321224655342f4831c84a700dc598841b030a2b044ce8c2316f6211c3cf83212246553418e8ec1035e094a057c037166202bc1e341ad887a357a0cec44115ae06145608fbb133e0f5a057c0371662061456080af088241bc56b40af966600dc59880af033a2cbc2ca82e90836061456089eb064220944cf89a5133a31247068c2316f63b8c23587eb232631cc891876d0631067616b8185158200dc59883130b4a2aa4007843f20e22b5a057c0371662067459780af1bde2ca2057c47305ae11d40578dc70cf502be01b8b31033a2cbc23982d708ea106c0c28ac1166632545958691035a0c3405781950cf502be01b8b31192a2cac37d8253137e369caa680af01d2442c1fc85f884a7094c42441ad806e2cc4412899d1846211c73e84b6833b0b5c20d83131552067431e8dc7166600dc5988185158231ac79b419d88e611d433d418585522cbc4398367006e2cc40c28b33033a2aa41778b2b042e20944cf89a5133a31245dc8b7b078a116c3278dc716361f0418581ad048a08b222dc85d23ba1e34a018b2c878b106c220919485df06141778b32833b061459984a705522cbc368811d033a0eb601b8b3106ce071a0cec03716620aa45978873030a2ccc28b8afd078a09820c2c367006e2cc4641819d0f1a2dd456b8403006e2cc41548b2f108e106c4398367104a26945dc818515520eb422d81a7151e0e7424441858736061222dc03716620d9c41289a517720aa4597819d0f1a211431e887309422bf42d69407075b3f4c81683ac833b0aa45978367006e2cc4412899f189206740d68245151e116c2d6846688b700dc598836705522cbc1e3c45b28190eb65958a4b165906b61f188d7106e16ac3aa940c833b00dc59881ad15fa06741d68260833b0aa45978313035a01241858311006e2cc41b38825133a21cc2d285ab001e235c03381a7210a067409d843f18dd0eb61548b2f0616442c0d68afd006e2cc49d98613151d0df63b8818e835b0aa4597831315520c2c188803716620d9c41289a5177221cc2d6837d22163eac33d8b2b035a069c5258067001e2cb429b84ed0b250df601b8b3100020df454743ab835a1202154c3ab006e2cc41e38b3306ce0eb45958825133a308c27782a90836212431e8ad7087a10fc0079655151e13cc7399137163513ce01b8b3106ce20944ce8c232326182c18e44ef806e2cc41e38b3306ce20944ce8b7b1846267c62489eb08620ca426fcc732246126a154cad7075a2cac258869908063b5419882a9075512ee2b882a0875b00dc59883c716660d9c412899d184601dc5948f63075a2b5a1e3c3c709632cb401b8b3103370d9c0cd44a796560bbe43582ef200e32ac3e6800e833b2b5c5bd8c23006e2cc40ce83291cc5128601b907888cf184c57e437d8c162c6a1b3c03716620d9c1c18aa886cf119c1b38b0d06fa2bac01b8b31070a2a3c24fc0dd2566103424c4477835e18dc6eb88d72b520624024436788ce0d9c23b449b8866075c16041858f1a061223bc37d15d511a633f805d05cd119e2178ac088c31abc1a08836885f00dc1bc8b3088470c4c899440b83fe044c6f343d7806e4182057c03716622c6c30180ae87772ccc433822484bf03c412f43af806e352459841eb87421c4c87d40ab83d62a3c01b8b3108f602ac5548371073a209457589a5067e085c5dc8ad717120cec59641eb806e2cc430586130c2207ac58d8afd161a2aa42de8713200611bc95343ad97b22aa40f58a8f2caa0eae1b38b0c83d700dc59886130c2207ac57e8b0d133e132c62492b31c7e02da1d4c71318150e9633e867f1652042e389810a85230ee414880371be62cc2148cfef15ad017e01b8b31166626746118b7b0642398c27f8aeb1656267c624896f134a2ee447189eb0c1a184402f8aa903c6085c51181d7112a23c40ad801f2586406a02fc99d184600dc5988b3316f613fc1908e630c060c7420d8611151e06bc3068afd1656267c624896f193a27ac11783a71d5e0bd44b580e9165e02ec8e292c305223b8c1a3821900bd0e360bc88a91b4e469c2ea8c5886fb00dc1bf8b3086cf00dc598860d0c222bf40008a8e86b318445474355806e346c598434f801a00dc96b8b30867f0f9c01b8b31072a373219dc3310d261b4419bc1b11b360aa216fc00d15ae110443583c7226a21645968dc705be13d4560800d006e2cc43ac8b64862b0cdca7442e3980a13c478485fe855b40b489c429589963b3c959412d873604b2121c1f30df6497a115c7b110150596348816508f64c62114c7851ef108963308e4d1511017e02f81b2841f00dc59881ef8c222c320f5c399104907661ca8217104a2df48ce41d5933e3eec560419d951e2b5c1c295c708620ca4724831c825b07fc85992e30d96159c86194b70982456a089c419271d04361889030820701cc47b40eb8c1a0752071c3131ee5027e4ce8b7b1846267c905820f013d) (ReplayFast.packedGroup 6 0xdfc0368c392522217c0748191239642042238ad6815f00dc598805f15d60dfc41289a5177201b44f580c5074a2aa410b829b0dba136405740c5806e2cc402f8aeb06fe20944d28bb9133a2dec4cf806d13d630846d886d909b22aa405785e309c60b1448a8321030902be58d92ff0bed018e01b8b3115d60dfc4418c9480af2c3414a8b2900be2bac02b86ff075e2cba02bcb0d00ae2cbc14a819e80af015c58685ad00c602bc59988670f72201c95982b3101d018e01b805f161a106c5988aeb06fe0a540318825166611344ce8c23018a211c17d878d0d320f3c9594057806e2cc402f8aeb06fe2c3414a8b2900da015c58d86d113d6075455483af104a2cbc4cf89a5133a269c2d68c4911c6308c5bd889100c62ccc4418e73108e54d4a1c8c730f1a03143aa87710eba202c0e4829905d223247cb82cf08c6068408782d280c716b4433806283ab017c57581d50b5a2cbc14a820f875e2ca20eac2951652017c57583af165e02bc59988670f72392c63240af80be220c0574185958204f6045822c815f02bc01b805f16622bac03680571636182c2f48a8f011634cc56040af80be2bac01b8185166101b609e8b33015e01b43348858827b00dc5988367104a017c31e899d1846220c424406d815e18f402f8aeb006e2cc420d8195027a021417082dd00da0754599866506fe320c8b38afb096e2cac34c935d0abd075609e8447033a2b5a0cfc19b1651067602f834f15d5066e02f83af15d501b609e841b006e2cc40cd8853088e2b5c194819d15fa16b4685806d1552544c595419d806e2cc40cd864f04c1066e31e805f15d600dc5988b33083606161bf8037190e2cc209ec19500be371c22840af806e2cc40578b331b8e1f043e58b2f03362cb2057c05f0f1a18f4441884b137e222c0ce407d87ee186419094c080bf00dc598807d166602bc02f863d0f1a06145608845137e222c217882480fb017c01b8b310c9e2c6c11680af00be371c3e78b2b0f962cb4343803716620b6442a886b0f1a06bc24683a718c22aa202fc185158200dc5988379006e2cc4412899f00be2ccc0c28ac11f7601f416f8b2e80bf01f459780af0f1a00dc5988185158227ac1b380c50ede1db41e8818f190a0614057807d165e03143ac8b2d027a00dc5988367033e094c0ea876f0eda017c97e823716561f1c76a8825133a308c107423786ce01f45978037166202bc3c68185158211544f58c95104a326c6e68181134a26741ff8e0d1772308c0c7815b11e610dc13681d70fd2288c10b841480bf094c06281d5030a2b04057807d165e0d9c3ac8b2d0f1a1d9c5948693027a067c3b6876f108211544f581ef161a06744cf899d1892308c4b78839108e063c1f18ed50aba55ac02f820f8f1a1f140078437082e3c2491941ef80ca4aca0eac185015e01f459783670eb22cb43b3813d033e2a3c5948693015e06140ea820f1daa4acc06b82832a560f742c58bfb09cd075601b8b3125fa18dc0f7419f806e2cc420d81ad192a1f14595413d86ce00dc5988ad703aa2092062c367018901f61b3807d0eaa031601b8dcf166101f60628afd1b6a16b44398185158204f44cf8c491f762b5c0cf820f25660c44202883510221c2c03e82fa833f00dc59881851582031457e8db515520e3c2d680af0f1a4d94497863d033d04f601b8b31030a2b040628afd1b6a3cdc55440c5818a00dc5988b29015e1e341b3813d1666209464d89a5133a2ee4611823716561ec41d64237908e060433f8dfb23860174150413d815e1ee43d98b2b027a2cb2065c313071503160658b2d10e602bc3c68037166206145608367027a2cac3dc86f507ea2ccc0d380c4829b0c84731413d86ce00dc59888250d0e0d9c057878d006e2cc40c28ac1133e26944ce8fbb1772308c56b8ce528061b5c58d84dd0776326c423813b83020b3415040cb90e602bc3c680371662061456087b31fa62ccc0d38367018b209464d899f0c7a3eec56b87f90cf502be0c28ac1015e04f45978257018a032c09d8b2d0eea1a4c0ce899f1f762b5c76a8cd50e92283c03483db06722d84366413b833a094c09d8b2b015e04f45978257018a032c5548873030a2b044cf89a51f762ee456b8a4b1666217463283d50cde4afa09dc0af027a2cbc12b80c501962aa44398185158200dc59886f507ea201c40485ab0622019c8388ad702760dd47b640c5875a061456080af027a2cbc59480c5033a267c7dd8ad7134a238c12b836710e6094c66a825b051202241748313100a2aa40f3823705b6085c0a6425b99aa3b545948037100e2034174831315521c8c0f382370d3208343a4806907b60ce425286f284a751d40ce40c584ae04f4597836710e602bc0c28ac10b5a34ac55481e704b6267c4d2899d192e312464e8fbb11c6308c5bd934715ae2cb41548b330586442484d82af018a122c17482370bae201c37f82171655031601b8b3106ce061456089eb035e069c547800f018a15ac12942af90e60c2c95f83ab28190aa6439885d1a12319212dc185158200dc79b8b3084af0f8c1b380371b9a2cc209ec4b1015e06140ce899f03aa312456b84e51c221d543b38b290d261d243a5828910720f8c03483db06720abc2a08b61001e1b340d3880304b6095c242406985120a0c034800f0a6e493409e425382b613fc0eb420f841e))) (q (q (ReplayFast.packedGroup 6 0x8412040cf8e0e033a164c39b14c5009601282c8873f01946454393873a11da097c6ff025d06de04081b6871b16f44e2438b8df226e21c4c7bb1e0d063634c818c86eb156c25143678e262342181c06506050d7e34c89a286b30e842054069851601a211fc23f033906fe3be81be86ab1a7460241b9837206720f2c69103c90d3e6e881988697409c0ea43438d6e06ea19fca0103350cee690820e866b54b40a343339d42064a18dd31b00fd0c56a39806c85df50fc0dd42e1893a144216fcf2104490b76301820e85b7130484142d98c56004215fc603157906f60de82be85af08641254015802a3f02169c01507d10b3e00a8f6e851b005414642cd802a0e7a048c0150121001600a80048067005401942c7802a3fa2162c01513350b0e00a90e48413005410440a7802a029a12ec01504b9073600a81cc814b005405242af802a44ea154c0151ab50a4600a87f284c300547bd425b802a544212bc0150d51094e00a9440848f00547554237802a55d2116c0152935089600a8ab2841f00544ff41d5802a2bd20ddc0151691067e00a83b4833b00545a6419b802a2c1a0ccc0151649064e00a8b16831700545654187802a2a620c2c0150e49056600a8b42828f005459d4143802a1c9a08cc5f10021043e38c8fca8213005498c81bb15e9025e9ac85fe81270ce40a1407982fa03f2016c397153500a600a8af715de2bcc57a8da9192a0dc498c8b532d42102c23d895c802b0054886802c802b043c060802901260d0c0168871002a314c97c403f8bee064c2fd402d80520304016803f157a452c199403f805a00a40608ae7002a00fc61e8a8a807f043c03c8093007e025c491890907ce10841c4845f07123d04084801a805b00a4060810f00f22b9c552802d157a024c01f809712463d1c1a18b14805b03040148aa5021e01e457383e7012600fc210814707460464545839306862c5402d82f7161e11744918c491cf600b45894119823221b46774147818200a45528ae706f600a40608aa5018200a4049810f00f22b9c1f3803f0842051c677886d162a016c79a8b0f211e2c420a3cae7063642ea09ec00d00d904de16386de821f030419a400d801a0042077c28307b20f7440e83392a562e1c252818a819b051c00840c58b7e0042060c62d002102de3508314815f142c2f940ab8042008c1a5408f819a0d2203fc07915c101b601f8b5080c745346bc405f8d42474a02bc9e5026d00de1408b74802300dc598805f15d600449ce8ac0802301b4008807f006e2cc402f8aeb15520e5402b8825134a2ee4595945d165a06c41988063075e2ca41f98ce080db017c575807f15520cfc56b4011806e2cc402f8aeb00fe2aa41ca8057104a267c62480b70662018c02b806d00be2bac1d78b291eca0a2c0088c8d1fba4f0c9aa4011806e2cc4123801080ff017c5758057041e00dc598801106ce20944d28bb9011e2cac031806d00fe2bf4389858901562e941ac40ab80c6015c036881b0d2602ac2fb408f80c600dc598801100da023c123407f806e2cc4306801080c700dc598835f0021015e5978057158200dc598801100be2bac3018b1b06aa267c62480630776317456b4063802200dc598860d15fa180c58d805f15d618445478355134e22444ce8b7b18460dfc0368427108e33c43c68fab16563b0c18e817502fe118c0ec919d05d22aa410683a12309015e02f8aeb05222b5c01b8b3106fe2cbc008806d0c06183458d8afd0776109c0bc838d1b4e2cac28f8d588023017c57580371662004457e80571666018c560829115ae01fc5978867044a098203fc0631582017c575803705222b5c5988b0d06ce20944cf8c49193a596459683af234e2ca405d807f103e030203fc05f15d6018c5608b0d06ce00dc5988825133e3124b2c8b2d075e2ca434991fd163600dc59880112065018e03f8b2900c6066c59740ab89b228ea03fc063165e2c3402b8b3300222bf401b8b31033a2b5c198860701564bfc4878b2a80c70d9c01b8b31104a015c0088afd006e2cc403f806315ad01fe4cf8c4900be317457540638776098202bc05f15d6015c10780371662015c3ee805f15d6109c1bf8b0d25ae209456b8c95133a2cac61188470f1a12dc3d28691161a1d2c14192b280af2c3459792b3006e2cc402f8aeb06fe2104586806300fe0f8c1fb8ac1066202bc1d6805705063202057c33100c201943c282011b820ec42378ce680ff00dc598837f1b99018e01b8b3100be2bac1bf92d315ad015e3bc806505060f3c3a7881d0d3e151c0428d3f1b990046586805f15d600dc598805716560dfc0318b2f00222ccc44183d7133e26744458c49184605e46ab884715822cb43c68637256620e462e877907c62b5c1988283079e35e43a7869f00fd004603685ad10ce4acc33d80af0f821efc8708010815f01b4433867b0332017c575885d0836061c7598df507ce0fdc56b8ac1066203749838fbd1019018e01b8b3100be2bac1bf8825133a2dec0318b33015e1e340628b1b01de2b5c1488d6f1cc22b04547808b155103be01b8b3100be2bac1bf8825133a2dec3c6878f165a031458d879b0f32269c448806d10be106c08780f301de075c46283af02b22ca40d083a906764d8c560410f963626745bd80371662017c5758d5903b22b0409e8aa8818b00dc598805f15d6) (ReplayFast.packedGroup 6 0x28e051833307a60a340478379020a0b4c05183331e661074167837103a606bc0068acd082e2b1437d869125660c3415c8efb139a121411084c7194e06440698124820b028c3d283328147023c1bc828d1e66107416783710ba2028c7ba81a90c1a0cfc389812b1175028e0478379051a00345668f33059e0dc416981050146053c0e9881506c243fc4df8da30db218345628177067d041614681ed067e1c4c08241ed8c1a023a082c08f06f20a340068acd08622adc799841d059e0dc40f6804306261e1406781050352101c4d041ed811e0b3c1468f3306ce010c0888786829f0a340478379001a0b4c5668f330eaa0b3c1b880a303a643fc4df89c11c1a183419f814f0d0e2b140bbc0751175053e14681d306f2183419f87131e66010c6d18371116616c42d9834f02ee3aec562412b80863aa4251812b001e02540b489a08147003456687550626211c4de8c49106e0f8c899408f883a1a9414682cf06e2062c1908377030e003418a829706261e143bf877503520fd4169814f030e083c3aa822f05ea06b403f8fbb07da479ca5a8875137a2eac4d9817b04e209d4139884718e622a40eb81f70e6222dc46688b303da0934051808e852f00340ce831503160ddc0c3841d0eaa0a341678371035e0a5c0078307087a26f48a08485083612da21ecc491f7620dc03f83e3087a121225bc8470f1a1e5c6918158852f4504167828d083a062c1bb8187001a0c540ce8297035e0dc44a983cb1eea54c214bc16f06421d5420d81ad00fe3eec1f691e7296a21d44de89b321fe31cc21988a90376073c0fb8f75118623a40a782971ee20d22251c0fb1d51107600680c106e20b3c14684a31e6606bc199841d05a63dd425384b182d625aa20ec3330946107439495311e660a341678367094f183419f44a3862a107414682cf06e2062c1bb8187035e0f2c7ba83bf2a621d54032830d07ea25ea20fc5c3075d107614682cf06e20c4c386841d03160ddc1d28186883b0a34167831306e20e9479943f5883610c424292fd00fd0e3e18993b30b5617e420f8d42812b473404a435d878a1d22196c75916810b7e19e838f05bd0cae3898295008612f216bc42905410aee00c869b09ee3c2425542a98622032a0cfc605030d032e1e383cb00cd02263008198806f21cc065401d8eaa030401b801d0552111c0cf840301120a061e383cb198e0aea044c6f508060cc4439800d078e0f2c033831104020914a4c95951fbe3f84299808917660ebc3ed969f05b1067e00e80370552111c439800d00da0a040dd875503160c8401e83c707964bf4033831105761bd43868159044a085c0cf8e52857721cc6828811035a40d215ad49d265100f60c58873051a0ddc3868313030e34140d682f4803b0aa415d82cf001a06ec03680c103261a940c5832103aa083c3b2876304ae05e401e801b11523dfc00e80c905690aee006825b03aa06ec03680370182064c107875506620aa422383c70796455403382011eda0d741ab8159002a02ec1b891b905760fec40b839105ae358215dc755006e111c00682a90662096c0ea81bb00da03040c9820f054e080415d8f6d04de056400a86871e561a8c8dc832b065a26fc4de83fb1c861d341c885db0e7224e4101852f22590a9e15383051af10c262d68d908503111c43982fb0376083c3aa878d002a1bd41fa8809100e05bc18885ab0502019c0a78390813b18040cd4037801a01b415484470612024403f80c103761d5420e84a30dea0fd401b868d0d1e1cac39786910dea10c45ba8193041e1d544df89bd1c86232c1e483c102aa1b1c1c884ad040602742ed403782de083c40c88b3116a26fc253843107920f040aa80370721129e45989bf0e5a2dd2252d23304b9128e20e807f00da10c40dd80911e560562245c8d70b564eca20ec0c1032616cc0cc83d50b6210742d9819907aa16c41e59330883b0b641e3841d0bed121e1bb8186883b12947f9430986120b3c0c5807f03aa10740dd82a90d4a3eec49189bd001a075403681790d4622a403e4309855201fc3aa8309088e3db400681d508ef0f9c03680151a8d0c2622381ff044a07e403f81bb08ee0c2486183af121d11de0ea841d02b20a446d389bf001a1a8c03643098eaa0c220cfc41b0916121c0d7819e86131a4437a87fd0d8d048616c855d02410b8619c800f0e8a1b0c23b42238df61a443de822306121bc440582e10d8d128618791f0891309bc27a44798d221bec44e4477819a0f8223ac3ad121d11ce299826a88cf1a5441040a18dfe028222dc69d2a451146a478b22888f06ec3ac819c88831a1c3d18c1888771c4c367428f851e544a217cf3305ea0a321bdc37f06f6089220fc3a7091e05a409242ad994e0ab220ac7e30aae1fa217fc41505fd038627b80e082cb1bec0b241b580c206d220bc7590875102e6918982871b19341c6413f80c2408a008c13f00210fce3108010828305040084145828a00421f4c65b00210f76325801087af191c00843d58c8a00421e5c63100210f1e3178010878b150c00843bb8a8a00421dac53d00210ebe5d08010875b171400843ab8d36006427b8e308753158c20f42c587420b120a6c3790299084e21b821281c31a7c070404d88f2013218bd10f062d097e079825e814301d405043a590e60f2a0dac2b903690e8e93c81468483)) (q (ReplayFast.packedGroup 6 0xfa11dc0c5047507767db8b150372183403a8b04824b0e9c09241c183ba070490542fdac6e269213dc27b06c90b7616e89e685f315b45bf42eb993a55ec48a42999cc60a6216dc37100564b8c12142d396261a0458742bd89e20a7a149c29310490abe26c829f875a0f542fb421d95be27ec4c083292246087214bc463053e117a10ec27b122907060e0821c80a710540294293933a308c336428d8c1a2c02029c0530fd109d619491230639009e01381f482bb13640ae423b877608ea139c5f70bf213dc22d9358807b00f40a28fd284cb0bf455d416782ce2b7a131caf7072a2ad2121c37b2d42075211dc4bf0925068e0cd811b8c02064a082c3c70196235c188877907d6123a079c26304ca1c6402340b3903a1a8434f811a81470ed43a8408f83fe112c270404d880606a44ec81ad001e0514637403d8282086c78280cc805700f407981990056023c14682cf1b6a066c0608601066500f6006804d051a0b3c0158313011e028c1b8803d020a02cca0685a504360f541d693e681670bd421183131fa61ed41e68651087e068c2fe93b3277602cc26787f504c9086e1dd869f0e91064621b87ad04360e1a0bbc3ad02ed055634e8e1c807b0dc4167828d0146023c015803d020b1c0418981af10e60bd494583a5205a0f34328838e807b0c54079818b002a00f406dc13100fd00f618a80f3002a056401582cf003a0b4c0c5808f01b600f40a340db8d0e04144b689bd0322500a026c2cf0056028c1b8808c805703cc09e80f300a2028c14682cf06e2210411d82530056064c06d80750e0e010c0d7804d1d5d00ae07980a3051a014411d8155058e0cd41df801d05a6062c190802b248d08ee051828d00a20b3c1b380ca82ab09cc079819d108201440c5820f01460a3411782cf06e2090c19a82530ece01d441a8199135a18fc32081af1d5e308c4b580e9232602ec0fb81f511b20554060819282ab22fc41a89b31b4e22a472189ad064216cc92385db04763cb435588a524e20d240aa81388487014407980a3051a0b3c1b88125033a062c1b8824284e70144051828d06e20b3c079819d031609cc3b38147024a090e0ac8797048509ce079819d011e0b3c41a8dd3135a1e343cb8c2302b2017c779807e805700ac0ce4271903a1a7c06683de84d30a0ca9581ad07e6195a0a7c3c50359014600680f3033a062c047828d059e0c54028878d077e1e5c0ac814f066a1a640ce87670e9609bc02f807f086221d20a7c6990df61d24134814f293909a634c86c683db464c422826d108d014618a80f3033606740c5820f051a08bc167845503da165c2cc8269066a1d9c41a897b136626d421b84391732383403981d70fc623dc17c805105260c7c95980a484d303cc18a819d01e6062c098807f01460b3c0d7828d06e2024c169801d12ea25ec4da8e0d2b720ba41e383f483db03cc0c5831501460b3c0ce828d06e207b2126c1f304420992121c131012601fa05bc1f3044202da105d10b1e12039490641ed826201fc616801d0ece024c0a341e1861a10141418456812706bc04981ad019610144a94093878a04fc065406f91e6255c17c806f00e2190a02fc9d90d32017c3a483c507760ed40d6800f25fa024a0e9c79f057906a634c87c506b904960d7812483230d8c42341779e0a05ac34f920c82d71d241e783b500cd01368b681910c6e019c280804d12a503ce06080f282c7442c6fe414f88f24aca095c1af01a725ac0698eae81e7028c16781af051a0ccc1b8860d067e3abc4b58603069e034e2588094811f028c1b882cf051a023c1899141226502be07c80390bf1028e79984870315023e0478783059e0a34069800d015e0c5404780a30336062c19a80f3014a0abc28682530bc606740838755045e11541b8812b0c2a204c4aa810511f2261c4de87eb029e0bfa079c08f01460cd40b188130cfe056439480af001a0c5404780a3033a062c19a828d059e0dc40d780f30c9a13e40c685f704423c22095c1af0e5204ac0ce4163811e028c0c58321033a0cd43aa90a310263532095c38d01e73bbc3aa829300ca0c3415c848507ea06b403f8fbb07da557ca5a8875137a2eac4d9919318e605ec84f826904f102fe07980f1000902be16780a3001a0c5422a828d045e023c19a818b01a606640cd8321033a083c3aa80770256308c5bd894f1ce631a48c981d703ea07dc47888d9017e0d040f081e9106e087417f89b3136a3a1470687eb015e22cc2dc85bb000902be409823b01e20dbc42180ae817f067463481d711e207dc0cd820f0eaa02fc29c86b507fa0ffc64b82ff031e261c2cc87ea817f066c3aa84b5095e053c0eb820f02b60ffc41b89b3173222a435783490d0a083c0eb8005017e056a0a7c2931ddd04ae4d6883481a700340694087810e082a069c28d0146023c167837101a6094a015c505041e16cc2db85b5033201d40ac844305d6325c3a692350d5e058c0f0802b2259041664b8c4908c1028e04782cf051a0dc41bc800d014649ac069c075008606bc8b6931f2282254c77740a3867e1834069408f820a1df4959808f06f2003456680a3020a1dd47d78f7506660a341678f3303520dc42538125808625ac75482432ade13ac16d41058146023c1bc800d159a3ccc20e82cf06e23eb49478785085e06a4156819102d60492069c0c10665) (ReplayFast.packedGroup 6 0x922037cc23084e33c44238c7302fe17a4108405f884e01f2012c6990f6200943a5405987761d4a00bc0c1002d014643986ff0b5a3f0c959404b958637bc5618825133a308c4cf8c49159a274c564804b15720954a9a884718e650e46e7878d002e2dec61186d10eaa0bec3ae87710d32056c4be87af1cc6492c3e1816a809720944ce8acd1b9e2b245bd8c2315861b443aa82fb0eba1ec402f8ab7249610c48918298804b16b437f84a8802f00ac006804b137a261c484802500da051c00b819d0ece064c0c5820f00b226cc5cc8e4300de0c848919193019201440c78317097216dc06185da80b301b4107896f00b20c84891919300a101be1fe81e9214d016684d92c3031d01460fb81d3194241ca025c025028e005c717819c804b00945878017162a00ac6f74025804a518400b8025012a003493582cf104a222cb32939b1b522bda012c00d00de40bc03780590096005c028802480df005c02c804b08aa14140158825004a267c4d2899d13de2ce459e8b35189238345dc8c2312de3b8c9619259192a063c422807104ce09b430186dd0fd2085c037407180e240ec029402588aa20944cf8c9719a209041908825133e31244b7909b133a2dec61189a51772383401284ff1cc611a45a087672586063c15580ad83a61f8a02cc059205e025602c801700a2005c02c8825133e312448e904880b300ac02c8603057a2c7202cc2bd002e37bc7db404b802e49ac69c82bd1175005e01580bb028e012c0ac867f0326062c02c80a5002e0c8406740178326066c300819902b2097433f818b10e60c84063822505ea038c20d83e305d6242409189af02d2025400b91cd015a0f54adf82d882474cac0748368819f062c0ea8257292e17549ec4059819e16b405d804b028e056433f81930316016425685d30bb22454457896d135a23ec6a8834703aa079c1128d2b02ba00d202cc0cf0b5a012c05d814702b2064c0c58059018e089438c8043127e494429540c78cfe079c60b8feb12be17544574059819e02ec025814702b2064c0c58247030e031c7f5822500b211b40ea40599b6a34ac3aa878d055e0162067c0bb0642062a064c3ff0192525a05dc04b01762c3c1ad907d16222af401589e3104a267c4d2899d18922ee46118b7b213601741e8818c8177003406780bb205d00f60a08481007902ee06780bb0c062c743088a9102e6209444583d526ca0d82067c04b0176033c146812300562092091c99f134a26745dc8c2316f618345848c4912de426c64b8cd10429033e02580bb019e048c0b9817704832d1433f8a03104a267c64b8c491966414c84d896f02b6092cb35417782e6012c412899f134a267464b8c491772308c5bd8cd1213625bc0128177042b19fc02e818d89fe0b9a0bbc5ad155a1c64021893f0a5613a42d741238176033c0b9804b024505ce16782df26ca24fc26884c505e9048e2d68825133e222c64b8cd1004a05e4301834b154e21cc0d78d2b109e043a067c0bb009600acb448825133e26944ce8c9718922ee46118b7b19a2426c4b784ff0c2211a454940bb9a722b0c566804b158a22ec01588250322267c4ce8c2316f603d40b9802b0bc62b341ea9365079609542408847063a1e3489181772495012e067819303160cd414e80a1014a00ac1a7814701420c840cd822503ce085402588130baa3d845f8404b828e08940f383210142066ca1582c70142066c190822503ce50ac0248873035e1a0c3428321050a079c0258f6b12be259c4b48b7b129a24142ed90a5145e02ec1f1807f02464afc07480fb238a003c106818c80971dc4120804a853b033c0c9818b028e0cd40cc85b30c02066c37f85ad00560b4c34c87b106ba064c0cc86010336089414e845906950b4e1908147003a0b1c4a888af03aa257c4d688fb10e620f41f180e3044a079c9b486b2850b079c3b983fd14dd085622c81d4819f003419a828513c62af45878b190056033c0508825133e26746248c9d26123eec6118b7b21362c4c569820b2a9201240a69109199a481c502846b09fe02ec57383e302b60c9c0eb40cf850a2af40158b19161e0cd408384830dfe16b406786990f620d742828abd13c61f7455295491e6e267c4d2888b1892238c84d910908d605e410a40cf9616120c58782d305f6446c5528043025e033c1a583f7084e25442f28baa864f21cc0d7856b02464afc9c24285866a0d5419f802b0c1a0a14050820b15fe277c0128aa2850b180c19f802b06aa1ec42418b1d13ce00945538d2b2bb900960f38f37133e325c6248c9d1966426c4b79109064e056c012828484171ec4380835f02aa082a1b0c17915d90d76021893f0a5613ac2098e8909a90d5619a833f0c1a0d540508aff05de0bec340911b069e2a8a1aac6030906224c58e8b271f0a1d7488d8aa7008604bc067834b16e226cc4d68da7184613fc0a6842706390d3e38080f9069300e41a0c3d5075a17e219fc3350c06183455f8abb01433cfc37f80a1205a0fe215dc3bb05750cd612382bd04b90a7643987b10d321bfc14e80ca86670514118d0bd019500c634c80310e0e13c41f48230863f1a4c13483c5027d0b8e87f8791083612245ee40579ec6482c7a083290862015a018c3ad06aa1a641718031212249dc18ac3bb05b10c4656c8ad31aaa2b42186c3ad07760384255403f89ee)))) (q (q (q (ReplayFast.packedGroup 6 0x604925821704260402091c7972326031a088c22f0bc6007c22a800d021a2d140988ada821b003401b882507a2267c4d2899d189232747dd8e0d18462dec7718c1315c6464cacc84ff0f2e0432077c0610efa03ba049c3a70125039e3be80ca81a70e9c095401f806e044401b80e7020e00dc5a08ac901a60b7c412899d16f6308c4d28bb911c62ac422a821703c6464427f8a2303ea0a9444c823d003e14140609048823f190421a884881a700dc00b811f0182034a08fc11116463edc303832b1609034e01b8111074e06bc0699048822303040dc40ed84323ad41b580ed023d0436063876d0975040651182a0818f063c15581ed0fd102160158037158a2b244f68ab6806f00ac006803681072a840918af08103069c43985ad180d00de00b80370102020c036818b002e00dc03f8085033603040c980891f7624242228340810b01fc7dd892300da1bd415e85ad052a06640c980cb0c0a061c0a681d505861084893878d05d247c2041c017006e031c040c10102221bd434880c1010a02041ee81450106043416c83cb0569043620f816a810705141ee80830dea16b41c583cb06721e141e380cb02da08ac2a482d91c020eba042c0c10dea40b40868151010a003c1e580cb0f0a0c1440486731015021608886f5010a05aa0b6c2b1054d05ae3488f4e82a340b40a8800f02fe088a0a8c6f50b4a1284065410d8b5a0e2c348838902a10406088810d02d6069c1ee843f028a0ccc0cb81010671043643981af02d60f1c08680ca82d721cc37a902d07961e1440388090b56331a088c6f50d220f541d68d1502220eac0a8814502420f2c3d8877502d5054637a8691055a0b82088c6f501821a4468a83ad07aa0af489e800f028a0b641e580cb293a1e14a8a40c78222031c09bcb270c060bc2063c111002e00dc37a8691057a031c0b64111806e044409b80c112b104de00b86f50d220af406382648223044401b8137002e57840a8820902e7005c14a824682a305440b4c0c10905054608386f50b5a0a540a88775004a08ac18780ca82a357a47dd8923137a0d2c449842103b6117c6ff87a918e60ba40a8878d22d652d2088c111006d055e15e80c104b9031e1d680c6829b16b4439936507ba0f2c065902d045104de0888017018204dc0bb8482826f03040c68111802e1a4437a80c1075a0af412e80c78692096201bc0c1006e062c0368159032604440ea80c7033216cc1a840c7806e044412b81d502b201b40c58169002e178c0fe81bb003a00543438b711c2226d449189bd12e23b2442388450e6610a40634111818200dc0c98169002e07a40cc809d032607a40cc8249033d02ae7089266806f05a40608017006e02ac087cd13159a43b457b40ab963207a49704037818200dc55e88bb006e030455e8169002e02ac0fe928f104a26746118255108d02ae00b81731a7100de0608017006e09b40559643021e0d2c412899f134a26746248bb918460b744b78b711d86055c449410f95ce2c2c74a91b1048e2a9475685ad0e16043c49f80430b1e04441e584a100cd02ae01b80170d4a02ac5778179026b22a4892805e815720940608169006e09b414085e30772267c624896f134e22444ce8c23134a2ee43a68c9d111630cc09a83f716e23b0c76480ab063a0a847d888430aee15e43438e8f072204dc39c4135933a308c619899f189225bc5bd89a51772276c578947b064205345338e8f2052094409a815a85032b9c4438cae84db005c0b4803703fa0304aee410f8b5a043a0fec775007a1a4c1ea83ad05b20f2c06583bb02d60a0c19c878d00c60f841f1841b237100de0b480c1002e00dc58881e92c8100de00b8169042a00dc0fe826d104a26945dc917514965a1a136c0c102d207f4133c247049321cc9b281af07ae0f740658303001d09065528123162508563ba83c704230c7c06541fd82d2030400b81e982e607a412e4037806e1c3497e83cb0f0a0a020f4c3d510e606bc9d985ab0b4a032c97e81ad1f7d05a6060801702d22c640368acd15c63eec484899f0c1a2c2438581e908222bdc8d88ab500860f2c08880671cbe07f4187820d1fd907a658c806d035318340b98b0882d3030400b8169031605640c9807f035205cc0cd80890bc6062c0f3c07f02633eec4de8909064610c4098912305a20c720d4cfbb137a248c1f6832303aa0324aa384211bfe3b2422f8c730f5a0cba0c6cfbb2bd105de43985ad137a091c9b2863d0796032c42287850f1a3de20b4c17702d22ae49698ab682d305dc0b4882482ef030400b81732242005c0b9817701820634412899f134a3eec5dc8adb22ba2a7a0c6c01702fe0c4c00b870d10e6458c75c82e505ea09720b9c17302ff0f2c3c241778182005c3ba817302fe2b1455b8825133a2dec0bb8a47153905de386817682ff030400b877502e620944cf8fbb063505de3ba86931e8a31120b9c87305520c220b4c99f1f7643b4567415d94962a0209ac24b04321b7a091c2fd1049040e08182fe819f1dcc1be40c78aee0a8205dc03d07b638b40d6910b078a0b6204ac5ef1a8101f6412899d184626945dc91c3133e24cc33f8c97189201444d3889100fa05d42159439026a0a5a03ec46907f63732028c773106e0a8c35740358b5a34ac6c68034805f1bfc2d6805125660ae4159880f205a069c01740718352) (ReplayFast.packedGroup 6 0x2a7417b800d159a20944ce8c231e16269c44885e304aa31cc424846302ea0a82025c03700a62b240068acd000a2ae4412899d18463c2c44589d300962afc7388c6903ee095416a404b8036014c01b8005001a012c37d8ac9159a2ae4412899d18463c2c2f18255108e31cc424878d1a46102c0aa934502de0a82029c00500a60b3ca6d4053800a0b3c01b8825133e312457989db01822b9c0428fbb159e26745bd8c23134a383444583d1002e006c0068af7232613fc301806903a607dc574822f03da15ac1d68449216e2b943aa87590c1e3ec454389d902c5006e0068037000a006c12b819d02b201b43cb825b2371006e00282cf021e001416780650182014c00d8ae70c06021a00dc053018200141678065002e1a9403c8b112cc20c840bc801b0c2222a46d380c300be35640378920810f0014167811115dd01e600282cf0525014e00282cf00ca31e40294065800a00dc5628255192a2b22029c005006e5992002c02b0009007e0068252800b003400f80c1032600141128079033200dc0368053077e01941dc81bb033a062c04986410c7e0c8410980c9010d024e00f803700da014c0dd8c4f0339001600f80790332001400b80c10326024c04e40878b660c8410781f7117e021409c89b3136e3dfc459868f017e021a049c125048d01e60028017003e00dc0368053077e01940dd8447033a062c2f18079044a0c841098c4f19fe43fc21c82a1194230b203cc3d5075a1a4437d807922861254a6680cd05b101e637d83ad0d22230427b8121028a033400781f3036d019600f806500d9014e00b8053078e039c1084053803e014c0cc80050da200dc036819d031608b403f822f06463eec48489bd023e10cc6348073039e236c46190671e82070402b85ed1166245a029c017003e01b40c585e3018e079a002c01f0182064c03c8199013a007c0c580370182064c03c8005088e06ec0ac8687033216cc45e40058a0a007c0c58037033a01b4060819300f2001403f81990b6605643cb8253041e024c1128321042e084c0648daf1ac21a2c21c809f131226cc4df82f3010a31a4029409f9b4e368c8e2825f0db900160cc8159041e0c8c7dd83ed137a047c2198c69093626cc4548261068a1a2434580c3000901e601b801f02b2027c112807904a600dc00f819d018e111c0dd8e1112da5172063c0cb018e053c09f40c7875a032c20280ee813f01e42f1801f00da00dc0ce81590f2e094c04984470376110c70889bd108a211c8c984390541024e065877d03c101e600f803700da06740ac879700cb036c0c5401f801a00ac00f40219646181c582401f80f2008455f93d5157e007c00b8295057d008603c8021164e03f400f8017052a01e484e402180f205a40638093003e01e4412899f133a312464e8c2316f63b8c01084ff2326027c0328c6903ee0f44069818e80cb00dc412899d1846464c5bd84ff134a38344cf8c49003e005c348808503a607b40fb87e10ad61d5422880cb00ca09a204fc037013e5252063c079018200dc7db409f806e005c14a90748127024c03c820902e6007a049c079003e005c092816880f300ac03c8157003d01e6083801f002e178c1d6829f068213dc27c935902c6024c4128079159a2a7404f9201156d01e600f8825133e031c7dd807915c5031e01b801f002e0a7c27b834126b20eb427c8163012628cc15e80c100f20c6a049c3a70df60c1c126407987aa0eb413940699dc6031a00fc02b00d22b1400f800d159a00dc7d78825082e2b1c4e98079002e03b42f1829b153a024c07ac0c1048d03b664a8c9b030220944ce8c23134a2ee40768a9d2322085c08040ed882e2b1c0608abd002e024c07a406981da01a458f860301822c42011c2830195008601080231999014e0fb82ed00a503b600680ed00d204da076c0ed003e20944cf8c9d00d211543cb832118220304823829b0221043619d89e681fb181c58440d38eda373a034c5e300f2005c00f8037001a03f44f98b450642034c4128aad133e26944ce81e3042631247068c2316f611ac27f831d0836043434992c3010a3d5c0e981ed0ad642dc3aa962f076a0eec19c92fd07b201a41ed410d801a2d1459f904f065a12ea069c0fd01a60432063d2c3010a074c06340d381fa030458880d3051903f61ea8079001a0ee400f8455104a26944ce8bb916f603b40918ab50ac2085c190951301d205f407e8ecb0db9048e2f18455022332543cb8c9b030220944cf8c491dc6267461189a51772383464e92c312de0c8421b8c110542048c10b8a2281db007c412899f18923b8c4ce8b7b134a2ee464e8079001a005c352822f0222280c190846b0256024c0608a9b163227a49618085038a03b40d5412b801a00dc4b14111845e20944cf8c491dc6267461189a51c1a327422a92c312de0c846088122821b2a4c0608e9e8207521c77e8b4a810b3b8c961896f031d01e603c800d010a2b3203cc01f08aa04440818825133e267464e8fbb16f6304c56d8a9f15aa492c10b9513053601e48e24103845e044400f845502062b6c75f8b1f1f7610c483389090bd25532081d24b001a209408683d1133e26944ce8c49193a3eec7068c2316f63b8c6098ae31392448c09187972326040c20a4111803e0444412899f1f762b6c54f899d184626945dc85e3001a2b8c3cb8c951936)) (q (ReplayFast.packedGroup 6 0x1c641624053800a07ec11c847b01ba4e0c86192b3093a17dc18784990c7a1944334866700a64eba032c37f15ed00b60168af68057019401580f481a70e1454940c9800a235c19295a929d60b94822402b800a00ac032c00510e600041b880651e2a089c00181af009204a407d80b50616123c24683e311ae106c1d44097800a0bd42118097032a114c46b85ab04ed0196000837107aa025c060806504b9025e002848b084500ee1c28a84802f0eb41dd91ab012d002607c81ff001100460028f75081e1a4437d803b0259000600880170002030e00283ad21960a7a04fcfd90781024e17d8c97189220dc732809307ce2b9457683b315cd024e56c8681062100466e583e5002220944cf8c49229e024c000c00102d1024e412899f1892175c00283ad002e004400086990126050c68e88208127001400b83ad0022000434c8093013e40f205cc005075a1a649ef409f801a0c341ba84d6812700141d68699006e07bc410803f807e1002008c0010182120c0028017000203043d88699075a0044a5982bb2079004600280170d32086c81e4001801a005c04f82950002024c0618825133a308c008899f1892567417c80b90c06114205cc0c3002e027c14a80d68023001400b809f0df206fc14a80930192300c069882502a626745bd80110eaa035a008c005002e027c37c869110a21b2426484c103f2019c1d780d5002202e406d80e91af9036e00b809f052a57a2069c005002e027c1ac81cc8193001437c84750062347204fc00d0126027c17d80c301a600140008093013e030c064812707462094701899f07c6399464b932123a10326a0f899f133a31246118b7b2b3a5114ae8947102cd027e049809f07461d9c064409f813e030c06b403180ea00c206bc09301a720944cf8c4901a5032600080c915bd034e1a5918d2bd10326000809325a62bca061c2bd002d024e0068092816711cc0024093800a005c0608093014d027e00280170d32031411d903c8127000c0024001800a005c06080a7002e000406080a101250256002869125a1024e1a592d32bd1023e00285ad06b20e840218e230a56159c3c4402f800a16b437f83a1008624fc9cf812f09d600bc06881a4805f40b4996800e8003001400b800110e600bc0534017801a005a045c171000901de63180048097001426580dd2006035c232914104d501069c98004802f012cac580170096300c01494cb002e012c6018029192a4b4c56f4017800a012c00b80c100822d145718b1918060ca4a898ab50c1a184458481eb1535010606080771622590402580770bc601044d6957080ef01dc060804b002e02143c68c832ba1021600287750d26086c3a490c310420ebc0fc8e970d921c2ca4e4077904a267461189a51772012c04280772a7e179c6c04085809620944d2899d1772308ca9f80770d0e35dc351805d027501de56e92d315e1012e02580c116324b8403b804b15c62d145a78825133e312400b80c116320204501901f2586063c19489a517721d340428b0901162ad45ac828e81172d141e38005169e235c8f290c3010e14b41dd8102810f0f541d682d9079648e488a4085800a0004b4440778096005c06081a916310146ada80048097012c060848300a20012037c00503fe10ea028c003048d012e412899d0bc6012c037401b800a0e6c0ff847101be3dd4047401780360144593969b00a2005c412899d16f6006c0028b270c0e182c5848a9b011626aa028c01700ee005c0288adb25a62bba028c017003619fc412899f134a26744d38c9718922ee4611889119a201448e180c12bd2021408f808108d1021657483e708423b2418e4017800a006c00b8b35167a2b6458e8431192a2ce43058a9100570e4c0018482802f005c00d8085168a280c5938ae30cfe0ca44128603133e26745218b19192e312448a8b7b156a01442d8809504320adc466928917de31b43aa82fb169e36740154085818201e4060867f104a267c4d2899d192e31245dc8c2319a2014402e805f0096047c173808187e220e2032c0050736000c6da81b50195006e032801b00ef2bb49698ad88037019460180c100362d1458c8ae315ee19fc1f38329104a267c4ce89a72872325c62488cb00162dec44880511aca0f041e181bd1e3d006e032801b0bc601da00dcc0315b6275c567801b104a36dc0ec899f134a2674a1c8bb91846447c23440658bc6019459e8ad900ef20944ce804b88620ca46118b7b00963bca032c0c100ee373c17d876700ca2d3a03bc0c100ee01e60028b111e4e18440018a9280832b6c218832918462dec020804b9cc631cc02540778182178c33f8077104a267c4d2899d1772308c5bd91c300ba01bc03c808108620872040cdcf05f60196032806904b901e6871827480df030402f4069800a21cc1ce810480cb00141ea82fb10e616b4040867b00a611fc082405f800a2b4c18d861100062a12029c75505f63f4c406404ba2460a8201bc49f000900ae002839b01660c4c4108eed2186052c1dd8de9038603ca00dc61b15b6275c5718ad90fba01f200bc33d000b00ac01b813d006e00140ea818b00361b4400b81790d4a04d201bc02b00a600dc002800d159a2b2455c8825133a269c61188911e16012c54e82f700be2afc7388c69039e232412a860b28724ae202fc00500a62ae401b8ac90096) (ReplayFast.packedGroup 6 0x194004835300c61d9cb1e4021810e00840a84063800202e4094804a804301940108003010e1244b50800d0096411c84e806500060024031860315d20a4c58f4063821a2c2c5888fcd0535012e03280091f6d0086043806300ca000402580210eb2023cb43402180ca0024010408780c6019409b8149090501960758003029e03ac0008065010e000c05c814b02920f8c41b928312b903ae000800300ca1d5405c800d07aa0f1c06580df025a025424b80eb1af2045c09a827f0bfa1b3424e80d080cb00041ea83ad04e6018e00080030012018c0068dcf06fe36a40324063801a02e43aa8ed901960a0c05a806282a3000c0a7d6a11b9d019e0f787c301d60254033410182024aca062c0b9018a2082031c0630d4209c2002c2e3000901360268004820b0414002414d99be00120a5d179000905261ac8004827f34b4002413d96ae001209dce17000904e63748004826f11ec002413588320012098c499000904be27a80048027004c002412d9fe2001208ec11d000904ae1228004825307ec0024127837e0012092c46f0009048e0a9800482433474002407b80f60012068c0d10009047e8618004822b3c5c002411383ca0012088c1cd0009043e261800481ef03dc0024103836a0012080c39f000903f66cd800481f3162400240f5885a0012079c507000903beb2a800481db52dc00240eb87620012074d39f0009039e46b800481cb28dc00240e19cce001206fd155000903768bf800481b7455c00240d997b2001206bcc6f000903565bb800481770d5c00240b98662001205ac4090009029e2018004812b0804002408383fe001203ac1f10009017e1cd800480930e840024041873a0012004c00d010600240208b450dea01d2020c0050006000419880090082017c0418263104a26745bd89a517722c2457b8ab51406085c3038b2707aa00f45a5934108825b4426c84db0bfa03a41b6836b084a009a01ec005078e00f402480ca811f00141988693066d021e00280dd27064acc2668ee88107001400480830d221bd496880ca8107017c0b480050002017c19880090082000cb508825133a308c0608083108e1e3404380eb110d021e34983cf0195020eb508825133a308c4d28bb90bc6000420d9661010e5a1461980832cbe11040c082d6810f0014198803d046101be2138ae6808300141d081ff0226010202fc0010012012c02f806f213901e63858075812a032a037c0050002002402f85ad06b2000cb50870b0096209400289a711222674611800100065a8400483310696109c423878d07961e1440582e902da11741f1865e80bf0f541d695bc809345541418f1680130024001804880a31d5401282fa80930014b508001104a267c624883907ca0f8c01e80231e2d00260028001007e0bec19881fb000600246e7403f800a0c040654003800a0e740008003078e3fc2016c9a517722c245518b0114962c0a001c00d000a0144000802d2caa00fc0028001005a000cb2a8048807f2c3c01f8def1629014600680050002595412780f7005a0126241860d07aa0eb413980b8805b00b402f8049000a0004b2a8403090606bc4398051257e03ec05a405f800a000406c8002805b0014000839d0806108a014c005075a100c19880ba80030034000400981aa0522000c00100125a84000800900520422015c02d1b520e5c8da4029805600040048149005600a4000800900ea035a015c00500020024015823f08f6037411c81fb2566430c2f08499074636942568d4d0d020d0a014c0010012300c015837f0051003e552839915150026000800f00123c52007c005001e00240008003007e18341c18aa2807f0e0c55240378f8a0f14509400f8012000478a800106e200240078049040e0012007c00520c60622004c00500de00dc0538005006e03dc241800501ee00dc037800f0d221bec004400f800a03dc01b95b1000a00ac07b806f006e00041b8803f137a31241ea83ad053e0d0401d84a509ee13e4a22800f26b20f8c0f88513022a309a01fc00500de00dc01581dd00be03dc01f8f6705dd00fe03780370077001407b83c7011d00de037800106e200dc01d92a3000a00dc2de92b30c6e103401f955c8077001400080370056564c0378165299e1d9c41a89ad1846000401b8d1f007610c41c2806f0056564c4238093076d01be06080db00de01e412e403b8076000203cc0c101b601bc241802b0002030406d806f06e2021cad8802b00f2412420b82ee810f00140ff8113035e021c3bd8ea6810f001446b8087103e4792043c00503fe235c8f290fd21863dd403382c901c209f45cf8452802f00141ea83ad078e235c8f28edd002e021a037c0050026235c264914100dd036e00280c10056000402983bd01ee183405ccd87161102be30883bc8127001411d81ef0801023e26b82bb0171014e1c291b48057000401580db1806019402996a102121c040a4800503f6037411c90c32566178424c849d07c607447704053800a0004b508109005e1c041b880e50416014c86186e9012626f477b95d10c7a1e3405781551e1100be0028701085a00bc240808e81b700040158c0300ca036c90f800500ca0424b5081fb047211ec06e90c32566178424c84ad07c636948dc83432c9e235206dc0012d42042402980d582125a8406a80d786fe257206ac005127e))) (q (q (ReplayFast.packedGroup 6 0x540cc85b30052004c0dd802500fe0364013402580161a1c3cb86171ec5004e003800102b2094c00a819900da0f1c0738013004900a6003800102b2094c00a819900da1d54223869300ee00961128217008a0004005879700fe02447b18431137e369c6d18d0106dd005600080c107aa03e400a8025037600a4041814900be03741a04029800201b4013c0ab044900960058001002a01b43cb804d003b4a7403f40158016001c00083d501f201b43cb8755088e1a4c02683c700ee039c1128217002a0dc41c080bb030e02540724015800201fc0488daa8017001c000819c800f00040608193002a066404e800b00f2001a00ac0070186002e0608007066a00040608193002a066404e80c1002a00340058007005e014400e800100060b1c0dd825b032606642d981d500da051c01284b312f649b492387a90f4e1904013402580020b1c0a390c707c90076003802f004a0f2c24040158002002c0a380c1000e02841d680a5053e0d0427c84f701f600e49ac81630dce00540dd801d1dea2e9c4da83e4802b001c816800d007a553c143844d0161002e0608007066a0aa409583c701cd001e006800100da002c0038046801f00cc0364007802a001c00580010332064c133809c800f001c016800b8002001c036807f001e0754005814d044a00a43c68dff137e369c1484029800201fc00781d50182002c0428006802b00040368015008e000400a81d500fe002c000806d002a075403f842107ce001c0ac86930eea0534112824301220a4410b8d6112121e34465809e802b0004003811d044a01b40ac800f005206ec00e80aa801f0004003811d044a01b40ac807f001e06ec00a95c2801f000403f8007023a089403681590122085c218800f1ac20e040348186801f001c060878d0109001e000800f000e01b4023c03d003a0054019c25b12f5003e00080030182064c036800703aa01fc21083e702b2051c33f800f033216cc04882cd006609844d686410c7e245c4df918d23420f04ae880cf059607da007c001000e075403f83e702b2051c03685e30322003c1618c5d0f5626b4150891302f6113a007c00103aa17ac03f400b800211da003c001000605640a3867f00da03040c9805d007a06ec00e8015001e0894525896d1772325c3a6800b138245dc6c287330e6a077c259826f000e04bc4a0841b0aa22132007c001007a06ec053887301c600040ac8147008e017c0078db480bb0004060819310e605640a3867f00da01fc048843100ba089410b8063033216cc6d78cfb002a0dc408240638002056410b81470862064c03181bb003a00545258e5312da0dc41c08c97030e0ecc046819a80c700040a384310cfe01a40c384d3121a2ee46d8878d04ba21cc2d6918901950176000806d00ba06ec02f80c102b2051c04b8063008f02940238d8512be2fcc6bb820d01e6032a031cd2b078e032202ec87300be0412007c103019500260008003028e02041f7815a8007083c000c00d001e0024000800302110006000800301b23c52007c009001e000c0884053816e012e1d7813a801f20944ce8c230012000c00080b9001e012c02e8cd70836014c05380d50282030405983af08ce033202ec04b001e153a029d6612d0a105c96f404d8d2602e406380cb016a0a0c6408e788097002400080458172338401ac0b9075e03f414581b1043e00d406c80df1af100d6349877b0145008606f80b90231003e02285d1001e008401a8825133a308c025861100062a4c6ab8a948097267461189a51772267c57789db15e251ec3438d7700ba10e413d40458042003c412899d1846030458c806f29fd003e41280090002036400780210c220132016c0c5024a019a007c8250012000c00080d9008a012c007804d0c26303c016404d934a2ee40018a9b1526057454a404b842a000201bc699017201340b080cb006e06b201fc699017201d411094e88013000c00480c1066900ae06681008013003401582fb001200fa007c003001e2c641208b10807f000c78a8dce806b000cb45402b800600848da80c1015d008601e800080130034001803500120bec01087dd0055008601a8021045e000c084941f133e325c668803e8013000c00491b5004202ba01fc03f00064f3c3088a9b152201f4549403f80062a2c5738b19161e012c58840358042000c12380010042093c02981c7000600fc53f82fb0042000ca6780d3106a26cc5cc8da30d5a12b401a825c80a70004010824f000600a401fc6112369008601f8021000100ae0158dce807f00fc00181091b9d00fe01f8767166a1f740018001001a014caed8c95084e0084576403f801a00fa025c39700f900fe17d822f000600040048b411672576c010802b13f601f45794021817207bc0874009807e0002001c06300065a846e7804b00ca0304004800300c612444cf810d134e224462496a10002003401081070eaa1db43b7808715ee03fca4391a105ee0f1c03881c901be05bc0a288c901ae068471240878006019400680c100c6124402580870c061d5402580090006018c0328491133a308c010800115d211442138f0b00e205bc18e40878ede1db4086899d18462b9c5858b191e1631a473894390631012e060804a80c7018c043860300ca000c8748ae8810f018c060800321d22b9a031c021000202e402481390182) (ReplayFast.packedGroup 5 0x1e2a00ac3c70041004e00780370013000406081930012066c0448007001e00440a18699075a048441040098002000c00585050182064c03f806d028e1d9c00882250e52004c0cc85b3009e02442188015137e26f44e08da7116631244658e0d0d061a14961800901020fbc4738203031e09e407883c924e20da40998235015900560018001001610c400881470ece089402785b31ce631a40eb849b002a250c4da89ad1732369c4598e0d03961a0c05f927106d208d411987eb0d6a12e42cd4013857a003a008c00d001e005c0298007001e00040058017022600440ea807f07ce024412d86fb00da004c1178699106e498438e9257136626b43c6879f0f3a05ec6d38c231226073c03983c11186236c137805700b2047c16d4017801e005c01f83af027d005e0058001002e01b4009807f0182007c3cf879d0032006c0ea92570e3a05ec150401f8862004c4bd401b801e000400c81990076097200cc0010345005e007800100da005c12d8019007e006c0188247001e1c1c0218049078e032c01080a9263e4f0200dc00f047601ec0154019801600040078007002e075401881990e0e051c009869900fe024445683e724c226cc4d6878d1b4e244c7d183c1030e09bc021804901ea1d4c02c8b950e9603a41da80d102621e2a00bc00f01ee024c19a40158016000c4d989bf1ce6126a009c00b001e00043aa87670226051a007c00f001a002c0008017002a004c0ea815900da006c3cb92610032012c03f4017804a00340038001002e007c00a8755088e1a4c04186cd04ba00540418049001600040ac806d0f2e004c2b280db0585007e00f800f801a001c0058001001e056200fc01f004b0034000800b02b2089410b801304860754036825b0f2e02f40af401f802a1a4c3898077027a1d54260800d0037002c00080150d26004c0ea815900da1e5c930807f006a060a00bc00d001600040038159002e003e0dd878f088e004c0074017800e00040098017046e023c00a4017800200543498137030e042c0cd80172566018404540178c12066200ac0070002007a009c00d0002002c0ac806d002a06ec00982252c2a292a009c0070002002c00181590026066c00a81bb00da111c22186870f2e094c06c807f1bbe3d8c2188599137a01ac04d8c490a6239ec80f8372802b001c000801304a600540c281270195005600380010026066c129801b03260224001800b0002001c12980d900da004c00d81930122056403f8f63137a1e5c4df8da31d6a3124160824b078e03b480f92c3010206cc48a8689040a017c1d6801707aa03847ef83150131004e003800102b201b412980c10326)) (q (ReplayFast.packedGroup 3 0x560008011069a051a009c00300120004003806d077e4a72008c003000206ea004c003000e00042234003801a004c00180b9001200443bd8f7501be00840a08e2d0fe2045463a83af0e7e0b62008c00f0006004c05c89d9078e037c00c4003801a002c001800100fe0044112806d012210c400981d5048647bc49289231242369c6248c2309bd004e00780010012030c0cc80130336030408d4013801e002400886f9078e049c09180e50221002600680010016002405c81470022089400981d5002a106c121805b07c6006400787c7002d00660118d78802f003c00380b90d3227641448e2d00b21d4c06683b500aa) (q (ReplayFast.packedGroup 2 0x26d44d689711846211c20d83d904de1cdc39a868d002e153419a80410259002e00889750015005e000800b00da464c6348e7308fa14c200ac00f0026001407781108027001c0018001001201b41df801c800b00040018007001201b41df803300020044005801300fe051c0368015136a26b44b88c230009) (ReplayFast.packedGroup 1 0xd000e000c0008009000a01b41df8032800b001c0018009002200040078005002602e423a8199002a029c03683bf0016))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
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
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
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
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h44 h45 h52 h58 h59 h61 h62 h64 h91 h110 h112 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u46 := (R u110 Z2329 110)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2899,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z889,Z3934,Z889,Z889⟩,Z1502,(R u44 Z2225 44)⟩,⟨⟨(R u71 Z311 71),Z3324,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1037,Z4015,Z1037,Z1037⟩,Z1631,(R u57 Z2493 57)⟩,⟨⟨(R Z524 u91 91),Z3568,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1190,Z4107,Z1190,Z1190⟩,Z1797,Z2680⟩,⟨⟨(R u7 Z706 7),Z3823,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u27 Z1383 27),(R u71 Z1991 71),Z2792⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z928,Z3957,Z928,Z928⟩,Z1538,(R u110 Z2311 110)⟩,⟨⟨(R u1 Z383 1),Z3376,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1073 6),Z4035,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1675 65),(R u121 Z2532 121)⟩,⟨⟨Z574,Z3614,Z574,Z574⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4127,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R Z1846 u108 108),Z2696⟩,⟨⟨(R Z761 u48 48),Z3860,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1415,(R u112 Z2042 112),Z2817⟩⟩,⟨⟨⟨Z163,Z3211,Z163,Z163⟩,⟨Z978,Z3977,Z978,Z978⟩,Z1564,Z2401⟩,⟨⟨Z428,Z3445,Z428,Z428⟩,⟨(R u7 Z1116 7),(R Z4054 u45 45),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1722,Z2580⟩,⟨⟨Z616,Z3670,Z616,Z616⟩,⟨Z1280,Z4154,Z1280,Z1280⟩,Z1890,Z2738⟩,⟨⟨(R u1 Z808 1),Z3884,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1450 u61 61),(R u121 Z2098 121),Z2841⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3295,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z996,Z3995,Z996,Z996⟩,(R Z1611 u64 64),Z2425⟩,⟨⟨Z468,Z3510,Z468,Z468⟩,⟨(R u71 Z1153 71),Z4087,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1760,Z2623⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3776,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,(R u27 Z1324 27),(R u70 Z1944 70),Z2760⟩,⟨⟨Z854,Z3916,Z854,Z854⟩,(R Z1480 u125 125),(R (R Z2167 u108 108) u122 122),(R (R Z2880 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2907,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z896,Z3943,Z896,Z896⟩,Z1512,(R u44 Z2232 44)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3331,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1045,Z4020,Z1045,Z1045⟩,Z1636,(R u57 Z2502 57)⟩,⟨⟨Z528,Z3574,Z528,Z528⟩,⟨Z1196,Z4112,Z1196,Z1196⟩,Z1803,Z2684⟩,⟨⟨(R u71 Z721 71),Z3828,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1387,(R u71 Z1999 71),(R Z2804 u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z948 u91 91),(R Z3961 u45 45),(R Z948 u91 91),(R Z948 u91 91)⟩,Z1543,Z2320⟩,⟨⟨(R u65 Z399 65),Z3384,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1089 70),(R Z4039 u45 45),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1682 65),Z2548⟩,⟨⟨(R Z578 u108 108),Z3619,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u57 (R u27 Z1229 27) 57),(R Z4133 u45 45),(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R Z1850 u108 108),Z2700⟩,⟨⟨Z777,Z3866,Z777,Z777⟩,Z1419,Z2049,Z2821⟩⟩,⟨⟨⟨Z190,(R (R (R Z3234 u59 59) u61 61) u64 64),Z190,Z190⟩,⟨Z982,Z3981,Z982,Z982⟩,Z1576,(R u112 Z2411 112)⟩,⟨⟨Z440,Z3472,Z440,Z440⟩,⟨(R u7 Z1124 7),Z4059,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1731,(R Z2589 u122 122)⟩,⟨⟨(R Z627 u69 69),Z3708,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1294 u58 58),Z4159,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1901 u69 69),(R Z2747 u125 125)⟩,⟨⟨(R u65 Z826 65),Z3901,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1454 u61 61),(R u121 Z2106 121),Z2846⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3299,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1001,Z4001,Z1001,Z1001⟩,Z1615,(R u112 (R u110 Z2464 110) 112)⟩,⟨⟨Z474,Z3519,Z474,Z474⟩,⟨Z1163,Z4092,Z1163,Z1163⟩,Z1774,Z2639⟩,⟨⟨(R u70 Z676 70),Z3783,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R u27 Z1345 27) u59 59),(R u110 (R u70 Z1951 70) 110),Z2765⟩,⟨⟨Z863,Z3920,Z863,Z863⟩,Z1486,(R u44 Z2177 44),(R (R Z2884 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2911,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z902,Z3947,Z902,Z902⟩,(R Z1529 u126 126),(R u44 Z2239 44)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3339,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1056 u69 69),Z4025,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1640,(R u121 Z2516 121)⟩,⟨⟨(R u44 Z540 44),Z3579,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1204,Z4117,Z1204,Z1204⟩,Z1826,Z2688⟩,⟨⟨(R u71 Z729 71),Z3833,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1391,(R u71 Z2004 71),Z2808⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3103 u108 108) u123 123),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z952,Z3967,Z952,Z952⟩,(R u27 Z1547 27),(R u112 (R u110 Z2359 110) 112)⟩,⟨⟨(R u65 Z408 65),Z3390,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1097 70),Z4044,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1699,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z586,Z3635,Z586,Z586⟩,⟨(R u121 Z1249 121),(R Z4137 u45 45),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R (R Z1874 u5 5) u45 45),Z2713⟩,⟨⟨Z786,Z3875,Z786,Z786⟩,(R Z1423 u91 91),Z2064,Z2833⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3246,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z987,Z3987,Z987,Z987⟩,(R Z1585 u91 91),(R u112 Z2415 112)⟩,⟨⟨Z450,Z3491,Z450,Z450⟩,⟨(R u7 Z1130 7),Z4078,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1742,Z2594⟩,⟨⟨(R u6 Z635 6),Z3719,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1307,Z4166,Z1307,Z1307⟩,(R u6 Z1912 6),(R Z2751 u125 125)⟩,⟨⟨(R u65 Z834 65),Z3906,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1465,Z2117,Z2853⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u112 Z3309 112),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1013,Z4005,Z1013,Z1013⟩,Z1620,(R u112 Z2471 112)⟩,⟨⟨(R u27 Z490 27),Z3545,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1174,Z4097,Z1174,Z1174⟩,Z1780,(R Z2645 u123 123)⟩,⟨⟨(R u7 Z688 7),Z3789,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1375,(R u7 Z1967 7),(R u62 Z2770 62)⟩,⟨⟨Z873,Z3926,Z873,Z873⟩,(R u62 Z1491 62),Z2188,Z2888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z913 27),Z3953,(R u27 Z913 27),(R u27 Z913 27)⟩,(R Z1533 u126 126),(R u110 Z2304 110)⟩,⟨⟨Z368,Z3353,Z368,Z368⟩,⟨(R u6 Z1065 6),Z4029,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1653 1),(R u121 Z2525 121)⟩,⟨⟨Z559,Z3596,Z559,Z559⟩,⟨Z1213,Z4122,Z1213,Z1213⟩,Z1835,Z2692⟩,⟨⟨Z739,Z3841,Z739,Z739⟩,Z1395,Z2023,Z2812⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z974 u52 52),Z3971,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u27 Z1553 27),(R u112 (R u110 Z2368 110) 112)⟩,⟨⟨Z417,Z3417,Z417,Z417⟩,⟨(R u70 Z1103 70),Z4050,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1710,Z2570⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3661,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,⟨(R u121 Z1261 121),Z4149,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1883,(R Z2726 u61 61)⟩,⟨⟨(R u1 Z800 1),Z3880,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1428,(R u57 Z2078 57),Z2837⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3259 u123 123) u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z991,Z3991,Z991,Z991⟩,Z1592,Z2420⟩,⟨⟨Z459,Z3501,Z459,Z459⟩,⟨(R u71 Z1146 71),Z4083,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1746,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u6 Z647 6),Z3754,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1318 u122 122),(R u70 Z1935 70),(R u62 Z2755 62)⟩,⟨⟨Z845,Z3912,Z845,Z845⟩,(R Z1476 u125 125),(R u44 Z2132 44),Z2857⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3318,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1027 u5 5),Z4009,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1626,(R u112 Z2481 112)⟩,⟨⟨Z504,Z3551,Z504,Z504⟩,⟨Z1184,Z4102,Z1184,Z1184⟩,Z1789,Z2676⟩,⟨⟨(R u7 Z697 7),Z3805,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u27 Z1379 27),(R u7 Z1976 7),Z2783⟩,⟨⟨Z880,Z3930,Z880,Z880⟩,(R u62 Z1496 62),(R (R Z2219 u108 108) u123 123),Z2895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2902,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z892,Z3937,Z892,Z892⟩,Z1508,(R u44 Z2226 44)⟩,⟨⟨(R u71 Z312 71),Z3325,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1039,Z4016,Z1039,Z1039⟩,Z1633,(R u57 Z2496 57)⟩,⟨⟨(R Z525 u91 91),Z3569,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1191,Z4108,Z1191,Z1191⟩,Z1798,Z2681⟩,⟨⟨(R u71 Z714 71),Z3824,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u27 Z1384 27),(R u71 Z1993 71),(R Z2800 u126 126)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3052,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z931,Z3958,Z931,Z931⟩,(R u27 Z1539 27),Z2313⟩,⟨⟨(R u1 Z386 1),Z3378,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1074 6),Z4036,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1676 65),Z2537⟩,⟨⟨(R Z575 u108 108),Z3615,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u57 Z1223 57),Z4128,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1847 u108 108),Z2697⟩,⟨⟨Z771,Z3861,Z771,Z771⟩,Z1416,Z2043,Z2818⟩⟩,⟨⟨⟨Z187,Z3231,Z187,Z187⟩,⟨Z979,Z3978,Z979,Z979⟩,Z1569,(R (R Z2404 u45 45) u48 48)⟩,⟨⟨Z431,Z3446,Z431,Z431⟩,⟨(R u7 Z1118 7),Z4056,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1724,Z2583⟩,⟨⟨Z618,Z3689,Z618,Z618⟩,⟨(R Z1291 u58 58),Z4155,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1892,Z2739⟩,⟨⟨Z814,Z3886,Z814,Z814⟩,(R Z1451 u61 61),(R u121 Z2100 121),Z2843⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u112 Z3296 112),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z998,Z3996,Z998,Z998⟩,(R Z1612 u64 64),Z2427⟩,⟨⟨Z469,Z3512,Z469,Z469⟩,⟨(R u71 Z1155 71),Z4089,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1763,Z2626⟩,⟨⟨(R u70 Z670 70),Z3778,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u27 Z1327 27),(R u110 (R u70 Z1946 70) 110),(R u62 Z2761 62)⟩,⟨⟨Z856,Z3917,Z856,Z856⟩,Z1481,Z2170,(R (R Z2881 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2908,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,Z3944,Z897,Z897⟩,Z1513,(R u44 Z2233 44)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3333,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1048,Z4021,Z1048,Z1048⟩,Z1637,(R u57 Z2503 57)⟩,⟨⟨Z529,Z3575,Z529,Z529⟩,⟨Z1198,Z4113,Z1198,Z1198⟩,(R u44 Z1804 44),Z2685⟩,⟨⟨(R u71 Z723 71),Z3829,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1388,(R u71 Z2000 71),(R Z2805 u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3100 u122 122) u123 123),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z949 u91 91),(R Z3962 u45 45),(R Z949 u91 91),(R Z949 u91 91)⟩,Z1544,(R Z2328 u125 125)⟩,⟨⟨(R u65 Z402 65),Z3385,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1091 70),Z4041,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1687,Z2551⟩,⟨⟨(R Z579 u108 108),Z3620,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u57 (R u27 Z1231 27) 57),(R Z4134 u45 45),(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R Z1851 u108 108),Z2701⟩,⟨⟨(R u112 Z778 112),Z3868,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1420,(R u112 Z2051 112),Z2823⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3236 u59 59) u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z984,Z3982,Z984,Z984⟩,(R Z1581 u91 91),(R u112 Z2412 112)⟩,⟨⟨Z442,Z3477,Z442,Z442⟩,⟨(R u7 Z1126 7),Z4060,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1733,(R Z2591 u122 122)⟩,⟨⟨(R Z628 u69 69),Z3710,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1295 u58 58),Z4161,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1902 u69 69),(R Z2748 u125 125)⟩,⟨⟨(R u65 Z828 65),Z3902,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1455,(R u121 Z2107 121),Z2847⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u112 Z3300 112),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1002,Z4002,Z1002,Z1002⟩,Z1616,(R u112 (R u110 Z2465 110) 112)⟩,⟨⟨(R u27 Z477 27),Z3521,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1168,(R Z4093 u45 45),Z1168,Z1168⟩,Z1775,(R Z2641 u123 123)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3784,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,(R (R u27 Z1346 27) u59 59),Z1958,Z2766⟩,⟨⟨Z866,(R Z3921 u45 45),Z866,Z866⟩,Z1487,(R u44 Z2179 44),(R (R Z2885 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z2926 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z903 27),Z3948,(R u27 Z903 27),(R u27 Z903 27)⟩,(R Z1530 u126 126),(R u44 Z2243 44)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3341,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1057,Z4026,Z1057,Z1057⟩,(R u1 Z1644 1),(R u121 Z2519 121)⟩,⟨⟨Z554,Z3589,Z554,Z554⟩,⟨Z1207,Z4118,Z1207,Z1207⟩,Z1828,Z2689⟩,⟨⟨(R u71 Z730 71),Z3835,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1392,Z2005,Z2809⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3104 u108 108) u122 122),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z953,Z3968,Z953,Z953⟩,Z1549,(R u110 Z2360 110)⟩,⟨⟨(R u65 Z409 65),Z3401,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1099 70),Z4045,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1701,(R Z2566 u58 58)⟩,⟨⟨Z592,Z3644,Z592,Z592⟩,⟨(R u121 Z1251 121),(R Z4139 u45 45),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R (R Z1876 u5 5) u45 45),(R Z2721 u61 61)⟩,⟨⟨Z792,Z3876,Z792,Z792⟩,(R Z1424 u91 91),(R u57 Z2067 57),Z2834⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3247,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z988,Z3988,Z988,Z988⟩,(R Z1586 u91 91),(R u112 Z2416 112)⟩,⟨⟨Z451,Z3495,Z451,Z451⟩,⟨(R u71 Z1139 71),Z4079,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1743,Z2607⟩,⟨⟨(R u6 Z638 6),Z3722,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1309,(R u6 Z1915 6),(R Z2752 u125 125)⟩,⟨⟨(R u65 Z835 65),Z3907,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1466,(R u44 Z2119 44),Z2854⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u112 Z3310 112),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1019,Z4006,Z1019,Z1019⟩,Z1621,(R u112 (R u110 Z2475 110) 112)⟩,⟨⟨(R u27 Z493 27),Z3546,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1176,Z4098,Z1176,Z1176⟩,Z1783,(R Z2646 u123 123)⟩,⟨⟨(R u7 Z691 7),Z3792,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u27 Z1376 27),(R u7 Z1968 7),(R u62 Z2771 62)⟩,⟨⟨Z875,Z3927,Z875,Z875⟩,Z1492,(R Z2196 u59 59),Z2890⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z2942 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z916 27),Z3954,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1534,(R u110 Z2306 110)⟩,⟨⟨(R u1 Z370 1),Z3372,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1067 6),Z4031,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1661,(R u121 Z2528 121)⟩,⟨⟨Z561,Z3602,Z561,Z561⟩,⟨Z1214,(R Z4123 u45 45),Z1214,Z1214⟩,Z1837,Z2693⟩,⟨⟨Z742,Z3854,Z742,Z742⟩,Z1412,(R Z2033 u48 48),Z2813⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z975 u52 52),Z3972,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1558,(R (R u110 Z2380 110) u126 126)⟩,⟨⟨Z421,Z3425,Z421,Z421⟩,⟨Z1105,Z4051,Z1105,Z1105⟩,Z1715,Z2571⟩,⟨⟨Z609,Z3663,Z609,Z609⟩,⟨(R Z1263 u91 91),Z4150,(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z1884,Z2729⟩,⟨⟨(R u1 Z802 1),Z3881,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1429,(R u57 Z2080 57),Z2838⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3260 u123 123) u125 125),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z992,Z3992,Z992,Z992⟩,Z1608,Z2421⟩,⟨⟨Z460,Z3505,Z460,Z460⟩,⟨(R u71 Z1148 71),Z4084,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1749,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u70 Z661 70),Z3756,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1319 u122 122),(R u70 Z1938 70),Z2756⟩,⟨⟨Z846,Z3913,Z846,Z846⟩,(R Z1477 u125 125),(R (R Z2142 u46 46) u58 58),Z2858⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3319,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1032,Z4010,Z1032,Z1032⟩,Z1628,(R u112 (R Z2486 u108 108) 112)⟩,⟨⟨Z507,Z3563,Z507,Z507⟩,⟨Z1186,Z4103,Z1186,Z1186⟩,Z1794,Z2677⟩,⟨⟨(R u7 Z701 7),Z3806,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u27 Z1380 27),(R u7 Z1977 7),Z2785⟩,⟨⟨Z882,Z3931,Z882,Z882⟩,(R u62 Z1497 62),(R (R Z2220 u108 108) u123 123),Z2896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2904,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z894,Z3938,Z894,Z894⟩,Z1509,(R u44 Z2227 44)⟩,⟨⟨(R u71 Z313 71),Z3327,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1041,Z4018,Z1041,Z1041⟩,Z1634,(R u57 Z2497 57)⟩,⟨⟨(R Z526 u91 91),Z3570,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1193,Z4109,Z1193,Z1193⟩,Z1799,Z2682⟩,⟨⟨(R u71 Z717 71),Z3826,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u27 Z1385 27),(R u71 Z1994 71),(R Z2801 u126 126)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z937,Z3959,Z937,Z937⟩,(R u27 Z1540 27),Z2315⟩,⟨⟨Z391,Z3380,Z391,Z391⟩,⟨(R u6 Z1077 6),Z4037,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1679 65),Z2541⟩,⟨⟨(R Z576 u108 108),Z3616,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u57 Z1225 57),Z4129,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1848,Z2698⟩,⟨⟨(R u112 Z772 112),Z3862,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1417,(R u112 Z2045 112),Z2819⟩⟩,⟨⟨⟨Z188,(R (R (R Z3232 u59 59) u61 61) u64 64),Z188,Z188⟩,⟨Z980,Z3979,Z980,Z980⟩,Z1570,(R u112 Z2409 112)⟩,⟨⟨Z433,Z3469,Z433,Z433⟩,⟨(R u7 Z1120 7),Z4057,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1725,Z2586⟩,⟨⟨Z622,Z3690,Z622,Z622⟩,⟨(R Z1292 u58 58),Z4157,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1895,Z2742⟩,⟨⟨(R u65 Z821 65),Z3897,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1452 u61 61),(R u121 Z2102 121),Z2844⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3297,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z999,(R Z3997 u45 45),Z999,Z999⟩,(R Z1613 u64 64),Z2434⟩,⟨⟨Z472,Z3515,Z472,Z472⟩,⟨(R u71 Z1156 71),Z4090,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1768,Z2627⟩,⟨⟨(R u70 Z673 70),Z3780,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u27 Z1333 27),(R u110 (R u70 Z1949 70) 110),(R u62 Z2762 62)⟩,⟨⟨Z858,Z3918,Z858,Z858⟩,Z1482,(R u44 Z2171 44),(R Z2882 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2909,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,Z3945,Z898,Z898⟩,Z1518,(R u44 Z2237 44)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3335,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1051 u69 69),Z4022,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1638,(R u57 Z2505 57)⟩,⟨⟨(R u44 Z531 44),Z3577,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1200,(R Z4114 u45 45),Z1200,Z1200⟩,(R u44 Z1810 44),Z2686⟩,⟨⟨(R u71 Z726 71),Z3830,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1389,(R u71 Z2002 71),Z2806⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z950 u91 91),Z3965,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u27 Z1545 27),(R u112 (R u110 Z2356 110) 112)⟩,⟨⟨(R u65 Z403 65),Z3386,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1093 70),Z4042,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1693,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z580,Z3623,Z580,Z580⟩,⟨(R u57 (R u27 Z1232 27) 57),(R Z4135 u45 45),(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1852,Z2704⟩,⟨⟨(R u112 Z781 112),Z3873,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1421,(R u112 Z2054 112),Z2824⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3237 u59 59) u61 61),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z985,Z3983,Z985,Z985⟩,(R Z1582 u91 91),(R u112 Z2413 112)⟩,⟨⟨Z443,Z3488,Z443,Z443⟩,⟨(R u7 Z1127 7),Z4062,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1736,(R Z2592 u122 122)⟩,⟨⟨(R Z631 u69 69),Z3713,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1297,Z4162,Z1297,Z1297⟩,Z1905,Z2749⟩,⟨⟨(R u65 Z830 65),Z3904,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1459,(R u121 Z2109 121),Z2849⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u112 Z3307 112),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1003,Z4003,Z1003,Z1003⟩,Z1617,(R u112 Z2469 112)⟩,⟨⟨(R u27 Z480 27),Z3522,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1170,Z4095,Z1170,Z1170⟩,Z1777,(R Z2642 u123 123)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3786,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,(R (R u27 Z1347 27) u59 59),(R u7 Z1962 7),(R u62 Z2767 62)⟩,⟨⟨Z868,(R Z3922 u45 45),Z868,Z868⟩,(R u62 Z1488 62),Z2183,Z2886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z2927 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z905,Z3951,Z905,Z905⟩,(R Z1531 u126 126),(R (R u44 Z2246 44) u48 48)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3351,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1060 6),Z4027,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1647 1),(R u121 Z2522 121)⟩,⟨⟨Z555,Z3591,Z555,Z555⟩,⟨Z1210,Z4119,Z1210,Z1210⟩,Z1829,Z2690⟩,⟨⟨(R u71 Z732 71),Z3837,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1393,Z2011,Z2810⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z956,Z3969,Z956,Z956⟩,Z1550,(R u110 Z2362 110)⟩,⟨⟨(R u65 Z411 65),Z3410,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1100 70),Z4047,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1705,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z601 u5 5),Z3645,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1252 121),Z4147,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1879,(R Z2722 u61 61)⟩,⟨⟨(R u1 Z795 1),Z3877,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1425 u91 91),(R u57 Z2072 57),Z2835⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3257,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z989,Z3989,Z989,Z989⟩,Z1587,(R u112 Z2418 112)⟩,⟨⟨Z453,Z3496,Z453,Z453⟩,⟨(R u71 Z1142 71),Z4080,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1744,Z2610⟩,⟨⟨(R u6 Z641 6),Z3732,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1312,(R u6 Z1918 6),Z2753⟩,⟨⟨(R u65 Z837 65),Z3908,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1468,(R u44 Z2121 44),Z2855⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3312 u126 126),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1022,Z4007,Z1022,Z1022⟩,Z1622,(R u112 (R u110 Z2476 110) 112)⟩,⟨⟨Z496,Z3547,Z496,Z496⟩,⟨Z1178,Z4099,Z1178,Z1178⟩,Z1784,Z2674⟩,⟨⟨(R u7 Z694 7),Z3801,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u27 Z1377 27),(R u7 Z1971 7),Z2780⟩,⟨⟨Z876,Z3928,Z876,Z876⟩,Z1493,Z2214,Z2891⟩⟩⟩,⟨⟨⟨⟨Z35,(R u121 Z2943 121),Z35,Z35⟩,⟨Z921,Z3955,Z921,Z921⟩,(R u27 Z1535 27),(R u110 Z2307 110)⟩,⟨⟨(R u1 Z373 1),Z3373,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1069 6),Z4032,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1670 65),(R u121 Z2529 121)⟩,⟨⟨Z564,Z3610,Z564,Z564⟩,⟨Z1215,Z4125,Z1215,Z1215⟩,Z1841,Z2694⟩,⟨⟨Z745,Z3858,Z745,Z745⟩,Z1413,Z2038,Z2814⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z976 u52 52),Z3973,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1562,Z2382⟩,⟨⟨Z424,Z3441,Z424,Z424⟩,⟨Z1110,Z4052,Z1110,Z1110⟩,Z1720,Z2577⟩,⟨⟨Z612,Z3665,Z612,Z612⟩,⟨Z1269,Z4152,Z1269,Z1269⟩,Z1886,Z2730⟩,⟨⟨(R u1 Z804 1),Z3882,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1430,(R u121 Z2093 121),Z2839⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3261 u125 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z993,Z3993,Z993,Z993⟩,(R Z1609 u64 64),Z2422⟩,⟨⟨Z463,Z3508,Z463,Z463⟩,⟨(R u71 Z1150 71),Z4085,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1752,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u70 Z664 70),Z3757,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1320 u122 122),(R u110 (R u70 Z1940 70) 110),(R u62 Z2758 62)⟩,⟨⟨Z847,Z3914,Z847,Z847⟩,(R Z1478 u125 125),Z2152,Z2859⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3320,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1034,Z4013,Z1034,Z1034⟩,Z1629,Z2488⟩,⟨⟨Z513,Z3564,Z513,Z513⟩,⟨Z1187,(R Z4104 u45 45),Z1187,Z1187⟩,Z1795,Z2678⟩,⟨⟨(R u7 Z703 7),Z3818,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u27 Z1381 27),(R u7 Z1978 7),Z2786⟩,⟨⟨Z884,Z3932,Z884,Z884⟩,(R u62 Z1499 62),(R (R Z2221 u108 108) u123 123),Z2897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2906,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z895,Z3942,Z895,Z895⟩,Z1510,(R u44 Z2231 44)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3328,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1043,Z4019,Z1043,Z1043⟩,Z1635,(R u57 Z2499 57)⟩,⟨⟨Z527,Z3572,Z527,Z527⟩,⟨Z1194,Z4110,Z1194,Z1194⟩,Z1800,Z2683⟩,⟨⟨(R u71 Z720 71),Z3827,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1386,(R u71 Z1997 71),(R Z2803 u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3096,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z945 u91 91),Z3960,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u27 Z1541 27),Z2317⟩,⟨⟨(R u65 Z396 65),Z3382,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1086 70),Z4038,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1681 65),Z2547⟩,⟨⟨(R Z577 u108 108),Z3617,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u57 Z1226 57),Z4131,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1849 u108 108),Z2699⟩,⟨⟨(R u112 Z775 112),Z3864,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1418,(R u112 Z2048 112),Z2820⟩⟩,⟨⟨⟨Z189,(R (R (R Z3233 u59 59) u61 61) u64 64),Z189,Z189⟩,⟨Z981,Z3980,Z981,Z981⟩,Z1575,(R u112 Z2410 112)⟩,⟨⟨Z437,Z3470,Z437,Z437⟩,⟨(R u7 Z1122 7),Z4058,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1727,(R Z2588 u122 122)⟩,⟨⟨Z625,Z3696,Z625,Z625⟩,⟨(R Z1293 u58 58),Z4158,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1900 u69 69),Z2745⟩,⟨⟨(R u65 Z824 65),Z3898,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1453 u61 61),(R u121 Z2104 121),Z2845⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u112 Z3298 112),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1000,(R Z3998 u45 45),Z1000,Z1000⟩,Z1614,(R u112 (R u110 Z2463 110) 112)⟩,⟨⟨Z473,Z3517,Z473,Z473⟩,⟨Z1158,Z4091,Z1158,Z1158⟩,Z1773,Z2630⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3782,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,(R (R u27 Z1344 27) u59 59),(R u70 Z1950 70),(R u62 Z2764 62)⟩,⟨⟨Z860,Z3919,Z860,Z860⟩,(R u62 Z1485 62),(R u44 Z2175 44),(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2910,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z900 27),Z3946,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1519,(R u44 Z2238 44)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3337,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1053 u69 69),(R Z4023 u45 45),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1639,(R u57 Z2506 57)⟩,⟨⟨Z532,Z3578,Z532,Z532⟩,⟨Z1202,Z4116,Z1202,Z1202⟩,(R Z1822 u52 52),Z2687⟩,⟨⟨(R u71 Z727 71),Z3832,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1390,(R u71 Z2003 71),Z2807⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z951,Z3966,Z951,Z951⟩,(R u27 Z1546 27),(R u112 (R u110 Z2357 110) 112)⟩,⟨⟨(R u65 Z405 65),Z3388,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1095 70),Z4043,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1696,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z583,Z3633,Z583,Z583⟩,⟨(R u57 Z1234 57),(R Z4136 u45 45),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1864,Z2707⟩,⟨⟨(R u112 Z784 112),Z3874,(R u112 Z784 112),(R u112 Z784 112)⟩,(R Z1422 u91 91),Z2060,Z2829⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3245,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z986,Z3984,Z986,Z986⟩,(R Z1583 u91 91),(R u112 Z2414 112)⟩,⟨⟨Z448,Z3489,Z448,Z448⟩,⟨(R u7 Z1129 7),Z4077,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1741,(R Z2593 u122 122)⟩,⟨⟨Z633,Z3716,Z633,Z633⟩,⟨Z1303,Z4164,Z1303,Z1303⟩,(R u6 Z1909 6),(R Z2750 u125 125)⟩,⟨⟨(R u65 Z832 65),Z3905,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1460,Z2112,Z2850⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3308,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1004,Z4004,Z1004,Z1004⟩,Z1619,(R u112 Z2470 112)⟩,⟨⟨(R u27 Z484 27),Z3524,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1172,Z4096,Z1172,Z1172⟩,Z1778,(R Z2644 u123 123)⟩,⟨⟨Z686,Z3787,Z686,Z686⟩,(R (R u27 Z1348 27) u59 59),(R u7 Z1965 7),(R u62 Z2768 62)⟩,⟨⟨Z872,Z3925,Z872,Z872⟩,(R u62 Z1490 62),Z2185,Z2887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z2928 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z907 27),Z3952,(R u27 Z907 27),(R u27 Z907 27)⟩,(R Z1532 u126 126),(R u110 Z2303 110)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3352,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1063 6),Z4028,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1649 1),(R u121 Z2523 121)⟩,⟨⟨Z556,Z3593,Z556,Z556⟩,⟨Z1212,Z4120,Z1212,Z1212⟩,Z1831,Z2691⟩,⟨⟨Z735,Z3839,Z735,Z735⟩,Z1394,Z2017,Z2811⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z973 u52 52),Z3970,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u27 Z1552 27),(R u112 (R u110 Z2366 110) 112)⟩,⟨⟨(R u65 Z412 65),Z3412,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1102 70),Z4049,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1707,Z2568⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3656,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R u121 Z1260 121),Z4148,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1881,(R Z2724 u61 61)⟩,⟨⟨(R u1 Z798 1),Z3879,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1426 u91 91),(R u57 Z2074 57),Z2836⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3258 u123 123) u125 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z990,Z3990,Z990,Z990⟩,Z1589,Z2419⟩,⟨⟨Z457,Z3498,Z457,Z457⟩,⟨(R u71 Z1144 71),(R Z4081 u45 45),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1745,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u6 Z644 6),Z3752,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1317 u122 122),(R u6 Z1921 6),Z2754⟩,⟨⟨Z840,Z3911,Z840,Z840⟩,Z1471,Z2126,Z2856⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3317,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1025 u5 5),Z4008,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1624,(R u112 (R u110 Z2477 110) 112)⟩,⟨⟨Z501,Z3550,Z501,Z501⟩,⟨Z1181,Z4101,Z1181,Z1181⟩,Z1786,Z2675⟩,⟨⟨(R u7 Z695 7),Z3803,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u27 Z1378 27),(R u7 Z1973 7),Z2782⟩,⟨⟨Z878,Z3929,Z878,Z878⟩,(R u62 Z1494 62),(R (R Z2217 u108 108) u123 123),Z2892⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u121 Z2944 121),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z925,Z3956,Z925,Z925⟩,Z1537,(R u110 Z2309 110)⟩,⟨⟨(R u1 Z379 1),Z3375,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1071 6),Z4034,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1673 65),(R u121 Z2531 121)⟩,⟨⟨Z570,Z3613,Z570,Z570⟩,⟨Z1216,Z4126,Z1216,Z1216⟩,Z1844,Z2695⟩,⟨⟨Z751,Z3859,Z751,Z751⟩,Z1414,(R u112 Z2039 112),Z2815⟩⟩,⟨⟨⟨Z161,(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),Z161,Z161⟩,⟨(R Z977 u52 52),Z3974,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1563,Z2399⟩,⟨⟨Z427,Z3443,Z427,Z427⟩,⟨(R u7 Z1113 7),Z4053,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1721,Z2579⟩,⟨⟨Z613,Z3668,Z613,Z613⟩,⟨Z1275,Z4153,Z1275,Z1275⟩,Z1889,Z2736⟩,⟨⟨(R u1 Z806 1),Z3883,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1433,(R u121 Z2096 121),Z2840⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3263 u123 123) u125 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z995,Z3994,Z995,Z995⟩,(R Z1610 u64 64),Z2424⟩,⟨⟨Z466,Z3509,Z466,Z466⟩,⟨(R u71 Z1152 71),Z4086,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1754,(R Z2620 u59 59)⟩,⟨⟨(R u70 Z667 70),Z3775,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1321 u122 122),(R u70 Z1941 70),Z2759⟩,⟨⟨Z849,Z3915,Z849,Z849⟩,(R Z1479 u125 125),(R u110 Z2161 110),Z2863⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3321,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1035,Z4014,Z1035,Z1035⟩,Z1630,(R u57 Z2490 57)⟩,⟨⟨(R Z521 u91 91),Z3566,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1189,Z4106,Z1189,Z1189⟩,Z1796,Z2679⟩,⟨⟨(R u7 Z704 7),Z3820,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u27 Z1382 27),(R u71 Z1988 71),Z2791⟩,⟨⟨Z886,Z3933,Z886,Z886⟩,(R u62 Z1500 62),(R Z2222 u123 123),Z2898⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
