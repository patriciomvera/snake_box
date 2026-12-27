import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2471399 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1007715) (lf 155653) (lf 155653)) (node (lf 123708011454621) (lf 1572881) (lf 123708011454621) (lf 123708011454621)) (lf 139100906021037) (lf 136903762043093)) (node (node (lf 1433745) (lf 17114587327) (lf 1433745) (lf 1433745)) (node (lf 3837174995301750308872) (lf 117660227125306) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 6644342851) (lf 139103322218715)) (node (node (lf 47830836387863) (lf 3195179) (lf 47830836387863) (lf 47830836387863)) (lf 4058562945784431853606) (lf 128107132035269) (lf 436900847076114464)) (node (node (lf 981871590655615122) (lf 1572869) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825639449) (lf 16040714439) (lf 16712016103))) (node (node (node (lf 303109) (lf 17249018073) (lf 303109) (lf 303109)) (node (lf 11476967587) (lf 16643981329) (lf 11476967587) (lf 11476967587)) (lf 4228341807) (lf 9150593986187843240136)) (node (node (lf 1450129) (lf 3162371) (lf 1450129) (lf 1450129)) (node (lf 8560118005452542083208) (lf 16913006716) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 112713432342723) (lf 9298167940976811344028)) (node (node (lf 18143619768329) (lf 3195205) (lf 18143619768329) (lf 18143619768329)) (lf 97318524526761) (lf 113813212455107) (lf 141302345441489)) (node (node (lf 10537361557) (lf 16643981317) (lf 10537361557) (lf 10537361557)) (lf 136902151184553) (lf 941365585509941392) (lf 4501501008774590709802))) (node (node (node (lf 40134926082057) (lf 8255266875) (lf 40134926082057) (lf 40134926082057)) (node (lf 11611218085) (lf 128653061865496) (lf 11611218085) (lf 11611218085)) (lf 1144019871287689390) (lf 122610379350171)) (node (node (lf 84672462880915) (lf 3293453) (lf 84672462880915) (lf 84672462880915)) (node (lf 129204361715875) (lf 136353669906516) (lf 129204361715875) (lf 129204361715875)) (lf 56630687899719) (lf 52232909938719)) (node (node (lf 119309428007063) (lf 3195229) (lf 119309428007063) (lf 119309428007063)) (lf 3959840787) (lf 630859) (lf 1900740)) (node (node (lf 4228112411) (lf 12482723847) (lf 4228112411) (lf 4228112411)) (lf 4501284810151336230938) (lf 51132995624981) (lf 7449960551))) (node (node (node (lf 1679505) (lf 69827243663423) (lf 1679505) (lf 1679505)) (node (lf 127005338443943) (lf 139649252048936) (lf 127005338443943) (lf 127005338443943)) (lf 106115557105825) (lf 68725718605901)) (node (node (lf 117108257235091) (lf 3162395) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879686315) (lf 126458870415456) (lf 11879686315) (lf 11879686315)) (lf 8486466154191170060422) (lf 140202833862815)) (node (node (lf 50031738724379) (lf 3187075) (lf 50031738724379) (lf 50031738724379)) (lf 101167217803412) (lf 6376005711) (lf 131407277777063)) (node (node (lf 8191210140627843104918) (lf 15704342535) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860085) (lf 52232641470535) (lf 110621361574202983892762670)))) (node (node (node (node (lf 548899) (lf 811059) (lf 548899) (lf 548899)) (node (lf 8265006124671624773776) (lf 14227767313) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139101174472885) (lf 123709622509721)) (node (node (lf 1695879) (lf 141304359002337) (lf 1695879) (lf 1695879)) (node (lf 128105521160359) (lf 128655343566906) (lf 128105521160359) (lf 128105521160359)) (lf 6644392003) (lf 121510733455517)) (node (node (lf 84023517438318590189256710) (lf 3178801) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16040468655) (lf 128107668971721) (lf 123710025212113)) (node (node (lf 2214830107) (lf 14227767301) (lf 2214830107) (lf 2214830107)) (lf 8120639513) (lf 53331750412361) (lf 16712016073))) (node (node (node (lf 1351813) (lf 141303956185273) (lf 1351813) (lf 1351813)) (node (lf 24741763391523) (lf 17046683665) (lf 24741763391523) (lf 24741763391523)) (lf 69823216705567) (lf 9150593986187708924056)) (node (node (lf 1812111379) (lf 3227907) (lf 1812111379) (lf 1812111379)) (node (lf 32438613270563) (lf 119860189937736) (lf 32438613270563) (lf 32438613270563)) (lf 13758931139) (lf 1826911)) (node (node (lf 252219172996694036) (lf 3162439) (lf 252219172996694036) (lf 252219172996694036)) (lf 797232803100295312) (lf 129206375243971) (lf 8302034753247350751392)) (node (node (lf 12684894365) (lf 17046683653) (lf 12684894365) (lf 12684894365)) (lf 1116998273120764056) (lf 5839167571) (lf 130857655943338))) (node (node (node (lf 110512261243017) (lf 8389615677) (lf 110512261243017) (lf 110512261243017)) (node (lf 1368103) (lf 98967321215016) (lf 1368103) (lf 1368103)) (lf 106115691421881) (lf 122060556427418)) (node (node (lf 29139004465171) (lf 3244303) (lf 29139004465171) (lf 29139004465171)) (node (lf 1053937981860438178) (lf 123159664394326) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 98531217785703672605851654) (lf 69825364418591)) (node (node (lf 119307280490633) (lf 3211615) (lf 119307280490633) (lf 119307280490633)) (lf 29140480991253) (lf 6241755205) (lf 1605796)) (node (node (lf 6375858207) (lf 13422362631) (lf 6375858207) (lf 6375858207)) (lf 105016045559979) (lf 46734747664404) (lf 8523735143))) (node (node (node (lf 918828892453732484) (lf 69827176546366) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1035920284480454790) (lf 116560312827956) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 141300197695665) (lf 53332555767837)) (node (node (lf 99516339658901) (lf 3326235) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685025453) (lf 139653010145376) (lf 12685025453) (lf 12685025453)) (lf 44535120453701) (lf 140202699612367)) (node (node (lf 10404224882845128286226) (lf 139269) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4228325399) (lf 7449731147) (lf 1071984270166769830)) (node (node (lf 53328528777241) (lf 16912449543) (lf 53328528777241) (lf 53328528777241)) (lf 68723570810909) (lf 51682885648454) (lf 140203773485263)))) (node (node (node (node (lf 1597575) (lf 2040039) (lf 1597575) (lf 1597575)) (node (lf 3422855203) (lf 14630469649) (lf 3422855203) (lf 3422855203)) (lf 139100905971869) (lf 123709622493337)) (node (node (lf 927837191354318982) (lf 141304224751841) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128105521160357) (lf 13423345736) (lf 128105521160357) (lf 128105521160357)) (lf 13624729795) (lf 139103322218709)) (node (node (lf 711652314142883974) (lf 3178813) (lf 711652314142883974) (lf 711652314142883974)) (lf 12819226791) (lf 7969930299079227113608) (lf 123710025179297)) (node (node (lf 2214830101) (lf 14630469637) (lf 2214830101) (lf 2214830101)) (lf 66524279021593) (lf 5436448841) (lf 1117020816129196200))) (node (node (node (lf 188423) (lf 8523849851) (lf 188423) (lf 188423)) (node (lf 10773096719422698307588) (lf 102264782405656) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 106115691405487) (lf 51133398278171)) (node (node (lf 3422740499) (lf 3350935) (lf 3422740499) (lf 3422740499)) (node (lf 10994736881380318609451) (lf 136352864600136) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 14295834821) (lf 53332690034719)) (node (node (lf 88520954929301) (lf 3162443) (lf 88520954929301) (lf 88520954929301)) (lf 434227) (lf 129207314800843) (lf 9445746396616225063072)) (node (node (lf 14832607389) (lf 1105937) (lf 14832607389) (lf 14832607389)) (lf 34638710399027) (lf 6107619411) (lf 876621))) (node (node (node (lf 237585) (lf 141304224522429) (lf 237585) (lf 237585)) (node (lf 56628003282983) (lf 116559507521576) (lf 56628003282983) (lf 56628003282983)) (lf 106115691389089) (lf 1810525)) (node (node (lf 46731190542357) (lf 3178773) (lf 46731190542357) (lf 46731190542357)) (node (lf 3020251173) (lf 138552827412566) (lf 3020251173) (lf 3020251173)) (lf 127007083520195) (lf 123710025195735)) (node (node (lf 7969714099905612644488) (lf 3195235) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 270246767524986900) (lf 13758980293) (lf 61029808365607)) (node (node (lf 12819112095) (lf 14362001415) (lf 12819112095) (lf 12819112095)) (lf 104466222637226) (lf 121510599237781) (lf 8523735087))) (node (node (node (lf 253959) (lf 17249067247) (lf 253959) (lf 253959)) (node (lf 26940786663461) (lf 126455917625396) (lf 26940786663461) (lf 26940786663461)) (lf 9445602264933595545760) (lf 68725718556701)) (node (node (lf 6641530511650192507012) (lf 3277089) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3288719399) (lf 139653412798566) (lf 3288719399) (lf 3288719399)) (lf 468418346611163204) (lf 9371954918370892693662)) (node (node (lf 102814874558611) (lf 10200743941) (lf 102814874558611) (lf 102814874558611)) (lf 4228177943) (lf 14027448523) (lf 7047274537)) (node (node (lf 88521357631641) (lf 10200743953) (lf 88521357631641) (lf 88521357631641)) (lf 11658900734477227884572) (lf 14967054551) (lf 1076488969238724782)))) (node (node (node (node (lf 873787397950718084) (lf 1892567) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6644097059) (lf 15435874321) (lf 6644097059) (lf 6644097059)) (lf 9298023808194401632412) (lf 136904298930377)) (node (node (lf 401425) (lf 1157564759124410592) (lf 401425) (lf 401425)) (node (lf 128105521160329) (lf 15033958496) (lf 128105521160329) (lf 128105521160329)) (lf 46734412128323) (lf 139103053717709)) (node (node (lf 1253401) (lf 3277119) (lf 1253401) (lf 1253401)) (lf 1450033) (lf 8560262142083443753096) (lf 123709890961617)) (node (node (lf 6241361941) (lf 15435874309) (lf 6241361941) (lf 6241361941)) (lf 101716973658265) (lf 114912858317001) (lf 7181262891))) (node (node (node (lf 1237127) (lf 8523833451) (lf 1237127) (lf 1237127)) (node (lf 99517413499043) (lf 117657945423896) (lf 99517413499043) (lf 99517413499043)) (lf 140200686117023) (lf 4501428942933745811482)) (node (node (lf 3025491222364862709779) (lf 3178765) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 102815948431523) (lf 119860995244116) (lf 102815948431523) (lf 102815948431523)) (lf 47833655337027) (lf 69825498701903)) (node (node (lf 88520954929289) (lf 3211601) (lf 88520954929289) (lf 88520954929289)) (lf 483379) (lf 1053962173398212802) (lf 7181459523)) (node (node (lf 2214846487) (lf 11274616839) (lf 2214846487) (lf 2214846487)) (lf 33539064487963) (lf 6107586579) (lf 1024077))) (node (node (node (lf 630813) (lf 140754468700348) (lf 630813) (lf 630813)) (node (lf 6912598055) (lf 126455112319016) (lf 6912598055) (lf 6912598055)) (lf 141300197744801) (lf 53332555816989)) (node (node (lf 83418980732527781374738436) (lf 3162391) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 401453) (lf 128657491050586) (lf 401453) (lf 401453)) (lf 118211393151171) (lf 123710025162959)) (node (node (lf 7969822190145161560200) (lf 3309933) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101716973625493) (lf 14832738501) (lf 495453140528414758)) (node (node (lf 14966579355) (lf 15033171975) (lf 14966579355) (lf 14966579355)) (lf 104466155389082) (lf 120960776315028) (lf 69826438324303))) (node (node (node (lf 647199) (lf 141304358887615) (lf 647199) (lf 647199)) (node (lf 2066251531580122365960) (lf 139650057355316) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 1597507) (lf 105181121531399715726917660)) (node (node (lf 1237015) (lf 3309861) (lf 1237015) (lf 1237015)) (node (lf 7449468971) (lf 138555109113976) (lf 7449468971) (lf 7449468971)) (lf 468418346611146760) (lf 53332690051105)) (node (node (lf 120407194820755) (lf 12080021509) (lf 120407194820755) (lf 120407194820755)) (lf 34088618868758) (lf 13893198023) (lf 8121032777)) (node (node (lf 123705863954585) (lf 12080021521) (lf 123705863954585) (lf 123705863954585)) (lf 139101174472891) (lf 14430036119) (lf 909393))))) (node (node (node (node (node (lf 286727) (lf 1007699) (lf 286727) (lf 286727)) (node (lf 123708011454617) (lf 1573009) (lf 123708011454617) (lf 123708011454617)) (lf 139100906021021) (lf 119311441764505)) (node (node (lf 1695889) (lf 140203773386943) (lf 1695889) (lf 1695889)) (node (lf 128104447402149) (lf 119859250413626) (lf 128104447402149) (lf 128104447402149)) (lf 5033746499) (lf 123709890977949)) (node (node (lf 5838675991) (lf 3244331) (lf 5838675991) (lf 5838675991)) (lf 11879702699) (lf 114912455598217) (lf 53332622835744)) (node (node (lf 981886983952629915) (lf 1572997) (lf 981886983952629915) (lf 981886983952629915)) (lf 8120639541) (lf 16040845519) (lf 15638257865))) (node (node (node (lf 565253) (lf 17249018041) (lf 565253) (lf 565253)) (node (lf 11476983971) (lf 16644186232) (lf 11476983971) (lf 11476983971)) (lf 4228341791) (lf 9150593986187843240088)) (node (node (lf 1712273) (lf 3187075) (lf 1712273) (lf 1712273)) (node (lf 8560118009301034123400) (lf 17047224446) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 117111478853827) (lf 9298167940976811278492)) (node (node (lf 18143619751945) (lf 3227973) (lf 18143619751945) (lf 18143619751945)) (lf 106114751783085) (lf 120410416455883) (lf 123709622460577)) (node (node (lf 12684861595) (lf 16644087928) (lf 12684861595) (lf 12684861595)) (lf 136902151184537) (lf 1008921229322190992) (lf 131407411765419))) (node (node (node (lf 79790579942186610048679940) (lf 8255135803) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12148088997) (lf 136349643374616) (lf 12148088997) (lf 12148088997)) (lf 1144019871287689374) (lf 121510733373595)) (node (node (lf 1220629) (lf 3326221) (lf 1220629) (lf 1220629)) (node (lf 129205167055019) (lf 138552693194836) (lf 129205167055019) (lf 129205167055019)) (lf 56630687883331) (lf 69825364451407)) (node (node (lf 88520954912905) (lf 3277149) (lf 88520954912905) (lf 88520954912905)) (lf 1482805) (lf 5436448837) (lf 1900708)) (node (node (lf 6375596059) (lf 12483354682) (lf 6375596059) (lf 6375596059)) (lf 4501284810151336165402) (lf 51132995510293) (lf 8523735147))) (node (node (node (lf 1417373) (lf 69827243532351) (lf 1417373) (lf 1417373)) (node (lf 127005338427555) (lf 102266661453876) (lf 127005338427555) (lf 127005338427555)) (lf 141300197728433) (lf 68725718605853)) (node (node (lf 99516339626131) (lf 3195163) (lf 99516339626131) (lf 99516339626131)) (node (lf 11611234469) (lf 128657893703776) (lf 11611234469) (lf 11611234469)) (lf 8486466157489772093574) (lf 122610245099727)) (node (node (lf 32437673615379) (lf 3219847) (lf 32437673615379) (lf 32437673615379)) (lf 103366241058964) (lf 7449747535) (lf 15638257831)) (node (node (lf 1318945) (lf 15704580202) (lf 1318945) (lf 1318945)) (lf 68723570860077) (lf 52232641470487) (lf 140203773485287)))) (node (node (node (node (lf 9518817198302440767492) (lf 679987) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1335331) (lf 14228267092) (lf 1335331) (lf 1335331)) (lf 139101174472877) (lf 119311441666201)) (node (node (lf 1433759) (lf 141304359002305) (lf 1433759) (lf 1433759)) (node (lf 101716705222821) (lf 136351925076026) (lf 101716705222821) (lf 101716705222821)) (lf 3615931174303144902723) (lf 139103053766861)) (node (node (lf 87421443301523) (lf 3211569) (lf 87421443301523) (lf 87421443301523)) (lf 11745452199) (lf 119311039013001) (lf 141302345490653)) (node (node (lf 1946378261) (lf 14228168788) (lf 1946378261) (lf 1946378261)) (lf 31339638497305) (lf 5436465225) (lf 16712016041))) (node (node (node (lf 1613957) (lf 141303956054201) (lf 1613957) (lf 1613957)) (node (lf 29139809902627) (lf 17046839422) (lf 29139809902627) (lf 29139809902627)) (lf 8523341871) (lf 1794139)) (node (node (lf 3422724115) (lf 3260675) (lf 3422724115) (lf 3422724115)) (node (lf 58827831877675) (lf 123158724870216) (lf 58827831877675) (lf 58827831877675)) (lf 14295802051) (lf 53332690034775)) (node (node (lf 252215324504653832) (lf 3211591) (lf 252215324504653832) (lf 252215324504653832)) (lf 864788446912544912) (lf 129207314784459) (lf 9445746397716005191840)) (node (node (lf 14832378013) (lf 17046741118) (lf 14832378013) (lf 14832378013)) (lf 1116994424494424216) (lf 6107603027) (lf 15772237994))) (node (node (node (lf 6198790635083801870468) (lf 68727731888189) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 2751782947) (lf 102265856147496) (lf 2751782947) (lf 2751782947)) (lf 106115691421857) (lf 999920078253801626)) (node (node (lf 46731190509587) (lf 3260687) (lf 46731190509587) (lf 46731190509587)) (node (lf 1053944579064430763) (lf 126458199326806) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 98531217821735768159698950) (lf 105784551419033653416149022)) (node (node (lf 119309428007061) (lf 3277151) (lf 119309428007061) (lf 119309428007061)) (lf 33538930286613) (lf 630853) (lf 15570862244)) (node (node (lf 3468267126628559306774) (lf 13422878792) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 105016045559963) (lf 414377900465750036) (lf 7449927759))) (node (node (node (lf 253969) (lf 69827176415294) (lf 253969) (lf 253969)) (node (lf 1035923583082487942) (lf 117659824472116) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 141300197630113) (lf 68725987057741)) (node (node (lf 117108525703317) (lf 3178785) (lf 117108525703317) (lf 117108525703317)) (node (lf 12684992677) (lf 128658296356966) (lf 12684992677) (lf 12684992677)) (lf 40136939708425) (lf 140202699612319)) (node (node (lf 10404368998033204142098) (lf 1187845) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4228276263) (lf 6375989319) (lf 1908841)) (node (node (lf 10625473221738958618640) (lf 16912539772) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 11658617006051033448476) (lf 51682885648406) (lf 140203773485231)))) (node (node (node (node (lf 1335443) (lf 2040023) (lf 1335443) (lf 1335443)) (node (lf 6644080675) (lf 14630920282) (lf 6644080675) (lf 6644080675)) (lf 7084401006900703232156) (lf 136903762026697)) (node (node (lf 1187857) (lf 141304224751809) (lf 1187857) (lf 1187857)) (node (lf 128104447385737) (lf 14228652116) (lf 128104447385737) (lf 128104447385737)) (lf 111063963566275) (lf 123709890928797)) (node (node (lf 963853893275631750) (lf 3195197) (lf 963853893275631750) (lf 963853893275631750)) (lf 16040452263) (lf 8560226109437932765320) (lf 141302345490641)) (node (node (lf 4093911069) (lf 14630821978) (lf 4093911069) (lf 4093911069)) (lf 106115288703145) (lf 6510223437) (lf 1925227))) (node (node (node (lf 319495) (lf 8389615723) (lf 319495) (lf 319495)) (node (lf 95119098552483) (lf 12886147096) (lf 95119098552483) (lf 95119098552483)) (lf 106115691405471) (lf 4501428942933745877066)) (node (node (lf 5570224147) (lf 3178761) (lf 5570224147) (lf 5570224147)) (node (lf 10994736881380184383522) (lf 138551887888456) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 14295867589) (lf 53332690001999)) (node (node (lf 84122774184073) (lf 3195211) (lf 84122774184073) (lf 84122774184073)) (lf 3959857203) (lf 129207314768067) (lf 7181492323)) (node (node (lf 8117414157133615939732) (lf 1187975) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638710399019) (lf 5839151171) (lf 876589))) (node (node (node (lf 368657) (lf 17181941980) (lf 368657) (lf 368657)) (node (lf 6912548903) (lf 117659019165736) (lf 6912548903) (lf 6912548903)) (lf 141300197744825) (lf 53332555817045)) (node (node (lf 46732801155093) (lf 3195157) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094009387) (lf 139652339056726) (lf 4094009387) (lf 4094009387)) (lf 118211393167559) (lf 123710025195727)) (node (node (lf 7969822190145161576596) (lf 3228003) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 252230719546621972) (lf 14832738507) (lf 56631493189671)) (node (node (lf 14966595743) (lf 14362402902) (lf 14966595743) (lf 14966595743)) (lf 104466222637210) (lf 119311307415701) (lf 69826438324327))) (node (node (node (lf 385031) (lf 17249067231) (lf 385031) (lf 385031)) (node (lf 22542605918217) (lf 128654940913716) (lf 22542605918217) (lf 22542605918217)) (lf 9445602264933595480224) (lf 105181121531399715726983244)) (node (node (lf 7822122132367603810436) (lf 3178789) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228259887) (lf 136355146301546) (lf 4228259887) (lf 4228259887)) (lf 360328107062231048) (lf 9371950412022486253726)) (node (node (lf 120407060603027) (lf 10201636888) (lf 120407060603027) (lf 120407060603027)) (lf 34088618967078) (lf 14027448519) (lf 66527500755017)) (node (node (lf 106113677910173) (lf 10201735192) (lf 106113677910173) (lf 106113677910173)) (lf 106115557187765) (lf 14564384919) (lf 1144045712696787118)))) (node (node (node (node (lf 1089541) (lf 139654621610198) (lf 1089541) (lf 1089541)) (node (lf 6644129827) (lf 15436226662) (lf 6644129827) (lf 6644129827)) (lf 9298010295745849426076) (lf 123709622395033)) (node (node (lf 663569) (lf 1157564759124410560) (lf 663569) (lf 663569)) (node (lf 6789194545579406164104) (lf 15436611686) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 46734412161093) (lf 139103053717661)) (node (node (lf 18143619768341) (lf 3309887) (lf 18143619768341) (lf 18143619768341)) (lf 3288719401) (lf 1663051) (lf 141302345474265)) (node (node (lf 6241624093) (lf 15436128358) (lf 6241624093) (lf 6241624093)) (lf 136901614280873) (lf 123709085573325) (lf 61030076801099))) (node (node (node (lf 1368199) (lf 8523833435) (lf 1368199) (lf 1368199)) (node (lf 11611185315) (lf 119856968712216) (lf 11611185315) (lf 11611185315)) (lf 140200551866543) (lf 4501419935184131276826)) (node (node (lf 10134659219) (lf 3195149) (lf 10134659219) (lf 10134659219)) (node (lf 129204227498147) (lf 123159530176596) (lf 129204227498147) (lf 129204227498147)) (lf 56629748359235) (lf 69825498701855)) (node (node (lf 101715631349911) (lf 3342673) (lf 101715631349911) (lf 101715631349911)) (lf 417827) (lf 1679437) (lf 7181459491)) (node (node (lf 4228128799) (lf 11275395112) (lf 4228128799) (lf 4228128799)) (lf 34638576115739) (lf 102157552558725185994768402) (lf 1024045))) (node (node (node (lf 9887797121271134814212) (lf 16980345020) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 88859811084653856798556166) (lf 128654135607336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115557171377) (lf 51133398294605)) (node (node (lf 83418980840616371454885892) (lf 3211543) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4094009381) (lf 136354072559706) (lf 4094009381) (lf 4094009381)) (lf 127007486173379) (lf 140202833862871)) (node (node (lf 1269787) (lf 3285391) (lf 1269787) (lf 1269787)) (lf 103915996881045) (lf 990906280989769924) (lf 468430992672604198)) (node (node (lf 12819095703) (lf 15033491552) (lf 12819095703) (lf 12819095703)) (lf 1548349) (lf 118761551593620) (lf 69826438324271))) (node (node (node (lf 647215) (lf 141304358756543) (lf 647215) (lf 647215)) (node (lf 3837174995301750325284) (lf 12886425658) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 4765294659) (lf 105181121517887267174711324)) (node (node (lf 1677910035) (lf 3227943) (lf 1677910035) (lf 1677910035)) (node (lf 4228243495) (lf 139654620758136) (lf 4228243495) (lf 4228243495)) (lf 128106595147973) (lf 53332689952801)) (node (node (lf 120409073901723) (lf 12080685108) (lf 120409073901723) (lf 120409073901723)) (lf 34088216215574) (lf 14966972619) (lf 8121032745)) (node (node (lf 123708011454623) (lf 12080783412) (lf 123708011454623) (lf 123708011454623)) (lf 103916399665325) (lf 999917878962077846) (lf 860241))))) (node (node (node (node (node (lf 286739) (lf 1007667) (lf 286739) (lf 286739)) (node (lf 7084274890716363292816) (lf 13422362641) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557138605) (lf 123709622509769)) (node (node (lf 1302663) (lf 1153061708313116862) (lf 1302663) (lf 1302663)) (node (lf 97318121824393) (lf 123157785346106) (lf 97318121824393) (lf 97318121824393)) (lf 5570617411) (lf 121510733455565)) (node (node (lf 5838659603) (lf 3260715) (lf 5838659603) (lf 5838659603)) (lf 11879702695) (lf 128107668906181) (lf 53332488618016)) (node (node (lf 981886983818403986) (lf 13422362629) (lf 981886983818403986) (lf 981886983818403986)) (lf 3825541145) (lf 8781650092566125297862) (lf 15638257833))) (node (node (node (lf 1122437) (lf 16712016089) (lf 1122437) (lf 1122437)) (node (lf 93469629776035) (lf 16912449553) (lf 93469629776035) (lf 93469629776035)) (lf 8523341883) (lf 9150562459341049888920)) (node (node (lf 1204243) (lf 3195139) (lf 1204243) (lf 1204243)) (node (lf 8560118009301034107016) (lf 116561655005256) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13490495683) (lf 9298154428528259072156)) (node (node (lf 31338296188949) (lf 3260741) (lf 31338296188949) (lf 31338296188949)) (lf 106114751783081) (lf 129206509478091) (lf 141302345441441)) (node (node (lf 14832345243) (lf 16912449541) (lf 14832345243) (lf 14832345243)) (lf 136901614182553) (lf 1008921229322158224) (lf 15973834954))) (node (node (node (lf 79791760533807327459983364) (lf 2072701) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12148121765) (lf 138548666662936) (lf 12148121765) (lf 12148121765)) (lf 1144019871287591070) (lf 122610245001371)) (node (node (lf 29138736029715) (lf 3162383) (lf 29138736029715) (lf 29138736029715)) (node (lf 129205167022243) (lf 139652204838996) (lf 129205167022243) (lf 129205167022243)) (lf 56630687948871) (lf 69825364451359)) (node (node (lf 101715631349909) (lf 3342685) (lf 101715631349909) (lf 101715631349909)) (lf 33538661834789) (lf 6241787981) (lf 15570862244)) (node (node (lf 4228112407) (lf 1572871) (lf 4228112407) (lf 4228112407)) (lf 4501275802401721630746) (lf 50583239802948) (lf 7449960527))) (node (node (node (lf 1679517) (lf 69826438225983) (lf 1679517) (lf 1679517)) (node (lf 783718705347707014) (lf 12886376500) (lf 783718705347707014) (lf 783718705347707014)) (lf 141300197728417) (lf 53332555767885)) (node (node (lf 117108525670547) (lf 3244315) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992683) (lf 136354475212896) (lf 12684992683) (lf 12684992683)) (lf 8486466157489704943750) (lf 140202699612375)) (node (node (lf 50029859659795) (lf 1105925) (lf 50029859659795) (lf 50029859659795)) (lf 846777897163456660) (lf 5302214727) (lf 128108608413863)) (node (node (lf 53328528793629) (lf 16643981319) (lf 53328528793629) (lf 53328528793629)) (lf 68723570860061) (lf 47834326425623) (lf 131407411994831)))) (node (node (node (node (lf 1204359) (lf 67076786634802) (lf 1204359) (lf 1204359)) (node (lf 2617548835) (lf 14362001425) (lf 2617548835) (lf 2617548835)) (lf 139101174472861) (lf 123709622493385)) (node (node (lf 1695903) (lf 141304358969537) (lf 1695903) (lf 1695903)) (node (lf 97318121808009) (lf 138550948364346) (lf 97318121808009) (lf 97318121808009)) (lf 13356277955) (lf 139103053766813)) (node (node (lf 118207768879251) (lf 3244337) (lf 118207768879251) (lf 118207768879251)) (lf 12819226795) (lf 128107132035209) (lf 123710025212065)) (node (node (lf 4093878299) (lf 14362001413) (lf 4093878299) (lf 4093878299)) (lf 66524279119913) (lf 6510223439) (lf 15638012073))) (node (node (node (lf 1105927) (lf 136904835801273) (lf 1105927) (lf 1105927)) (node (lf 29140078338083) (lf 92369177608216) (lf 29140078338083) (lf 29140078338083)) (lf 8523341855) (lf 52233044189267)) (node (node (lf 5570207763) (lf 3293443) (lf 5570207763) (lf 5570207763)) (node (lf 58827831861283) (lf 126457259802696) (lf 58827831861283) (lf 58827831861283)) (lf 117111747322053) (lf 53332690034767)) (node (node (lf 252219172996694024) (lf 3227975) (lf 252219172996694024) (lf 252219172996694024)) (lf 864788446912512144) (lf 120410416439491) (lf 9445746397716005126304)) (node (node (lf 12684861589) (lf 139271) (lf 12684861589) (lf 12684861589)) (lf 1116998273120665752) (lf 5704933443) (lf 130857655943338))) (node (node (node (lf 7379382255801213173892) (lf 8389369917) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 56627600613411) (lf 12886278184) (lf 56627600613411) (lf 56627600613411)) (lf 141300197744829) (lf 120960977551514)) (node (node (lf 46732801122323) (lf 3293455) (lf 46732801122323) (lf 46732801122323)) (node (lf 1053944579064422562) (lf 128657222615126) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 113812943986883) (lf 105785658228184424664121374)) (node (node (lf 119309428072601) (lf 3318163) (lf 119309428072601) (lf 119309428072601)) (lf 33538661720085) (lf 761933) (lf 1892455)) (node (node (lf 10805829787) (lf 14227767303) (lf 10805829787) (lf 10805829787)) (lf 103916399583387) (lf 50583239688212) (lf 7449927727))) (node (node (node (lf 385041) (lf 69826371108926) (lf 385041) (lf 385041)) (node (lf 1035923583015338118) (lf 119858847760436) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 7121298999747529801888) (lf 68725987057693)) (node (node (lf 117110136316053) (lf 3211553) (lf 117110136316053) (lf 117110136316053)) (node (lf 846773498580123812) (lf 136354877866086) (lf 846773498580123812) (lf 846773498580123812)) (lf 44535120453641) (lf 8265145767599913156766)) (node (node (lf 102815008792731) (lf 1089553) (lf 102815008792731) (lf 102815008792731)) (lf 4228276247) (lf 7449731143) (lf 8121032807)) (node (node (lf 10625756950164884652048) (lf 17046683655) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 11658900734477227950124) (lf 47834259308566) (lf 1144045712696983758)))) (node (node (node (node (lf 1597587) (lf 2089191) (lf 1597587) (lf 1597587)) (node (lf 2886000675) (lf 15033171985) (lf 2886000675) (lf 2886000675)) (lf 9298023808194401697964) (lf 119311307448473)) (node (node (lf 139273) (lf 141304224555201) (lf 139273) (lf 139273)) (node (lf 128105521225897) (lf 14362869846) (lf 128105521225897) (lf 128105521225897)) (lf 1613893) (lf 139103322218701)) (node (node (lf 963857191877664902) (lf 3277117) (lf 963857191877664902) (lf 963857191877664902)) (lf 16040583343) (lf 8560262138234951729288) (lf 123710025113761)) (node (node (lf 6241394717) (lf 15033171973) (lf 6241394717) (lf 6241394717)) (lf 106115288703129) (lf 6510223433) (lf 7449960491))) (node (node (node (lf 581639) (lf 8389615707) (lf 581639) (lf 581639)) (node (lf 99517145063587) (lf 109961363914776) (lf 99517145063587) (lf 99517145063587)) (lf 140200686117051) (lf 3468402267056396386330)) (node (node (lf 3422773267) (lf 3211529) (lf 3422773267) (lf 3422773267)) (node (lf 102816082665643) (lf 139651399532616) (lf 102816082665643) (lf 102816082665643)) (lf 7822338331541218279556) (lf 69825498701911)) (node (node (lf 101715094462613) (lf 3342667) (lf 101715094462613) (lf 101715094462613)) (lf 3557187619) (lf 981897982156300482) (lf 6913024067)) (node (node (lf 1302559) (lf 10200743943) (lf 1302559) (lf 1302559)) (lf 34638710399003) (lf 5839151123) (lf 8389484621))) (node (node (node (lf 630801) (lf 17181941948) (lf 630801) (lf 630801)) (node (lf 56628003266595) (lf 119858042454056) (lf 56628003266595) (lf 56628003266595)) (lf 106115691323553) (lf 53332555817037)) (node (node (lf 46732801187861) (lf 3227925) (lf 46732801187861) (lf 46732801187861)) (node (lf 368683) (lf 123159932829786) (lf 368683) (lf 368683)) (lf 127007486189767) (lf 140202833862875)) (node (node (lf 7969822186296669536392) (lf 3309923) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 270245118056103956) (lf 14027432133) (lf 61029808136231)) (node (node (lf 10671579287) (lf 14630469639) (lf 10671579287) (lf 10671579287)) (lf 855787295844155546) (lf 121510330671253) (lf 61030076833871))) (node (node (node (lf 647175) (lf 17249067199) (lf 647175) (lf 647175)) (node (lf 26940786663433) (lf 136351522422836) (lf 26940786663433) (lf 26940786663433)) (lf 9445602264933327044768) (lf 105180088500219139439820828)) (node (node (lf 7822230220957683957892) (lf 3195173) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449485359) (lf 138554169589866) (lf 7449485359) (lf 7449485359)) (lf 468414498119122952) (lf 1843297)) (node (node (lf 120409073885339) (lf 11274616837) (lf 120409073885339) (lf 120409073885339)) (lf 34088618967062) (lf 14966989007) (lf 66527500754985)) (node (node (lf 123705863954589) (lf 11274616849) (lf 123705863954589) (lf 123705863954589)) (lf 106115557187757) (lf 14967038151) (lf 1144045712428351662)))) (node (node (node (node (lf 73733) (lf 2039929) (lf 73733) (lf 73733)) (node (lf 3615787041520735256611) (lf 15704342545) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 9298023808193998979228) (lf 136904298930329)) (node (node (lf 1187977) (lf 1157564758855778496) (lf 1187977) (lf 1187977)) (node (lf 8560118009301034123428) (lf 15705047146) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 11953832472922519257092) (lf 9298167940976811344076)) (node (node (lf 13745439023113) (lf 3350935) (lf 13745439023113) (lf 13745439023113)) (lf 3288703017) (lf 12175256455500821782594) (lf 141302345474257)) (node (node (lf 3394471143134332141588) (lf 15704342533) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 136901614280857) (lf 123709085573321) (lf 61030076801067))) (node (node (node (lf 1630343) (lf 8523833403) (lf 1630343) (lf 1630343)) (node (lf 12148056227) (lf 123155503644696) (lf 12148056227) (lf 12148056227)) (lf 140200551866527) (lf 4501428942383386017818)) (node (node (lf 10403094675) (lf 3244301) (lf 10403094675) (lf 10403094675)) (node (lf 129205167038635) (lf 126458065109076) (lf 129205167038635) (lf 129205167038635)) (lf 47834058006599) (lf 52232909938767)) (node (node (lf 101715094462601) (lf 3162451) (lf 101715094462601) (lf 101715094462601)) (lf 417811) (lf 5436448843) (lf 13060772241828601151522)) (node (node (lf 6375612447) (lf 12080021511) (lf 6375612447) (lf 6375612447)) (lf 67624193450027) (lf 1744981) (lf 1639378441197944876))) (node (node (node (lf 1286289) (lf 140754468700348) (lf 1286289) (lf 1286289)) (node (lf 96218610196643) (lf 136350717116456) (lf 96218610196643) (lf 96218610196643)) (lf 106115557171361) (lf 68725718605909)) (node (node (lf 86321931657363) (lf 3227927) (lf 86321931657363) (lf 86321931657363)) (node (lf 368677) (lf 138553095848026) (lf 368677) (lf 368677)) (lf 7896134315035445444742) (lf 123710025162911)) (node (node (lf 32437673631771) (lf 3342703) (lf 32437673631771) (lf 32437673631771)) (lf 103366442524836) (lf 1695823) (lf 495453140528185382)) (node (node (lf 14966579351) (lf 15435874311) (lf 14966579351) (lf 14966579351)) (lf 33539064504365) (lf 120960574849172) (lf 69826438291535))) (node (node (node (lf 9961593105864873607174) (lf 17114718431) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3837174991453258285064) (lf 109963645616186) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 5033730115) (lf 123709890978005)) (node (node (lf 47830433718291) (lf 3309863) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449468967) (lf 139654889193596) (lf 7449468967) (lf 7449468967)) (lf 128107668906183) (lf 53332622934096)) (node (node (lf 120409073868947) (lf 12482723845) (lf 120409073868947) (lf 120409073868947)) (lf 1515577) (lf 16040714443) (lf 7047028777)) (node (node (lf 106113677893785) (lf 12482723857) (lf 106113677893785) (lf 106113677893785)) (lf 103916399665309) (lf 123709622509781) (lf 663601))))) (node (node (node (node (node (lf 548883) (lf 811091) (lf 548883) (lf 548883)) (node (lf 8264866511433774596240) (lf 13422960712) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557138589) (lf 136904298930391)) (node (node (lf 1433735) (lf 141304359002361) (lf 1433735) (lf 1433735)) (node (lf 128104984289447) (lf 126456320278586) (lf 128104984289447) (lf 128104984289447)) (lf 6644359235) (lf 139103053766869)) (node (node (lf 5838725143) (lf 3309867) (lf 5838725143) (lf 5838725143)) (lf 12819243183) (lf 128106595131529) (lf 123710025212121)) (node (node (lf 1286173) (lf 13422862408) (lf 1286173) (lf 1286173)) (lf 8120639529) (lf 1712209) (lf 128108608430249))) (node (node (node (lf 1220741) (lf 16712016057) (lf 1220741) (lf 1220741)) (node (lf 1351717) (lf 16912621692) (lf 1351717) (lf 1351717)) (lf 69823216705583) (lf 9150593986187843141784)) (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (node (lf 1400875) (lf 117661166649416) (lf 1400875) (lf 1400875)) (lf 117111747289283) (lf 9298167940976408625308)) (node (node (lf 31338296188937) (lf 3342661) (lf 31338296188937) (lf 31338296188937)) (lf 106114751766697) (lf 120410282221763) (lf 9445746397716005191888)) (node (node (lf 10805813397) (lf 16912523388) (lf 10805813397) (lf 10805813397)) (lf 1116998273120764072) (lf 1008921229187940496) (lf 15973834922))) (node (node (node (lf 79791760605864921497911300) (lf 8389615709) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6641602578041397330052) (lf 139648178307096) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1144019321196232862) (lf 122060556427466)) (node (node (lf 46730922074131) (lf 3211535) (lf 46730922074131) (lf 46730922074131)) (node (lf 837765199746654370) (lf 119861129461846) (lf 837765199746654370) (lf 837765199746654370)) (lf 98530627489893313900199942) (lf 69825364418639)) (node (node (lf 119307817394325) (lf 3162463) (lf 119307817394325) (lf 119307817394325)) (lf 33538661834773) (lf 663629) (lf 15570862244)) (node (node (lf 6375596055) (lf 1572999) (lf 6375596055) (lf 6375596055)) (lf 4501284809600976371738) (lf 50583239802900) (lf 7449960495))) (node (node (node (lf 1679533) (lf 69827176546398) (lf 1679533) (lf 1679533)) (node (lf 8486285992611741450374) (lf 109963242962996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115288670369) (lf 68725987057749)) (node (node (lf 117110136283283) (lf 3277083) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879686309) (lf 138553498501216) (lf 11879686309) (lf 11879686309)) (lf 1646665) (lf 122610245099679)) (node (node (lf 50031738707987) (lf 1089543) (lf 50031738707987) (lf 50031738707987)) (lf 4228325415) (lf 6375989323) (lf 16040911015)) (node (node (lf 53328528793625) (lf 16644104312) (lf 53328528793625) (lf 53328528793625)) (lf 68723570810925) (lf 52232641372183) (lf 131407411994799)))) (node (node (node (node (lf 1335431) (lf 2089209) (lf 1335431) (lf 1335431)) (node (lf 2885984291) (lf 14362484822) (lf 2885984291) (lf 2885984291)) (lf 139100905971885) (lf 136904298930389)) (node (node (lf 1695919) (lf 141304358772929) (lf 1695919) (lf 1695919)) (node (lf 128104984289445) (lf 139650460008506) (lf 128104984289445) (lf 128104984289445)) (lf 13624713411) (lf 123709890928845)) (node (node (lf 118208171548823) (lf 3309873) (lf 118208171548823) (lf 118208171548823)) (lf 16040452267) (lf 8560262142083443769540) (lf 141302345490649)) (node (node (lf 6241361947) (lf 14362386518) (lf 6241361947) (lf 6241361947)) (lf 66524279119897) (lf 53331750395977) (lf 136904835670185))) (node (node (node (lf 73735) (lf 1153058409375531192) (lf 73735) (lf 73735)) (node (lf 29140078370853) (lf 98966247473176) (lf 29140078370853) (lf 29140078370853)) (lf 11732696719070832476190) (lf 52233044189211)) (node (node (lf 1812127763) (lf 3326211) (lf 1812127763) (lf 1812127763)) (node (lf 10994736874783114616866) (lf 128656283091016) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13758963909) (lf 69825498701915)) (node (node (lf 252219172996677640) (lf 3342663) (lf 252219172996677640) (lf 252219172996677640)) (lf 864788446778294416) (lf 129206509461699) (lf 9445746397715736690848)) (node (node (lf 14832345237) (lf 1187847) (lf 14832345237) (lf 14832345237)) (lf 1531963) (lf 5704933395) (lf 1024107))) (node (node (node (lf 7379454313395251101828) (lf 68727664771132) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3154452519) (lf 109962437656616) (lf 3154452519) (lf 3154452519)) (lf 106115691389105) (lf 122060489179290)) (node (node (lf 29139004497941) (lf 3326223) (lf 29139004497941) (lf 29139004497941)) (node (lf 1417261) (lf 136353804124246) (lf 1417261) (lf 1417261)) (lf 118210990497987) (lf 105785658223678075989245982)) (node (node (lf 6789122479188201341064) (lf 3342687) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 270246767524986916) (lf 14027432139) (lf 61029808365639)) (node (node (lf 10805829783) (lf 14228185172) (lf 10805829783) (lf 10805829783)) (lf 105015911211163) (lf 121510599237829) (lf 8523735119))) (node (node (node (lf 647185) (lf 572024230268092478) (lf 647185) (lf 647185)) (node (lf 1384489) (lf 123157382692916) (lf 1384489) (lf 1384489)) (lf 9445602264933595545776) (lf 68725718556749)) (node (node (lf 117110136348821) (lf 3244321) (lf 117110136348821) (lf 117110136348821)) (node (lf 1433647) (lf 138553901154406) (lf 1433647) (lf 1433647)) (lf 44535120437257) (lf 9371954918371161129118)) (node (node (lf 120407194837147) (lf 1187973) (lf 120407194837147) (lf 120407194837147)) (lf 3422871575) (lf 7449862223) (lf 7047274569)) (node (node (lf 10625756950164884619280) (lf 17046757502) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 11658900734477227950108) (lf 51682885550102) (lf 1144045712696983726)))) (node (node (node (node (lf 1597603) (lf 2089175) (lf 1597603) (lf 1597603)) (node (lf 3422871587) (lf 15033573472) (lf 3422871587) (lf 3422871587)) (lf 9298023808194401697948) (lf 136903762026649)) (node (node (lf 270353) (lf 141303956119745) (lf 270353) (lf 270353)) (node (lf 128104984289417) (lf 14631305306) (lf 128104984289417) (lf 128104984289417)) (lf 46734143692867) (lf 139103322218653)) (node (node (lf 963857191810515078) (lf 3211583) (lf 963857191810515078) (lf 963857191810515078)) (lf 8781505959783715651750) (lf 8560262142083443769480) (lf 141302345490593)) (node (node (lf 4093878293) (lf 15033475168) (lf 4093878293) (lf 4093878293)) (lf 136902151184565) (lf 101553310987325458780586000) (lf 7181459499))) (node (node (node (lf 1122439) (lf 8389615675) (lf 1122439) (lf 1122439)) (node (lf 11342749859) (lf 116558433779736) (lf 11342749859) (lf 11342749859)) (lf 140200686117039) (lf 4501428942933745877018)) (node (node (lf 5570256915) (lf 3227913) (lf 5570256915) (lf 5570256915)) (node (lf 129204361732267) (lf 117661971955796) (lf 129204361732267) (lf 129204361732267)) (lf 1630279) (lf 53332690001951)) (node (node (lf 119307280507029) (lf 3178833) (lf 119307280507029) (lf 119307280507029)) (lf 3557187603) (lf 1053955576194228418) (lf 6913024035)) (node (node (lf 2214846491) (lf 10201653272) (lf 2214846491) (lf 2214846491)) (lf 67624193466427) (lf 6107586627) (lf 8389484589))) (node (node (node (lf 368669) (lf 140754468700348) (lf 368669) (lf 368669)) (node (lf 6912532515) (lf 123156577386536) (lf 6912532515) (lf 6912532515)) (lf 141300197744817) (lf 68725987057755)) (node (node (lf 83417800140907063963435012) (lf 3277077) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4094042157) (lf 126458467762266) (lf 4094042157) (lf 4094042157)) (lf 127008023060679) (lf 123710025195679)) (node (node (lf 7969822190145161576584) (lf 3342691) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 270246767524872212) (lf 14832771277) (lf 495453140528414790)) (node (node (lf 12819095707) (lf 14630838362) (lf 12819095707) (lf 12819095707)) (lf 103366643761306) (lf 120960776315076) (lf 61030076833839))) (node (node (node (lf 385055) (lf 141304358887647) (lf 385055) (lf 385055)) (node (lf 26940786647049) (lf 138550545711156) (lf 26940786647049) (lf 26940786647049)) (lf 9445602263833815416992) (lf 105181121531399715726983196)) (node (node (lf 7822230220957885309060) (lf 3227941) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4228243499) (lf 139653681234026) (lf 4228243499) (lf 4228243499)) (lf 468418346611163144) (lf 53332690051153)) (node (node (lf 102815008776339) (lf 11275378728) (lf 102815008776339) (lf 102815008776339)) (lf 30789681332246) (lf 16040730831) (lf 57731273269289)) (node (node (lf 106113677910169) (lf 11275477032) (lf 106113677910169) (lf 106113677910169)) (lf 106115557187741) (lf 14967038103) (lf 9372022478413690945710)))) (node (node (node (node (lf 172037) (lf 17249018089) (lf 172037) (lf 172037)) (node (lf 11208532131) (lf 15704662122) (lf 11208532131) (lf 11208532131)) (lf 1564735) (lf 136903761928345)) (node (node (lf 1319057) (lf 1157563659344150720) (lf 1319057) (lf 1319057)) (node (lf 8560081976655523119240) (lf 16644571256) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 11953868503918561476612) (lf 8265136760400524181660)) (node (node (lf 31337759301653) (lf 3178821) (lf 31337759301653) (lf 31337759301653)) (lf 11215841098488869093392) (lf 12175328513094859710530) (lf 123709890896033)) (node (node (lf 10805813403) (lf 15704563818) (lf 10805813403) (lf 10805813403)) (lf 106115288604825) (lf 123709085556937) (lf 58830516477995))) (node (node (node (lf 1122313) (lf 8255266907) (lf 1122313) (lf 1122313)) (node (lf 99517413531813) (lf 126454038577176) (lf 99517413531813) (lf 99517413531813)) (lf 864796144299262110) (lf 122610379350219)) (node (node (lf 10403111059) (lf 3260685) (lf 10403111059) (lf 10403111059)) (node (lf 102816082649251) (lf 128657088397396) (lf 102816082649251) (lf 102816082649251)) (lf 56630151028807) (lf 69825364451415)) (node (node (lf 119307280507017) (lf 3178845) (lf 119307280507017) (lf 119307280507017)) (lf 3959840803) (lf 5167996997) (lf 15637979301)) (node (node (lf 2080595991) (lf 12080701492) (lf 2080595991) (lf 2080595991)) (lf 4501284810151336230954) (lf 51132995625029) (lf 1957999))) (node (node (node (lf 1417361) (lf 2089087) (lf 1417361) (lf 1417361)) (node (lf 127004935774371) (lf 138549740404776) (lf 127004935774371) (lf 127004935774371)) (lf 141300197728441) (lf 51133398294557)) (node (node (lf 99516071190675) (lf 3277079) (lf 99516071190675) (lf 99516071190675)) (node (lf 499757) (lf 139652607492186) (lf 499757) (lf 499757)) (lf 8486430125394151096454) (lf 140202833862863)) (node (node (lf 32437539397651) (lf 3252619) (lf 32437539397651) (lf 32437539397651)) (lf 103366442524820) (lf 5436465223) (lf 16040927463)) (node (node (lf 14966841503) (lf 15436144742) (lf 14966841503) (lf 14966841503)) (lf 33539064504349) (lf 1761367) (lf 69826438291503))) (node (node (node (lf 1302673) (lf 17114718399) (lf 1302673) (lf 1302673)) (node (lf 3837174995301750325256) (lf 116560715481146) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 5570601027) (lf 123709890977997)) (node (node (lf 2080579607) (lf 3162411) (lf 2080579607) (lf 2080579607)) (lf 7449600047) (lf 119311039013061) (lf 53332622934048)) (node (node (lf 837756402579759250) (lf 12483338298) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825639465) (lf 14966972615) (lf 66527500509225)) (node (node (lf 123705863938201) (lf 12483436602) (lf 123705863938201) (lf 123705863938201)) (lf 139100906021045) (lf 119311441764553) (lf 60480119504944))))))
set_option maxRecDepth 524288 in
private def p2471399 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x17a2624c0d30b8d24c60698350882f25844984415882e018c20a4bb990aa2ee45cf4c479062213a5cfc40d173d31162aa87409887310c34a88529887214c42a8697173d31065b38534987f156425a4c3d813e028c5078a170c0e1cba61dc02900561d1a61cc85310aa102c59e4c37871630d6020812e9867073c0ed8472967b1a3459e4c3189b2124a617c39f0406055a616c40906bd30ae11e8018985303b43088152984f08dc3a14c25870e25d2611c6ab0dfd30862128bd896fb008c00e877316f9307e1758068983b26245e8898c98370a941518221061609b260cc3db10a9305e0f181569763040c5d84c159196256c48c491392c6244a609c7330eda2f1e2608756976326345d889811006008c00f8817135220f4418883b12fa26944c883f910b61a1c5e34c1187f2303e3408858981b0ffc5fdc68710b52ec65d88bfb13420e3c605c021003e2fda5f2c56117c9251e4b08946976326345d8881713512e5e011801d0ef22e5a5dec023003e2ef2604c3f306b92ec65fd89a1071226044bc881913322f841b88425176225f45d78974980f0e4c5d548cf929e22c603e88b1119d2fee0818bfa980b0f841e04c038b2a1c0a600c5b10d5618da5ffc80b0b912ff624684de97f7204c4c64bf98fba219a5fbc33106a52fd61ff885a97e71ae44364bf180d22fbe259874897db1dac5d34beb97a226225f4c31101212f9e35c870317cb158c4334be3881221725f0c7c910d12f7e25685d691c325844704bdd80fa05ac4638bdb92c6238a5ecc6b510d52f5e2f4856d10cd2f561ff83d297a70d6c3a44bd18046007c5e44bcf84862f363c68742979712cc0344bc98b5217225e3c5c913112f16444885297871b8c298864e97830fe442a4bbf911621525dec6670b992eee3e7886697731a644294b798046007c5bc4bb78d5221aa5dac43516392ece357886a97631dd4010801d04f92ebe1c98bad87e62eae121835c97530ffc42a4ba784861d0a5d2c5330c9d2e8e4498854974319f43244b9f881601a25cec4b10e952e6e1c9824305392e662528018972f165427c4b958cae213a5c9c4bf0ead2e464af88fa971f222c4294b8d86662e2e010801f06a52e262588518970f1f3c4344b858d22214a5c1c4c50bd215bc3ab44cb80fa132c5c0c8c9125b257c4964b7f8e6620325bec4c109e92dee2d886bd098a17a25bcc5ab0b912dde44786050db61cba5bac40908ed2dce4458b7188122152482c95b12092dbe19983e1069d2db62ac806896d71ee43dd805a96d310140344b678aa6214a5b2c2c50f592ce60ba817d02f62ce400c82b9057e01a42918090967305d40bd85270a5a01a415a8090966b14cc1628018962f2cd4571883315ce20e45748b39162e214a5b1c7c115c12d8615a83d496bb12542e24b39966a2b8c4198ae7107e2b543458a17132e1a3403484010d0e194441c8ae9100620044ed8b3916ba0f441e982b902fa006442a888715ca2aec40a8ae10f821db43ab8b5f8b8a12dc24a849296bb2cd4571883315ce20fc56a868b142e265c3468069080220e45748b5990ea21525aac107020a2c525a0ca3d01a629ba59fc3cf0c9d2ce659a8ae310662b9c41f8ad50d16285c4cb868d00d2100441c8ae90c862cfc1e94b378186171a59acb35166e2ba259acb5515ce2d0459c82c3058a0af450b89db132e20ec59a8ad50a6614c42958019012201a40be868d16ad2cde5aa8ae7166e2d545738b5910b52d6e061835296b32ce45a08b5515ce0af450b89970aa601a40d28b5896ab2d0459c82c3058a0af450b89db132e20c441a8ae915aa14cc298852b003202440348b5502fa10f40d883d296b3215443a83d296af0f4c0ef864896ab2d0459c82c3058a285c4ed8997106220d45748ad50a662d2400c8b5382fa19225a8c43307a52d3e08183749687094c1b94b4196720b0c15e8a1713b6265c5a08b4315d220c441d8ae715aa05ec0ba809100d21e9434585830c8d2d0e5a08a1713b62d0c573883515aa05ec59987a496872d0c5a6c7a5169721c442a4b4196862d043278ad510762ba441a8ae7162e21525a0cb4316720b0c15e8b4115aa20ec41a8ae915ce1e9443b88549683285c4ed89970c9a2d24574883115ce2d04346806896872ce41618a1713b60f345a18ae9166e2b9c41a8ad50c9e2d2637586e901212d1e06685c6968b1d243a0878b048d2d0e59c83cd057a285c4cb883110762b9c56a840300d22d06345864c967b1a2c0344b3993b6285c59e8ae916722ccc3d34b39967a2ba459c843d07b12cf659c87ab07ae2cd64188ae708062cd259cca1713b62cf40d18b3902f61e9c5998ae9166a1eaa59ccb3916792cfe21a8a98967b0f443d381d7142e276c18a8091167715f43d54b3995aa20d45738b3787f22a6259aca17132e20c441d8ae715aa1004295806896671fac3f480909663231c597c05b114f229c45d4b2d8f821d62595c8a100152ca629987aa964f002c02d88a112c222e2592c8c512c224da591c40110b52c862988b1f8dd2191a58ec3f307a52c6e2128868963313342968492962f222c54c4b1584ae0964589c00b00fa22944b188c69623229c587c8c700f92c3624787a49617089c3a44b0989561d22583c4b10e812c163b68a7096032c0457f4b038eda2af2580cb01070e090c5264b0186fa0d7457fc38314c9) (ReplayFast.packedGroup 6 0x18246808a0a9a13090c3c287469a0b20643fa4d0193e616ac32885c5092a31244fd8cbf90321d0464dccbf0e91238e4718a2300c2017429e860f0d4a18744f98a0b0e36194462889fb14062dd6050809f072e2dd2471c53d0e361c1c02e80610ca2238c6808a0b0d4a284c35f8a2b0d821af42d88c810b8a326c67b4ce18f0a1d0264dcc9b0eda341420f88850f7e33842f38d0786e21d72670c9af012625ac2f684c10986281c30d89f3018e2c546704d05935e024c4b58d050bda0de41ba84c3067a2c52682c9af012625ac2f3810313e6186c503849716aa1d6c40483729a07232403e4d019426238c35f8a2b0a7a16c4306861113e6281c40a8cfb143533fe26085ec99f7130462f48e38a7a284c2d889af012625ac3288cfb145620ec319863710ce21ac2f485eb05fe15b40e28483015e01f4463896311c622ec4998cff14161a44513884f031a2daa67fcc810b8a062c29f81690a3e0eec3cd880c99fb0e244f94c9b8706326c4fd4cfb8a7a284c2d885e9194a186c5038cf9898233de40a8a1a8a7b284c02e80610ca2285c34f853d0c0618545078c8d140d14f629e8a2b13e6285c67a8817141d33d62d886ab190d14f650b86510a7a17fc50386af19e71944658453d942e27cc507883b17b21abc43382ff0b6226bc04986ff0dfa079c5f2807d118e258c49986330bd214f42418cc50a3d33c603e88cb12b623c40f5488d911a10d45014c7f802a05f463f4cef8a22281a672ccef07a5223644686510102017c438881707a20f4c5078ce519e2287c16482210f5e289c3438a0b0b52325a678c88d07a621c41e88ce519df190c3d24ce58106020403f806100be01740c08013002a0b24671c5350f49334e4478a0299a3222c5014cbd81f20dd2446c85100c2017c02e8cbd13f61074446888f08be288c35386a310a2289c1ed8651013e027403f89b312de21c440b833107060d441a7884f0186089c4198a1f0f4e1e943a483cd166a173c0608159022932f61f98a02914716c46434877900617aa383ccd30e0e203c5114707997a283c6728a2714061c1c4f98cd30d521944050809f190e0e240818803101616c4427837514260f6c3d7841f0c7e21da383ccd11406228c3548651013e0274076839502b21c1c30a8ce299a327ec6688a0319a619446728a2719da27fc21a88a30142027c33e870b142611cc41a8c9e99a3280c669865119ca289c4fd8ced13fe10d465e86a90142027c041807f142e1bb4658863f140e3344401884f0f5e0f6c43bca1f08e621dc3d24cd1997a283c45186a90146027c04e85eb0bd2321c07c84b713e61854668815099db20dc1f0884e99d70e0c4fd4ce990fa1e92673c25306ed339665e88a3010601fc34386910dd9334e65e88a3010601fc378867d0de532f640b8cd3144e28ac3548cbc99c7285c6588a06997b20c465e4ce186ee337e404875899bb1fd43d24cdb813e02741be8383071227ec4f9860319b303b40ac4cd7883e21aa66ac7af143d334e451808300fe1a1c34886ee99a317542884ccf8f82333639987569997039c1b14cbf84861e425afc3a701da0eb2451c06100ba228c5af86db0dca1a7a638c0a1013e21b4433841f107a31c25afcb5f1146285c3288cbe99930f4c4ff4cc78f7e219a662c839191132fe5158a0b0d5232fc6564cc38f021fd2660c4d7143532fe6588cbd100620042ef89af0126171437e858d1032286c3e4876d10da1d643ab82fb085a11ec5c0c4c7170201f265eccb91977206450d4cb98f92219a65bc893140532d606983529967094c3ac4cb18b2a1bf2656c81314452d7e5158b5f13f60cc445186d11426282c32885ab0d52329e41d8633101a219c28d879b0f7e1e9450f4b5f91461b44509870b16be28ac41d86a90142027c4358a03083e10242394c9b8142027c1be8b7514052d7e451806100ba1a9c36886a49147020c03f88a3194e1bc2451ca0b141e16a43548651010601fc4d9896f194e285c3768c9b0c7e19044078623195a2d7c2f58c8101f2030c45180c104160062451c343023216a44d7896b0bd617a42e28c81014e11ec00588a11146234406b8caf83221bfa656c1190b521aa432889b312de2d7c2f58c8101f2030c0608019041632b25afc5a916be17a2656c9fb0b5226bc4b580930bd617a42e28c81014e041c23d80d50016228445188eb03d61bfa655c14b02820302654c25313ed329e3838c9a9947055c4f94c9b9416283c64d85a90d5219446518ca5990e27ca651c09f013a0544650c0c31901327e1ed884e993b16a435485ea9937282c35480f9141e32662d485ea992f171464ac4950e91324e2d48c8699230cc41a84c8f8b521712646c59519171aac37e4c898f86219a643c1030bd532161ab8c8387b6216a640c5a90b8d31fe29b864e98fb1f4c3ab4c7b8d6a219a63cc0a1013e020403f8475101e111a63bc10313e531d619c837498e713043ad4c7188e60fe44ff4c6f8fa61d62636c7bf0eb131ae2d98b2a98d3194442d4c6784a61d6a632c5ad0b5e2c9a631c9af12d6024c06380d1164d31863438852914b258c4524b31966201f262fc1030bd93176081837698b70cc41ba4c598f42150428e4c57819e0d425e4c0d31791315645c805a98a710d42394c518b523122588cb111175313e20f83d09657228c5954c4d883e0f6c2394c4b8982)) (q (ReplayFast.packedGroup 6 0x14ac3234b25964a01f26c1c8951b062aea6c7c2bd07a9360e42d8b3d187a2ae2653c9cf14161aa46c18ca701221b9c55c4d8b858a0f426c1c6a90dc6329c55c4d7f87a635e42364d6b956e09bc4e78a0913122734505898b01f21e345d68a690662205c56288131582360c1c1837506ee10b4215824904ae35ac51b8d7f1586362c18c8d8d90621f243ff87bb17ca01f4463896311eb22ec47a8b6b0462033c1a94d8b88de0a746c4c3db1b0f089c1a74d6b8f1a043c3058049021a0a8c1508325046e024400c84d31ad5360e3c68bad14d20cc407c8d83146e0e041bb82491afa273c66481111b0b07541e94d83975a29a43c6860b0092204c560838306620ddc12482a3054211ac1138b5b02b1360625287409afb0f6c2318d7c9aff0fe42388cc9039e04426bec34f044e0a726bdc1cf08ca334259ac9cf1416262c41c883b157e2ae415e8b3d166a191a6bcc1cd033e081a6bbc4af00d12e6611b8b989adb35b43ab4d758f5e2afa6b9c52f092535c63c687409adf16c455c4d6d900e17b243bc87710cd35ae25285149ad30fdc1fa8d6780d2359625787409ac70df41c18a691ac30fcc2364d5f86161e9a6aec31f00fa351c484492992c224a2221c339084a0f02220c443011611026adc4c10bdd34ae3368d2b109d356621686c910d5355e18782c89aab20141a74d538d361a6403446978d2a1a5c0344d5180ca019c2094d4f86c20d740d680f297d300ec5f44d4d8c0217626a5c9e7012135264078817159d351e4b088c49a83123c29b4d158f7e32ca65bc333069d31c64078d15196e204450d8a2b0f9214f468a8681142e32b435a8c71140534fe4188c7a99df028c04e84b7098233ba68accad1022286c6a0853d0cfa285c69f8d150e821dac3c4878b140e27dc2608d4584a61d726a1c8250e8135065138cad1022286c38380a3013e0174030865114161a9c2d48d1b0e5e187430c89f3140e13043b78d3f0eae1cd439b85c50b8e126c3dd8c629a7f1f2469ec80f145534ee16287aa9a4f184c6934d398d6a32c265dc5e709ed32b65078cbb195934de58583529a6b202c2e34cbd883e32f2695c1930dfd339639987d3196532ee1b58a0e995303e462d436b997614f41b5867d0d0e194450188171951330612187489953289c40e80a1013e28ac44c88310f92213c626886886d732a429e89af013e0274049808112d6020c3288a0b19821a0450b88190be6205c50d87f514561db43e4836b143e339443688690d761ae440088030eae1d642e285c708f6030c58a80a7018e34ac4f9837d029d339629e841f084a27fc50183f919c90dae3e4876d135e024c4b58733107233143ac886903921ae41b5880d0b5a16bc58a4d33907221a2698c243053534be06985cc9983289c65d874d198134a63df87a6995332a465d4cdb873e11b2654c74d1952289c660c0810106205c51587f50f923302651c37d0712328a660c8310a7a19443d7884f10d22c6c50f83db083e33944ff4ca9998214f438389af013e0274049896b0ca21a043438a171416205c5158ca90bf612dc40c8a1b0f921d5c3ae8801100e1cd44348cb90b8e10b435c80c3162a054406389f297fb2ff450d4ca981f2205c51586510a7a1a1c50580a1013e206450d87c91a5234ac20f842513fe280c69783f913f611b466d8331073e32a41bb4d2f8142027c1ff846d072a336a695c375100a21a2694c0a1013e02741be83890706280c4f989fb0812056423680c3083e171c401886899b701fc4d98cd18222332605f83d299831de46608a06994f20ec4334c2b82a227ca5fec7c90ead14f629e87070146027c02e806119921a8c3978d250a7a332402e80610d461a945098a27106a329c383809f014202044b780830ca2217c694881914362ff44278a0307b61fd43e487af10d2287c20f87a508da14d400a848f0922176c2fd813501e12ff651186511032286c6688a27014602744b789b319b6213c1ed8bfd140e12c428885db0e92133c0738c2a97fb286c3838bfd1a561754076874913e6089c12189f704a634b6020827c9a57176c39f836297fb286c4b789b317fa1d043a185fb0956089c121823d13ee0064129810d04fa01044f94cd18ed61dcc6684d298146027c68d872e97fb26cc0418b8917fa1d02653c707014614f404f805d00c23324351872f194e34966698a2a994f284c66486511a4a329a693c789171134961ed8a271a4720d44274d1f9446346e44b8a02994f283c5098651194d33465c48a069993346c6808cc89983028c04e876b0eda330428b4ca78d7e16c46534cc99992281c6688a2b0a7a284c02e8061142e1a7c5c487831a3a286a668ccd11a35332668d8cd11a36284c3288d231a02285a653c83b194e18dc435815b083e0eec6644d1b8a7a284c38380a3013e017403086510e5e285c34f8d1f1712346c5034b89814602745c44d1f9a3e286c3c18a070146027c3978a171a37346c691ca2b1a431abc6584d1f8146027c3978a171a3628ac68ec7c91879346e051809f0e5e285c04e8817141e16c43558cb1140e12c428884b70bd130f641d8c3c9a33146c3d24d178d7e331268ac4950962281c689c76f1a2313042ca84f09a1f207c42a4d0d90221fd2685c8150fe1340644a8a02987b1abc43348e38f062c1a29eca130e0e14f437a871b11c6283c61e85fd0c0a) (ReplayFast.packedGroup 6 0x23045b54d7b88da0f44392820303f60b0c6bd80910bf616042bc87a49b9f016c460c94d1181373635f8dcb8b6217a2664c83119a22b041378a09131227344c58abd175a29a46c68a370c1230bc0ac8cc90ffe219c07a85870d5236ee0d787289b4f213c1a783510f7606645b58785117a2af44af8d9d11ee08c26bfccd1158223d455289cf1416222c4478ac31576165440b8ab70c42365c40a8abd09821ebc5d684f109ee2afc5348495007e1e9c198838305860b141368d7f1b430a3c3a44d7f8536089c1a7835307b6030c6d381551afd365e5048989139a1efc3d78abf0fc62af4260875d0eae35b440387350bd21acc5aa4d9383221c126c8c65715713346504880f158a204c55b898b14160e846688bc1158620c44088abd0f921e2c43386c7139a21a42158d5900fa231c4b188bb0d7e2ae43548989175a29a43d78b6b0e862afc0c383e90482213c03486511b21360e3a08d67892a13c2668c8131b762ada653c33102060e041bb4b3581f20dda47acd67073e28dc1c98a69066223d413784e706fa2cd45628ca702060dd41bb8249139a2624504842b085a360c66888769b071ad4363807d119623144ad896111e222cc023812b025a033c0f64cd18f92373455e4ca7956e360c55b8d9304de139c6b3837d073e28dc1c98a6911ea2cd456283311416365c3c68da108e633446534da185161d0a668c9cf1416262c0fd8c43158620c443386a919a236826e3c20108e5365e3c68d969b672afc6d1c7af1585364e13784e71ace0df41cf8a37072629a447a8dc7166b0cc41d78a091312273442f8b25166a040c1bb837505f6205455e8d9d1ada13142618d93037630526c9c12d0252011c06288b5114b22940054ca79b2611ca59ac817156d2c963df8885102e20543548ab7157a040c1bb87550bdd23d66b3839314d20cc41d0839f146e0df427383af04de28244e688f502060ddc1ba82fb166a2b142168db310ee368c363889500fa2b0c46289610f761ee44848b25063e1ffa59acd6706fa0e841c98a6906620e7c51b88f502060dd41bb845f075e273c5048989139a282c4c5888f157636cc40a887307a60f4455e815b1ada130c2628b350b6a16c42f08b15157206ec59c86ff0ca2191a59ac103066217ac35b8b15018a02e247ac78d1ace0df41d0839314d2117c1cf8a3704de2adc6e58819102e0f4c1e88abd158a23d44e78a0b1316225455d8c3d157205f459c8b3510ce1aa43238b3d05c61d0a59ac839166a2afc1618ca691eb2b145608d9d066228244c489cd158620c46c6886905e61eec47a831f12c6242a47ac7bb11e936ce12485df1b662b1440d8dcd8f0e370a6d9ca09139a217c40a8db31579372e40b8dc7958a36f640c8db78f922af2453c31f00b6229c485492392be248a6cdc2f305e20dca6b5c2c307a1359e505898b0f1a2eb453483311b6e28dc1c08dbd064e359c1ed83f71b35359e6b5878d1b7a0c9c505898b08e20f4c0cf8d669b7b1e346b58a0b131635a42374db7975a29a4198878d1ad6282c4c580491b0a2b041c188fb064e359c1fb81fd08e123ee2378d8905492326364886500fa0de41ba88c90676257c47d825a9b6b258c4904b4990be273c50489cd14161efc44286a916922ae42d885eb0bd2041c3aa8d9906e536163c7861f105d35f656183f90d2e21626b5cd6b0bbe139c1d7898b1b0a36f45608d7d063211ac23183d30f1a2eb45348331070637246d48a3702060dd41bb82491b6a2b1440d8dc7112a2b0c6db8dc38f7e21946e14db58f1a0c642ef8a09139a217c44788150c462af46da828d0e85372605e81a101e9371e55d8da30d6a1efc6e1c5ef096e1da26d4c049029d35f66b58dbd15823614505898b0f1a2eb453483310706370c51b810306ee09241518d7d1b5237160f1846c9b871e3402482a5044e09041a980c3029e07f46b34dc187f222626dfcc690dfd36f66b58dbb9022203c44988971b732af45628ac31b5a2aea6dbc7ff0f722c926dacdb30ffe35b42c384b70a2d36ce6cc8755039217ba6d8c22307a136be16483d09b5b1f2469f4dab820628da6d4c03f009228dc0818389025936166b585df139e36a42318cc91b0936a63c689cf1416262c6b48da788da33240e781169b4b0b8c1e84d859b0a045a6d1cabb1b3f1ad443b4d6b956e35ac6c1c819157935de12483769ad72adc1378a0913122734505898b1ad61e345d6881314d22b0419883831b06205c5628d9708de11c418c83270f921ffc2c38d77146e363442a8ac29b1b0e0c3e48d9d066220c4434842d085636326cec2570e6e1d626bbc78d0c1601240fe8d770a31365e505898b1b39360e40984e71416262c6cb8319064e118c40b8ac50f921ffc2a38d83164b2b1450489cd1586226441886f510ce21a45f28597039210ac5924745846e1d126cbc78d175a29a4198881315820e0c6cb8d9f1026282c6d183f9112a35fa6d1cac50f92282c4c58ac3113220c430288670d52368c1ed83f708ca0fd442780690ca2167c3944da388da07ec6d0c9cf0c0a282c1e885fb096e134c3ab80910e660b0c55f4d9f8f1a204c5608bad14d20e0c1988a0b1316223c6bf8d9d87b60fdc1fa8d9b869e01a411384af0e8936663e587cd182b01f460a842e9b2f182c024815502ae030c2358353044e0a926cacbc11585364e6bc83d29b23))) (q (q (ReplayFast.packedGroup 6 0x1e925cccabd1416262c3e488691a6620c441d8abf15862ae429887ab10b60af459e4b6b8a6216125a4c381169d0a365a48aa517322af45b5828c96930a343b58a0b131635a45a44d77885621a26a3c04902b12eb612082a497331dbc1464b6b8ef220445604b49851a262c4e7876b14160f4c5888d6500d205c43a08b990e852c9635f8ab8962309043a148c7833e11c245dc8311baa1f6403e88c712c622ec3db87b500b523d62528492918b1e942a88740917307641e9458b8b622ada146c8f5154a162c1cf8a37072629a41be8b25051a09bc5048989139a231445c8d9491f70af41e848b9866220c445c48c5964a162c1cf8a37072629a4198837d118a36f455b48c582060dd41bb82491ba1162e5888abb19a22b04592828d11ea2a945048989139a282c4c58bad14d2231447d8319064e1ffc2c58d7d07060cc44188869085610b403e88c712c622ec6648b6a9243066442748fb918a33445608b25175a29a41c1833116222aec14688f504de273c50489891416262c237847507b60fe41018ac3009a20c46d388fa918b2eb45348b1115760a34505898b1a8e0c9c6be8bad14d22c943e787d119a22b041c1833111ea2a941378a091312273441887f90f7236f455b8d5900fa231c462896312c222ec49088b31692010c6eb4d47964a1f2455e8cd115820e0c14688f51aee2ce640c8ab69667351c03e4b1199a22b0447a8aa5164a0a345048989139a16545998a6906620e0c59c87ff0632366c237847507f2078c56187030d722c4259cc8f5154a16545998a690dea2c941468a0913122734505898b0f7e1f443e787c3157e2ce419387a516222b0c1fc885908e206ac2a98b3d0d3d2c4641888c91baa2c4259cc47503c62ce2599cb25051a273c505898b07e611bc2388319064a0c9c3ff8b1d0f7e1f0c0e6819f157e024403485250f492c96562828d11ea2a94599837d073e0e4c51b8a6906622c9440b8ab70206205455e8d97898235b25a4cc1516d52cce1468cd1158223d45d68a690706365c55d8817156e35dc18c8325064e205c55b83311416262c5a487ff0b0e35f44e78a0b13161ebc55f8ddb03f6024459986df1109376e23883db07ee0d3c03482271bba2ccc370872d0ab21d225a4c3af1692205455e4d778662273c505898b08de11d41ed8203069e28dc0268227020635dc14d4ccd898233326cbc8f5154a3344560828d1bb60fe45618bad14d20cc41c183db069e089c1fa8a0b13160fdc03488170f5e2adc55f8d971bbb1e942a887489bb711bc238831903c616543ff87030f7e1aa44424dd985ba0d3a6ebc4f709f211ec24f4dd58cda374e1f4884e9b1b0bfc17e8372919310b4460c6bb10d50a3666888f5154a28244c489cd051a0df41cf839308be28dc53483311182232455b810306ea0ddc215842d0492363444a8ac3106230546e888670d8e2c465888b6a9ba3040c3e48abd0f0a370a6c6c85f1576374444c48c99182334447a8aa5051a0e7c51b839314d20cc422f846906fa09bc5048989139a232444a8ac3106236f445cc869085610b43dd8c1516d622e445d896112c62314485807d063e162c3ff4c15819e0fa41a848c990be28244c489cd1416262c55d88990b2a36f461e87ff15720b6442d8651167a32c4382824105da06f435c81e9057a2afc69987b108562cc2460c8f5154a0a341cf8a37072629a4198837d075e28244e68ac5111e2aec2ca8817156e040c1ba837705f6230435b86b31829230638185ef03ce12f460a428d99a22b0447a8aa5141226244e68dd3158a0a3455b88c11192225456188311ab221a4433842b0d8e01f4463896311762dac5d68a691ac70cc41c18cc987d2306c42748c9958a2aec44c85950d6a0fe43ff870306323712460ccd115820a3455b8dd3158a33245048989139a282c4c587bf0fa21f3c3e18abf1182225456188311ab201f44638963117623241938b6b0f4a061c5d6806914d21544198838307d2361c3a548c994121f3c4e687d119a22b0447a88311ab201f4463896311761f244c488c9040611b46b183db07e6213c5348b6b0662306e0cc8350919309bc4e78a09139a282c4c58a37009a040c1c482a311920924643880b06ed23066e98ac519a223d4552828d156e2aec44c86b507f235ea146cdd3158a23d4552828d15860fe444a8abb0b2a36f46ea428d9ba62b146648cd1158209bc5048989139a262c422889910322af4460831908d6118c1e98bad0e8629a46e4828d1b1a28dc3048158918333246e98ac519a236f44188ac104de306c1f9846514d2358c19888c110cd306e40c8cd11ba6211444c8cc911ea273c505898b08da0f44101804d183523063548a091312282c4c583db07ee0fd442788c1069e01a43288213044e20343a5862d0aa2191c55c4dd3999223d4552888f1576205c2ca8ab7102a2af42608d829aff12543a04cc991ea2a946bf8ac519922b0c1fc8895157616546e98dd58ffe0c6423681e318d21c126e9c8f5154a0fe46de8ab71ba31ad46bdcc6919612ce64e78a0b13161c0c38286a90d5e194455c86470c922ce43d34cc99afe33446648785103533266688d7f108a22645628831158209bc4e78a091312282c40c8abd0f922eb453483310706367443386a90f5e2afc46083db1af60c642358297199123063dd884f069e0d44118819911f2) (ReplayFast.packedGroup 6 0x1e0c55a84bd1962165432c86550e0606e472587ff0f660c6c5984e4b8e761e6c3e38e4a9ca7383c7264e518f061d02727c4ab0925393671589ee9c9718f468181671151392618d87fe9c8f10a42138b309c8b046c37f4e4382ce2c9a720c8d5117938fe2ca84f69c7b26ac5158bb9154538ee04d80970e0538e634c8b9f10a938de5098011001a003c4a04e35866616a4329880d0bd238a437e4e33893a002c4934e29890e157c2e385c5019a13a42a18e289c630ce44064e2f8666203270cce1902d138b60dc80af031205a2715c83d10862b7a714c49d123e24a459587370991389e46e8d029c4b19444294e2383d6388645788f09c3f29b43558a6a9c3b23ac0f54e1b8b56194c37e86ff17ca22fc47881eb031218da70ccbdb161d2f9e37f8be70cca2cc270bca4d071a299270ac38707062922709c83d10762a0a707ce0f1c222b5435f8ac89c231abc35a8ac69c1f2ba456986ab15bd383619c83729c170adc3d44e0995ca195c56d4e078aea15fc28b4e0593422b944f28a2114861bfc37e81e903ce380e2c9858d16613806077840706bd37fe08185ee9bfb0e241c38a2c9bf707640c04df9872201041404df795d2195c56f4df583a6081a6f9c30f062608926f8c2c50f4d37be2bd87a49bdb20dc4198a889bd7077408a4de98afe13926f2c83510662b62637c73318dd30fe571865715b12d8e53d89ef884a21aa4f5ca4715d2298455a8595008213da4f3c5830fea278e04586f093bf022404286f093b720dc4188a8e93af2d8c571404f813a013a4e9c01306160b1c02f800c939f040c51d49cb8bb606bc2eb49c7906a20dc54149c386520b843d349bf9282195c4b249bb901a1d6c2f2c5e506ed26de3d38749133f08844cf49b38c7e1e924d8c4ab134f14cc249499f85c6091a4c3cb0d0966338a4c1c895188500664c7801892ff262c4df4973930626ea4b7c9a7136d25964cb89b292c7268c4d84961935625924afc99f12c5256e4c3896092af25ec4af495592e6256a4a9c99b12ad25464bb8954929b25fc4a949419326254248ec96f129900de4b68940804b009401b402d92ce00b200dc01b123902461818c3e809f0094027404b804a012a026c0250099011604a8044808702540214047812a011a022c02f0089010e0178042808f00bc023401180220242007c00f0121003600680908033274c00c49bf939e00624ddc9c7003126de4f580189367276c00c49b193ce00624b2c9ef0031258e4f1801892c3272c00c495f937e00624adc9b70031255e4ef801892ab26ec00c4953938600624a8c9d7003125364d98018928326c400c4087810e0062042c085003100f601e8018807700ec00c4037806e0062016c02d003124764b280188113022400c40398072006202dc91d00b5002e48e800a91d32474474407d929a01f2456c94d115922fe4ad88be915f256c45748ab92b622aa492c95b1249232e4af88ca9153257c45448f792be23da46ec95f11b923564af88d4916f257c45b473d92c61cf249ec963128124ce4b189329203258c48048d392c6234a2ddc9610b7523fe4b088fe91b3258446c473d92a21cf2466c9570e79232e4a9873c9187255439e45bb927a16ea03ec8cd00f922fe465807c80b7230c02d48bd917a016a457c8bf00b5002e457800a915b22b400548ab9156002a454c8a9001536663e48d9896ab00c45aa4b1580662c52450c0211141308641e8c2098271f046094d85874a36126edc38318150426018810883df025c0f741eb812e07aa0f6c09703d9036600f80d881b7007c06d4dc9907a2c6a18fc099063d08c6010823084b700cc12d44c7806a131a264c03509911276011849c893f008c24f45978136165a022c01d0089010e00e8042808f007402340d7803e035a6dec893178133461cb8c08987f02846684b7591262dd22d3c02b187d169605185a489cb00f427244dd807a1372270c03d09c1138e01e84e289bf00f426f404f806e013a2d1c0a30b4d168605185a281e3028c2d04027804e03c2079c02701e503d601380f486530284194432d81420cb2197c0a1065d081604f8204809700dc025404d806e0132103c09f040d044601c8110822b00e408a41138072044a135c03b04d5099601d8264822f00e408b44b5805612d207bc02701ed0cae050832a8413027c1044269807609a2136c03b04d9099e01d8266848f00a41234d79813e35e26cac0271b9135062a88d4091431cd439b800b046222844b088f299a30b841954b998092055a146cb991b2a0a3421a8ac5139e282c21884330122107c6688819156e20c46ed4cd19b7a2af25ccc28d086a2b144e78a0b086210cc048841f19a22aec44a8ac310622e6440c8ab71bb721ac43487af0d7e376a6bec5310c8d2e66146844d173133461468435158a273c50584310866024420f8cd110322adc35a8bd91afa331441d8ddb8f7e376c55f4cd1851a10d466886f511322b144e78a0b086210cc048841f157a206c3e488691a6620ec6f28abf15720af46f3c5310f553796505898b107220ec55f8ab90a622cf46f1c6e30c8d378620f88689bbf1e2c4174ddd8e5a1c9c10186249afb107c4348d33107635f26edcab91ba314c43d24b99851a10d456289cf141610c42198091083e2e626dec28d086a2b143e4841f1b4f20c44344d7d95722afc6b4c5310fca)) (q (ReplayFast.packedGroup 6 0x5ac4cdc2af078925ee35c899a84e32ccc7758b0e805709c4015897a9de31f245384eef8f8629ca63ac0f918e925ee53b897b14c93bb65998b0f1d4a3bb477385c69ddb03440638eeb98aa12644524ee992662c3a4bdc9fb12f630e2712c6b5193100ae138802b15ce389454c4eb1990215242e44e25942e265c61c4b1b8f862b8a015c2711c4a00ac52f8afd16363ac45224ee78b5a16bc4524edf838607a437c816b0b5e312276cc4950e8d3b565998b0f1a0622a462a8ea509313ac6069838b107a28944f483330c560d4c21288aa9d43088c1634b1b94be0dfc58d4e8f97b23a8258dc62b14be2c6c57c883d1d612c6e4d28a25107a27a408c82f5084a09e217ace791d8620f411588ab1daa10a4213886505e900ae7128271163600aa60cc0d5019a315445e8b2b116e0934022827c963720f4551883d183100ae0158b1a9c6b16a45694c19945626ac61c4b1b945626ac61c8aa2805700ac58d8c1914ba38d470b4c19963600ac1c68ed9153d2f9e37b84f096372c6c71a8edf18310bd674781eb17cd09e6199835301a6033473c8ec3171621a443586bb0d7209e45998b0f11d6315475281eb1d3d09e617a82f905fa09e41e3827b02d61dfc4728ee5916e0112771c09501320a02154c2a907893b8617c8b309dbf0ccc3158021045608bc761896d12ce3b5445588650852109c5f38e8f03d6034c7638be517f21f6437e86651d2e373c76ec80d0b921204461496792ce26bc61c48ab90d61ae435d88691d8608ac0108333115608bc1158021066619947528e971b9e2c3c40687db0fbe0be44618481077e0d342e4496d92da024c61c48ab968e22ac2d685c51db7120440648ab915622a44738d0302d63b5a76cc9a3144630e276bc2f9078d3b56761886710d21aec35c84271d8f2ccc6818b0f18aa3a9424c8b4711512c6e3158a4d1d8e1aec35c8a01138a2c6c4328ec30666215442983db0ca20f041df8bdd168f16bc5a344998b5a12642e24ed186660d4406689e51442389e1ba8d8d1c4e0422763c33310d610a42138a01138a26047618e7917ce3a3c76881ea9d1f23ac4768b331d4a266e5f286fc80573b1c1bf8dc91832089c747885510a6102c6388b3d00561d2c3c087c913353a3e1138e8f0e853b4e3e48a9a9da321541ed89309d1f1f247474ecf8f862a72766cc7110a53b2e01587489d930aec3d34ec79c6a2932761c33307be3ace06a83509c6b25dc4fb8c389c4b09c4712883d1c6a2bf2712c2711d6638947618afc9d8b0044006803a9d8727bc760c6b5066637244328ad114be2be41c683731d7f094c75b4ebd808209fa75dc5410f413ae602084f89d6f20645774eb583d61c02759c2711c4a2bf4758c9ef0d6a3a864098ad09ceb1f445874e658f922bba33dc05b128a19ea71acc61158938966308e2497bb0be45ee4e259316282c61c8a92877715ec6a042719c5609c47128a7914ee29a45378a6d0ca616ac35786370c6621ac43383bb0f7e2034732879b14e538961388e3515ce39d45728e2515aa2aec52b838d0b563a82757c7351d5b1cdc5894eab8d8a1b0c7418eaa9b1336243a44eab8e76229458784270fb621a2754c7811d4f1f245704e4d892a172271ac2711c6a39345308afd158a2b7c2d5865310262bec1c68ea18b8a306474cc49516153a3618c87fe9c9b09c471a8e2b1d1a39344f786af0d761ae455c899113aa284456e8e99161e340c59988eb1d423a8c7528c490b8a171c06a8b2f0a8639fa752c6690cca2cba751c38d1cf30ccc73c4ea1957228444ea8991071a0ccc2d685af115208ac1a98cb701aa034c2e083dd03d62cbc74fc5930e093a7632a8b2e9c9b3934357881315b53a6e3e48dc89d33109c43487bf0fb6399456c4e97845608bc6324e958ca616ac6244e938b5a16bc5954e918cca163a747c7811535306660c8cb69d1b297c52a86af10ce1efc7328cc514b53a2e2dc88a89d0b15a45984e7d9432277459842719c6a38ac73a82711d0a2ba44ec8ae7132a28544cb8a1714ae2b545728a6f1c7a1b0c3628ae3103239f45704e898f863722742c2711c6a3a14357899314262b7471e8ad910322b5c743c7d31b913a161388e751c6a38ac4d58afb135227b45148a2b14c22bf456f8a791c7a1ab43588af710322bc473ec7751cf93a0e39c8e818b6e203273fc1eb0e0939f61998733101a16e42db8e390eb21f5c68188a9055a08ac10e4e3984a2093458942719cea38d47158e4d13562bec5748a2b14c22bf456f8a791c7a0ccc57b881915e21ccc40685b90b6e09c455a8e39154509c653c8a29071a1dd43998cb10b2a1f0432a87ff0eb20c741384e39896217fc71c85d69cf719542c7c58f0df939e61ee822f069d39de494891e9ceb204c71a4e3d9c7a39ce6a9885284e300cc1998b8b049a09c44548cb707be22f2729c595155d38f642a82eb05ca1d243d387ab095615f46204e359c7a383c7158e5315d226a44f68ad3158a2b7c71a8a789ccb1e94429885516ce3992738c81115e139be1d18aa29cdb32c45534e6b884a3832734c495044e1d1a733c85310aa1d042ac8e6583621a7a731c6530b8d39863298cb09c7b383c7158e3d13de2bf272fc2270e8539762128b429cb70e8c4174e59884a0dd272bc4b10f121d0271ece531c7939562588ab49c971ccc57884870b6228a44f689a90ed6) (ReplayFast.packedGroup 6 0x3d842a68b2e9da30e2c37c80d31da202540974ed187161ae435d862b107a01cc4d089e5084a21a43e88b0f1cf23a9239ec6b90d761aa4328883d06661cf450489cd15820e34751864902b610946e48e0d1b1a0f1c3e1824b161e2404157473d8d6a18ac39e8a21141a0e342128e0d04a6206450c473d8d6a1ae435d8edf13422794212837f1b923b441ee8ea51ce90aa641e89ef06661aec35c86b5055227d44ba89b914ba294470a84251b922d1c7138e0d1b1a034c6248b0f06a6083477342a98d721aec315883d06661cf41c582a9141227345608ea3084a372462b83751c1a363407d824b161e2f6c48087c302d63dee15783c6855318ac17a807315f210941548dc880e71ae435d8eed084e01ca39ec6b50d721aec41e83331ef628244e68ac1071a10946e48e2706ea38346c68005000e02cc1298b0f101a1f0c39e4f7b85ea1ad435c86bb0c563b7c4d089e5084a0dfc6e48ed107be0f743e88f6e9dbf0ccc2128279006200cc1bd4279871a2e3413c4e05871620f4435842708523b7c73c81191c093de611583529dbf0bd441e897b1dd9315e19983df18ad0aa63e8883d0d5218ac17a80731342268c51189e50d761ae458782a90f7e0ccc3e18af31dbe0f7c7bbcf75077d3b7e57989e505ea2c3c5ed89a10c560ccc70187051dbe22ae7ba83c680e7034c1c586b90d7620f41998eed00e622ac1a942a986660b3c1ee8b3d18921924773815b05513bb6069838b06663a8c5c6835304563bb4018802f02553dd615387a68f3320f44358429071a3a8c7b88b8d0f313dce0f588ed0b262cba17ac09b012e1c1213cc38d107a0bd413c4f71871a3b0a73fce031cfd3dbe5998e0311d639fa7b6c3e305aa0efa7b5c7d11c913d862148427161d3d5e2c484bd09ed1e6637f86fd03d6151c710402b8f3200ac1d789db14f23d5c7b04f6997ca15b427b4f579eae29ba7adc6b51eb53d9e07c837d1cb30ce472c4f618f3200ac1d789db1ec229e27b2c86b084e10a442786fd12f60f8c2a38b309ec7185478a4f6194ea29bc4f78f5f94921ad45358e15084a38341298f5d903229c27adc81314d53d664fd800d0022003c4ab4f57884a204c5ec8a6a9e632c3c3dc8b2e9c7338e43ac479980561e647988df719d93d562c087f49e631e640158f5506fe3cc26c8c6671b213cc63cc802b1e623d5652b89ad14a93cc63cc802b1e6210947a9cad5075e276c1f0833319da0f04317886a9ea320645704f4f9cf22b542138429142a26544ec8ced0a9a198c5978b0f1e9b1b0c5dd4f4b8cba33b2798c799075e00ac4ed8425135a3cae4c88a111e55387671d897b0dfe2ccc0c88e1c9e2f28444ea89911e2d3c0e3b58742935b195c676400b8a3e24d402d89ad00151e667988a6106fe3c0c7988a6115d218ac01587991e1506fe0df80af02d53c2e67683e106660d440618e79158a0ebc4ed8dd5145226a4328866b0bba22f425888d507822ad478580a9037e06dc06c8f49808204b23cccf031e622ba40158ac514c23d0c57d862b07c20ebc4ed8ced1baa19ac3cc4f47838a06ec0964d4d83921acc58747998ca228a44f689a9066632dc73c83510456373c06189071a9a17642ee8ad30c2e184c24a8a47156a031478985b309721e641e28f4583823c2a3ccc2f7055e3c743cc848a9e870ebc4ed8ced1baa194433583e1158a0ccc51489ed13520ebc4ed8cb71cf20d4411588bd1b9e030c46a89070bba12542588ab50efe3d0c06c8f13008213d4243848510193d0e05480ad078a203417b8f1c9e633c0c31583af0056276c7988a57084a0dfc50a89951e830ccc1f08ced0a9a39e479b818f07813cde33a88af12853cd61f08a15132a0ccc6768c1b0a9a19d44a28e7900b53cc6781802b075e276c2128f311e6e3cd44354f3f870228b279ec00f12a13cd635a8a531c2a3cd279bcf3710d53cee45e8f3991ee08c279bc6b90d7637544dc897513ea3b861f08ced0cd63b8279ac81314b93b861998cb7077e21a416e8ee09e630ebc4ed837f1e613cce00789629e633c644358f2f86661ad45c58f2f10262832797cdd506663cbc01883749e3318ac67686511e323cac6ed89a09e5f1ae435d8ced0cd639e45978f01161d390672080d89e5b28244c4862b15820e34795c33307c233b46ea83c110d619ac35d8f0a8b1f19ac2c74f29814e16d42f54f23965e3c8c5874f278fa62bb2792c2e9030e106a791c6b912f62f94790c66b1c461c0a78fc8f103d53c763cb82ae9e37007c00e8bb102553c6619983e11442282404a809b06a2030c2ee8495096228143bf84f89e2f33b43358dd5084e10a419983e1196e39e4785822b165e373c1e28b0f120e1ae415788bb10cd3c2621384291e113c5625885d69e2732dc73c8f1184562c9a787c5b5015e17aa784ce79165e2c3c35c8f089e1b12ac2eb4f0b866639e41a888af0152239c0b54f0991da2c3c5f281eb0e053c0e0158f031df62ba2783c1bb0dfd3c1624d8ab49e0700ac1d789db084a3bec3ca4f018fa221a277fcdcf120e0aba77ecb3319da19bc3388e7918a91e5619983e1077e21a43ca82a70f7e1e9c5714efb8cce33b23cec79d055d3be6066816a97af1b1c5eb4ef78ada17a277acb330f763152779c6c717f13bae1c6833307c233b47518cb71d860d442a6822b019a170462a88bd1152203447088ff0e72)))) (q (q (q (ReplayFast.packedGroup 6 0xc6c2654eb5896217fc754c7490bb62d6e1138b5a9cab180c2ec48ef90322bc203ac07314c20e344f689a915d20ccc4778351018601d46588ab50962395452386150bb53956751877b071a315c37f86fd03ce048c70182fb0f3f0bcc13f407580e629841c6833311de0d3c11583511d4616f451489a915d22f7472a80751086195445e8dcf11aa241c06c85b9015220341e2863d05ee1e7c1574e5594c20e345ee833306a2030c1a782271d461dec51489ed13522ba408c80c51caa210c32a8f130b6e203439a84870e862bc43c189ea9cab19442de8a29135219ec2a485450bba3ae472a48ef80e629841c68ea315fa28a44f689a915d20ccc1ef83b7076a3aa45238e8f19622ad430a84b11f122b7c31b85b90b6e176c06183530456108421188a911de3ad27c5c6870bb13e263438f149d1f01cc7474f1d88462c3a754c3df14c20e343bd8ea313da26a45748e8f0dfe32c437e81e7156a380c17d82f304f6089c25887489d1f0f6c6348afc80eb16f451489a900e901ce7478073107a109443487c315c61efc3d38ea91c35086e10d8f1c9f0f18bc1e04f459b9e241c1f083331e893a3e7478073084a20f45ec881314a53e163b587409f0720f44354f818e861d243c484b49ea70e2c4984f4596de3d147a94f7f8962176a797c5b30bd13a3e0398e8f0e7a20f4212837f1e5d3df600f802106a93dce244851e9ed30a9c3df87d1055e241c6e787a71439380e04d8e029ea70f1411582ae9ea338ec67887029e9f16a42f44eb790d21f2475b4f35890e1322796c6af0e793cae40c8ad09e330e2c62b8e79165d3c5e3578b629dc3079c5984e8f80e610947708e8e9e13165475c4e8f907a3a3a770c425107a21a4015807311261f2476bc81115351e5676b864680e701cc3ca8a5d06fe3b82775c2e50f4d3b865728ee11df62b02770cae514ba3c244d68ada8f2b01cc41e8ee113b2265450a8a57071a3c643158f1715761e5421484271dd53c6641e8f4f1ea53c5e2de838d0c563cd2770ce1500e63c5c4dc897513ea20f4212886b170e1aec41e8dd51dc13c5e0398efb107a3c5c21289ad1e5a2ae278bc073107a1cf43578f091e2e3caa784c5bd107a109478c4e9d8e92267c3d54e1b933e1d0a60bc66901aa32024cbc4e70b2a013c3108c170e0516fe74b85bf0b261bf24acc1b906e924f62e685c90cca3a5a3decdcf12b21ef23ccc37f14b919ce32c8f0889171bfc37e81b91ee507be02085951cf622f44918dd6833b165465881950e0501d62a6867a80e701cc74e8ae714ae2b941c6873d1ea23da451e8a5715ce18ac03a86031c3501d652b8ac90d522b9c343864902b628f41c6883d06663a8c702861515561e6436386c90d522b9c343864902b6191c28d862b071a285c4cb8a15132a27642de8333084e3d8445f8a99127a23c40f7807515c61ec43398b2f07be06741a780c3019208ac2ee88a5092a16cc39c84b9091501d634380750c8d3d463548ae5071a3d447b4ce0f084a206473f8ae09ea30464572838d06661a1c3248ebf0bb217742588627084a0dcc1298f509e13058431b4eed8a3e18f274ec83d1d3a27ba76fc04109e93b5e0ec864c9d6b380c75a4ed18e06151437f4ec18efe01047b44ebf834202f401340758a5601d274ece9d1d813aae3ff82d9063d3a763578073107a10944348e9d1c1e1f2470e4e9d8d5220f419986870c92056c3cc4e3f806a00bc71f89c89cff094c7064e1b871a386a70ec81915ad386e1998e051c1e206472e8ad69c0b1a1c2ec8c1b8186320c1a84bdd8666306a455c4251d7e38323cccc83078101d65cf885a80e720f40398ae715ca01d44f742f98b8e17342a58e9680eb2aec52b8a15132a276441e833300ea2b5436186c51ee23a8c17c865b0c5e2cbc7b08b0f1dae21a217cc5ab14ae0e3450a899513b220f41998b47101a1714755849515c61d24113899f196e1eac3d3851b0f7e18ec1da886880eb295c1c68abb142a276441e862b1ee201d4328842510d22e1c154cc8304f30ccc1a883c1077e03340e18bdc80eb18ac52b8abb142a26544ec883d06663dc47518b47084a21a45c387bf0f861f445718075038622aa03ac271161e22fc5ed894b02d61b2c1e385a904362032039c83d055201cc4358429084e01d44fa89b914aa29442d586531892386a03ac83d10d6109c214886704f20e2c03a8989141227345608ab91d461f3c62b8f61165e380c32a86fc80eb3a547028adb0cd2199403a4279907a21ac4338279131228244e68ac115720e343e78f611d460be432c8e9c85f327345048989107a21ac213842910ce1f3c45f88f106663b4470e83df06a109e641e886b04f2194c3348665132227545088adb071a3c2213cc83d10d6109c214827915b627945108e1a84f338ec3cc40738d5e1aec35c899113aa284452a8ab915b601cc7518f7104f2109c7b088bf1d4a23c473f42a985520be439e4edd8f7e3dd203ac0d3071620f443584270852219c1998ea3171a0d4c71d822b1dda373c03a8bf90fb23a5c76e4c1b87be306a768c1eb1c061c0a39ec83d13dd0be632883330d521cf4528864902b626e44ba89f50d721aec41e842510d20f1c1e082d305f23a94587473d8d721aa4328883d06661cf41c58ed1131228244e68ac11d4619240ad8c571dbe21a41e387bf0f860a9c3d38abe9dbf) (ReplayFast.packedGroup 6 0x14ac0784eb7871a39e43bd89a5144a27a441e86f50082315c65d8ad11f363e5c75b4f9b97ca3e662b584f69977315c0208e79107a1b243638f9710d21f4445f8b0f11e23c640f68591197604b27cbce470b22152c75c467780ea1cf433b8f8e9f270e3454f4ee590322a5213ccd031dca09e27c7c425107a21a43df87c30f922a747258a9a9e571a4478a4eb18c1a381233bc83d112a2be43bd834d884a2e1c43487c30f921f4457786771e56291430d89a5144a27a4273883d0d921afc6818add116e011413c8f8f158509e6587890117b63a8c1c683330b523b0c13c880d165e3ac4199834d019a09f40b582191ef519de795838d18ae269451289e90dea1b2435f88b1161e251478c8f930a922f2433b4f9581a617227c9c6bf15ba31445618f918c1a3e3e33e8f149ebf13047adc757100e17a203ac02b00ea29e45378f5b1ebd3e363dd8f710f7231527b8c66d07ca213a7afc0750e7a29e2770c5951962163c381866d1dc13c1624f892311793b06695858f18a900ae37c8845113200aa37cc075005629dc37c889314c91be603a8a7714f21be47828a7514de29a452489f9137a25e476086b514d620f440c8a711e8710945f04ec18b2a1dfc41e8e91196221ac43386691d821f3c723831d05ba37e2782c07514ce29e47828dc89e171cdc12687589e0b1efc3e187c914e629c4725c7831c37386c3d349eb9d3629c237cc07514ea385403a8a7514f220f44fc89bd14de292437c89eb14ce25ec725859519621c1435486af0d7629b4343864902b60ce46e48d8d0886064c6784e4b94de1dfc53c81190b2a32c475c86a90d5e125453686870c923afc2ee49eb907a29bc725868714da1abc4f546f980ea29d453c89bd14de292432886f91c96299c78285951d813c1603a8a6f1ebe29e2760c83d10d6219c3818429084e1f3c0ca8f509c97392c53746f98ca216f453c883d13f226f45378e4b14ce1dfc020859509ee3ae423d84950a92127c6da85dd018604bc37c886b10ce3b047b04e4b907a12c47848a6b0d6a27ae43387c911c629c203ac07300ea29841bf89ea98331ebc57b49eb95d227ac77d8ac497cf392c67649eb94c22f9c57d8b6f044e0f8419983510186306455a877d15d233b43288e4b0c2e17744f58a469c9719442ec4c198f122e725f3cced15d20e3477d86571e863c2a03ac07300562bf403a89ab91262a8a3dec4c109e116fe45b88bc85f31bf40de870480eb01cc57e80750b7e2ba45308afb158a3dc47518a2913520ccc015889d1356194417c880310821ef217ccb4714c21dec1c68a2913da26a45f382f918323c1217cc38d145227b44d482f906a52f9e5308a2913522f9c60c87bd8b8a152c3de4c1981a628a44f689a9100e16a42d585ad15a6392c7c685950b2630644774f8d95a61c140de81eb11d6251c367856b0ade1d5c4774e4b84563a5c749859311d6392a5f3c3531d3217324d5ca611ee23a8c57e8a2b145226a44d58be71082216c5cf853b0f792f9e530877b1ee22f9a782c80d0b8a1cec39c8733092a22a45788741117a1e0c7824be7871a28ac51489ed135226ac199885b07b62e7c1a783510a76089c0668e971e261d244068487092a12bc2e28be71569392e38281bd03d516fe03985bf005524f658684b48cab16ac2e245bf95d2298457d8ac50b7e3dc4751838d145626ac19983af113a195472586510ca6216c56f83db08162e7c1a783510456033449e884115ee14ac3d587a50c8e193418781d90dc6003c163493d945227b44d4893d15ee14ac3d5864d054e056c1e24e4b945226a424586ff0dfa164c45788f103d606ec1ba493d927a1bf42c98c551d262cac4cbc739101924f633285c1117a203439c88a88cab22745748a6115f62b142df8a471ee23a8c1c68a2b145226a44d5833315a6326407c848b0ca2216c1ed8b9f08be0d3c4cb8227156a12bc3a445bf9ee20e3451489ed13520ccc0698f5306a60f6c49e85bf18d231220f7c4b91e5d01d60398afd00ea07bc0398afb14c20e34015889d0666392c707837304a623ba0f7c07500e62bec015889d15fa07bc0398a61071a2ba432a865119622ad42588a470c2a0ccc754465580e62984725838d0ef63a8c32a4f6f89623c2232ac07315be38ac5238a6115d20ccc32a8ad30c0617642eb8f150186125455a83530b2a13e413983728cab28a44f689a9066616c4339880d0bd617a4243848b0caa216c1ed83511e523c4a75ac1051151392e1c68a2b13560ccc343885b0d0e0f6c5cf8d8986a212cc265c0c30bb907be0398ae915f629841c6877b066627ac6c4807315d2298457d877b071a28ac08c804b1d462bf426589a9145216f462b81ef156a27ac199885b0ca21bf42c6859300b624d47258eb515a5392e37e8587108616c42f4880d0bd618cc25b84870a26392c28f4f098bfe175a265cafd17f62b7a03ac07315f629841c6877b145227b4574833300ea0724265834f06a2089c3a4849509622ad42ca84f909e227ac13b82730ad61ffc17f88bf11be0ddc2f38e8f814e04224f5c49509623c2455a44cb80e62bec03a81c914c23a8c57e8a2913da26a457483db07be3a3c2658bfb15be1ab42108f6e899701cc5748afb023229841c6877b145227b41998bfb1c1e2b7c2ef86ad1d6a2ad44f585951d72125423d87490e82089c3c88df90e9a)) (q (ReplayFast.packedGroup 6 0x11c2831c5b120c5419e3e98d32a0cb161c28950638d7e17aa830c803108e171282fc4bb09e941764058c48a0b720ec35f886aa0b31b9432450578b621aac2f550558cce323a829c5a90bd9414639a87371151413e323904d8b061e92825c1bb037a21aa824c833109d411e0fd8728a08b0cf42d7880ca087125c593504187fe0d8a81fc83316fd348e32e8d22a07b16ac32e85c6a07716543ff503988760f4281bc0cd017140d630185daa0672e1c71350318ad61d5a817c315088940b6161843b07b140ae448896c9e2308bc78850298d8e12f42f45027911225b2812c7c31a65408e4358b8718851f663ec8b32a0430b7c1f8501f885a0dd40e3886aa03b02a40b4501b885a03fc1ba50198f1a1d2a80bc6870bb94056357883b10d618dc20f815b07a5404e1f888af12293e7630e8f9c88930d842248362a02311f428e500f88a21caa783c6b71e0d403608385eaa01722bc48a83eaa0131bac3234f8d906e3e32803c3f907a140161f983d0a0070c2419448c1907a10a446050018b56171a5f9c7cf17e53ffe44a88549ffb366c3ff4ffb8f9e1b1c4364c0f912a303a2a2c5430a8a323a7fcc19b032e32027fbc6c717753fd6101872b0e5a186c7bd4ff398d2171a7f8c42b1b1a21a27f7c2c30f4d3fb60f487049fd7080c23a4fe983be07641ea4fe7811a137a7f2c4c1199d0a063fe82809fc7023c21f4fe185fe2cc27efc89310a53f762bd864c9fb7074c1044fd98bfa176275ac2530e6a3ad41bb4fd781da0d7a7eac4c3098a2c4a7e9c40f082201a25b6c85510a6103c2088b6c983f215442987430362307a739c4011ce539be198881115e2204c569837d1cde291c0818aa30742339c5304fd18206339a7e7c48d09c93f363598dfe9f970e845514fc987a60f64172841c9f8f0f4c17283d89f8b20241a74fc383a608127e0cb1710862a127dfc8371f7b2c5c5424fbb942e003c00689649f7300d45978fb29f6f20341ba83730e6a03ec07f8b149f6b0e54604411183aa04427d9c56b1f6307245874faf86ea0bec1bb4fad8b6612e42f64fab9baa201460a4fa9818a0cdc1a84bcb8bb2176c0d88bca96d338045b44fa78f1a012428a4b2d8e662cb27d2c73f0ab53e8e2568f089f43003c00880389f3f186c3068a369f3b080c0ac4f9b8d862fe27c9c09b012a13e45024f698b5618da77ec0bb004d25d6101847084f301d413c8003084a3bf47c189b912ea27d41f0833319da1eec3378671165e20f41e08993170e070c58742d1841e0b441574efd92ea27d441e86f51dfa21aa7a0c4c90bd9266e1098230800709e403a899b0e7a10941bf80029dfb0f8441e833319da1eec7b483c10f72063c79b40039f263d045c68ced0ce220f43dd866f1b9e241c1f087af06663bf41df899300060aba7a0cb8d1e823e4e7c9881114313e5e72f8b6e9f271dc47c7c7c914253d0637a883d1ed23d027c3c0d302553df61748328933709e403a873d06fe10944cd8f6987c220f41998f8719d9266e4cd8a2113ca268441e86f51e823bf61f0883d06660f044c98b8703863bf27a2c7af15e5266e1f0883d06660e343bd8ced0f763df41a7899317ba1ee43d7822b13360efc7b4886893372f7419983e11efa20f44328a1318aa3d1447f862f1335391e33086631c8d3b36101872a9c0b16a4528427984f201d47028ecc9d6f3adc54a4f7b8ae203c2766c8111d9720f47a18a9a9d6f1afc54b4e0593063812758c67d0bb1381641e88111e862bba621c8cf0d9530ee248857909b9263e39587310aea03c24c1c8971d9a250a4bbc867198a1f2457548ab912e186438387891876260a13cc279149a09e452f807512ee27dc4c142fd892a0aa606185c884f301d413c82fd05522a8217ec27905fa01d44c78af915661cf41c68eb71f3a22ac568498f80ea1cf44c78c429977034c61b4c438d52268c4a14a13813602643ff49a3813e028c656872c932720f42138f00931f1afc3548943013e028c50986810e59262e0dc81ec92cf069c39849438052260a383c967013e028c3838730869b1a442ec42799f1e0bf403a873d04f2268c5118c4315f109e641e80750ef60d3403a8279128525b63408852928701d435489430c0a259c4b6802980523b2a4b6c98300e9259e04f80a30e5d250e4c78a0f130509e627386f50d7e09e44c54925806a00c42f64279907a0e3419985a9101a3b0c35f8925128609e44b389d484f320f421282790f8621a24a1c96d142109e635f86c70d920e341998b8b0ef620f421288690fa209e2022c8b3008924962d480d318a217242408549093a19e4492894293170e3419989931416262c61c8ab893273ac44c98a13130519de0fd847285fb01d433b82fd11360aa67c98f7b197620f42128b8710d228cc3e48a9b1dca27145008333107a1afc54b86811c0a2a4c76182a89c0b18447024cbb9f262a7c41e83330dea1dec73c8b8b18ae3e5c43487c9140227145488a9b19763b927cbc77b107a28044e28a9100823e6c7cb4f7b907a0ebc5b142fd907a0ccc44a89e9144a2be4559838d1cf21cf475b8f9d084a0dd47068dc904962e1c0e382fd0f8601f47138907015e3dea7ceca4504061aa41c68e791566269451289e9107a1b2436386bf15ba109443487c30fa22bd45878f9d158616a47618b2f093615342e24f9d8c2219f432387290a62) (ReplayFast.packedGroup 6 0x27da680cd0121e943de2998646a1eb43d442950f38146027c8798728a1eb1a0429e50f38da224f450750f184162472877c2c512392ffe1c7893101a62ffa876c40910b543ae343853ca1d3323c5054d5582fa0f5a490c3e906ae355449050e784da0a6a872c0e10c4d437e040807f0106199c32e8a170daa38da86ec5a91895436e0be864c98a7028404f8c52a1ab181c38349a3941e1b6c4d150299b6209927bcc6510b8d33be04f809d00fe435a642c3351ef124f66778a1b127a1e144fb90db01f22e2450389af013e0274049896b0206041c08289f302ae05440618c85205207bc63b8ca3162540a686d80f9013a027c08189f302a2030c5c48a0721ba194469c8c81141532161c38c84994710ac3e8886c990b020403f80830676280c1ca8f791eb131de81487cf1006219a180c42b0fa20c6c127830098570db4435493d971233bc50d90db1856289c4188c8521ba219c3df90dd0bbe020c6628a1f127a1d043a184ab09ba1da410f891d0bb2038463b493d80c224f43a04c859856289c4188b89140e436c4d7809312d6194442782df190a21ac43381c505fe1f3c69c87b9161e282c7fc8b2e990b436c29e86b50bce285c33e8a0b1afe4352615d0db01f2328c040807f01061d043a18495044e43947ac8c2b1416437c06185d5190930ae04f809d0b52172406180d3185543963a18741092a03e404f809d047a439450585a90b92030c0a88c76a1cb12ac48e80e721bf17647c5853c9947027c04e8ca2a1b7436c50590df0b5217ac86e865121c735fc2e250db9712281c69c90df19de286c2ef90dd0bd617bc401887710d6436c6e182490bc9437e5c48a0721be438c5058d390bad438e6778a1b0f0a27dc3b58b89140e26bc049808100fe25ac04185a90bd6418c2f690771c4a1b2486e8e37142e194434085c5144e126c2748831109e0b7c7fc8b2f1ed62c3a86fc49521be439450585c50ca2438a872d0df1712281c69c90e3a1ba17aa69cc6510a7a19f469c8a16a1bf020403f80830b5216c45058e3721be1ad486e867d142d437e6778a1b0b52282c255807f0102020c2d88e370f0a2e245038877198a1efc50f87a721be3ac42ec8cf3142d437e4fb80c321be27cc870c391008204aa86fc85f010201fc04180ed01c23d6413c891d058a27fa86ec0a3013e1aa435a8729142d436e04f809d00fe0df41c489f321af055c0ac80bb022d2e266778a1b014602743c18b890a2e146450584b7092a43562d480a3013e17a435486b5142e1ca471cc6510b8933be2ef89af01460274049896b21ae435486c8a0721b6282c2d48c990bd212dc26184c519de145c24a878d0b9227dc79487c910ce21b440081c51c71436626090d8a1b712c467790d98f923d6a86ac5df21aa435e3a680a3013a020c3b58773219a281a86ac6b5142e01fc04080830d7e38dc04f86a901461ca433e8a0b0b521a0451388310ca21b1c36489af012625ac2e2849519de171c42781970a960b7c5978b0f0fbe1d7417d8da6a1a703b42ec50d184be0a7a867c80906a5433628b8fcf0a313586050809f1ac1432e25487a50b02124a864c3ff07a1179640585e4a18f218c36650c59002319a861ca8f19ca2a22860c1af0b4e005407950bf86ba42f61fd83fd00d12576458895c8c7320d432b86af0c7142ee16187eb0f4d42e61798f00a16f213c3dc83e518a942d61e983d903620b9403450b387ee05d40d945c3892e170c1ab835105ba084419b8b269d1718042eb45b78b6e3a2a858c19f030142be4298697215b100442a4e198c7a18cc0e0818f1c3142ae2d5880ca1533dc433587bb114d429e33e8fd8a14b411419d88a89fbb3f7432450a393e6003c008800d12a942862c9866520f1427e0d680269cff2b2c73f8a809e5f14142d34b6d88f63cba014c02916d939ce0148e7296d300a45b44fd380523f4a7d0c0291f412ee60148bb8983f00a460f4bcb80522f2a762c0291d892fc60148bf09c7b00a471e40878052021a4efc02913bd02160148084807300a401c40898052022201dc029007500f6014803c9aa700a46a9469780521a5a6a7c0291a9d30e60148c38973f00a45cf4b3d80522cf25a2c029168901a60148068a13b08b4597509b836206941ea509990761afc43350978c2a009a84ac61502a1424e2a88534a1230ba4195508f834605fa844c2cd05d9421e25985dca10b00a45b8888b12c210240439087129a421484590891d12257a846c1af0d3e17542e88510a11300a442d80890f56154c8448534a1170b8c1635085881242141ae5087a10a2dc44458961112a25942048c09210e0d7a844c029123a091459e50878052030c042891d10b606bc844841f21162f64843508b8ca2200c41d89410d0e171c4bf508980522f541e8818105c62cf2842cb71112a2594445896108120e542299089129a216c0148bd5010a247484281a503020f4459e82e306c5422641e84251842421e5f080191032254a842c029010a06bc07986871282060441d86af17aa27bc4a65083834e11ca840c1ab040d41fe0d28180a0fb0e0c198834e9a630e4c6984fb18ac23ec283dc21504b541e635a86fca0ef17b42b585eaa0eb04042f581bd025141ce0818128a0e31f9c7f7506f898241b62d886ab0bd1417e020905e9abf0fa4067835684cf099c1898d5ea0d719742e250699132))) (q (q (ReplayFast.packedGroup 6 0xd72885c2db05ae09ea884c4351ac1223644685dca20f004c07a5105966613147e64be391162f8a877c33106ed257607f812c8fc325743f04bbb87f2216a4f7c6b9177518e641887a50f4e18e4879886b13de107c58e89fe8c73056c08f8a17010201fc041851b0c7243bc71b510386622d2287ac015004d43ce08f8a17010201fc04186a90d5e38dc87786489d3f153474f50ef8a663bd2863cc8320f93f8641285d69deb01fc02e8ef500260b140bf4ef58102017c48e817d058d1c1e24884de842f1f443ff411f823e282c3838a070c1a085c78a4e858c223362680c5b10d7e312a383cd01144e085c08f8a0b0146027c3838a0f0bfa1ca435490fe989b198c3308b2e8e0f1c1c501888f1456340451388971446047c50589af012624f430889f3189a1b1c3648e851b4e1f4458789af12d6040c1c48fad06ea0cec19e88a49d0b047c505807f0102020c3838a03111e28ac62686bf1c6e1b243638897144624f430889f30e1e34045138217135e024c20f8e8513fe191c324810307122ff47d68b0f19aa05f44d7808100fe25ac0418533123a082c16288a507a20f6c1f98fa91eb13a162128a2a989b047c50587071406223c5158897144624f430889f30e1e020403f80831d0a1c1c4478a2b1a02289c41882170c92191c6628a1f10ce1efc040807f00be01743d38c4d058e004c0bf4c4d82fa43ba383ca031a02289c051809f042e1cb477a86d5145620c408f8a0b0e0e17f450786a90c2227cc435841f0c561bd4050809312d6313423a837d0f721eec79b8199032a41ca77ac11f14161c1c2fe8a0f0c2227cc051809f042e1cb4354808100fe020c742c8a31c6d085e08f8a0b0cfa14f208fc217023e028c04f808100fe020c2d485ab141e32b471b86090da21ca210bc2171456047c7428609141e34045138fe1218e19c477a50f190d6437e0e285ea9deb20c45eb89af012625ac6ac8bfd1de943561c18f58a18f085c515811f1d0a182450790c70d8e1b2410b8a2b023e18245078fe11a02289c41889af012625ac42782df1ff231545fe8b32a18f3404513811f1d0a1824507821714563f8441889af012625ac7fb884f10ce21ac2f582df1ff21f440e28b30989b20c4050809f109e31344354e859fc2280c10b8a2b023e340451380a3013e0274040807f01061c1c44b8a23127a32b439490f30d5238dc32e85c70186056441889af0126020403f896b01060df41ca8f590662407c42787bb0c66219c65183e91d093f8668087b9144d3bde338884e9a4b19bc68fc49b0b8934664098cee99a7027c04e805d194b05640ab80bb01e9085e669821693472c543ad4217823e027c04e87071346187430d85a9140e085c2e284950b8e030c40a8a1b098217b407c814f18e31d043a482910f2115a668c8632842f340451380a3013e194486f872c823f047c051809f194a1aa43968c711a02289c08f8ca50d52028c04f872d0ca214f410b85a913e6171408185ed08f6171c068862b0e0e177c2de86f5012625ac511862509ce0e242b4884f0a960b7c68dc05b124e1272652c2170b52329208fc11f1a3d0ace4cf8f80823f27cc1c48d01144e047c3378671042e16a415989f297fb1f44180c42b1b4d0ace08185ed190e3404513809312d6280c1598faf169e1eec7dc42b3867227fc19889fb0676040c83b8d01144e26bc049896b111e28ac3d787bb17fa373c5978baf120e2c3c4fb82b3060133f6458894f0d9932fe069835697ff1eec5974bfd82021b242f548cf8ade3bda32ac23d06c515a640289af0126195208fcd01144e15a408f46558206321c7d78b4f20ee072446790c685031f7c6d3411f842e16a44f985df1a02289c2de809312d6171c2e28c51109e034424a854b13f60b7c02d89270e921d0411382430ed627dc6698a2b0caa139c08f84c114361e0451186251279047e02085ed09ee047c14046558ed6281c24e8783090211ec5fe4217941e085c5118d1b21a9170e32e8654842f27cc6808a271fc2085c2b4c8311a49085e4f98cad141e340451389af0146027c049808100fe25ac04182170c0a1ca435486db0da228ac71b865d0b56171c06885c51a463da4319886710d614fc2b4421793e632fc87a8a0700fe02040418a0f19fa085c6808a2717fe3d64878884f0f7219c42e150f19a02289c3dd80d300fe02040418e37195a26bc049896b07d20f844ff86490c8e05f442687af0f72171c50f8c551d2614cc87850ef90ce33143df8a1f0f4e14cc8774bff9a02289c03f8081010638dc40e85bd17fd085e6808a270b5619742e380d313f6171469184950936125c16f87410e92318c3b58227048627dc020827d0432085c4064cfd9a02289c4d78093010201fc4b580830d521b6c3688a2b19fa38da7f0ccad141e340451389af0146027c049808100fe25ac04187070e5a268c30286a90da228ac5038e37106233f632e85ab0b8e03442e28d231ed218cc433886b093615a616f81c10ad23f8265fc3db13e620746568a0f1a02289c2de80a3013e020403f808319fa440c691884f1c6e19c433786d10e52181450385c313f62ffe5078cad00c21ebc50f86470a6612d465f45c3935e024c4b585c317fd440e5078d01144e20c4880c817145543fe40c8817143628ac87ec7c921f720c443350f981e60d8a87ac9f306fa0e3c1c889fb1756) (ReplayFast.packedGroup 6 0x3d641c6878314361dac4d780a1013e0274049805f00ba25ac129833106ee0dcc07c841f038a11b423a83db11160d441a78a270836030c053822f04560ebc0a787b91b3227cc6598c150e6a2c9a446c53d140e0bf43c18a1b023e1dac137881d145600ac3e489ff111a107c43488011965223608f80a1013e11b46e0847486d7020c040807f05fa3d6408f8a17135e024c4b585c90b9a202c33286691d2e0d4a17ec88d14460dac29e8a0705fa1e3448e42fd911a0bf248ec38713ed223629e888d140d0dae29e8a0706d622365018813141e2dd451386398f1234121b5ca030a7a281c04f809d14460bf43b5878d0f0627dc50d8639111a43441b58a0b17c6289c129891d13e6182c1ca8157221203e44ff8b8986720dda48ec7bb0f72047c50b8667123a3c2c65988070e6a318c2e3491d8f76047c50b8667135e024c4b587cb0f9a1fe437e8705037a07a4798488d94060bf429e8a070c721e0c50d808100be283c48e87bf0f82287c3d38b8909621d2411e82c7086a0fcc6b08c5306b222325c4ca0f123a1efc50182fd023e285c29e8a070c721e0c50d87c1143e1e9c3e687cb0f1a27dc4d7809312d6282c2d4825317120e544f98c8702061adc2f683771a06130c3a7880521492e2629e8a070102017c88482c7047a33dc3a4850519dd247650182fd0ed614f450386390f06286c3c689f7135e024c4b58f0b04a632cc3ae88091d6a13141bb8373038a040c68189f308420e5488489fe8c73288c29e8a070f06286c08f8a170f1a27dc3b58081010628ac3fa87c90c7224748688a0f19a634fc50f8a2721d6447248eca1b14561f24511811f142e028404f891d141e1ad449e8d3f10da188c513841f072a1024236491d943628ac3e48cb306d6286c51587c910021ccc4338d39143d18e629e8a070f0628ac04180810fea14145c48cad21da289c31c8cd485fb288c501853d140e047c8748a0f1d8228ac49e87410962129450590f30c4616a448e8395047a0bf2760ca230e8243a45078a031d822f8c6828a269d8314f450384b100c3125408f805d00c23b0435350f39446282c5078a03023e285c04f809d127a188c1ca80df222e053a874ca03102e20645158a1b174e27dc3ba825318de287c40b88190bbe32b469c90ed21fe289a868c5df195a14f47b78a06a0b30ce481f4e7581860d7a69ec53d160e281a682c53d140e1d0468284b114150bf63a382fd06c1341608f8a1719f3199c6bf8c8e99ef004c11e8d4e9907320c1a7453d8a7a280a37cc4bf161d14f608f8a170df2165429e84951022286c3b784f10982204c50746f98a7a125408f8a1714461be42ca877909e2205c67c8a0e8df31be451549fb8d5e195c37e46f9823e285c37c89fb0b2a33dc8768a270f5e1ee43dd8a1f1cea1ad46828a0e99ef047c50b865120f232b237cca23068633dc51390591456047c29e84e70102017c03090e91a7a1efc3e487a7161a286c25a90eb10b60fe44ff82c721a21be269ec11f142e1de429e84950b2a13e45139059145626bc04987ff1a7a1ad463b887710da1c0c0ce812105e607146784d3d944e28ac656885b07f234f2874c11f142e287c8908cd3141d416629e8ef5892a2e3c760c651195a43ac8744cf7944643cc08f8a170a7a125404180610b2a1ebc3bc8a1f09e233dc3df87a70f4a2c3429a8ef5102a286c2608a0f195a416267bc779023e285c2ca853d092a13c427c87bb0f72024c4b591231962213433688470cce3b046e788af165e1ffc47c890f11ae22d467b831f071a3ae413b834f06ae0cdc06c51238ef21eec3dc811f142e16543ff912307d2375433688050e0a0644893c38306a1448e3bc811f142e165429e849509e215ac27c89af012625ac6e78c55165e23e448788b519ee2ccc7d9831f038e0e3413a837899ef1de418d82f100860e3c67b89af12d612ec3ac88090e6e08c45959101818a0d4a879c11f142e288c4d7809312d628ac4188dd50b2a1ee43dd877913de39d462a86bb1666085e85c8216a1b3089c83e4d3d9b9227fa69cc081010628ac3fa8ceb8f4e43cc3d2453d8e821dac8808a0f0a7a288c3c08a1b21b234f229ec11f2202283c273881d0a7a1e143a48ceb143e2054515893d0c42189c69c9123133e44963af87a6a24703b42ee4ceb823e285c5078cd3102a28aa669c6b5198914f63a4881d09ce1e441218ceb023e285c8808a0f0ed6286c2608595103a139c3c8824309ee0a4411390d91456020c040807f1eb22074050809f20fa0cc41ed83530a7a289c5b789ff140610d4236453d823e285c42d86510a7a1a1c3828cd3024627ca86cc11f142e1ad486c51019406448c51387af143e1eec3dc811f142e16548918a27220234162ef8cad023e285c040807f0106217c73a86a90d5e38dc32390f31a0a1e9a73ac11f142e20c44f789af012625ac695870310ce2cbc8258e74a247047c2ef8cad0102020c4228b8f2242216c88e840907f21fd44ff87850df144862ef8cad171e28ac08f8a17010201fc02e808300c2287c66286af0d5238dc324864710b614dc1fc911f802a05fa88ec08100be1e9c42d874904420fe4163511b8c161462669c11f0e821d243c682910c42334a88cc88b07f2314a88bc0f91c494456069838106a1444e35c8bf8a22303b4887c39906c143463c280a1013a08dc868510d8726)) (q (ReplayFast.packedGroup 6 0x60403481d7080244b615c83d0a16b0df41b08e14972b18ac4e38b94805700ac85a50bf805642fa857c02b215d00a601580289ce700ac7394fd380563f4a5dcc02b1771307e0158c1e979700ac5e54bf180562fc271ec02b1c79003e015800e801b00ac0064011805600426a9c02b1aa51a5e0158696987300ac61c49438056250a5cfc02b173d2cf60158b3c809700ac025404d80560132034c02b00d144ae16f900aa0ff0f5c1e881d720fd44a62d4880ca24716b42d78b14a243222c5e0511d95ba416c57e51198e161a7288bc02b0d121a14034510983523f5a5b4c0ed16d13cce01580111e6543fe06283509a9700ac37486eb1a9543ce77a880906ed43ae1298ae0a1d31cac397855701e142f601590bc96d300ac7eb836116d20bac86ac1b1083143462d485c70dfe3ca40c8811b03d6035c46988eca197389435a85a90cce34fc41885c50b8e1bfc695886b109e152c08d82ff05be2cd2852c6b50b52199c69f88311baa1bfc624897b10d6412c17f8a0ea11700ac2018401079601a459e852b0c953cf601580111e7922e60ef88b8a0bb10945508cd11519162625f858909ed4076015868f0d2601a2515c80514553f567d98afd106a2b7a7d9c83110762b727d8c7ab0f4a0c3c1634fa18056003c006801112993e6e43f87a49ee30c341634f6d80561a2c7e988549e6300ac4498c389e471ad465c4ef584a61ddc3ad45798af2124429a4ec5802e14bc164415f805614ac034868302de1922065cb2f114a032c0af80b89d8308dc6f94cd583aa3352750c1a704093a5e0ef8e789d07067c3964e7d857a1e9a73cc1d70c9139be02485129c53070c1e34e1b84061cba6fcc7af14e537be31d8633038640726e0c439086e3d626c8c5a91c6135860ed80c09a7b109419c837a9a73042c04240b5816a05a2693c25f0541346617583d09a0b0ce45314cf183b610fa677c64f0c8e06940bf4ceb80c61a9a66ac0bf02fd32f6015800d1f4132b66c88abb0cba2b52641c10d01ea056263ec2bf07a131e6631864f0c8e06942ab86a698c715c42a785a098a70c343d34be98056003c008800d12dd2f8e02482a496eb0c4c041c02b010524c64038e28800709bc00147ef871e24c213cc85f04f101ce1a180728fdb00ac0d080688d431fb404787ee8d3b1a7403286a0966b20c4791448b9c76122a515c8092149000e42f8002944f1dd46594a23806a3f5213cc34304f1287e41b8f6c9437008474b407390be01ca50bc83916fd148629090ca941f025c6784a0b933239f2503c8371ee119ce4218672940720fc74149ff8b0637ba4fbc77f1bf127ce3998c7c936f1dbc7f249af81363ec2383c83b1f3518e601a8fb2888720f422145738bfa0d3216ac80f1cdd086e16a821a8a7b0c2c750436b8af21c1a17ec2212115044605f8110823f1ebc57540a38a2a15cc28c40a18056003c006801112a5027e015800f001a00444b9409d81c20302049c02b17d1020e0078ec48103199c02e407f848e1d2202ec84f10061712015c083010201fc17e8f5900ba00ac1c089f2805701741be853d140e00ac511861f1a310176041808100fe0bf47ac853d140e00ac5118d2714161e24501805d074627cc19880618e86089c65a405f87f2216202ec02b1446280c050809f00ba289c4498c7907f211da02ec53d140e204c31c8a0e805714f4503802b13ee1e3402e8d3d14150176041808100fe0bf47ac8383140614f4503802b13ee1e3402e8a2700be194472f8083010201fc17e8f590662320a02fc53d140e1e34041808100fe0bf47ac80a1013a017c11382a50e8e0e7c24a8d2f13e5017e041808100fe0bf47ac83310a7a281c050809f00be0d4c1a789f301860f6c1cf8da9197a11b202ec11f142e14f4503878d0106020403f82fd1eb2028404f809d0cce0174198806113e60e7c15282a3044e09241a980c3166a36a2030c083010201fc17e8f5901a632d473485cc80bb020c040807f05fa4352015c09300560174513405f8106020403f82fd1eb2417465a405d9a7a282c041808100fe0bf47ac838d04de14f450380a3013e027402f805d0e861d041238495002603d41b58d0501a6283c4f9860b0a2e17e40a8402b8126280c03089ff04de00ac77a874080570bf440e811f00550186501911907f2024c4d7853d140e216c3a088e300c126be515809304de0bf4040808314361fd44b58e1b143d25ae3e4893d8ef622363998cb28127020c04082fd04de2074501853d140e047c3c18a1b012628ac3fa802b0f9227fc49e8a2707f22234656885a927b047c50b87af1a7e20c450f8cad19d6219a446c53d140e047c50b82fd19a624f450f8505136d024e446853d140e020c040807f05fa3d641c687831436047c50b826f103a280c4d780a1013e0274049896b0756094c198837706e603e420f81c516ea289c445911908e627fc1ed8e79084241f41a8822b0186029c0a890950c16282c50780d51d8e16a47ea86b30bd12dd629e8a070106020403f82fd1eb20e343c18a1b023e285c198825306ee0dcc0e2885f0ed626bc049896b0f762dd43dc8d991e1632cc3ae88010e6a375402d88bd165e24bc75a8917098e01ec2174b758106020403f82fd1eb20ccc29e8a07023e285c1f08ced1df60d443288a0b0186247625885dc911b280c446853d140e020c040807f05fa) (ReplayFast.packedGroup 6 0x20f4546524190d621a43e491f6a47f48fc5608f95148548fe1988e1706a22a6c91e80d31686294291ecb43145948ee5458a7f0fde28c2629c31518a548e65308afb14f20e345308b4315e148169028afca46f077c0eb864aa46b0234919c08f088d483e0d0817e8ec302343b0808f241e111a918c76b0f1601d453e8a8f15022a1c54484c113e5486603a8a8c98e72b4c5788c731569483e9078761011e02340098b211fba05fc03181a10346067c1659219245f14142ec4c058666301290cc73f102a203c90c8790a45b37b49148c05245729f45408a87136e2a22914ca7114d629cc4db8a66a433089443a8289050e11dc21f520f8ec2023c04680170e7e483c29185310af612d43c1878d2431489e3d78a9ca44b2bcc911c7af15f148860aa8157034e03d290fc7330eb148661359218a43b16a45648efb14d52d06406921b23da2d042e4521b957e1ccc55e521980260894165806302fe192290bcaf915ea297c57792158f8224f2909c7af15c548468758a56a41f1d84047808d163e111a906c7af0b522b32905cb9f10b5482654085a914fd481e6258acca40b20c441c8af4a4070e547eb4f279e4e2bca900cafd158a47b457450a595de27745708abd14e2429456551ff811e02341b180f31f6a11123b0c08f0ec23f741e788110e7e47f63c591dea3f70e6c1ae51f995fa2b4435a8ae6a3ef2b8435a8acaa3eb130456651f395662b4457a89b715dd47be5748ab5158a199c65851eb8f5e29028efc26b0449476e8f78ad2a38320c44198af68ec3476c046873f0ec23f7425884b3079e0f2c0ba822500d21d8c8e082ed23970c9c3c847618e7e476c20f84950ec21b8c2bd86d31a76478c8f8864d0ec60f3c1124761a3b6107c24a91df23d61d8428284fb0a021e0c3b28531239647c68f88afd15a22bd46698ae6a3e344f48f788311b4e2f644eb51ef95d2415456251ed8cce17123b2cd3b0d4216123b0d1eb0e7e476c00b84b50eca154469d864b0d420f3c3b08224a3d71cfc04780170c8e192440c8523079e12d48f4c2250f1a09aa8e5c7270e5211648e551e7959e1ad457251e5864e0bb28f1c85b10a60fe444e51e186ba0d8c1cc80f2a3b7203c8ed51dfa3ba148c89c51dd8c960f2c42d51db8e7e476c7ee84b109660f3c1e58175102a1e441128069050e0bb28edc73f0dd2023c40a91db0f1a09ac11283cf0c91476e00b84b50aa2191a8eccaf923af2b445598aef18262bd28eaca9515222a6c6098a9ca3a729c45358a7514e6304c53351d19bf229da8e7c33116851d9639f8017096a15442aa864b0b0a0f3c27087650449472e29187892272226a27fc4ff0aaa12d27dbc089010e0b244af82e510b61ebc5f44eaf9f6e20342158eae87d706bc0d88651001a00441f591cb129a0ce4676897312ae0d7c1ca8393214625448e78425230a205440b80a11fa200628e7c00d00222d0c5a791ce87d70694032802b07d646148e4c435013d0fae03181b1034a0f5c16480650056107c00680111062369c43587bf0d521e9429a83eb0d0625921f5c063030e0194008800d005a00dc00d83af02ea19243288b3d0d1200ac0d781b117d225fc20f883123921ae435d91cb1b4e213c16f83eb0d6a473e4a98499903245e21f5c7df161e244c59783eb09320cc45a391cd962a0dca8e5c37d07060d7c4ab51c9906221aa66bc1751026192435486e70bee17c40068f3323920f4c42d8cd717d14726006802507b642f40d481ad1eb217640a8833112fe1fbc8514cd7a30a20c466b51c785be2cc28e2c069238714ac3d251c1862211128dfc1d5017e045a8decaef0cba2b5a8ddc06500ce106a78ec4211e3946e6121839306c946de12887d70eb146d636e86d9230b003c8c251b39fba350432651b18d0e2bec1c183db235e12cc5cf8aa2a35f17740618350a35b01a48ab915aa35708d469351a98ab2455a1a0c3411019469e3c28c26a34b090c8d1c7850e85468611f8364a33f06445074e4381da40d20b0c1611c8546763bd8a56a3371ebc54451998f72282a8cbc8e102d146562558740a3271ebc57751918bb6272c013518f8e1e1c2c2eb518b95d2462c5515187a306461a8c6c7af15f9462e4a18afca3132e7c42a518783be160c18a9185801a00444b051838b06077c18a800ea30323dc45e517f8f5e296a8bec5331f6145ee3d7895ea2f30044006800f003145de3d78ad0a2eb1dec52c51739166011a8b8c11f15dd45be15182a105ce0caa8b6c0690966175a8b5c0f10e5134b61c88d2ca2d31ebc557516785ce0ca28b2d13d15a1458e308901d0bb1458611e8360a2bf0d841af8fa522ad4576122874882bf1b5c0af47d98fb61f628adc0e906bd456632e863aa2af101c20280689cc716ac73151558c92191c0ba91538a5601a28a8c40111f5453e1c48a329f871cc47e18726964f210441f8a8287870f1c1e1833f06820f941f18b26a29b08d41ae4b8591222e128a5c27914d5391e4498bb8989b210c4c98c4d1e9a10a43dd88431c8e2ccc85b4c4d93261eec421886b170e1b145998b0f189a42da8a4c04b0a21451e160800ea28b222c5dc514390aa222c03a5141870629aa226c85b089a214a89fc3d703ae060289ec7af159944ee1fb83f500d144e642d9137880644d62008068a26721542008d5296bf0d745af8362a263130435f8aa8a25f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47660d781b106c53dc639f844d1ee219f425886890baa173c91c91d90f02110491a844909be48cc91852e795121ebc54651d98d0e19f492985cf0d1212c420f91d9244a48d426f923324824a928ecc6870cfa494c2ea873f083e1e14220844900ea2a2454691d9151d48e67b88817101e205422691170d0e1754258873f0ab219443c89239257a47cc9148ced23354b96540810314614af68ab91b8a47348dc929843f061a0c1c17683db257947c655587bd15c13dc639f844d0ab2194420f84950b4e3cbc7c0850709f614043c1878d1ee247c4340868d246648e461c8b9f08a64b8e1ae92e180ea4b7e53f92dda412171291cd25524822a8a8f8d2550ab2107c22091f1035e1a9c91992d724724b6e8ab835ca5af1144229872ea3e3110492a841f23e21a0c919844924734a6c91c51f18ab2107c24a86a7034a47c42fd81db0c9e111c0478d40a59f0894043523b94fe2b1413c8a689ee315647c092cf167a1a04346923f247648dc21f920f011e3dc291fc88b187148ee91b841f092a082421f808f061a0c1c6a082ed0c9e0f6c7e9815b19aa29940a88331247648fc40183c0a5a3171454952cf8ab23e0440b92d10d064b5c9674e1b911e386a96cd227242d4b5e91b920f0c9e3504047843f111e1cbc101845108960d7407b52cf8ab2205c968868300d2194496752d586722dfa967d23724a6107c24a921725aa10fc447872f08a2080c2258365259e2b3c53a910314854b3e967884ea5ab494c186830725a7327c17652d1a4a61564328841f092a1a9c91281af0362485c4278363259f385473f8c8f25320f8453f52cd8b060042965cae715a24b266108afc9bcf0aec6f3800ea58f2a8453d8837109e4b161f08a6499e33b247cd8c530c8610fc67892c38182021270bce17153d48ce96085fb1a82076c91952c18bf6335432752bf891e1d8295ec84f154148de04681d71ee3350432747618ec2193a73ccac3191e2b423b0c1a503ae05fa226c41f0ec211347b88c53079239e42558e9725764af48e9808912de48dc4b052bda576314c5a9915501120af43d3875f0fe94aee440915525030af443f87a68793216c2008403079201a48c3c5510f5539e62268c531ee21d8420f92811cf2077c8e99187094a25844b788312569461e73c81df089a314c9408761083e4a3c3d28583230e004495ccbe9246f20c491b4e79a50211346298f710ec2107c87b8b530c8e39e4044896112de4a3c3c180a1256f1f246d3528191024a02941d0bd06c54a063b0844d1ee22d4c87b843512e53dc674b844d18a63dc42235237801a4ad27b8ce97089a1d844408c530c9235f40bf80631ee21e9c43f8446a3bb0034008897f0dca1b5400c90551f7535f66be800c90f74a3c43d84b49fc743dc4bf808922f216a424a86470c924a3c0bf85050a02067c394928290f7019c7d8444d8ec21cfc91b844d25023f8c429885b0802100c1fc80690aa2477443d84449fc71d84226841f1fc612ac8d992a902fa25bc4af883311024ad65db8960a567490494a52b192c2257c8338952a55f00448bd8be89fc71d84226841f1fc6470495492ad8d524a5a955c86b12c14aa65a9926b0c8d3f8e21a8fe2a503023c18683071a82436c3268087079605d42549280a3a700342bd90da9fc748dc24a843b1fc61ba436a86e5002200345f491791f7641544bf4fe3887648dc5a9926b163e027a226cfe3089a474a953c8130c1e48c2952caf7156a2bc46098ad2a3b31f0c8ec52a3a2ae332a950d20d0b914a7e57a8aef19ca297a94ec84f0cce35d294dd29b253229aa94dc33104f22a249048b7f150d4a665318a7314d2494453851d3a3a648dc223808f1a82107c32386a924a64a5e435929598322bf2949c6a924a6107c9498a8d0e7a2bf2949c86b183104fe09f829aa1872a1c8618a4aa4732a3c19c9238a523168c2c24eef9dde29e2807c453201d4a3e2a8848f09694a3657e8be115dd4a2e3e48a86a5132a2c57d827914e947664348c18a3a73f8c91b873f083e4a2425884b32366056c9078815102e203c94291d90662474a944d253246e1cfc20f84950ed6205440b880f110221d432386491a821544247857102b6483c25a85050f1a1c9c9129217216a4a149438e7f20aa29fc6028a689cff39fc529528795c22b8c92f8a56a50b455c1b15283a3da3eea7f1cfe308814a061768068a4ff2a3457e827914ed452e8a58a80a4fb2ad456990dd15e149ee07180c09e372bec579906715d925c678d89709fc722047f15279957e2adc55289b7157949de8bd896ea4eb48245408c87146149ce54e8a95152226dc54d5237811a350491b5219a43249bc938cdf904f2466a937c075151d2e365c6897ca4db2a748338a9a9fc7192432381d71fc63502935cd41091e0222933d2670c9549a61c18a78a4cf483c2ec5265a41e46ca931caf50fa62bba930ca81150e26dc53e520790d6200c41c8aaf240e2baa92fc2531659497657f8a9ea4b7077c2235259a11e216a92bc1a319a9495692a883d10722a2292aca8f10822bda907c0bd241d494e6f68a8d10822bd2928c3390b522dfa927c0bf0222483c0ac524d80ca019c20c52478e7e491a925c23905d91d863b08e97001e0c34049873f0449476691691d8a493304c56852478622491615f8224a40b10ec21e800ea3834704902524393b6) (ReplayFast.packedGroup 6 0xf3e6bc847287972afc0408ae2813b1dac20f844d0ab210fc04e83cf091e4204856873f094a1e044078cf11fca11146de91c110260f2c8ffc86923971f243e18aea9fcb194492d83db08024704409884f23e533c620f8b3d00d247040ba92ad0c9d21e66588a908e330e5c1af444f8da616121e7c09d087e11342ac83cf0e7e1e047c09117101e32921e7c44d0ab2027439f8f81101e1dac20f87810d0e19f48e08789102649041e5caf1156a2b4c7f28af6813b10fc22685590ca2107c24a809d091e123484090ad0e7e129425583cb167a1a04200885524b600442d1844f113a115c17683cf0c9e1aa437192f7100617142fa8839157d113e67888790b090f2e04e84ab094a1cfc21f9081215a1234247844d0ab2125491c868300d248f48e091cb1036005408b868300d2194420f876b0f0a013c1e5925b00221114369928d0c9e161c38c83cf05da47fc2279221248d4a3636992818ebe161292dc30d060e0bb21e5c651083e0f2c32786a910d617d2923c5f510d21f0c65451cb8da2193c1e783cb05da0c1c40c91cb088948f621a8815102e385a91cc41f0d4e05d432786a919e2470494b5081891e1eac6298b0d079e193c0ef92cc9fcf1a0444e885499e310ec37480109953296c5578eb9148127fe15e87aa8beb2b146478ad288831614008409d887e11342ac8651083e3cbc220867d0baa1a1c88b89ff1fce226439f84b10f0a329494191c1247248f4678843307ea0c9c17683cf057217d4136809d19524a3204ec4770536420409c809d004932a61be92f70d5237e465485faa47b10fc2268559011e491c043817d018217dc63f5239a3824aca7f3c44d08821a1c33e89ff087e194420f8fe7086210cc2588791103248e46b49179230a3eec5f486b510624bda91cd1c1252a4bdc43487c3246f2b3435a8ae29fcf27fc2268441222e19f421f855909621e4440c8fe7224b0af48924fe79fce1114856c1df246d3f9e047808b248e1bc463f80868beb0dac2fa864e99e333c47f384449ee304442fd4cf1888a076c0ef85fa93ff113422086870cfa10fc2ac843b086a10f42588cf10f0a168c40b84e113fe385e91391f299e3110425888150f212dae5688a77220629124ffc09f08931ba43f48b6a88831134797843f0ab212543b585a70e7e141c27d85010f061e3422089ff0d0601a42248ca598a60af43d387ab0a621fd2224c6810d06194420f91c108923c6c90b8e1519e237e44279239183221ac35492d71c2e080c6524e178b9a0d1c069923d147d112634090bd217e4bbc1b192d7113611241d649ff8ab212544ff8e1718a64b1c7b8853121172cfc3d54f7198a6206c2fd81db1979385e328841f1ee22cf42008855113a1164218843308a6206c70b80f902ae17ec94392390d521b8c2e686ff0236428a70bcf1b1c2a385a7b8c41f1e36385432886a71132485c03181af035606c46788e17086203e41948151075611da70bd2390b8a202c1ba4cf1a4da30624ffc55923b242fc353802908a62272441d0ad1679110622685a70f1a1e0c39f843f0ab2125440b844111061a0c9408068910710ec21a832d110627fc59e908b057a0bb24ffc43d086a10ec32886a702ea193c2989205001a45e44bf85a925a11106220868113fd2d66647897e93ff10d496c4449828a1cba220c435083e12542208449167a10045ac44498ca2385c90b92d110161ebc54d8b4314b511062ac91d90d4e21d4014443f889a156439f8f7118a610fc4ff8f2f19e21e043c587891f02013c33e85d50882111c0ed81d1102611240a8923580ea329e5258a63150e2a045188253194d27fe3b089ff03be0042678c44d087e3dc46298cf10cfa496c91a4cf1889a3cbc21f8f7118a6169c27d8783258e33c297fcc8f25e3452c56952c78c7e1e942c187f49e5f173c7975235887e3dc4629873f089a194420f92c7096217542e78687088248d422381db03a2112497f878509be17ec97892cb151a2a3c4ed9240a59733b496552ff809e01d40a88a8d150a2a2c5258a8f14c637f44ed833116862f6454392fb90322a02978ca7924864902963c5a71e5e13ec3c18cf1888e076c2fd881a887f3dc42268883101e10fa441c63f11061e9221fcf710e7e11342ac8651092a205c3b08cf10cfa169c79785010f061e34629841f258e10fc21c92f09f372a2c6768a74887f314c20f843f1c363e6c2988dc122f2440c85152c7a58e10fc8ab92d706b94b1e0e888750e5d33c62268f710ec2314c32892fb0d0e33c496384391f3614c46e08fa119da2fa214cc1510532054a678c44d1ee21d8497d91170baa12c42ac88150f224af443f8cf0a5f7205c7b8873f089a15642d387830f1a4bec62985590ca24bfc21c923f0d4e06943278531001e00347ac8fa11f762fa477d897ea5ff107c24a92f19526385c97852fd870e2d0a97dc87523b23db43534761802a14cc3b04f5394c229e47a98a46a5f32a946588abaa5ef21ac97acab519622ba2979c68300d14bc66478e7ea5274bb48cd4f719ee2077c226873f0ab222049498b3d0882111c61c8b9f08ae0c3417652ef90364afe36891d90d4d477604391dc9ee311347b88015257d48e655f923915894bb66768df8a5d74a5496f914b04f2323c53452e9909e2a345618af914ee291419987eea473419c55e5233993e2bd4577906715f9)) (q (ReplayFast.packedGroup 6 0x1b9c324534f812233c667893478da2206a99bc3db092a12c43c684af22ae48ec03a927f01022a1296cd2610dae4c3432452cf929a09e44ab52618a621b4c32342ad827e451c1729336827f1e9c5ba92cf0fe90246048923f10a6216c5e29347027e4d3440b88730c8e15446a08fd30aba2054682908f014a056c1ed84950ed64b649308a9f153a3e4c1568a7d150e304c54042ad90060ab42d98a94a4c3341454c8f9326a24984420934ea6a32bac8facaaf1ca647d4278534f901a2a7439c82aca5b3141428384b125b14d36324864d0dd2350296cc3db14ca34140d1920f237e082496c53478122214c4399346a6970f149a4c3bf038205aa9a3c09110b6214c32486470346154403482e5268b21c43d3534394fa2a146888a86a6832b845e38aaaa62b299c5378d1114e14b660a88a93153e1fbc51950099596321c51f4e83959a321c5204ce994822dfc51f42d985b21ffa655cabb159229bc5e48a3c85130f141e082f7055d0a1e41b92d88123027404886eb027e2054045808d0e7e12543b590090c9215440b781cd02f2491c03480850f7e1e8c167881710e208948ef824905120a1c3c6847505da12d407883db082a1cb41b080ed19d232ac720cae715de2b446888ab299d32ac45768ce9159d32ae8a78a9912e232ac53e8a87150233a6260875c99573e4c41b8a07109e15345978e3f1c1a2a5454d8a91084235347af429994d629a482a8a6e827f1bac0468d410c8d024604e8299096612c404886d50c92483c853813f164203c44e98e4102fe223c74149d3801a05cc165d30900d104fe36a8647260220544478e1681230a6425884b30e7e02741658b21102a205c6748791012232ac00687eb26124a5c19287a700d217644e98173027d32ae3b5809d0e7e0a6425882cb102e33a440a879101222c8424a81171956192443e92cd1fc7259400c895b1a22254a655d20f02fe17640d1819f1fc6189a048cb21113e390400687eb26124a5c3d388850a7a17640488645027f189c655813f0181390698a809e918f2e2c4bc42cb853212c425985bd0e7e027424a876b24a646cc90785d9102a205c3c886270232443c68292251f2648a48f983831bb6385c1cf82cb0c8e21cc463806902fe0b3c19380a51c8211ba463c1a3118d0b2e3b591f3092a3e4c3c892530e7e02746a0808f059601a40bf82cf064e004c05282cd05da39061ed884f06a21ee40cc8e4085971cfc0d1819f05960a1c2364fe3873e053c14b846c855b0f041e2842108460ab44c089c516250a6614c86d50e7e125440b88150c8e19242a8928f241e141428385010f1a33c4394888f033e0814034817f19aa04640aa82cf014a3f8c90b83a724a60d0c1b183db1526213c3378671241a172400f80d711ae280445751ed801e3eec5f491ed12fd4cfe92f8a50a64f2b8c5968ae085331cfc04e8495102e205414c8b2123ba1414283878d095e33a47f186a910e621f432292cd0f4e2d040069309060601a4998933b1a0a420c06080f91bd607f486b837d264e2b0c99ecc9915a1420e0d69082a64f1aa407c8deb03fa11cc1ed9327157a339c528533b81c64a127f1cb2123ba12bc3248fe310e24b343d3933900d24c2421f533980c605cc99bc087058d4cd641b83c5077e213c0e0816b0a9a239c3dd88aea66738ec50a533195422a4c54c905515294c9e64c8081159148765648667156d3f8e5908817013a22143f5800d001e3f8c5f44ce999d2191a8eed28f10f64c8c0074b418dd247744b74299813a0a6424a88170ed6494c40a873f264e1414283878d095e485c943929d07b64cc46a09301011e1ba41358649241e46fc9428d05059601a40bf8013059a0bb423581511682482490e83e114d10b2e6a0808f00c605cc165822524d54cc61ed86470c9a4a343548873237e4a1499881e3109a1bfa998c47102a20eaa993d28f096a1e44323864d251a01943748873264e10fc8dd83251fb711bc239839f1af10a6640a889f2602205c39f933305321414283878d242e3f6c54e53019a824c0437488849fb7191c326928d0d5246fc1b183a702aa4cc214cd28f096a18848f987910c8e19349468065153a1aa47ed8cd506c60a649985333a4a61dac1ed924d096a1e3490b929d250d4cc66828a9b24ea40fc90e8a92a65f17240cc85c4a65b0414511532b817600e291cd2390e1e214a994c66715c14c9e1c98360a64b05fc8a385830c954a5e991852b259a1e9c15b9296a6471e9418787aaa6431f9c96687a7056e4a5c2ec531f8f924c7639e8a86a637490c43353198fd6382a98bc25d04494c563f59313a59a021a988cad1158629dc5e48a44a61f2a346e48afca12b42540aa839f04114c3604587f5248d4c2e04587f4a6131fac15b87a6a60f05e40425305847e0d72981c89b0e5a073410253018afa350222ec36106c6493422f845d0e614bde03a8a7aa5df2a3c57e8a7913b64b661f083c4a59b451c3d3524782de05e49238068a56701d45468a8f13b6219a956caa3152a2a649218c7aa52f01a416380e5010d4a3632390ad0c99491e7648084a47b483c1b14d058662341291cd1b31f1642b60ec920ea10310945464fe5951a2be45688a45067210946fe8b4e99e314142808726943f0ce421284431b92396480f8a1f170e0f946c68031166111365468aef1d0e2bd221fc00d02fd) (ReplayFast.packedGroup 6 0x443490c8785252a11368e59253089a21a48f3c42523354436932889923ce12cc8ab910d209e4ad48d95265a4ca429a8f3d10d0f0a2a8c8e58a1ea21b20643c84ca9a69e32a285ac6d10c8d32a694a915f251e191a22dc36108b60d8a50fcdc914f511769a7845d1952287a71ad1572219287e50f873f252a49c42599265250911769a78ca9269e12d429d928f143e494c39f84950ed6489494a845d25463e4c69486a90c96056c907836306c242d41ed8e3488bb4a5422e915f8d5234a639e8cc51511117639f934f252a12d42aa928f143e192c907927108ba457c1ca8624943f4d3c39f876b143e32a63c291e6943f4d4c2598d291546494c9aa8495143e161c078857124ce18446545353896a155469492951136494c9aa935324e349c493f53558d522d8a9a9c7270e5a18940a3814d06c14d3e3c1878d2676472c3b58dc921854cee57d933995ee2bc490a8a609d433a8439553218d52219a977c971269d4ace544827914e532a665492ad8f5e2a82951d23b24fe4bac03a8667150948ae5468a850cce29fa900cde324010ab605f82aca3cf397487fd1cb1b9248aa7f2d1e715f53c6e54584251e3539769528afa9c6b0e547f28971253a4d726f1ce35158934a694a8a9d0f864ab2678d31f10cd0ab60468d410f2902fe048873f055a02fc3c187851ad243fc25980f119e234a46f188190ebe1bc43d392cd1cba19226f1c6f51ad203c467885bd0c561d7c3d392cd054e378c682927f251238544638e5d0c921aa4951873d1f424c849b092970e2206cc03452a39a0a28a45478a7925de0f84676818f26b1397699c806926c210fa6f1d2a3250a03bc0bf894d12c225bc32488371bc534a639f8091055a02fc3c28d69013a1e0c87f84b301e233c469488990ebe022c92392b29a531b5c324875f248d33c65af927f25ee287c3548d288bef1b5c32581cd0e5902fe04882ad0e7e027405f879110f612cc09f8cf10bee397444c904f10364ad432485f10bb2069c0348df5064e0e7c23752b5a41e39546bc504fa0d20a542394e5d8bee3974792d3470c91397690790a7103533c62fb8cf11e4a1bc472e85f1001a176499180e5252e01a43d1830905d93c962fb86491cba00340b98f249cbb4d7c9aa4cf1a4c203c49a38a1f9136287c30887268bef4d4c40d40bf817e04fe298904e817f027439f8091055a1e3409f8cf1113212bc95a80bf0de217dc72e800d26461914060936100d24cec06e81a7075641a29b0c2b7261b0c8c1764e5da6be254c4b0894d12c6254419c83871cb94ad6046808b261a1fd4959c9c308e6074c3244cf181224d1c6784de3884a4ad2678d261017f024405f881a827f12c424a8cf1266204fc2988de2827f0244257849509621e34678933126a60ab439f80bf0d5204fc945d26f00ea4a2c959413f86ba0d8c1d680e901be01a404f82b7027d02fe257935309f6141439f86490bf602fc01c935fa28e04fa678c091113633c29add323013d4136298904ca66f2a14981c6b5150142a6986920e9e4b01a415b832105d9287e44d86490e5a067c98142ad8122027424a876b07b60ab485487830f0a35a450f90ff0966455c03a927f251225f44e089fd14fa292c5428a63151e276c2ca907d045e213c6ea8eb911922ff42a68b34943f35a41ed84950c561bd487f85bd0966455c682927f251238544638a1f0c921aa49b085d90e221c3c3088f9307564d647928474a3bb0ba420d4a1f93b60f6c427854d1a0a1bd4315815b1f264d640cc835114f2287c53150ffa51e1e548ee50a9855a024439f84950ed64cdc3c8887b09664c9485486a921fe2a2c39e8afaa1ff1aa48ab83db0c563e4c9b085d921fe1e9c15382e500d2061c9ad931f135249a499acd05151e2bf453c92ef266a02a41a8535ba6be341498d88c726b62a3c57e92ef01524cd287fc6a91a0a1e4c31587bf13ce160c9a986030fea2dd402682ef064a0a6c1be931b118e4d6c5478afd15d229e45238f8d019e2dbc87f88ff05a24cd29b0cd0507b6030c0d6841b05ca1e9c3df935b26bf4c6c934535ba6360d4453c50a9a2ae09bc1ed86470c9214c40ad930d0346483c21f841b0bb20bbc19282cf05ca206c3d386030f7e2dd4026829b06fa34144638f9326be276c427935b10ce2a3c5748ab5215240ea9afca8d15fa420441e83c0a6b7276c427854d26b621a40e4935d0cda1ae462a8fb914162ccc019875ca6bb287c542535b93b62a3c57490a90dee1ffa992d26109be4c9440d535993b6213c2a687bb1e6d4d3e5ee8f36a64b1b442fe925690f74a3c25a887b0f4a1eac991806500264c9404687f4a66f0ab4048850509f64cdc40d86d124ad0ab6048924d055a1d7c3d382e500d2068c32486a91afb2a84694c9db26b510568b183ac855b4934048873f092a1dac6948791096a4d3c1378415249a0f6c40d9353055a039c88783610bb20df42f886491afa068c1778419059e0b943d387bf12e24c3c7c989db1532213c2a6866d1b9e243c9ac935b96c62a8a9acc6f726af0c7c3ff42ada11e3f74156534f882a493493092d9269d4d56043809ea69f0ab440d80e7214d34a6926809111361cfc24a850509f612c4550934f26624d4c92b86e30d520f6c15685f7001a4c8c32280c1035a10649aa82e51a514d56549931b01022ba292bc64924ae17ea9a9c08d261a))) (q (q (ReplayFast.packedGroup 6 0x21ec30085d50cfa31cc409904e93d709e44f5504fa4de4bc403a8a7d14962a1c26082531e5f1f243ae4c73904e0d82300c87b096602443c4878b0f0221f46398f2f0c02487494d85d88c0342a430b8601209d42a62ec8813027e42a4324804f252e1bc40e981dd246a0e8c0ab5297827e42a432486a9018603c444b92d90e6208041018027001a4a5c3df927f13b64bc44338a61156a29e4523804106fe040c0954f2f98e621ec25980910f121e2c3c0873f10fa1dac79792a7253e2bf2953caa324e2466a94dd28d23663504926c08d241d48763c48781254d3cbe4098f2f0c2e413e30792349e5f04fc2ec90a90c9203c4027881f104e3cbc53286f103a607740ab8ca704f22a8a797c13f25b21cc40d3820501c24d7c967896098e721ec25980910e7e31cc1cb92da98e721ec048878110fa31cc66e87951e5d3376991813f19b931ce048887d0e7e1e043c4887b096631cc6a0808d1e5f46cc90788250bb131ce29880f1104a204c40f88270bb2434c1ae80ef215210647e1864905ca279c3d3487b81221e243c0873f10fa3e042d3887b24a61e2494785a70f161e0439f876b1e5e31cc3c4928f0e7e0e5c94683609e5f494c3c4878b0f021dac9268f2f18e7204c94d8c729e5f4a341b1487d901e024205fc0bf157904ee90e8ad0817f4ca457740bb86c60d741ce80f281231dac39f80911e5e02fc34385a709f61e0c3c6813b10fa1a043438651092a02ec937923b00ea292c54387c90b8a35764038a2681771a043468b3d0d0e156432884950052103c44e8d5d250a0d74061839501e602ec2fd86e30dce18fc006932325fe430a6aed31525bd04ee04880bf092a205c09d49b38f9a2cca09dd23f0d0e4c9205fc13b017e02443c185a70cfa17543c285590ca21cfc4d9928500ea49bc53e8a8519621ad497d49b38f0a19449a787850ca22a844ed8c9f16bd04ee40a80bf817e04ec43ecaed15f61f2426fcdc9151504ee05f80911e5e1564328873f013a12543b5813b0b4e1e4434485d5222e19f413782cf113221f44d9832709be0f6c6fa8a8d13d2289457e8aef15ce2acc3e48cb10b2a1ae435d87ff132635726fac9db109d137e827846f073e081c6fa808d1866137c2fd49b393664a2e9a18aa093672a8c921836305ca11343d38c9f0f7e4c3a43ec87d257a39044ed884f25da2a049658a6a90fb39044d98363268504ee79785590ca21cfc24a84fb09621e3443e813b25164afc8ab93550bf606bc05d835d026a03ca945d27f26ce1aa4368928aa6cf17ec07c8d051c2a4d945258ce7150d4d96676936393d629e29aac559250904ee28084fb1e5e1564328889b269e4afc09d85fb035e02ec35380f302621cba9a7d27f2687276c14c413b8a0213ec7978559257e17ec8ec83610d4e0eb409d872e90fb21f496f9311262b4a1406192ff8b9a2b1474d8abc90fb4bfc91d47bd83ee0eaa14cd34f109d02fe04e8091017e0a6425888170baa156439f84950ed61e44328887d257a39043de92ed150233b453552eda62a0f849a147bd9bce213c3fc883714fa2a1c3de8a8093670f6c1728de7109e1efc3d38dec90fb227c88b86511c2e4bb4720935510fa26ca9aac8850f7e0d8c6f3934fa58a29ea976c65107b60b943d5863f110a1efc5508de7909e200441b8a7d150e2f1c54042998ab21cfc24a86a7102e194496f8e7919da476414c40bf81223cbc39f809d092a19f42d3881709f614043c680bf0cfa2b0456785a91c7102fe2ac868300d219f436a8651092a02fc73c934f0e5e4c440fd92df1bce4c04976923d0c9d379e98484491bce45e40068b58a69f19f44479324a68b489c55053258ca24c465498c8f152946c6042809e817f19f436a85590ca212541ed80bf110a1efc99291571c3646c49885325954246c64278c6f900220dc5258a27150d02fe2ac868300d20b941ed8651268a494c42792168123024405f885310b64c9463787852362227490584090aa2495493792b30f864c828d8cc6f0f0a024499280bf10a6216c9a7889523624a3c551925526aa191a637c091264a02fc42d934f18de4d8c2598b9f153d4d8e57d8af3251e191c3548cc4a473225454f4c6f81224c9405f885310b631bc91c935d89662e7c44e5239a69e4a3c25a8065247149969328a950b522a4a932ca99152a2a6c9328a90a473495444e840908be119491c91cb26434c84323523987b62a3c5628a79254a0ccc3f7864d251a191c5238cd50be2054a637c091264a495405f885310b64d3c39f84950ed618ac37a889526ba48e4323851b1a822a8c8e58f9310ce2a746378a9aa6bb4a3c85a90ff25494c969928785012202fc429885b269e4d7444e920b0aa21d7c3d2535d90b6214c44a935d236312cc7e992a3151e29e419991b0a6bb4a3c3d287bf143e2a8a992c091017e216c9a7887b0966214c42d8b9f264a22729acc83d26a73b4c433534f8f1a12bc7e98b9f256b2a8c951ca7b24e309e4532526782063962639caf715e22984129873318e5499635a8c4a98df15744f98c6f0fa61ccc833803504921e840e482fb054e085445f82251296022436580a50982261451152198c22434a886c86719521f4c5778acb157a41545704ca995ea2b345719055157d0f2e1e58af488bb2a743e98a9a855b2b146f185c8817f0ab405f8091013a4d3c22e8ca924ca) (ReplayFast.packedGroup 6 0x443698fb699af0ad49864c7d802209a418b4c73870e29324efc795027e0f2e99180108033006404889df18fa0f2c3238649255220cc6a083cd10220bac04791fc8797006463983ca99872bac57b8aaf159a472c5e343cb8032203c00c89df0d521e041e54c89959a324c5204c7d93be0064048809d10b631f4954912d106531f61dd90db0f2a3224374927718fa003a644c6a9168320441e5d1c10795277e00c809113be2d045a986470c9245540bd83cd05d6203c29880911912098c9af4c898a62021c66187a69683006463989df013a024400c803b0f12335c94785510c8a0f6489d82bd104a3f240d68bca93bf024404e89df11f645524efc019101e027404880190f024b3c66e4019a43a00646448091013a12543b5873f027e277c3c68b4119ae154489b8cd70c8a05347f190fd99ae19140a686a907b20af41618069035a43f491a91d2a1fb254c4b090fd12dd2d065a092d91fc71b9436a92c31fc52d061628db10449277e00c89df10b604fc39f921d1912024404e84950f2212c45a092d9a4d64b3e32283d299af19341e687aa93bf1cfc90e80191912024404e84950f22141428084b1095e44dc09f8b4124d619140a6813f07b20af4161806907ee335c0d481ad11361cc44ef86f1246b07740604b418dd64b0c91a8b40a5871bac0be902d23a548d66f88df3001d4876048801922aa0af404e83d10032024432385310c9205ec8aa82bd0f4e2dd439f8b5307ea42a44b9510d84ba0c5a1d3c5a9142d082619887ee8033024400c8c89013a08241d391e310b610049a38832874f1cfc24a91c1074e1e3428388330d520eec326879502ea01a4259921d248a1b8c369910d1cb9487612e881b0dc6020a419c6470c9215440ba80688a0f1dac15c90a907a209241fa9295239648721d3d1c10e7e1e4425783a70d520f2e4bb9294874f191c3248d4102ea023c034826b2151082604880190e7e322401d809d092a4d3440b817b02ea48d432386e90daa21cc922800f10a636c412e83db0f22141428384b1095e365490b806907ea0f2c10483a71066056494e8caaa46b4d340ba881704161cfc24a876b0aa23504034808f0aba0b3c15c90a923be0f44124826f0f1a0f6c20083f5244a2bfc91490ef066241f40188373046207144798f9316660bfc90eca9b243e2a7200cc09125520eec86d895f1912254c354801912c244963e090b59072219a00cc0912552322424a934d0dd61b940be81750032258c4a9895f1826256c25884af16824176591806899133224048905d0ebe37c282ecc89012241c440a87830f0a013c6b4803b20ba216c42991e307f2100420183a722aa01a4354870f0e2e1b4436b84b323a645e486b897f1926255282ecc89012241c440a8d69013a417435490b50aa219141e983d905ca01a41fb81ad013e077496150b5a1b61e944b0896f0f7e43ea82ecc89012244948aa4263a48a098c0074c8981221cfc82e91b3096605ec0be817500d220543b190a916463222854c2b90449322604492a90d52322282ec7830f0a013c048873f0076125425a928f00ca436c32687950c8e03d4354881510321d8c82e885310b6478c38788950e2e0f341d38159044a25544bf8c930031417640c86a919121b4c94a8fb7998a32a2644d1c10ec649149678c8912bd3c8e1988b7e9b4b3c8c5714d4f8f862bf2310c0690bef0fd4896414d858a0f6201dc091013a00ec0a685590baa445c27fd0bd1b4a4a0a0a6c091007605342e984fe8be30fcc90144ff8e7e12cc941414d813a024401d85d901ce03bc25990bd00d20f441e982bd057205ec7db403b8122027401d85590b4e42f43c1878907a605f490e403b813a02448548bf521b617dc28284ff096a1cfc032806721f217c401d87810f0a1884312832f20ba353c40a889b24ee053439686d325b105360a3814d22c1353e6b4935a8077024404e90a90bee14142f8803b104a18822f8c5f10c8d00ee2fb873f0122027485490db007620b430e8d4e8077027404890a90bee141425a80650e7e019c27f803a86570d8c0a5835c807742d431284e121b643e43c88399221e052401d832b12c6256c4a98019089f304c4af432ba0ba48d4350844f001e0974922403b9a764c8c01d832b05354b6e3338abea5b3003c13182bf0ebe0c5a8f6cae31a7e2b3282ec17b0dae192a2fbc091013a42a439f85f70f02334486d8bf5101e4afc94a91cb153a34cc3d7905c8bef1cfc048809d2152436c5fa91ed0f0612d4032855521f220542fb849521521e0c25a90db0e7e019487c8819266117de39f889b0122436c39385f70da61d8c4b99245a48a003a967c961248a461287cc3f31f6a43e28f6c09117ea027485490db23da4afc94a91cb23824c82965c7af19514afe69d808924d54a9e8e591c110cd48369068d74a4d71e9499187f4a3db024404e90a921b62fd490e84b50aaa12543b5881709c249ac8f69297995249f63d78e40a3db11249918d3b12fe006404285a923d949ae04e90a9246b1b54323521d8e7e1e3425790bd25060f441e987ed057a0ae44b1895112be48544a950a98aa242f439f83d107a64a0c0be87ed057a0ae493549e3811e278a300d28d0bb1024604886012152207c63050a98c0202443c485a718e7207c429487da396372243dd27d1589180604887890f161e0439f887d0ed6)) (q (ReplayFast.packedGroup 6 0x642ac81d30a0e00ec048848f094a0cac3c58015013a1dac32781a502fe01a4353808d039a49ac96d889721d220b45acc47105d211d2220c825103e43a2195c32b003219442838441102e48fc5ac432b8076024400a801908821a3424781d30c9e05fc045808d0d022cf425280170e7e141c2ac8e6d06564994551432b8032156439f803b0122005c24784a508822cf400a868d03a6193c0bf808d011639b40ad8681091a141c96086290656385a736cb9f0f2249ac19390889c2f3414935889d10aa0f6c92a8a7b0782173e2128aa286573f4c19544418076024424780150a0e074c00c85590ca2027424a864f034a05fc03486a7011a022c0e68441102e173c59482e505c22d64447847296b3125498845cf8fe2221444793108a03294c565888d1599110601d8091091e074c3278015003206940bf808b011a15640348507094a123400b873f0ca2027424a879124d60b342208e7926220c9c17683db1be9110692a8559034a1a9c0bf81cd00d2335432885fb0c121c6c8608441064e11cc94283db25d1110694a9255251647849139081246500ee2e7880f0032027401d8b3d22a2027400c803b167a3f1c32185cf088200ec283850109f6006459e840103a61564328809d16960f442c282b516b1110601d8019167a173c340850703a6156404e928f096a168c246864f02f610045a5844107a1343e55d8595154900ee2e7850703a600642ac809d092a343c2828501094a1e3440b803b1c2e39b496586a69cdb1a0c94b80689c2f1944988920122761a0c034888f1c360f441d582e108dd343e2e7850703a600642ac8651092a4a3c3c8864f034a01a44ff881726220a348f98c8f22791c7e8248acc8b9f1cfc28381d30032156404e85cf0f123e04947848d0c9e06940bd806913fe1c7c2008d0e8e3f0694350876b0d4e204c70b913b19ae00442c285870e3e39b418c91f30ffe472c60c52cfa17a02ea2e7c73f0a0e074c00c85590ca202742e78b3d0d1a1a042008855113a335c96f84fb0a024a5c35092cf16b3129424a8c7f16b21e3425285050e7e487481490a8a5bf4a3c25a85a313fe1234350864f0b0a05ec00845cf8032156404e85cf00d24b2e0ba802a8b9f074c00c809d259613ec28092970d42173c967cfb70b09173e04e80192596129494b80630a0e1cfc0e985590ca2125463f85cf1cf2489c66b8b5996b205ec976808496b3003c5ac91788b9f47043c684a50a0a487490b82b90b9d4b2e04e801903a6141c2ac80630d4e4a3c25a879113fe1a847e3817b268a123403185592276417419380110b0a1c7438f8472a4fb094c5285049991e2afa2e7cc9f07a1141e28380190cfa1a1c88b85590ca2027424a876b096212ac40b80910b9e39047e3817d22f60ae41e883db109e41249a88b168b9f445c4ff86430055141e00c867d0d0e445c2e781d3013a12543b5873f096212ac04892970a0e3f1c0be895f243a49f294bcfb713fd110615a8440a43b00f401c85fa9f6f190c7e3487b85ca1eaa0e9c87b1026074a661d13b07a921ee0e9880f10f52d0653e8cb1150921ee00c8b410d0e074c3c086a90f121dac34089e3258e21ec4bb8cc51002330a736c473105211b25a0c1d3003218fc35487811cda279c3d28b409cdb074c3c48781003218fc354867d0da649ac2fad2a710f5074e0e985f50dca027400c86411f6e2cf497d92cf16c21a04354865124aa129440c897725e917d600c8fb70d0217d40e992fb0d52194424a84a5243a20547368ae519622ac2736d297191e39b45645297957e2a9455b8c131579487697d84a500323edc34085f503a61aa42ac8651013a125494b92552596227401492e10f0a4872965c1d300323edc34089e3092a02742ac92fb002e17d494b82cd0e7e2cf43288b9f18720bb4193846925c54a5e320802a96c310045b04fb78bea074c00c86410d521564328809d092a3edc35381b124021b9494a83d31a5148069658e789f6f125400c86510da21b542fa85590d0601a4386870b25f64a5c0e986a9013a12947db92010f0a4bac988832322ae11ca900c87b239648027dbc01903a64bec36a86830dae3eda6bec97710f517d625592fa83a74bec00c863f0d52194424a8b0d1652413499187bf252e4b3c00886eb03a635f424a85f524034b7c87dc83d10cd35f637586a90ca20af459e920121f639e20e9d2fb003218fc991904d00221bac0e9929716521aa404e91170d0e0af417282e1113211cc6be52fb803219042ac809d00560242976c2b907b14b6e94a9227253d4b3e37186e700211fce2c187f2a52f1b4c36b8010a4b34b6c571523d87e60e5c8fec3d1060611ba82ec73f0952335e89d8cd700d1006600c848f20ba191a847d157211e0d8c1ae816f072a03ca847d08f2479417600c848f002a41748fe864d0f2a496290ec45d10f547f600c848f0ed6277c8fe86e50daa205424a84a509564a5a62ecc5d146d47f600c848f20ba277c3548d292529117622e8866a26b2b0486e8acea0bb0064247864d02ea41748fe44a790b6129c89a505d895241728fec019091e277c8fe86e50daa487291ac10321dd487624a84a5095620543b59296a3fb006424789df0c9a05d43ca8fb69fb722647ed4fb7892a1cfc25584a900d24a543548fe31f6e44b61fa8cd69f6f00443718fb69fc7331454e4fb78d52) (ReplayFast.packedGroup 6 0x490c3b58a7d150e1f24434872509962a02392c4c11a0e365a265c21f14c60e0c3c8803b0e4a29fc3a4822704820d4c88b84ca8e4b087c54387c92486298c4348a7b083e11341c18791043e00ec6f08c710e92089c11b8293051e41f41a98cb5129a0f6c0618a31021a11bc23681550e4a2262226c21f08994b6e1c18a66a5b30e0c534495592e646b44aa52b981de4baa955cb0b16dd4a5e1df8edd10d149b61f08333077d48e668192378e6e3ad23cfc54d25dd0946128879ea46719f490c51d3870e292a89ac3e1188d41a69a9883115413cce88b864898fb31f455941d3887a10ec00681d298fb2a943338aaa83a7107c21d843d01423ccc79e81d31eb1220e00782c884cf2acc2608ad0843f0064133821f0e9237841978b3d10b6100c034852b21b64afa197c2eb194a4a5c42d42839106214a10fc21f15f6099c00c8749044e3f6c53c82830482474a141d33b043f099c00c8749043e2bb4141878d046e09045588b3d10a6478c42d840300d20cbc4b18b53231e1aa436891348507087c13380190e923f6c3508791133e31f48f18b3d05d608ec42a8d55113a0a0c4b14c7d8d0248e4429421f84ce00643a48fdb044e087c11b8241167a214c8f1885b07b6100c034832f25f64d1c5a9432f89a6149c3898fa4843f099c00c87491fb61a843c8899f246608ec10f8b3d10a6478c42d889508060cbc034859f0ab6148c63e9068a4671d247ed899f23961a8412382eb10b621546aa8681113a4b6c141c99f048e0bac6aa8b19050610cc2188010a40f023422251d3967a431a87ed20723ee419c91b506987b20c5c0bd800e9fb72fd41228b3c98fb107c9364283848e0b9c4cf809d02f631f2133c0190506474c7ed82671bc22584834904d21fa314c0ef91849fb73f6c82690fd18a6077c93251d39a760b1420e852b0a621e9c11d80690fea05d4629814c9fb73784834896284cf0a0c00c8fdb0e92090c122823d04ce378491986a9209a49ac295863f0c8a42f482e88b907a6474c5f4841f10624aaa919cde120d248cc8aa92bf011202140439049222e14ac1f586a69fb70a0c7ed904d24d614cc87e841f18a6077c00792b8a1fb413493585330c7e14ac87e92d89fb70a0c00c876b1fb620044188aef0f921d6412492339bc241a495f896f0a5614c4162923304493f6e00c82830e92378483492bf1fb614ac29882c5246708ec3d3915500d21fd4629909aa0d305f49708b530c9e3294629852b0a6201a4919800c9fb700646f08089010e4afc4a987f50a561f243d38869057a267c20f915500d2412414881b1035641a44b94de18a66124c3d2858124d5107669d82c5044a14c43d383130fe90a0e94a91c11fb60a0c00c8749244a472c8e08de108394bae88b85dc883b090c11e92e1048a472c20e86490c8e05d4034852725b725444a9893d12bd10769708651083a190c3c891c11036485c42783db07a20b2404391ed899e124a141d1cb23824b6c6f082829fb71aa44bb4c318e92090488b44d38c92191c0ba852700d10a0e91284d30f1a470435080190ed64bac8f68227046e0a3c1418fdb07b20f4418b817d02ea05ec1ed806925f64bd461852fba0fa255a7edd2e11fb61924327855300554bd629386470ca2213a7edc17500d20b241e680870606149c3238493209212dc7ed922715de4bce6678af4a5d7134c00c92e984821d22618caef15ea2acc5f4896f182614b46188ad0a5c719445a352e182fa2d4c7e383d30c9e445c82481b125bf154c35344d389a64b6e35492a689a74b6c00c84d302f61d244cf83d8a5b7472c8e08de089a747b400c879125b6091c009899f07a20f640d1832d00d24b841ed8247043e267c3c886a109a6003c18b846308c2166496f52e1a22e425e2ee90970bad4b7e8e09217253a484a2ccd0492515134e00c876b0b32148c26991171f494b6e4cf91cb23820bac965cde107a12c6658c8088a3db00643a450a587ea36c485447658e4e119439444d3a3961664291855b0eca412425b84d3214a27cc8f68af4a5171cb4284872a813b267c04e8246a5030e548d6523383b648ca932c00d1e6548ce0d780c0a3c316a467f51cf8f4e423e15e9089a092455282ecc531ad5412633f92f29a3334641234fb787ce213a73cc5d70bba03b43134e6d802605f45a980e7083a1a1470bc245250533ae7e39116994f08ac19a824d043920b629680108a0f019c675441d8c9e154c85e840187a60f5c18682c8865b0bac20e432b92ae254c4b1895103a70e1c8e7409d85d60f5200cc03b0f02006440a803a812300440bd864e8033006404e86870d0200ec195809103a6123c32780151032156432884950e7e1e149708029211e2272195c019013a2cf420086870d021a3401d81d30ab21e0c42a85a3251e12d444e864f091a41740bd928100210b3655a903b15d1027600c809d059a445c25580911f6e0064166803b0956024488b873f03a6193c4ff817d0ec642a493b42cd80761e143c1873f03a600642ac8651092a4a3c25a80150c9e0694166881906561d7c586432ba5d6423c98842cd80d227fc40c8e790f5e1c7a01dc32b101e006441686810a0e00ec04884a503a60cac346848f0c9e335440985591e621e2c00a817f01160cb400b81cd011a2cf439f926b059a0bb47e980f524de013c412815110fa329a416c32b101e)))) (q (q (q (ReplayFast.packedGroup 6 0x4f7601d808d2732445c3288dd127b71d241229292a7b34ba43c853d78fd237429c0c4c527014f564478aa088331e9c1728418a7a7065c2e353d1820e316a9e7c43708722fa29e6c32708d94f2e5468ac31b222b429e4d23f153d4f1e4e585dd01d6189a9e2c43d25c202129c9c435272519de1758676887f192439681cd033e10fa96fc47308de0e546bc86490c9e06ac96f47bd87b64ee423987bd08dd4efe12291171cf14ef69de93bf0b5240fa9e1c52300d14f062a9864ea77f29fc93e8e0ca77b4eac52d8809168539fe73f838714a54eee55e927d18b94ee67ac83e11f414ede534866714dd49b641b926ca76b314c9d9c7a705fa1d229d8c5230c8d4ebe4208e30a75b210471753ab957e2b346c88a8893770e1c12983391375345668a8884a6e316cc2da9370a6a328649a88a04a7532cf45fa53a7820e288a9d2c331235d33ae3208cea86df1d6c1b7880ca747496457a53a1905a14da9cfc333235d4e761cf847487d7003c1f5539b9be2021a9ccc649241e17729cbce7d26214e5657790dd1585277e29989dea72710ec21e809ea573018c95c522fa45e01a2086c4390dd6221201cc10d00714e46024839f0c1648829c7c48b19310be63e687f905f22c3a9c6c2bd1aaa2ca44b0538ba51a17729c4c5a926fd4e1e44a896ca70b318c2d085770f49355615e8d54a7070c2c111826ca703130c5aa537f907a38ba9bed1370d16214a9bdc89d10a54c0e9818a98a6f316842884f6d9eda214a9bbc5ed09862c541bb51a99c864db48d492028cf3016c4a2867898b70e0c62d5375858a08920d4c1a703520d7a9b9c67f0b3e1c9a9b8c25716554dbe1c48a46a6db185486943419d260d04595430d861a0f4a9b5c2b507a14da60088fbaa6cf44ec2188472a6cb004c079535f96c620f453d535b950a0ccc5375355900e2d543ad53518136025450684c109ed4d3e89d92ea98cb17342e280d518c94d360fc920ea68f4124396819f0c914d0e88b8f330c8e14ac3f685dca2fb005c8be533b950a33b4537533584660aec1765331873e080c23b4957929a33b44ab53298a5634ea4b2c97f0cce25926b0d2e11ac20032992cd3b1b164c86295913aa62b1f742628756a623445c8aa524b8576492a8f6c53323d948be88b92b901de48ba987c73d15094c360068f3ca5ff3f4c42d52fba2ae11c297ad0bd25d70f4c1e8817524ad3ef641e8fbca547064c382529784a609fa2ccc0690402166292bc2bd00d146b633f855aa2bf00d4019875aa0232cf48aa4ef78a56156a61cc3e91ded178625b80f90bf5117e3388ff9109d11362b3901087bf15ac2f08485098d08160e6819f0409087e2ee86151d7d057622f844d0076457c61c889502ba087c3a48b8124de090411b8b3d1f620796295920a82bb11348af815d0812301c22f933a82bb117c226915f15e22bdc3e08c39112a2ba44f689a914521dac53c821f151e4954937833304de1e3455a85950f620b3416c8ccf165a12fc178831f1212242c5998b2f07be05740f283c103921c0a8afc45f15453c9607385dc9703457c7f3445f889a00ec10f845f0e922e04792823704823ec459e852b24162a7a792ca8b153e250c92b8074970300ec226845f0e92087c5c0823704823ec459e852b10b6214c905889d0a5601a40d18b3d1e492e0601d844d08be1d246f0821f0ed62e048d6925788123f9a8d6c943044e267c70a8d050f4e1eac3df852b0a62482c3fa8651167a1a1c17782cf047648ec0438075014a25f44e089fd150e298c5258a851b3a32cc83e835304a62d0c400819706ee07144f7827097032e04951915f85d608f47e990ff8a563ec27f3c2451e372cf442d445f843e117c78d4b819fce216a22fc45f043e113401d91cb08ca216c2048a1e88cb457459e445f889a087c73291cb00762e04429885b143e119444a840d08be43fa8a9c389145d43fe8af885b0c921e3401d8cd522a6175c2ee8ebf0c0643fa8a9c78d0076365487f864706d6495c314814f05261d225c0d2e91679132e36b8648889b113457e821f151e00ec2658cc115f629e493492aa8997087c2268a8f06722bec5518afd106e2bc44f689a9145218ac3c88a6126760e1c3c98b43084610843dd8b8109961f2c5998f8d216e2ba47c88ac51ecf19c43378c5489972bc41298387151e0ce43b583771686108421189a91452289c6ce875d0e6a12dc265932d15a5132e07c8a8f13da26a45148eff15d23e3459580fb148e0e542654eff8da218142fd4b81951e2bf453083870f762bc419c8b43084226a45148a7926ca0f845b78bdd0f7208ac77f933489bf1eec3dc8749165e08dc120818722a63ec2226c44d15da1f2410f84de899700ec8d6444d889a087c921803b0ed62e04273878d1ece132a8d6c749235a091411e85311f6146b63a4926b048a14ac8d64f67a48639946e4931f10ca1efc19c8de10e921e9c3d29297048a08f415382fd0a560f6c1e3808700d2056c07180c11ece0d7a8bfc7350ead132e5468a871496474c3e48a271012132a732d1cb10fa326a683c38722fd326e5438a4b127a2a225c0c44d0076326a226c21f24861dac22684e70f1a49fc6828e1513d6132e4e089fd150e292c3e48a2704a62ff480f88670e6a0ddc3ae85e70ad62e02226c44d043e132c6829243084a21a47788e6507c24a5a265c21f1a0a) (ReplayFast.packedGroup 6 0x4122311c88f244d137e0ae81cb03e6494c33b879109be00ec637888f110a043431186492516483c225845106bd31be0f9922689bf466c7c8803b102e3854955929909bd19de3c681f30076057440b82290cee475a3dec5810afa124c04446f9811a022c3f8467799821be49144623a2ba4122114ca8714fa2a046098a8883e705740e5822927ae00ec68a87eb03e62fa43a4916710e221fc6198677154107ce0ae8d150fd61efc0e5822927ae07cc01d876b102e21c443f8c6f1a9a30cc3a482cf05c60b9c11d82451652021470a8d0502f2192426f8651109e1ef43114d4d80223e84050800d001e45e479e803700360e1c19c825313762d0c39b842108461d7499683768c47284c63787b9109e385454d92c50c4516663a482fd048a1eac29585989a2b345401d93e29a2b05740e593d700761d243d287a7276614ac29982e313a631f68248648986741240af86468df30e0c955422982ba072c01d92e90f1a412487b82290c8e1924295815f01e201a49a38173111e1be2618c7eb013d1be604f8087046e451c98b42298076023c3f493b283e700ec7c884fd0f21072e0f982290f7e1dac37c879109ce072c9ee921724a64f9c900884f0046152c16f8c9b07ca284c3d788bd12462bac9d58735093914262a98648839708a40f981cb0fe2022c37c87bf00764e642848aef14be24f457a41cb8df21e440f982290f7e0574046857d102e072c90b857d011e023401d92530c9e191c0d286510a0e05fc913884f0652004c1ed874910e221fc96f8246839700ec3b593990c9e1944344815b241e05fc2ed80a50c2a14244d28a2515de2b9c52f8af515a229146678733236e3c2c51186b71e0e04040f381ca8df307cc01d815d0f1a1be440b8c308df308a40f986f90fe20c24187808b0f1a494c01d93990ca2445c9ee91f304824b4a37cc78d03e600ec0ae88170df230c68f98c7d27c91be6046878d00764f649cc462397d627045258a7f1e1644a47fc89568b4b188c8a441f383e61e34114815d0fd61fa43df876b0b4a26944f48a2515de2a345f48a5f036a3c2c40b887110fe2b4468a8339070e094c5a18eb50eba10842628d028b4b1be40f9878d045205743f587e90f7e00ec3b5881710e221fc6378c310e920bf48b38b290f5614ac2d2823d048a0214034817901c6192406081b1021630cc1d6835e8b4b38542d2922b25564eda683c5070c9131c687b850722f930c67d080a10022003c8bc800d1f76006c79e8037005a281c3dd8f0b0f720ce41c38a2712af3ad445e46f983e61e34114815d0fd61fa43df876b102e1be456889a513d228945778a8d15ce2fa452f81b50672094c1c38cb306ee383440381050842353237cc15d007608a43f487eb03e61e343df887110fe31bc3a482fd0f5614ac8b386f9048a48ba37cc5a50ca2087e78a821f0c91169614c87bd109d137e54092ab14d507ce01d879109fa1dac137822927ba3bdc01d815d0fd21fac3c884fd27ba138c4d3876b0f7e137c2d28749048608dc04281790c92194414c815d087200ec3c892e90ed6379c1ed8c710e9208dc1478fb108da14ac0f980688b4b33044ab44df906e137c0da8fa089fb4ba49a144df900220dc7df897d13822a1c4fe8a7d0b2a1ffc3ab875905e2137c37c4229986208a427e878d242d13f66188ab304522bd457793dd249108a601d85a50f2213f461885a514be0e1c5778253151a0ce45738a2513d226943b58ac327ba2d0c5688423084216a41bb81051a9a2e0c3ad880d1e3a288c1de8d07043a08a47524d4d8e6a1cdc4528a231a9a17a2683c253070e0ce41bb81050842108c40090c5077a288c2f38ca721a113f691684fd27311696618803b0ed609bc3c68dd10b4a4f742718d071def2acc5778ad109822b9c2ca8a2513d226945619053020e040c0828e4109ee4e5424b80430d662c54459875b0e6e2caa683d22d0c923bdc9cc4c318ed630c49ef878d276a494c64d93dd250e4cfc94e8a0724024ef41f180230a96341c1d887af15d628744f08a5b159a4eac91b88bca67f4a1c05f93a30cce4cfa9dece7f1936341c19c93bd023d326e64d8a870f822a229dac15d27be1e349ee8dd100764ed49f486510c8e192487b852b2766022c4e953e9a7d2213c1ed87a50f4e4ecc3a4852b0a660adc160808b133e274c034808701c60d7c060839502294fa663788371f7e4fa44e08a8713fa2a047838d98a76b057401d93b4a7d7056c1e353e9900a20dc5438a4b23a62d0a9efd3df18621e449ee8c7d00764f9263ecc7d027602fc4db93a2a7cf1ebc9d153e58e92090c94953df807605746e893dd09c6269c6188791276a33049ef8439086e255a9efc15d007630c49da93df27c7022c9d953df80761e440ae8dd127ba138c4d38cc112ae4f7c9f0c6470c9214ac4e9d2cd13a6021a9efc791064a00ec8e186a7035606c4638846c92af003c006896512ad4ed644f93b511094f7640b815c986300ec61893dd273248b428453dd807613f42848f150c92191c2ee861502de05e475f915d00d2149c3a4823d0109142632893db222d13f69168f150c92142427e8ef6a45b445c3a482e30f4d30c60ae93dd102e00ec3b587910b4a138c61893511cf219249cc8d0502b606d477b9229245a0e0c95589c1150e29f45408d990e493bde4d88ef7248d4f6601d93d9222d)) (q (ReplayFast.packedGroup 6 0x1b6c8da4ec5811e3b12860c5d52181490e42f9242a16307348585093891e424a9facb2f18aa2c3c12a8b2a97c70e7c5f153f38b52312437e87050d6e07aa9f8c54b09394fbe4aa8a9e84ab1f3412a8758a7db1f2c587531b90ce1d3c89447d78fae096490f52f78d6a4492827c0a9051125564aa902b209e4bdc09e93b4a5ef413c4aa813d27d6203c4aa8f31027a4bda765cf311d9629ea97bd31b25ed4e269c48a94a7d72e043a153db9e622a8a98dc7410e8612bc1208b3d12ad413e4098955101e4c6c4498891209e2a8a832c4b720c94f661228742a63725544298955027a1a2c60f4dab9b562ada4aac81312a931f63b78771149d2d269648243054a0a84192826c92ab04f49ec8b49072e255444b8e5b105e186463e91570cfe4f6a63ec35d06be091495a8c7c92ab203c4aa8aef15fa47e499f931a92ab203c4aa8acb15a61f246e48a80a7d31dc452b495592aa4fa498f8a84a7d325549f4931f15c14fa674d8954a7c7203c5628c7198e22ada635c5b518d54b2611e87429c431d4c1bd4c71a7c629fa4aac13d27b22d241cb880f13b62bc45478ae91bc62b143338c192592291c7108c711bea0f6c1af835d0e82037c122823d095e2552710cac515d2199c51489a923de2ad435b85951c414b2619c8a2913da26a4333880d19023e3439a8737018e2caa22bc457054502fe05f8cec96934f6409e92c91cb62d245468ad114ee29141c08103101e396457e4b49827a396c6828b49156e2a045358a3907c244525a4c13d1cb6225c40793e716922a1c5318a310702040c9b18a7d0c3220bc1d08a4b27bb094c87753638b5233ea5a4d363027a396c4ed8d0527ba10945a48f43147d4f7672d8d7f27b94f9e5628a691dee440c51b52c9a7ce2a345738ad1101e4b229f3c80f27ce2a14540931f151d4f9e40793e7027629ac89a8ad2a7cf203c9f38ae1263e2bc29f3c80f13b63d0c9ef531f8d6a4c7c69f53e398422aea9efcae9158a3bec53c53dd958a29e45e48a46a7b74edc32353bd8c3a4ef29ecc80f279329ec7658aa2a77b0e9441753b7a51e1d02710c705140e1eec0f587b91c414ed63a18741251e4eae991939585fa1eaa72dc8970c3a396a9bcc38114654d1e57e938915a14c0e1758068a56b02f40d080f2a3e70d7c0a3920f03ae11c259bc80b03532cdc1af413d827a203c09e81a9205606a409e8f6d9e621e2c97b881f1ed9413e8e58fe31b924c0a6f0cf3115352d0655f8acd1c4a2b8a0d4c13d101e2d040d48a7116822bc4543813d0f1609e20d4cb4115de06a408f4b41827a203c09e8813027a1e2c3c4803b23e61dac5a092c5209d2d0609e878b23e649fc8f9813d0f161e240278b411bc243a495a4de19a0a4de46f09347247537866f08a7ca6f3298c4f58a78a1d3225c30e8203074643a404690d6a68f0f847a9c2791ea52d06937807525e22a1491586b516814d0e452890b063d0c46188826ca67f1f2457e530b811a4c2a96fc03d01124de2969d1cb0f822bda962c67d0c1e175a8f9c13d101e47ca94ec23d0e9147ce8f98813027947ce0d4813d0f1247cc0d4813d007636943c4881f104a4574824864725331c9c924c5710a9e03c26d2d253252a1ebc6d28acc835304f440981a89bc32a049048cfb146106a609e878b0f12013c01d8827104a37848ae8749047a3ec4298852b249201a404580870352038c0b990d7022a0302924c7f5276548be17382e906c546de295867f0c8d45260c380689c0b381452950d18cfa183c00c85d69def109453f46f98df204320e5c37f14e904f60e5813d15e63bdc9114fbb82060e141bb4ef783964f240ae459984820bb209ec1cb02ba4f240e5803b02ba04f487b8b210c92191c29585990fd649940bc816f21a116660ae813d0c8e14ac3248b2121ee072c77b413d9f76072c57c803b1516057409e87eb22921e4452e8817236e223c2cc874914ea089c900c37f16dd46de5458af90fd21fac932843914ba46dc3288c790a0e31c480184e50b4a07dc7cd839510e211d28dbd1170e92089c17582e7048a29d45b7837d071611b40fb8a42827b3eec01d81cb02ba470c91691490f224f749eb91b724ca270c21c810d111e31e43538c71036206ac0d284e508da07842d2813d028214428dbd22d2386194421b8885111e31e43538c71036206bc27285a5236e0e541af51b79f362be28a4c1cb0076194457c8cc11f3543464b18de700d13eee0e58a9e9e7b43dc98386489def491c4e992649d6b10dc21c92649bcf08ec3a44dd18bba2f4e5e9885a9a9b216c3a482eb0825137e5668b4f1481072e0ae81cb09be4f746a6923f0ed62a6c526925f1539353691f878d24e53456343939898df1f045654b4b811a0054296817f0c9d19de1a78a6489bf072c26f803b0e922e044cf87ab0a5619dc4abc85b0c920bac0d180688cef072c26f815d00761d245c0899f0f4e2cf41758b4a89bf072c0ae803b25d248fc3a48b3d0486216c20981a30c910ec615393ea83e7470c97f41cb83e619dc90b815d0cee1e4426f81cb03e63e44913888f102e466c37c87bf24a600ec3b587bb1426140463786470c924a2c2be819f040605fc6fe801512e214dc29d83b10f5e2bac4f08a5b157e4eac78586711012255a1d8c50114261eec9de884f0f5e0ec41f28aeb13c2296c9d588bd1e163ad2637c65127b6) (ReplayFast.packedGroup 6 0x1d0c12092c7227601a4975905d02ea10cc5f48531209a193aa1dd3a9282a45e28fdc24323f5337e66f8372a8732d4c269895ea86f0cf44545435a39621b2a0bc10719314ea6816800f240a505a6aac3ff275235548a88087010a1112a19c23d26e9100685e806902ea1002a18d0bd217e0d7c12292b5080150be86d8960a85b48c451652c78a564c8c9358cdd258e1484327817d257d50ae85e90bf06be091407480689fb73f6ca14c74900321d0a197c32f1529509e32183d4a83f1dbc81d432f865e2a6aa0ccb6d09914bc6a0f8ae6865f0cbc4078ed315450cbe549881d08ba2a641978aa11a7e203c551432f953250645518cd30d6a2a7497894190f121d0c3a084af065e44dc78d54259f8e0b22a11c4c322fd508608290eea83f1ebc571902d27ae4e6c9b4541d82ea0f62a0dc66903d307a437f5419910e0a0a9cdc43d282d40b69cd817d2059505e0bd814d282b022c37593c5012314cc048539b8fd60b0c9cd85330f59504e43394118f7e37c2815c6192055503e23b830708e14cb6083932ca7f3255436a86a914f220f47788866a7cf29ec4aa86a90e7a255436a8aa29b4b1e2c5d34d91906e20f457e445d88ba364457d8a8b1fca1cf26c8cda508ba2b3c545923f15da364457c8ac115ca4f9c354813d19f14f9e4f28a2113421cdc39a85a90bd604145958f8c9b232b04545923f15f220dc6c8531f84864b2498f53e397024fac01d87489b4b117454f41f39b4a07ca9bfcb3d0c914c7e15282a1060a09b26d2c63f26322cf222ecda508b94c761ae8245250143ee7788d3e9b4b25543548da5101e3db698e8af09b4b3cc44078da5281e2a026d2cf31101e25543548da515fa4cfc87d4da5901e25543548da50e7a2b4a6d2c80f12aa279c79889e30d524f8c7b6803b276636927b6c837197216a4574866721c5117622e8a9a991306fc221445d99121ccc40089550d520b544078a65263e3db49f5845d15ed4c7e54a8a9915464c7c5504c8994f60b544aa8a93101e299464486a91eda4fac92a935315454a6e06f8d8112a1497e9188a4c8c3f187c815c789105d37865aa8b2c99132a8441b8d9115290b5694d80bf15da2a2c16a86d51d362bea16ac0bf15162bb4560929b19121ccc57982d51bc2278c9fc904d24d64b1c0f24de195ca0d0c91f8af90cce3e6a644c0bf15ca2a2c5608acf0b52497c16aca9f017f4a6c35480bf0daa378440082d528222a1a16ac6d50da61aa48158f3105aa2bc45778c8904f21ebc575926b251e1e2c3a04c89a7ce2bc216ac3430e660b549bf93e704f21e2c72d8c89276e49aa9f3c8970c3209e49efc3a10f1e20ba9bfc34305aa225c569934721ba2ad29acc2030c3a435a9a3c6190f120a62815ca9b0d521b544008cb91545378694d80bf0daa378455e8acb0b522a1c9bf8af09bc34a6c05f86d50d5237845478a7b1e62490c65c4de1817e40ac6f052f1a1ba2a426f0c333253602fc36a86a906864d6416a8de115a22bf42d4883d10193d4e0818a349bc320dc1a186d70da61b54354935905aa37847a9878b25e1378641b88971cb637841d0882f0e2218640268f5322f20c9423a809305453d4e19991289bc30f8419983431ea50b5655b923b0f16396c9f3429985aa20ba05fd29b268e0a646f08299150e02fc577429990021aa440782991e624f7ca08ccb9151d4f7e400880f06861aa4a088cb927bd5046400940d95fa4cfc43353898e863b2e17e87a68533203c14c8ecb15450a665498aa1153220041a1866705314d1e9a38a9b157a2a1c5708efb1e622bba9a3d29b0d524e244079347150250345695347901e4d1c798940f950a2a3c3e48d3f15194d1ea07880f1e6216a49a38efb26fe2ba2a07c80f0d5229fc562940d907a32e2a05cc51148d50266438a46a80b00340089404a71329ec549880f27114d669ac8aa2a7134e245515407801a0044007895aa80b003c4bf54038f822afaa00c5b310194ff687793ef8ea617b294dc95515da4a6c9f7940115161ccc4a18af915e620049fe8f4315f54ff6545834327fa0f841998ac1222a290aa00d3ef25364e1c4aa8a8b06662b3c56085a915f220dc40653ff864e09045f153fd8406223c7cd865127ae1cac396861b236e03c20fcc61b03f21caa9fdc4af00d14a6e4aa8ac115162bb409e834325361ccc57993ef27f248fc3a193b500ea1d042578241167a482a9fccae515f2199c1f08801109d4a6e4aa8ac115164a6c9f752df81aa19a42e3529b95ca2b3c2d4925f9df62be491f937f15f522ee06a85c68fb71f6c45d51fd8f0247f285bc7bb216d1c963b98724a12b012484a4185802606126e8c4651ba134b63bf8d2ca49f1bd403952318ee2497a81bc5ab206d399e19b8e66a39b0dd4083810523993d9671d8f6481973b9c06543c3906e0f0a8fec789246142de41b90b693771dd44dd4d6182fa358284ac615212924c601a8930a3e70e548f9512f804a4b7a0c2d12f030931de3638c76a1e710c48fe41d583aa493a82fc25321e51dde3bb905e80070d0c00142558e6e095291ec431247913fe03384fea2b3175494d4bb390762eca81bc83522b1322e3298c8a9ccf16bc81b4e3d9c7a399a9cdc7eb27354b4e3a692d2a5874b0c5a94ca78e6e329a143c333050d1d863b090f6980b20dc6024c85871a32129fbc6870bad113629f844ca36b))) (q (q (ReplayFast.packedGroup 6 0x222463052c795ce32c455952bf887633aa191c3f5064611b2872d0e50bad336e0fb8cdaa56344ec1e852af95c64aa66588aaea4c700540be93c5022a2d4c922c5d101813f3e7e79212a47b1ba43758010a2e731ac8b9520da41a40b49eb8f58a44306ac2ec520d811a5052190c2b706420c5a903c0e10bb5420e006800f255d009e8418026a2df43fc260880718bd43fe2608ef499df14cc67750918fce1eb25a5c64f0c8e06945a54fc990622a8a6bed42507b1350e5698a792206291a67bcc5d156d3376562940b15a533463e18aae92e705f44b98b5298ff0ae41eb4b1b811e481a4b9d3c118fd220e5538aab19a62aba22bcd6500d1017e449805e883b023c046882d0c8d10063e18abe874b2c6c574432f96a6191c954803d004a318c28942b38d1644dc59e82bd08390a9640880f684bb216c0d3c4af226d03de40780f6823f4d3c089c0670cfe455207bc813017f0cbc40e811f01ee02fc9f381a7112e097207bc32f01ee225c08f811304bb0e5c8154113865e03dc08f8113086210cc20f88970c323cc4815825d0da6461405092b717d109762188433083e4b5c807859d12e60044007800d2561044e19780f7112e047c30c93df0f12396c025845702261b4c36b90cd0b3e1c5489d847307a20c0c17088828227186444b878927be4dcc89d874107a2129415940f781ee0974089811f0f120a92089c113065d097607b811f0f120974152c7430e8208f412284af0801097696392f48227314c08940f7865e5114550922701ee314c19780f7022711146529049289103de07b832f288a047c3c483a481ef0a9408f87890226022c08a825d02fa030407b830c84bb022c0478d81010e097411b92448227047c19782a5288a1e24089809f0da64b8438bcc2703eb2c6425280888227511436b817b25c2044c0f081f51f910a96197811f054a1e24a2283a5874a1d0c4cf83d0874b1d0c4cf941d06590a963c4832f0c3201249de83a511220a9404590d70e2e4b8408b9220854b45bc13682371b62424415247f7811a02443fb4955a092134a2fac02b0c910e6e5a982bf056a134c043411f823e0cbc40e80bf27ce069c1cb889712aa1b5c36986a919a2013467b839b0bea49546be45f583a217d4629846f0612270e18187a68beb111c3fa89c308dd07468ab840521fd069e9fc8a62823f0cbc08f86d30dae074444b81a70e1a19fc3408683209217d40068be922f25014050918512e63344a1892cf106216a495f45f586464d9a0d3c32f03a2225c02f811f0d52069c2fa4cd19cb60e8c101861d21ae1e2c027485787464d620d3c32f03a2225c963913b10ae33441cb8baf247a09148b3835f00d2069c23b485783a2047c963913b065e1b5c3698cdd269e4a3c322843107ae003c15e8b44888308040d941d1865e07443409049023e18fc4ff934483a30cbc0e89345065e047c36b92c719ba4a3c322844083a322449be8856823f350c19781d1112e5114931867f209250c402790e9241a047ca18c3a10f160c9c1208e5b009a0a92931c647251e1d044129298a41b0e5c67b9430823f498c90691c124c6047c578936395ee3c8c53c411f823e4afe8e58c7d24524afc55b921b178e2a9295fc33116fe2b3455793631481498e5778afd15ea498c399944ca22b0cc488a4d43865e074444b92c712e643dc25a92bf0a6203c46a18726a57f43dc5a992be92e74b1c82482bd194a27fc3218cc283a30cbca2281d112e64d12967c245259d25cea2592c7065e4b8497592f528a225cc0a68175065a3e02a28c53321ee513e4ff9048a89b2b44559876f178d1106220944b98a61112220c14d25ea3f1c5a241d1865e02340bd86490c9e19fc015928f03a211043a0544982f6132a048c09102f64b840a680848123022c0468090a88f09141b1544591220a0a197c813065d510e629846ca88326744f08a1d166150fe53b833114ee2914a1ec3811969509e25a8740861b0c341eb531f81a604ba94ac5ad1a361732909c5170a2a15542d0513d835a216a1cdc78b07364c7a63ecc7d14b21df455640f7835a03da845cb11167936e6175905c883b509c4ff432f901e1074197881d08ba3cc4568913d258e4d3c219843122f214c4826908a883b203c197841d072e207422e83f306be33441228f311b720fcc96392eb00d21fb420f8433086206bc8f78be9230a4da44188bd8a3df14c43264e839d064bdca04441d901e0cbc798841d1b7336e41978f3124262b9a6dcd1c1252a472c63d441d901e0cbc7988db9065e207422e92c722763cc420e8af115de20c4920841f25d51076197881d08ba4b1c89d92eb083a107c8f78a7914c20cc41bf8b42a3df107ca1f924088af4b1c9a7441da87a207422e832f1e621074963913b25d610cc218826d288229e45748457230a1aa48f75441a87e50f46d6832f1e62207422e8cb90d524b1c89d92eb086610c49b491ef8a6247baa1fd43d103a1174197883114f250fc5308253106229e4530837f100a4b1c89d92eb083e0dcaa1fc81d08ba50fc20ec237083950fe40e845d065e20c47df8f31258e44ec975843308624614136853108ae1aa48f7c6470c9e05d4353445787421e2c33391ef18a2291c30f804908ad50f61978f3115fa47e499f8867065e3cc499f943f287a297aa1fc80104a61dc43ac543d865e3cc440e845d0f16) (ReplayFast.packedGroup 6 0x345425989570e850c16407845115621b545728595102a2bb43b780271a9640b454586e5159e1304182914515f228844d085bd09e2158c24a8a750fe239e22b1c8370666127c2ca8ced0cda19ac3b784c109e21eec782449f8e6a5002228c6e5102a1bac37486a9093e1db49a88451247a0034a03800f22f23d7c00d84c11ab6312c0f7856288a3231c01384510b1e1fc688b863f2631163e3728305004e40b43f5880f0daa1bac3748e79161a4b344ad80e70bb2189c0e8920288a31aa437286d5101e0c1424f82ef004e40b49ac87eb118e20544db87f10eda2df49a8849508a226344e88ac90b1e281c2ca87bb0e0613c427c8b2f097e22d45878ee10376010c1378e7e88a31db422849b78eda2a1454084c10b2a32c42788651092a39e2463c6e50daa127c3b683050dd61ba43548027136e4d64463923d26d23e840069407001e45e45f4858f140e00dc00d802d1ab6312c0f78bad1ebd231e01387eb05de0c1437286d5093e26dc9ac86eb0dd21aa440a862b26a22df446389851556299c53e8f8d140e0f841998ced106e238432889df259a256c05287a718630a9c9a548c78d521b9436a8305093e009c4db935905de20543f58c31245a231a618d35116fa30c424a8451131a27445648a6b0b1e281c2ca87bb0e0613c459784bf161e06ec0db8c04918f009c40a86e50dd2138c4d386d5101e1fac37592cd118d30c6542897d13822a042c784c11ab63d6c62581ef033a2eb62ca87cb100e16d438187bb03724fd25bec9e915ce2acc5688f5f0982356c0ce85950f9613dc38181b90242283a4dbc6d50dd61ba437286a9205a48f49b4800d280e003c8bc802d0ee613046ad81030b2a041c7ad87cb0f9a06747a8449f860a203c37286d5102a1bac37486a9004e16f45568acb15c2028465887790b2a0bbc81687eb0ca24d645438aef106e34ac33587bb03de1c0c24f8e79092a13c425e8a0b037606e40db85eb109a202c1e0449f9332286445e892315de20dc53891d50666127c27887a7097a0a9c50581bb077d268e3b98775174e293a463c08721ca1772182c80f060a2a7a3f8ce79222e18fc70545638f964d52182c6d50d522a442b186d50dca203c1828e79092a205454d8a910ee61aa49a88a99152a2e5c0a343058daa1aa454883050fe2158e3288cb115310c163728815004e158c54d8a910d52125418247f1901e1b9436a87f10c4e175a3f8c027102a1b9437484e3134e1bac2b1938b0a5630c42ee80e101d601a476493092361158e37586e9205a027a228d35116fa051a182c77326a22bfc68288c7152a051e3b984c11ab607bc62584f11eb602cc08388070ac6268a013c817028e4b3c4078027244908a63088ecc804f051c18289b7111e19f432392cf17421bd440a85bd0c561be40138bad241e184411493990aa24c046a091570ae20d7c228872c8453475c11487f1143a29cc1c183e120fa0b743dc92ef25251fc68eb91930eda08a4949935124520e0c1f0907d1bb62f7416e87b51e6d009e447867d0c8e2e8421a817d110a4c042be87f10bae17741cd83090c220f441f98026975b19f475891590bad081639686110409051e0a3880f244a051c310c80f26b22a7a0a3c817028d137e1938bac828f188440a830509be04f40a393d9222d20b61228ed88c43051c343881509be194494991d689bf203c0a38685222e2054310843507ea137c27f83d10baa0b8c71a87910e95137e4078815060a051c88b86210d0e10d4970865107ea0ebc8eb8df909be1d0425585f724ed137e1c183310ed61e44193882d0f5e2b8c72984df0e0a0e7c6e2482da6a21ebc57589e1159a2abc5718f071b321c92310c1470d0e4d120a3c817028e0c14324815b0c8e205440789b726b21884416849522b215442ec86271c82455c9014e41a4a63902416c815060a191c3248147136e4d641918621886a2d4c0ba817b105a49dc00785230c410c8e09e874082971db496b4147902e0c14323808f1a82022c9cc83050c8e023c6a0880f1cf247749ac84370c9220544b9839b0bba175c3a08ebf0f22052c0a383250646134c93b8ec12219477640b89b7902a49ca440c0ed06c90afe00782bf240a0f42182c80f0daa205435483050ca2445c342868711024b1c9a289b722b24a4c727d157288d26de3a093e50f2122061828641222e1ba4440920525d9220640a86e50dd2138c182863f1c9e1a1c3759277257e0032182c80f0dca1b5440a8305136e494c9128881092a456425991b30bb2056c313887324e64774720ce41045147768ab91f29c830ce48ee91711c821db44eb87c123e939068b8876d1c821ebc1e08acd0e4a2aba8eed1d50eda39041f08df8a3ab29c41f08aee9103203c40a86e50daa26dc1828e790bba175c3138147029603ac439888124e611c48ee8474936f203c372881523aa2ac45678af3136e2bb28eac6e5247e20548ea52d78ef22ab2182c815101e4d9c912830500760eec25584b32366436c0ba806924ee113e11d8742860b203c40a86e50daa220443985dd0bae189c070814b028e1ba427186eb24e611c423a83db060a003c22743059cf24b5c1818305044a089c83e9228889f1bac37486e5247a02842279178a5af17742eb862701c24b5c043536790e631829acc88b18c1113e2279406a5af124c322852719860ad49e38068a59f)) (q (ReplayFast.packedGroup 6 0x457403442cb83ce174437586e9004e203c2eb86150596352c5f48fa11eb2428c9dc83330a6d1d163c687448597074c3f581e70bba4a3429585330dd61ba416593128bcb0e0c8a942cb81ca0b2a0f3c5d10dd61ba437286a903a6203c81693a91a9648f4006917926d200dc00d881503ce445c31f89fe83cf074c81680a12752009c2f2920d26da079c1c490a28bcb074c81680a1004e0e0c0f3c5d70bba185406190a3190e37fc83985b5090a179426281e7162917460e98687202e1744946852b25fe451489e8d4c8ba321cc14141d383a60c167c8802683a7009c2588305004e074c72883228b1f090414e432f873e2e620e9c305101e074c736889f181a134c197922489a7009c25891170d0a09141fd858f0c4226c494182bf00221744897432f860a074c01384b1113e39b432386490bba05ec197806707f618844d893a0865f05ec3f68523253a134ca1c808712a60cbc39987c10f1a289c986462188764daa1cdc39b2071074e1828027101e12c43108687244a009c25881d30bb6030c182862112c637e41c183311a6d2c66008912e83a70c1444f8027096218843439117101e2c644d88b070e921e344cf82eb03a60f4258cc0270bfe185400992629363023c01384b116321d0411d82b923d1258e44f8687222e009c2588af515de1ccc3e0894712b7289c52f49478482406244fc8e3004d18863248b5302ea425a2c7c43d02f63f1a2b1c88507a20fd444f44fda0fa29da182c80f060a2bcc3109222860b009c2588305222e457427e83050d0e194401386e511c62c1c3c692532526163c57a44fd860a1a1c37586e9257e420a182c02709621b9478a8615060a13f42b188150e82494c3c68dfd128e2b345448aeb1482296c19c8fd0928f1ebc2c7cad115de297c54687331375158e18286eb004e3c5430a84b12572081c79286e9102a158c21a83f3175e0afc1e8858f247a02843cfd30d242a257a2c7c30310e611ca2b1c305268a13f601384b11ba10c1601384b10bba030c78a86150dca3afc326851b26ce205418284fd14e62bd45448a4106660f8429bc38f235d13f692984fd0a6e1ccc68287c10f421ebc5688a77148a2a341c183b3169d14de8ea8a86860b009c25885dd1e2a185475f864d060a4d9c061830d07b613f68e8838319210c1637586e9004e48f400683050a6d138684f885a88a3079c7014449892237a2195c5490a861bf2182c065095a425a0a3c4370fd62212013c80f028e256c5458815060a04f4013832b0892445c3438af90e86089c122824114ea480452e4449a1ee191c324852b02de05e4034844f12c50cae01393d7004e203c0a3881524ca205c27189b10b1e2054182895b027a009c407814724ca1fac46289d30c9107469cd9264828f009c18281470cfa43dc5d0881503a20cac09e84490cfa0cac01383050c8e14ac87b8b21174211443f589d288a3009c33e8b21060a191c29580f121ee0034007843f111e46c2195c027060a191c29592bb25e907460138305028e19f487b8ba1102a074409e832b089330cc0bc8b228657205418281d1027a009c0a3867d16424b3c5d0920f1d62184419587eb17d23e847ac90a30e860e3c1138b6e8657051c182867d0c8e07445d0920f1d6218448538815027a4b3c0138b210a5643dc37a85bd0c560cac68a876d26a2274c7d08f5921461eec676838f0f3d0cae4e98be883a3203c1828147259e009c33e90f716422e8440a9311205a4b0c0bd93a9057a0284a03803700361e9c40b876d0f7e45e42608f5b1ada1d74a11872516aa0cac2b08d6709f9051e40b881508a2051c5f68c7c828f11444078027060a138440a813d0ac611245d68b4b036a217c9a88d83028e26144e48aa7155629f47c683391522164451a9203259207422c8c10307123ebc88241478c56051c24a93bf0e8d051e9a88dc5028e38fc5cb85951f1a13c426084bf166610845d38e7e828f0ce43dd883726a226544ec8ac923e2051c2b085910d9a25244a78947165e22c485b83e5031e10841e04dc5950a34445404d83902a4d4401383050ac611442708449175a2d2c0da813d13322ab45708a87159616545038f8d0f7637143df8ba70ffe360c52c87b9097a0c6c5054dc5950e2b844ee81b515360ce44629157240628fc08183891f5e2ccc25e8fcc975b009c182845109c2205409e93eb15de1db470544e188a2158c013830526220fec03392eb087a10d49eb809e88a3205c4ad8451102a0c1409e856310be11245a58dc50eda382c2708a6714fa0f845d644e18eda06d409e85bd0c5613843b693511c6a281c3dd8b971f1a1ee44a38b2f11da16546c18743098212fc1138a6b0d9e2dbc381838f03d538d64ca935b14de4cec42687b90f761d0c79b822703320d52270ca8509c22a02705cae7156613845684dc5902a0c144ad8451027a34525a5c13d0142501c9b491790eda138626085951b0511261828027102a2c842988b4b0d0a13842d184489a2b29c454391d5175b397c83e4b23889e0212228c815060a04f401386870c92191c228852b02de3cf4227806892b70c14013931100ce256c21a83f525d5256e01383052622255c2b1895b0fd226de9cd809e92b7009c182939692af1a1c59148c78d6e2cca3f8cb331f19158e01385630b1f4c2488b4563804e1fac045808f060a43dc9f044518d0e) (q (ReplayFast.packedGroup 6 0x2f443b68a151f7e2a143dd833912c6203439a87370ac22c641c3838314ae2e9c5374561924a1f2c2b084c520ee1ffc3ae810504a64d0a58cc339239a108c67e43218fd616a42ef82ef144a26944f48ae7151a1db41d48aa1045a10dc3598b0f0e9e4f2c72f83b70642508c5e386e8876f0e1c1c18a5f174e29da190c6b3067227a44d28a2505de231c2f3875b218a092452f8321174e01a453b84fd030e0eda463d0530eaa0dda1dbc3b707ba383412b8ec68e9f1acc3b687350e6e229408291e120a61d3c37446eb804e07cc1828815057e04f41de84e30bbe158c35bc5a919f22a1482c8ae28ac7494c57a87332795138e5708cf915dd0ef655d8ac314fe2af44e68a0913120bbc7c683bd0d66231a15fc305205a205415f876d22e10e6e3b68ae0857f009c1828815205a1bac177917125e2158c9d18af5153a0afc400884f113e1ee43dd8ff90d6e1acca2042bfa05a2bd401385df195216a40f9843b25c22e0c8168a1d0b5224942ef82ef075222c449382bf22760fcc29d8a730f76305ca2042bf892a10ec045808f057e0e6c1e98621010e0694321806908f2124c29d84e309ce12722b1d1710b521ccc5c187c11826333ca1185a9124a2f4450986e90ac617aa375c305205a009c6d943a98d6e4032182c1f3102a0ea42d48305027a48fc3758a9b14f62a7442092d4860b07cc40a83a90b520bbc81686e515362a6450089c513022a7c54e876d0e661f046098b83199e508c18289b18dd23262372c3f90dc91bae045808f0fd62314984917d13a64dfa374c6b711622c3c49393f1191e1bdc16c8ea48753009c1d446e58736188459e43a9a47e2a4a0f9c80f0dd61ba40f9800f247a00349b486e522f2009c3548d4b102a0ea45f489650142009ca02800f001a006c01686418b521db465885c516da0cac6408c991e9e321c79486ff020e13140c88a0f04aa38ca1d4c1f307511746006800f22f50ea637586e9247e027a0f9c3a9205a1b9401381f3247e1fac17786a90ba22b24540813b15a20ce441b89d1131a34ac3dd86fd0dfe380c3d38423036e0a9c1e345d18c820ea481686e5004e205422e81f3247e1aa459082ef045a199c2e88837113f199c2d48d2b19023d3c64c89250dfa1bfc2af889e8ba316a44e08a8719023d3c64c8c8716461bfa116c5a9144a2bbc4d289e9151a1db419c8b7d12c6139c4008f4f19322e0c2618b55020a041c4d88a231666164c116834316323d3c26185a90eda2e0c2e88c98845b26945128a7707064b7c7068c55076e08b427e4b218c820ea4816881503e648fc17786a915c2265450a8ae71f7e2a1419c89638b52203439b8f4f265a3262320c3a9205a1b94013881503e648fc17786a9131228244e68abb156e2af45618a7f077b0ce441b8d2b0f763e341de84c51666041c21185eb26e20dea1dec5ef1bfe041c2458e031e4107ce01386e5102a07cc35483a9205a0bbc54d8a930c8200d454a93330b52326486e84c509862a6453d8aa11df6281c2e841f38646205401386a9075240b4372845d26661fac1778a7b12c600d454c8a9513022a6c2d48c990672321c0828107098a130c5118b550e6e20340f98737161e0ce44c08aff14ca473460b83bd141e0874768909c92c71aa437286408753009c1d48859902a03da1d4c3a90dca009c40a896308ba216491249638dca258c56683a9247e45da4d8c5a915de2b9c26286fd0e06321c0838669141d258e40a802707520bbc354896313622c844f08ae315d64e8c6408c991e9e1bfc08d8b23898a06e48cf4b2196421db48c94b2199323d3c999856397a216a43d78aef0e66158c5774b198cd232bc64049b1a47e0ea242cc88b086e0fe4165885892c7009c55f923f1b45254e6438a0e913f06e408d8a0e90e72b843b98aaa8c833d3c54a43a9901e0ea231fc5af0b5a3a4c77388a9125618fc263858d0dfa0b6433288bc8c7f165474882d918a917466438107020a2c3c4698db501ae1724195849c8b433d3c2d485eb17a22a6c2b1cb83098637821d4ca9f102a0ea4269c76d15350ea654e86e5152a2054354832326662f447a78c99060b0c1454d4323804e2a4a182d38116590b2e59e864116c108ce55d8c811591087e239814508dd05fe21a934e804f0c1401384b102fd079e11981d3853e0a8419383a882ff074c0f3817f0d0e205410f82cb01ce0c8c81693d71ac10b2e10f81e702fe20542698322843f079c0bf821f03a6205434382cb06464f5c9cd800c8597079c40a8027059646442ff8563064516465688a4514ee0e3c91a4563901e074c0f3817f102a087c88b82cf0d0e19449eb93a927360af4851920d24ca2fa49b480a1002245e41c78331003600b401b81030eda3eac5a790ef1f5e107c78382530ac6164470187bf12124d5a165c1e702fe087c40a86870d0a009c30a82cb027a2c1a165c1d3004e4f5c9d4939b1631087e0e988150d0a009c047808b205a1fac2d0813d043e0b2c00a88170f4a04542728643248a143a165c1d3011e022c81687eb19de4c4a10fc13d004e18542ed850f01c233bc40b84e482ff079c0e98b2121ee191c324852b043e4ae4792806902fe0b2c9cc808504721d22165c1d302f6472497a417f811640b40bf421f83ce087c01341e783a6079c165863f245a1d243f593948597079c0e982cb25721774946852b0a6f) (ReplayFast.packedGroup 6 0x205c1418209102a1574116884524a6009c22e8abf159a2a2457583390b5228744f0899d101a0edc3dd87b90e6a1cdc595810520a6032c132c7531e3a0dea104c2650412117421d8a9d1a16043215fca31222a298a141c81704ca0a0c11688450412024436a802708ba10ec54e8435110a4b842be82bf0c8e0fd432883d10e3e0ae424a87bc857f024436a82be88bb1ebc116443b80220034007895e876729341c88a32865b1e3438b4265845a188c048422d902e0fac01388151362082413283eb04590afe824864713ae1922141c0910daa10f40bd85f50cfe1922116c815004e2b0c56885a901221b5455084350df222149708be90afa191c328867f2092171489d849507a20ae43de4209902e0ecc7a283b3041237b4013884501221b5415f881505de0a0c21b88850f7e08b455f899d13c228745448acd15d60ce42d4876d12c620343dd83b70e6e23fc1de82af084638a2116c7af076508261d98f45057e024436a843b110a0c3c1e883db102e0ecc013822d22760fcc33f86470a9e1d946ee861b0f5e2afc5398209148108b615f83b301221b5421d8885061e0f641e881a3108a1ebca14822d065a08f48249438876720541d983eb15de009c40b856287d7409c04843b3857e024436a843b102a221440b8323242e2be440a91d701221b5404789731d82021c4aa84a5128d0c8e4b68090857f02444478a9d0122223c44492ac8507489c4d84265812222249ea422d85d618820f9c1f72739024640780908177476405d4091902e024401381f3102a11720f9c32327ae07ca10ece69196907ce013828301220afc0f98815027a0fac116898d141a2744564813b15a22a04565883706723bec535884f1f1a1d045d38743092a294c73f82270b8a094c1d98807043a3a4a116c027064602441418265045a07cc15f8815027a0fac2718cf90b5226544ec8a151f7e2a149b4839b067206d440687350e6e0edc1de87cd16310ede3dd8f67216d08b60f982bf102a04f401383eb09c62fa49e783b709ca1efc462822c89cb2b9c269876d151a0ce44d28a25284613948e6422d827a138c57384d30eda06d4546833913d2269451287cd118e08b458780f90206179c3a78a450eb607dc5aa81e108f2491a272c76d28462b9c2698a8d13d2269451284210e4a1ba411643eb931228244e68abb156e2b0c53f9405157a06d45818f8d077a1f2c4d943bd86723674a118c6b16322cac12c8421020a0dea132c28301222a5440a802703e604f45498aa119f22a62111c22304c90a0e1de832303e6024401382830fc604f491f93e30e861d046828aff044e12545498c8f0ca2216c1ed86768507024419182bf271200649d9409186460afc0f9802701220a0c1f581d081230c8c15f81f3004e1744048943b07d71fa42988b1f0c9e141c0ba91c481230c8c0f9809110fe0fac2988b3f0f590fae9c9809186464f5c2e881f325c20c8c0488027057e2054a028be90022003c9b480a109ca006c016896507d61efc63c876d191e125464094231b3a030c04f8b171eb233041f9835f0e821e441ca85a487d702445f487a7057a45541f591c30d4d17460f9832305070a0c808887522a10c8e2e88323244917461919165102a07cc2e8813d0646009c6d989b10f5e1adc57549b18ac62bba2e8c32322ca009c19189b1102a07cc6d985d1086a4b8415f92f117420fcc58e83d102ea43e411e824505912e8633385a9174220044028bbd190245c46fc86e509a60bd406a80cd0eda19041c183a926ee179c3ab875b0f9a095c3dd8ed49743199c2d48bbd190245c46fc8c390f761b9417a80cd06621ee44069051117917464f48ae715ea2bbc3b686ea87bb00442e842ab866616a489487390e762c5c60b8665055603342e4835106a60f7402d8dcf124e23e424e82310b2a1de43ff831b04ee3d5c7634b99917a31544548b19020a3eba155cb2b1152315447282ab07ba2e0e0b583c4962f305c5a38c8f165623ac9f985450b2a38ca4ebc175278526c69a28323a47e0c8a416c651167a20b464746b385c60b22191c323153d1686121839906b90c8e1918a9c89a713143594323902a009c1918a951526134c37285a115361bae3e08a130b521ccc5c19423165a304c5e889b08b432b8439986ea86472a5440a84d306460ffc40a802716022fac54985a90dca275c54d8a010f821ccc6669423165a2e0c12c86e90b41275e2d483ff15c2285458b89d7250e4c9c3999423170641141218b1520820d74061839920ea28f2191c815064616a45e886e517322a6c500876d18261f043999423165a2e0c4d8c25916aa26c25cccae1162e29bc3998b7d866244a25b0c22728512d2e3e38e489647030c590cc950b992c665998b2b020a41da4e9c0c31fe5216664a85c88d671acc7a746eb95922a142d493ae8dcb00d4018905313a115863bc877b149d0c860619040860b126c59842bf804e21640f983210fd6009c2b08305057e022c0478815027a205c55b8ac915a22a0477d8a6b152a231496693090dca45f4940806913a6045493d43218ac20afc19046e5811633bc0434561902e0afc1ded23f15290c1618282bf205a0c8640b9164860b205c0f986e5152a0afe01385df060a205415f845d205a489215fc62b004e07cc1828815057e0ef409e84e30dd61fac462832105de217c67c85a9124a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4de09b832d05990986130832505450cb695e8323895e342216ac6ab0c81099632986ab04c90b36024839f0f1a2d22049c08f01160c94151809308d90b2e1cf80491a8e145c28a81fd0aaa455c8d0806885570e3c19b910084cb323c83686fd092a4192104c0ef073a185c884815883eb1bd47078cb083a316ac56f417f8d2a3f4a0bcc78f174d058e3a48245047a3ec42a98068828f1a1c3488a830d5e2a12099c1330bf5032e065802715f61aa46628af2822709243b440cb81961aa40138113270e05fa089c6a9004e05fc0bc80cb02261de43bd876d0ed6051c0b1840903a207d46038a5883eb102435481f51a52331413241f588120df41c492c9174e28b494d835e83a310243bc876d0ed615845568d09175e46e41dd908b2519058e089876b0eda1dec3bc81470d5207443548163198a2afc5398383066234a41fc81f482c733145574147804e2bc45308ba7004e2ad457486a924d229e410482aa82271aa408981470812058c3548d29198a2ebc5578a5b070e09948e5897715d620045134265957e1aa40fa8819100a30ac5a04163828e10243548113004e27b457b8ae9158a2ad4132816302ba2bc43998a270eb21bac530824915a62e6c37386e3064a46120b1c027158a10240b14265804e2ad49698af102c71e0c40c8ad3105a216a0a3c1630d52044c0138d29198a4ccc1fc8abf133a29cc5578383066207d48e58977286a2bac400841f028e2b3437386e308760b2c8f141f58d52009c3c1881913c62b343f985a90bd212dc3b4824911720dcc378841f1b620f4c0be81f482c71aa40898027135227b45148af715d22b149348a79156a0cc410482ab15e21ccc3ac8d9d0eae1f5c37581630dfa1bfc2c681e704ca448c6244163804e1944334863f02c62dfa155c331004e2b145748af7145227b44d486a90c561e0c40c89e31bc62b4c16687f30bd212dc3b4824906e6107c1558a8f07f222e41e990290de205f419642ab90820aaa166cde307522b4a132c33103ce283c116c0d503260d42104c331156a2bdc51489ed0f7e4b4c3e287c715e21e0c40c8de315a60ea42f488b1117e12dc49789190ed21324124873906e64eb42174113804e139c08984090412331463492ae841310246bd8ae88227139c1048cc5255e1944089420989ce4ccc4d489ed15ee2ba4562926914f232c42ca8e9106621944334870304120b3416c8d9b114e478c137926e84130cc40f38d8d0f8a283c59987ef196a0b6c62a41e7837625620bcc6a9004e05e40bfcafd198a2bd20bcc17f02f107466628aea82ff1aa40138687022505e6354802715d205e40138af125a61db457b8733145226a43438a270eae1f5c3ac81d102fe2ad4934838926da291a0bfc02715ee2bc439992d3144e1db451489a902fe074455a85ff1f1107463b68cb10b2a507c3d8870305b20654453417f804e2bc46ce8a2913da26a49528ad309ce3e242589423098a185480b8b55148e3a0c0619173025505e601380cb03a229e4198926915d22bdc51489a90b7a1aa4315817f156a32c42ca8703032a05e20e8c68721d905fe3c184b10e8e2d6c80b41798f621ecc33d4163a3c649520a3cf5b10ee13142618b550eb104f644a8c608227478c694410d885a4f42065ca9d0d52009c6628aa281230f6c9d24027901e08249eb81130196024436a820904ca205440b80270646043416a8a75236e3ad40a3837b24c9044e0658a9e821b032c104902d03a1032e10493d70412099401383eb01221b5440a8817022604f43c9822d019646dc0a3817f021a1efc43f817902c630cc167837b03ce1db43728d05036a1efc41b87930c56284c1e1898d228229ac1db8d9d07c20d4461c88e111fe3be414443c38eda1efc50981b517a20ef41db41e794e20e0c0f3437b81221b5461981fb028e2054013915708e611c419382e705c2116c1ca91df16524cac95a81e083cf3e5c5384163906e0044006800f014245e401b801b005a1db42d48339101a1eec1db87b90e6a1cdc47f8b2b077a01dc211816282f30824132802707d6043443f80910daa205408988170196051c8db940503f605e41be92fb25b105e61048265004e0fac04886d5102a044c09e88170196051ca028c33045a05fc0bc865119da4f6453441798412099401383eb01221b5440a8113027a205c0658147280a30cc0fd817f06722adc8db90f70f2a192421f872b1fea05e4078850b256a4eec62e897f257a09240f3410d845a05fc41b80910daa009c40a811307d6205c0658147110a043420f8761280a003400780a122f200dc00d802d0b520ce440683b70e6a1cdc59581051c42414a0bfc0910daa009c40a8113027a0fac40b80cb028e29fc4be89c113fa2a049048a870eda3e840da843903f6043461987bf059e508c6ce817f06f60df48e9832708e90dee1418c5517320cf4595416382c60abc1e1422d81221b5440a8817022604f41f5802715862bbc5468ad115424f3c44287bf0fd62fa40da81fb186608b41be8b58845b0b3c3b68d9d28460ce42d489e9134a28941418b9902ff35fc997411387d6024436a822d022605fa132c20927ae082440a80270122223c444822d102e032e5508a9514f6280454989c513022a6c2d48837067220343dd83b70f721cd439b8b2b020a414c065907704c90a0e2a5854d191d08b681689b68413) (ReplayFast.packedGroup 6 0x1aa48da8819107607fe65c80a0827b25cc9328011001e003401b8025003600b465e813d230a009c71b85b107ba3d64198838303fe203440a80a10e6a1cdc49c887b044e501c4d990a30206321c15585ed1f5e1b0451149b38c3630ba4d8c97324ca1db44cbc815014107fe0138e370022003c00681fe92bf1a5c42e4939827a46141ee8f59001e00340088331004e38dc2d88939101a07fe41a81fe927325cc93283830b620044007800d006e009400d802d01061cd443d94070f1a0a841cf90a302064ff243dcb7b0eda16c462584c119fe1b0443d43dd801e003400880271c6e16c40418037004a006c016908507262fa441a824305421dac40a80a116f61e34a038c4b098233fc360887b0e6a0dba09ec00f002200340ff883107ba257c09e8ef3014104f609e883112be028449c89611c6d24e6050878d12e64994273885f0dea0044007800d006e006c7c8897f053e0c6419387f50eda1f243dc87ff118a165c03487bb1272061c597495f827a20c40078011001a00f404189b112be25043df8da710ce372420f86a9023e253209ec5df12e649940078011001a00f4041813d136225049c38be9132e1aa43c287690f7e2e9c6d38dc91eb2107c4a6811f12a1265e418899693631afc41d8997801e0044006803d0106219c3df82a38f0a1da209ed407014204f46808e36827b501c050897324ca0044007800d054604f45f488311de613043b98037003600b43e48cb91b2e508c364887a8547217c4b9815d280e028426092650ee600444f9843b0fea2314a13429f8022003c006802501060a8c14f837d07260e7c1138f5921460cc465a4973813e203c4d8897326d2225c4099179132e396c41790a306fa0e841cb930d1eb2040c40893dd0141265e40880a1230a25cc9b4881322f2003c0068011132e258c8688940932f0284409899722f126c640791851022204c8bc897326d2183c050899781ee258c71b4973901e461440880a10f9220440508813230a1bd4196874d12e60044007800d106220ec41c883d12de250421d894d01ee1a1c4ab915492e7204c63d917883ff250c4b7415181d607fc0a8496d8bbe003c008800d007a020c4b68769103525b600c89868fdb003c008800d22f2176440c921d0bae028435484b3102e461439e9125129a10ec04f913b10b62fa4418886710d61efc20f8e7d0fda0f4a4b1c83b12c31afc65c495f8f061da24acc60d1e55255637e86ff161e164c5ed89331c5a147c31a495390be0044007800d106220f441d894d128239f40078011001a25bc40e8b3d23c5230e4038011001a003c1c1917910be207440d87bf007a020c3b4810d12aa25341988d8d0e9a0d0c01b802d0f0a1e0c98694070f9e1f0c587807d0876234c4998e7d048e230c9b485950d6a06744a987029187201c008800d001e0e0c01b802d285238dc82d86bf20c6321c0f78105013e230c70c89430426321428f8be91242349406c4955866236340068011001e1d3401b802d0e7a109472c856f0bc6383403e880d11fa0864001825a92a345e421d883912a21b1c4334951a2f2043421d8839066216cc1c1800d001e004401b801b005a25441bb8373020a10ac58788a50e7620342f1886692a345e4086843b10720cc42d98383001a003c0088037003600b44a888070e7635dc58788a5020a316c72c841f129a35f40ad80b91cce030c062897f2146219c35f86b512824da43088eb092a320e42d9880d0b622544587842b1f5e178c43745b38b66265a4a8c933101a31642da82151149251e3d382bd238a107c032934f013d231e40c80a107e6004400687bf0fa610ec46391c325d5231e58e818100ca338a2b6d1791a7e1efc35a88311192217c006800f002200dc00d802d007a020c40e881b0ed2432c4bf92032146321c08183891bfe202c2d985b506ee15b458788a504961e144a848b98f9221fe40c80a090f704145aa875d0eb61f3475648758aaa156439648418c223c32416cac50cce2bf2412c33915191fce06885c68f8f202c1c783508f7b15641b191d90baa1a7a3d6c81321d11d9606180ed0b8e2b123b0cadf1f1645649fb474f912e18649ef471f83621c7a3a3c1b10e921c7e2ac848f10f601a238bc9df285d1be6508802714511bb641a8007015240dc7b486eb8ace147a374c1dd02ad1b963078eb08dab2bf43578adc8d6f37dc57e467b959216a455d46419bc6009c09bc641026e2ada2e7c5cf14f519de4e78ac68c8304dc6b7463f9542197454946239faa5032310c253097e1f2c3ae45f58da237ea2e8c831109e15040c6912a8b4b20e441d8ad88ac74c1403445199cfa458a28ac617240d142e4a18aa289cb1e943d382c505860af44cf8329168a1d0c94784b3095644ec034896101ca207c412922108ed138e9ee8af089ab12ec25f8b1283d319640f444cd88f6131a22ecae115aa3f0465c8ae888b732b456e8ae70ca62b0a21fc73b10190f0e0ee832c86474ffc9fd410b82160f0c034832305990f0e16687870785042e085839f01d207f46d443eb895e14621e1c23f064e2f8a1bdc4cf099a0cb637680270de10b2e0fe8d4684c3009c0ae41378b5616a4563410b859a04dc1cf80490f0e46ac130810b197a13541658515094a4caa085c787073e01248d581370216076c0fb80851a8e134407485170a2a15548ab93cd00d1)) (q (ReplayFast.packedGroup 6 0x5fe4448bc502fe215209ec011001e00340e9896f027a421404f413d801e0044006813d12fe009c71b85ab00760a7c9b486530b8a12547ac8331060210ec74e87490a6a019c1234301907e2dfa14fc29f001e004400681d312de0b5644490ae853f009c71b8011001a003c4a6884303a625bc09e897f0b560ce404f880d11161ccc620843b10aa102c7d841d392e6499401d930d001e0044006813d12fe009c71b85ab006e006c01688350cba40f469185c5032e0b7c2a58b2f03a625341c382531c1a0ed478e90370ace18da0e9c00f0022003409e897f004e38dc4b9926500764c343ba8d23207a065c41a865d05be006c01b85ab0b8a152c62a841711c222f4491802d075e37bc23e8a2b093a40fc310851e827b009c71b803b261a25cc9328011001e003401b801b005a04f45f4829f075e074c04f888f26d226fc91883dd20da415c2d88b7b008a041c35584c30f9a255214fc011001a003c4a6897324ca009c71b883500764c3401b801b005a0f740ffc38704a63834210842306722dec91c89ba83a725cc932813d17d2009c71b883500764c343ba8011001e003401b801b005a0e1c12983dd0b6201143df87cd03a6107c97e837910120cec19e93a706dd011612983870eea1d64404837706e6071439a875d1e161c94081810514462cac022825083a7074c2de80271c6e221440b8e7d0d520cb48bc901d0b62312c64394071f3e3c520e9c13d17d2009c71b883508761ccc04f8435021a0cc440b880d0b6245e20aec5b10d82403209ed145013d0436007800d1eb235f40c0806307fa36ba041c93f0a9a315433a82dd197d00f62d886bf1c3217a4241851e8077027c09e936905aa46140068011001e00f41c98025010625342128c21176645e44a08819198200ec5a44083975e00f64b992651eb20e0c7ac813d26d20b548c28011001e003401b801b005a07fc4a08331021a406c180894d007a0fd41fc913b07b62fa429d834f222a20c46ea897f05ba3154041843b0fb634cc433842b0d722cca041d1170a564c4432686a9079a219c3df87a8807b0044006800f027a4da416a91851eb207fc0868301129a250401e80830876057440c91790206367a0aec97305aa4614008800f001a057414f8da710da25bc3549011064e255c0e9429f85aa1fd44a341d3853e25fa041cf59021a00f4008800d001e04f49b482d5230a07fc4b98301129a250408c802501061e4c41c8d3310ce107c35a917910320f440ae82c905c6074a151c7c3087500f63df82d5230a003c008800d007a020c3e482a301410c06198901b0022003c0068037005a20f46e48e59084a315c6108e0d1b1a2e1c8bc8b0f10322f6c48080a1037e419c12b83c708860b4c157410d9eb20cc4006800f0022009465e8083214604341cf83db069e0d4411380c3053611840a7410d801e0044006830112de428c1cf8f5903fe250416a9185004a020c223810d1b9225341e889391e35043609e936905aa4614007800d0022111c08681ff128222843e18425087611ac4a6410d92e6499435d842d021a21b445c9178888f0cc409e936905aa461422386bb03ce36fa223c2d5088e107c198800d001e00440ff8941027a4da48c28751107210ec450886d0d521ad48bc901110321fd473e48a185aa461409e936906621d4441c843b12e649943df89528ea30dcc1ba8011001e003401b802d10d22f645c391791c4e206405980a10ea22032180d0a3027a4da416a91851eb2003c008800d007a00dc0168cbd10620c0420f886917b221ac5c391790d521aec2fd881906620dcc713860301421d44822897e86030b548c28831027a4da47ac8011001e003401b802d0662407c180894d277222846e4842518420d4405490328603428c1cf8011001e0034012808307a20c041648939864e0b8c14d48a18022003c006894d2772110a180c00f002200347ac81ff12820b548c2813d07a24bac29d852b057a20c49b48011001e003418093110d52331c3d24301866220c480f8dd5006e006c0168965109e0f9c3d28b350f7e0c0243fc78504c111ae159885a83ff04f49b482d5230a0044007800d004a00b465e862b10761abc5d98867083e0bfc198901f0e7a25340ff90a3073e11ac4b783f907a642c40c081a1029d11ae357883b0cae375422ac97b141e1bfa0ffc83b0d5e33d48bc881903fd0b564d8899705aa21fca0380271c6e04f49b484551272428a22accbd004e38dc09e93690022003c0068025065e0e7c0a7860b0c2a030c8bc897f0ca6320216ac87f280e020c0138e37027a4da4137897324ca0044007800d006e009400d802d1366428c085839f1eb20cc41c182d501860d4c1a88817044e0b6c8bc832d053641b482b8b7b08aa11ac261810516aa22144508c6c85ab21fc16a94069367009c71b9369127333d41ee42d5997a009c71b813d26d225cc9328011001e003400d802d021607f484a939112fe45e432982d490ff009c71b813d26d241bc1eec81722f104f609e917910fe04f48bc83dd102e46121eec011001e00341ee8831107620f44b78941129a225460843dd827a45e41ee940712e649943e4877904de0044007800d006e006c65c86a9243a18242fe90a312fe0e246ce8dc9129a250c5f487b9175e3d641988c15196a1eec79d43dd801e0044006803d197a181477f85fb1c6e) (ReplayFast.packedGroup 6 0x43dc5a980848c47188c577493f8b5640f42e28d2501a2031c8214939858a0f5a3efc7df084e21a2463c7351d011d16258874491871b7482348b9a03a45b2450c7430e820914443c4b300d1218607786930bb120ae52387c3148107760ee90d6905310cc1e848238fca1f9c006456388660032043c28f08ed0216042808681130e4c70091570ac5021e044808700191fb64e88a0d131a2b445698a81189a2b1a3edc54f0f491ea689d843308e51e7e101861b065d1d46562865d15bd1b2e560865d15b517d635f8adc85c30b84194456d86722a022b3c60d1e29126639e85e31cb111ae35e8f1c888f259c7e1434d8c220d3221dd11726d90f7641e884306572a8c0138a968567229477382a388f6172209ec031006643ba08fc86705fe21aa086c901114a059c14440f38f1a2c1a05dc397112e20ba050c8530e8200de2ac8c1e805b1f24436401181761d3401680151752221c449889100220ffc8fd80a10096204c01b830d07a6216c40f8821088a1d040468fcf0b4d00de5d483ff005a02f401b40bb9752224c76b40a1805a2ea41ff80e719960d7c122882b1aa6176204fc02d002a004c5d4888711260a940128b5321b63c946aa83ba805b00b45fa403b957236ac831402d9752224400883ff004a41fc0168d5305c60d743de88290e9500b605d82e3005a06bc01bc82306bd00b6079806906be15644148740804b1a1c152401187fe21541ff839d06be03a47eb82a501be00441ae822105c6224c443802d01160b240128069011a14a468687a4805b0604186844507a500960448087010a25ca008c3ff0021006e3288bf4802344fc864400f9c0e484a006c13d0142003440a9184801b00b4006800f027a02844b9926510322542007c2a3001b00945f48831006e219c3548da7083e006c04f813d01420044007800d103245e469f909926d2047c4a04037807600b41a187bf027a02840078011001a25cc932802517d220c440c87a7133e0cc48bc885f118644a44bf896d0e9100b600d802517d220c409e80a1001e0044006802d10d221ac3df86a9103245e435a905b26d2250401b91cf087500de812802d813e006c7ac83f3002225cc932802517d220c409e80a1001e003420f842b005a1efc43386a9103215b43af83d122f24da484c8941211e4f64164402d827a02840078f59083e10ac04f801b07e625cc932802517d220642b68b1d07a245e49b4802d021a0b241719428805b00347ac82bd005a38dc0c0906300ca040c94090a2805b0af484486450f49006e008800f001a25342128011001a003c4a6897324ca00945f48831027a028401d930d006e006c0168869170e21ac40c91790d6a1afc364936912820acc7ac8387067236345a78b3321460edc919897e85670044006800f129a00ec13c41d386a60d3c0cb82df20250096195843b001a074c01d8011001e027c8428f5910be009465e894326d201d44a683f910b621543288c3d12820acc343868d083e114c22c897f01ea21a40a788031892428a195c1d3013e04f4050883910ce250c9b486b50931074e15187bf007625cc932800d0022003c04f90851eb2217c09e80a1103245e4198894300ea0cb44a68e7d202238dc41d85b1118620320e3c32b0b8904f604f813d230a00ec986897324ca1dd4008800f001a071c4b790851eb20e340e98801100a32cc4308b4283a704f48c28be107ba003c008800d038e25bc0e9894d027a46143a6894326d21fd43e48947187a38da1eec011001a003c4b9926500761e7a0e9c03b001a004400781c712de42147ac813d230a493c4a19368838f0f740078011001a074c4bf897324ca00ec9868775027a46144188037003600b42238da710d62e1c3ef838704a64bf41bc829f10120cf419d8a2b06de071c23d8a23116217144a7865d08d5111e09e9185106232e41ee800f002200340e9897f12e6499401d930d0eea04f48c28831006e006c016886503923c2c223838704a60a7c659804508c2202439a88b106ee22a44a780a7207a171c235c6670d95111e09e842b23090f7609e918510624adc09e918500764c344b992650eea0044007800d006e00b4129842b085a118468141d392e6499401d930d0eea04f48c288310022003c0068037003600b41c3825308c2074c404833106720cf419d8cb31eb225343ef85f121460f744548d03085a03fc1bc43dd8022003400781d3067225341988f5912e6499401d930d04a61dd409e918510121d6c65988310976130ca0391790bfe231c90e841f176d074e4b9926500764c343ba813d230a20c41298461070e074c008800f001a00dc00d802d101a4bf480f83770e6e1cd42158425129a0f7468188a901f6111c85185f11eb111865fc87dd0ad61d72223d17900764c344b99265027a4614008800d001e4bf4212894d083e094c1c3837701f6029c85183510c060f6c3f6921d07a6069467585f50ddd0f7680f92371de6340a0e9c97324ca00ec9868775100e0f740e9848518cd0f76405803b261a25cc93280b3070e339a0e9c97324ca04f48c2803b261a074c21d880b10621d34008800f001a00dc00d802d07ba219c5fc886b0f7e1f7c20f881b070e407c39e8d03129a22a43d388c7054e329c7ac43dd92e6499401d930d027a461414fc80b100e1dd4659886525f9074e09e918500764c344b9896b24c9))) (q (q (ReplayFast.packedGroup 6 0x37a60818f489bcb03646424de38dce1b8c0064de180ea2fa221fc33b087d377636490f09bb325b44424dd183f62c0a6e2c5b1007a3c3c0038eec8193032405c41b7836e05a25fccbf90fba40c26dfd04b03d936c65318be9151634148934daf87060cc480f4be990222fa26d6c7431142091411e89509b470c1c1b24d9f8ee2365e5a1880919652fa65f480f715062a1c4078813151e258c5404d91844e251a5f4ca8717d2292c53d8d911462395c53e916f10262a026c8cbe90c2e364472b8d9715092fa65f483a114f52fa64098a811b3e2fa4542889714f52fa640785df17d22a1a6cfc78b150e20bc409880f0c1e2a145f4cbe914f5365e02782089ac335845464d91950e203c4098be9951e1bd45408be9151a258c7988a829b0729f48378a808ea720243a983768aeb03c404685751d4134366c18d8493d334344f44d85951a2f8c01389c69aff20f49218d7f150a360e4a18a7a9aff384c921868710be495440e86f51afe405c946852b1af71a1c6bd4d7f8d0e207442d935d10a535f62598b9e9af7482c9bd4d778752200c4644d6f8a5202926b0c97d0b56194c2e38835109e065c2e2854b13fa0b7c62a841711c218cc23e87af1aab16ac41a86370c661bb40b480790a3d353612086969a9719c43f94d1f8cde152c6474d158d76412c37f4d0d804e4952685c337019a0d4a680c8fd04b533f644789be99df2db424e4ceb8c22176478680e089d313a42e24ce78b2a2b9a671d15f27e933664188f64981b20c46064ccda6363d3a665c809246d31762ef8c5c998f217c9534717804e1c5a3efc027271905f6013926a81cf20f43ef40bf804e02fa042c0e7010905c60b8808482ef05dc04240dd81ba0212070c0e10109037e06f808481eb05f404240bd817a0212052c0a50109005600a80f4830300540c040138026060265fca550cba294265eca4514be43845594caf8c7e2a5a656c73f0a2132a62d5865b1a3d150e2d5865b0a8617120ffc84303fd3296360941680772b1401d8ab699232b0c41a8ab88dab2b7457386ab15a1188e36a862298f750fc5614c6d95be2b5c6d68ac698d71e2c5834c67818640f2630cacb0ee2294a62ed0090bd6312c7a949518d262542620c23d044930ce3578ad6985746f455e430788ee0c1c2384c1f894a47b2416c82d15d1304e57e933f10d130463338c48981b32e435c89930fe12fa65478a851b5a2a020afd04902bd05ce0b9808497c736444ed8a8c974708dc98b489f829a460c5b248578b522f5a3d6c39528551cc6101861b0e511ba62158d8d10d9157e7a78c8f0dfe1bf45b681eb0abe23ac49484c8860f0c1c8b346df823e227a28ac387008a417c77a8107100e202491b88cf1b1a340a0cdc19303361bfa272c3e71bb10e7639587310dbe03c2104c8130746080c42b86e90f59045e076839d009e082408b84b31fae4c0c1b0411789ca0e7430b8cd9039e145472181169123022c0eb4821886a11c2270d0251539017e02f82a4813f06b4175835b0825017e02f8c61013e45644108f8a813f318441093f680bf1a1c04f8be311222e8c02f8be927ee405c30b84e097d31a1c5f44ba38d0e2fa474546f197d2175a02fc68700261bc2012cba3004e470492a802500be2d4a5f4c4b322712d4e54e883915451bc6013817d16a63f744f186f11d2e35f25f1cc6105492e8e5d18b599bca2d6457a4ba393d236f45d18a9c975b36f454b4ba393d236f441f8a96974344cc42945a58b4a2bdc41f8ade97371ebc56c430586360c1475c4b5b8fa20b625acc83f15b92d267918ae2968b1fa43f5800c8c27184c5624b41a6f2299259fc695173d2cee52a85ab14a12c7e40385b11552295487f8ad696332b4c2d88ade962f3bdc56240c18182021215fc2bf14fd044e25b8112960710e42394a2b951e0ccc53c49e9964e2a244218ad883a3074456249e195961afc56b4037806e214a4ebc835109e18dc1ed815b07a926fe101861b0e611ef63a494290f79114637f84510df925ce5358e1f0d6a009c53c496f92de25ca4dbc10320c526ce3a084a900d126c60ef832c8f7b1ef442d41638d5e3312014cba910a6215401481b102c5038e071808492db1b7c4b649978b060cb24bfc47108ee0c1c194497390aa214c0d8806905d61d1c7c0496f90a62d9c2ac8e9c92db1b840064967912e2a8a4b2d0930afa1e9a06dc12d025e029c06d415f82be1e524abc78908ad25565d18f3107f22a3c7158b9f15be16ac44988111fbe2d9c57885591c621d2439993ab15ed254e30686050c811fde59d87a68f1f15642ed44e58c2e0e740768154888b2b1472d8ae91022204c72b8ad3158a185c55a8af10ede16542728651088a175a272cac507462ad42ca87af15ee13944098ad3191a32c43828adf0d52078c3c58ba714f233b4547931107ea32949e644e5958a204c0278ab50f5e2bdc42286170746165437a8ad3191a32c43828adf0d52078c66c926f21ae139404584330fed07d607b81f50c27194c56f444595e213046b3417982f229e42228ac50f1e184c4d58298888b4f6c2de88130f1e05e453c844515d22b7c3298aa31126361466e44459122186414c41d787ae0f440eb844492a3183c45c85d91e1a03960728084929f175c2ec84ad1d7e44ec1e9494d81ee2af4628865100be46f24a3c33128791fc635d87f09283) (ReplayFast.packedGroup 6 0x1c643ca8ced024e291c62a88bd010e238420b89230e0a0a443fc8ce91b661d048ed85cd18ca1294061820b01ea307e01c80c093b71dac3b6874115e2125440c91da824b2ba457d8ac5105a2bf402e87bb0f7228a44d489ed0dfa1bfc3fd87f903c6276c53c8c1f148e506c22888bd124636cc2e285cd1016046c0928fae9b67139c24a93f11ca2120423d875715e1307e5518afd18320174416889902160e5460f84950e821d24674830707b6255a60fcac523b617142e6860b03a2030c0a98c1f22c200e24edcae9158a1bfc2738a2913521e54093848b1c4606ec62d479581a6171c0939294897710c499183058a564d3a148cac515fa2b7c7ea81d1207a1ab46f785c508fa147a093cc3910064b7a043c8af037a3c7a02ecafb15d22ad42ca87791546226457e8c19010e125427c84f10f761ebc3dc8a29135227b402e884d109232c438286a90ad606f40c98c55117a22bc20b8b3311ee23c40f58041024e048c53085cd158a12ac259805f15be0a443a1878515e2095425d82310b6e2cac28f82ab0c76059c8054291844e090c5fb8a7880bf017ca14405d9546226457e8c19010e12544ab942905222b14416805c8523089c57e8c1915d22bec55a89571546226404380190b2a1de424a84f90522089c0208a61174e0c12148caa315f6291c1488305a0fa29e2148c3951142101c7eb408795d22bec55a85950ef22bf43dd87b9145226a40438651109a1adc41686670cda22f43a087490bba248c43f82271bae2984020907d148e03b453c408795d22bec55a85950ef22bf451489a919621c140f181bd0f2a213c1ed8193117a22bc49188f103d60a445628779145226a44f687410e92089c0438a61008227dc27b856b06090a464d485bd1bae1d043a4804114c2021e14880868f2b1aa457e880313b63f543ca8ac5262250a41758d6784761f7a3cac1bd0ef228a44d489ed0b8e030c0c888af11e207ac069812314f213dc1f991b906c615ac5308227060a27da196c795065a191a674c78304c10cfe19f880c964b23e4118474790aa02843a488530e8e1e342d34b1b915e22f447388a908fa37ba4b2c6fd0b1a002c31949579faa1adc4278afc929b064c0cb812e8f13298408b8a8f14f24a241c68b6e8e333b345474619802e3a8205dc2eb035a01a202fc237048201a40b98f32804b3adc4334011822e1e2438c805f004a004440982a5102202ec70789768177186405d4011854a2044008805f1b66045c38c881312ae37e413c8be9026e00941988ce9129a2b2c5bf8acc929b0cc4012894d0206418c5bf8ad880bf0a9438c805f0f124b243a18741048a12bc25291571da201a202fc78900bd255e56e8ad11a2e2bd238cc7190f120a9402f89568e331c644abc01126891c66408871887d7167c1f548ab964a2ada38cc7890e861d04122823d115612bc03484a516361c6485e817107a51c6600880f71faa1c6408b48ab81ee424c93547198b9e1046769886880bf1d0c3a0899f095e1294750401190261e2400882a500be1d0c4cf874112ca1eaa02fc2a500be383c2088fe3022d10466de801117d201d402fc8ab1d2d00463c4801108224fac02f44118f121d0c3c48d8100221e249ec89ab047a255c20880e30e32045c00885cf09c126ae3a193ab0e82424c25784a5011e0bf47504117822e1e246b389ab0141359e08b8e57054a3a4408b8e57158a1e243a0882d092a07442e249558aae144208bca61022e291c55a881310223ac457844a78bb2175c07584a6822f3a444aa811714f229841bf881315d22ad42ca877d0662185c569881115e213046b38ea892ab2a8c4098e91158a2b4c55a8ae912aa2bf40fa878119f107d60fa8ac4979703b45e54ed181c61c62766cced14f13b0682e87f49d5b03842ec4e919d222ad4756881115e2204c530804f1d62291c551860f04113ac65698eb1100e43fa756c8130c823a4455a8ead1ce3291c7388eb199f62b4a756ce91009e18741048aa29d2318643c48967268e3a4474b4ea18f4e1eac2be85349d2f20447088e5701ed38464078aa310223b4c54b881321322a52379c08f01161bca6d9cdb30b7a3a847568db31d423a5c91385bd0f12204472d80f710262b547088cc69d5b0a9456e4db39cae36ca750ce971d423ab43c487af15ce396c5504ead8f122b8c72d8a9c9d431abc4088cc696932d245704c6198c2140274bcaf7231a2044578805f10262c6457b802526c6004496a8be89d2302ec53c4e8b97362b72740c8111d02203c7364e8381f2056c0604e819022472a73cc7c315b139b69698af09cd32ab43e08aae9c932bbc3e08af49c8b4cfc5774e4195d20e946e4457b96ae0c34324864d0af600325abc17b16ad38fe1f382dd1f892f2e1b0824517960d7a195c6ab0d6a0caa71bc0d9000a413a25cc4b909023eb408e84f49c6b1af43608d029c6320ec7a64affa1a62bfa5e9cbd3081f354c2078e3097a738dc71a8bd29c6f177471ac4b325fd38c66a9824506c6354c12285d50e9138a63558e4520ad388632b8fb680ff019c03f47cd8f9a4fb24b7c02912dd387e1bf8385145d24fe32e893e9c3328ec0698ab89c173afc2ed41018b621b0408085ea9c0319b44274dfb8ca21ca2058c6ab0cae213c16f85b10bd6066c37f82f5101a18dc0dc80b118aa0ee48cb4df78cc6374a6f6c5b11019)) (q (ReplayFast.packedGroup 6 0x25141a88b6f05321bd4013828913aa19d45638ad7019a2df439a8f1100e50a261f088370f76213c5ee83331716153438c88af11ae0d446e789071a4638dc7d48119117a2dbc09e882d101a084c45482890e6a18bc804477793ca268458945bb883e3dd493644f5891a161214cc7af053102b606185bd235e02b424a84b10bb2036455481190c4e177c2dd80090eee08c214cc837004e0a6456a8dd500760f844278e09108a116c56c84f50706264441b83e1109e153438c833316de0d4495582dd015a12cc2558c551d42238461844f5804e20dc1f0884f05322b546ea899100763824422845b0b7a153438c8333101a0e0c5b78351255638fc03984950962373c45e8aa9120e23543be85951d7238da14cc027007620dc1f0884f1c12211422d838307c20ebc5ca899513b220dc42786630b7a153438c833316de0d4416e8dcf117a241c46a882d101a01cc10992ab092a12c455582991c6e0a2402084f502c10a665018797053120b631885b7041e0a1a27ac48709e90f162ca8dd6853305841e2407385ba46044cd403b807601cc14c8811004e03dc30b8a4707c250a4113895485330f8401d8073101e211456f89570c1e181c30e8ac50cba3372039c03b106e0f844228333101e045c3c58299109e19443a1822706aa030c55185d9112e20b201dc3e1066600ec039860f120a0d440618be6920b01cc4f1803b0c1e225c1be882f1cae1e2c02782091209278e01d80730c1e20dc1f08343109e194478689e304f21e2c3a18b41046e3ab24f1c34316de089c3a1878b24e124161a18e1f1e7d01de03b816a80e720dc1f0884f0a9a00ec2de8719066620444828ae1132a1eec039878b10261d0c564822706aa06644b18f36920b204441b83e110be213c328803b06660ebc5ca80730f16204c63689050bba12cc2558b6100be1d0c4f389e31d952d8601d883707c2217c4278651075e2e544098c6d066624142ee844302b646ca58cc3811c6d25561c08cb680770a94408803b15ae239641b8f42807720dc1f08343075e3d2c549885f108a213c91d845b0f16204c72d803a8e332554061871914122394510883707c2213c3288b1916de089c3a1878b04f2203c5144b19870227c430b85d892ab239451083e106660d441aa822706fe27d43c58742920b030c5b0835491cb0e0c38c8a0916de4aac113849509621d0c3b58f928e3333b42de865d14221c641528a208e330f8419987190b82449a38cc71913ea0ccc1f0865d103a28443c480cd06aa089c43f8e4d0e951e2641b8333101a01b403580510f122394481816b04360a1a3c4c8370666203402983e111ee266c1c18cb68e33197437c806d00d6014441b83e106660e34212835124da301406685c102d62034473890504350e2e258860d0bb501c61c583e11f52315c13783431e323c4c476871900e200c41c581ed02591c661d786f500ea2e5401389d489eb1dfc27a447f88fe3b6a35bc8951771159603380630d4914fe24086331e9e14fc2b28541893a39dc26444df965e15042a58def0b9511967e58116810f03d41eb404d804e013426f8465010e2bf226fc02704c236cc08b4465809a119426f80f718ca445a26fc027108a36f2232c027108a045c02e90490f5e2bdca14844f044e091417587df0f110136013804d1545021e58c8740809b009c0268465010e469408b446596321192043c02700ba41241229428809b009c0438a4714f21c6435b8687222e017472b81170f160e8402684de8d6f009c53c8087148e1c6432889551e621ada4aac027054a017238cc6510cfa009c56280d312aa171a222d0710019021e0138a791d22045c08c8331088a19444d4862b0df21c64574805d24de1a1c59e8b190816379c56282cf1ca250a43ef8ab5044e2bdc658859506a61c1406a87b1010d1c66013865120921a0457e87190f5e0fd457b8d6728513a460138785211620446dec05d209231961209428888b009c6328a7919c649a41c08afb148e2a8c3c58f3115fa11142de82a49b671e2c1304ce3822e29841c68afa98cb009ca148243022e29841c38afa96a30e1c5304b1980322cf422780270d0250a484593d905d60b8c93787df07ae03d42558027054a2beca148175095201a41228a79048229841c68ac515ee26a431586f905d6125411383af18321ec457e885b0ca2171440581d293b70d1c69a441d8a0e10724b2c17b16a116362c686ad0df91ade55186b7158a034c53c805d081225542e2849508ca216a4aac8190c811ade5628c8103d3206456940fd83d203f4671429184960dda092c0fb06ed017657e8c1900ba04945838ce90d6e238c57884b10e9203cc57e82910bfe3c244e586a300ce154c4aa823d0499255638c87959a76091a148cfd50d6e2b7c57e8ae913522b4c7078b191a5618dc3dd87af0f7202c439a87371e1e2592126c5ff1c863c242ed89cb0096021403484cf12a9049602e8afd0f761ee457d8ae9145226a44f68ac5105a04944ed8291049a1e0c6748af115be07444ab903d0d6217140cb88bd165e248c3e68db2849b0d0c5628a29135227b43a08743174e125425784a5047a091453085c520c2476c2e6838700d2201c40581d10b5a213c061818702e620648958c5501822bc41a080f9049a0dda148cafb15fa20b44ed8ae9158a139c3dd87af0f7228a44d489ed14f2) (ReplayFast.packedGroup 6 0x4b4097810301a628347ec8a0888cb194441887af143a0af480e904900d2282450885591ed21d04432876b142511063b984c10449109e35586b50df10e2e1c1838913f227c45008355845227d40858355145228143bc8815102e4d421aac22913ea0d543e491a514310d5611489f5021628143bc8a12847f03b4888823f22c508a61c58a21070e01ac036805300de014402a822914160e2c510877506a9106e3578976871701ac036805300de014402a822914161dc4035806d00a601bc02880551416203c7c78a2886ab026404a929685ef222c8128a2884530a941aa8a050efe08a411382f686ab08a4113826f11c60c3c510877b05ed0c3e407801085ef0e1c77142e9892a3e4a168c10302590ade1e882c302f635a4006422984521d0a152c81114410a663a1829927b21d049d589ab0aa24a3c6a992fe85333f6c5c042298f0628143b58229012a026c77182879d3213e2114c781070e2882112c095013613da0bec86910ce07240be8225161e284484c8a0c844b275484c89d082fb1b1c3618ac682f342e418f415f809a05e45478845022e017403b8a7902be0984143811702f22a3c03b8a7902be0134422805d261649840be852b22ae1fd41878b7504c2277c62093d90451057e02689df022e05e4547807714f2211402e8d6905321f9c00682b702be0a9411c876704490ade14c87e702f20bf4a1442999ad2045c0bc8a8f00ee29e4422805d009a277c3d287a70a56455c14c82a5230a0adc11442a5a60e132a14ccec902be451a143c7a50a56455c3d389df0e864f64110822980d2038c0b9844082f305e49928d3b097610cc298918482f3211408b805d050e08a482480f502f24c842bd428787ea1f7a114c533289e277a0fac11700b9070609581b9025d05ae034901d17bd045e08b816b03821d3c55141c182d6259c0fa81170f1608a455a816b03824ef43038e7084530a940e841f582d6045c0fa881f04371d043a184b3046e09044a8806883eb05ac307811708ca377a0e0c465105d05e669d871682d720440b58ae9022e2bc44098ad30f1631ac3a08ab5092a344a0b5c8131022045c5748ac515a605ac0fa8ab502f233e457e416b8f16045a086c75318bd02de0a781530c36013a03bc07100761c6441b83e10666213c3d787bb0a9a01dc2de80b70c56198c0868cb706aa007c0618b2f115e373c46b89071c6e0e3c4f28afb1c1208a45678ff71ec2416a086c0b707c200ec03887af106e1eec427854d0e32198c0108dcf120e0b440b3863111f222bc46b80770b7a0ccc1a183af101a266c1378003251201d44f68ce30ef63c4c1a8848708fe030c71b838b1dbe2ad205bc0770b7a20dc1f08071109e15343dd8719068602dc14c8021021a09bc1c6807517ba1bd479b410d816e0a6441b83e1109e1eec3d7816a816f0ebc1a1803b00e220dc1f0884f00ee16f42a687bb0f5e1c6419989a115b64a2443f8743044e32dc1aa8199115e373c46b8907163101de38c803b038226840388ac1076e23fc470883718722bec08683e1109e0ccc00180b706aa17040668077101a086c1e041c1821a01c441b87bb07c21ebc427829903822b14001816b816e063c14382d1041e3ce448140b7804220dc1f0884f0a9a1eec3d78719066622bc6e7807311ce23e4483880d04620b4405b816a83830a64010883707c2213c2a687bb0f5e1c641998c39076e373c47088ff11f20b4403b8351071a08c4002816b841e4d2203bc83718720f8442783330b820334406816b038201da14cc83707c201c4427854d0f761ebc38c8333068632dc1aa838f003e06644578dcf11ce235c4838e370b820334406807724d2086e213842904362e0a03bd26d180a01dc10d410d906e0f8401d8071109e15343dd87af0e320ccc3158d230cc61b2c5628989139a22bc6e788bd11ae241c001810d196e0d541c78e36821b20dc1f0884f0cc6153438c8333105a0ba2038c83707c22114013810d109e32bc41b83e1021a213c0138299083611ac5ee871906662e2c2a68b6f05ba373c48387af00e20b4641b83e106660f0414382f705a101c641b810d004e0a6420d846b16de0b741f0884f17ba0ccc5c5854d0e3222bc46b8dcf120e0d442de87af1c6e1bd479b88f90c6220344cd82130b76058401780708b770f840138299021a106c235883716de0b744278bdd06662e2c2a68719115e235c6e7890706a216f43d78e371f5216ec47c899b0ef6030c23f8edf07162a422ddc10d004e0a6420d846b16de0b7441b83e1109e2f742a6871906662e2c6e788f9133600d42438f1288d720dc1f0884f0ca221141c78caf1466184457f441b8076043454f42e980e62032086c03b05120a6442283af021a1ebc579838114860ba475a87e90b750ba61be888f0686080c23a847123760ba420d81b108d625b46ec872d0e561fa430d80f088d70c943cc410d902e0432114c6511fb21b2a086c7af051200ec40a8aed16de009c01d828915b62b3c2d88837066620341098af31342279438c83e1118e08a416e87b9021a05841e0846b0c6d08a6144803b004e0ccc1f08351018619443658229011e1fac4c385dc845300ec1448acf07c2009c56d85b106660a641a880c30d960e2c55884c10ca2223c4b6822918be290a144c7af0706205440b8333171620dc3dd871907c2213c2a68bdd00b6)))) (q (q (q (ReplayFast.packedGroup 6 0x165c2798869204a1efc54489c3288513ce20f88651d1a11b226fc73d09be21aa065c81d0d521b4c36b800d09e6032c4a18afd0e7a2a341f984311ad513ce1ca86d30dae003430d820321ae00fc35492330036042c40e846510621cf4433886b0f7e137c8ab83f31a5233a446244df883e11f42368a81149629fc18c8c990ef60dc413f44ad8ef6294223ec43108d70f44181846c88cb057c60c444980162fac68f84419ff244aa00dc387003510ce41886de884f167c33f87288717186c101839506ba0d7c122823d01be4a0425084cf0b3e124c2a9872885ef03b4901840522c507e62b2897e8293080c1ca872b03f226fc36c859f001a455ca07413d911e1b6c39540f78db21b740064035a0c60da482d401b821600d40198a51072a20741ae835f047a091406180df250203dc8e9813d1b02098452a8b3b207a171c00d8a5e827b12943c184d1188a143c0a4851281ef129407b8a611b921f247288a5881ef0ce41d7802714aa2cec40a8a5901ee0c0452d40f78a524eaa01ac03322ae042c2048a5f07e6292c41b83db103a12bc528884f0ca2199c65f8e5114ae33a4101859f0c3646b4394850f0da21122019c61501da480c8ab8031895a176a017c9c5006200d44f680331a7a270401789b901ee2ebc09e40f7805e26e401a89ed01ee279401980311a7a0e0c4e08baf137900be01780f70ef62792017c0f713ca0e1c017803304fa00d44f680311a7a43bc4de8227138227141f9802f00620d8c7da82f6806b00d440a89dc81ef00d440889dc806b03dc4e8881313ca00d44f680f7102e27420fcc6dd03f10d562ff8f7e85ef030c09589b4827b04f44de42d1973a09046a940f781ee27542d8892481ef03dc4f2802713da00d601980350eda3cba07bc02713da1d34019803501ee0b44307867d0f921d743b78f1513910b4601389ed13b21ad401880350bdd0b3619d9436856f002c36186c51a460b7c32e8835161e0b3461c82b6859b002c5ed85ab09bd0ade00582df0b5617142e3854b032e2cbc80582b70d8a1b0c58742b78c6e0ed443542a595a22b0c57e80551e9d08a60b980c0844b29fc5468d231505026e6868099938e210c56e4097900220d43ab8ad6812b10f41e883d300d62d32037ccf5154d01b64b98a6e80d70b1415e817702da14a403440558bea2b42029c10306ee0de440581c9190d0076005801d0b7e011a028c00b003a00bc598400b8016288404b8225142203dc11480511f222812028c2251422002c510809701ee08a4962849501322834035806d00a601bc02880551416025404d84c109e508a604c8a0d142a109c999422581322834035806d00a601bc0288055012e282c0058a21101e258c51440998016204c5104097854a002e037806d00d601540288053001627f404c8a0b044a281404b8a290df227f440b8a0d0b62009c19c822913ea0c0450e878d1355025e035806d00a601bc02880550132025a112c06b00da014c037805100aa282c15b8a0d102e28a4212877307163724706875504490ade035806d00a601bc02880550882282a04cc00b13fa02645028815145220645068c21142a109482d838b140220f4435822913ea025404d84991cb204142f384f70ed62e9c4a189f90f12289204cca01001627f411489f50f0e20545148819141a308450a8943144a1c645d389f88017002c20f8a01086a28a42188433001a207404c8a0d1036416c50890251ad2287204cc06f00da01ac02a805100a6206404bc0991415002e00582b7012d026604c809b08d5025e035806d00a601bc02880551416025c5068817145228048338a1d256e28944a19151142a4ccc5d986a92022284204bc097103a08a44fa85df1036217c37c8a0108ca0b444f88049059a186c61789f905eb03e462d42b78016205440c8a29141a416c8128a01142228749a7852b26461e946b4800d0f7e25946d383f91449025e5008097142a281417a8a2507f20f4c5e0888b14520d5450c82f7143a0adc5d98a1086ab026404d87730f921ffa17ac06f00da01ac02a805100a638ec3548427141a206440b82f5141628a432b866720ce369c5088a09143a1efc9cb4097940a0e2c11489f5012a01bc036806b00aa014404d80531402250c512809713e20d543bc8a1313f213e427b8331092a1d041b987850eaa282a04bc38b045227d404a806f00da01ac02a809700a2026c029812f05a2030c5068819102e282c51487731b4e13dc3aa8373066227e41f991b888d71f243b687fe85d30f4c16ac17100d1002e037806d00d601540288053001628a437c8817102a2834505846505aa28941748a050ee64d42232ca150d564cca174c5b1045227d4079878d14121d0432e8b5c85a30e2c04a809705a1002e40e80970136002c50a870305ea1aa421386af0ca22834508881904c208a44fa94290e820904419400b94020e2c00583db07e627e4198834f044e08a44fa87430e921dac3c682e8801728044a18a2507a60f440ad800b034a1192005c22913ea250c5128baf13f20f4c0ad846b073e080c23693cd064a15345048d95001628448598b5700d2003436993b080170cc4418806f00aa25a402880530cba40dc2d587af0b8a2d1c28d847d0016203450e84950f4a1cdc3a0875f143115363089163099703ac45c44bb873e25d2235c9f90716025404b89f11d7e) (ReplayFast.packedGroup 6 0x17ec026c4cf2592037a019c03308120e547f3835c806700c48d48409072a216c616835d01d21a7c2ac8553006200cc267823d01bd00ce11e849301bd00c60188b73006200cc08583950232139c0ff804c8473093c12c8a588197037c1af404d804e116c11c804d01960fcc5da843502b60f44170846d03c61bfc55d8ad51f823da2170c30305c10136005802708b604dc1a186d5009a263455b8ac70b8e348c0cb87b922550136013845b06860db42e380c3009a213c15bc7b9088101360268d848567002c42787b9201508e6005845b026e0ebc19c82b304721b544e387bb07ca1ee415b836d17a20bba1b6cab90d562aea15bc00b06d908e600583af05660ce422d81370472271c3dd83e50f720adc1b6c98d156e0bbe02d892709e50ade2f58beb00161ee402d848b124e13cc55d42b388b6089414886d504710a464e3884e8473002c017845b026e2b7452f8ad1134a2b0c15b8ae683ff002c0178027006604dc085839509ce080c30d888f027608e404d83db22ae167c1128e1b19fa0ce43548651101a213c56e8a5f15a2269456181ff0a7e323a11cc02712fe0c1c238856524b625b4395413b87e62082026c3f306bd00c6018804d08761014901404d8062013400d810b072a046427382ef04720dec8e0829102764e8c15985b306da334c55d436d801600bc7f88d592252215c2d48bd10e761ccc4588d03125e143c45442b3a74604ec8e0880b17ae0db455d82b315cd0db640586b517b20db42f542b3801600bc19e833b1016356408c834317a219c4812842b06da2ccc58785ed11a2035c1594291a3821124148833908aa0f6c1f9884f15190dee273837b07b6455c1f9852b24860f04224884f104a0a421e0d2430ca248ac19c84250e7a0f04354815b0c950dee273850d0ada2adc55d8ac308921ad4610883110d648ac20f896528264bac1e9894101ea0dec25089a68adb139c22a8e75103a04ec2d485c9092a33a43a0450f820a3d02286c65108aa1122281c1910abd115659b8291100606a2148c02f0016407c7f8829115922b9c4ca88571a3e213c22f91c68523002c0178ff1203e25ec5998d03161e247c46e8455131a294c27985af1dce042414844f38b8a11fc9f84455801600bc7f8901f12f62ccc48f912920f2323c24085450939112655b8abb158635dc35a8831054908e600d804d00620bbc08c84e7081211248768651167a0b3c11c845518e2002c01784090c560e5459b901f1fe213cc2128dc91cb22e1c3df88bf0f4e239c153851289e7002c017920915022a145eb85c50d6a22c45b685e9199a24bc2644455900620f47de897d150229fc35a85c70dfe06449c742399f6a0af411c8b29010d1126204839508922b3455f85a913a630b2224c01b0062013420482ef08aa31a42244455801600bc41c862b100e202c33d901f1fe2334c4f787c3204a3a2455b88b1083e48242d6893507a20a9c62c4449809a0bbc1ca8449018630b2224c5c70466334c55b42ef8c820bbc2048c69072a1d9461642ef903a0172152c02f023e34ac22a40cb950629fc6b08a848063013408584e700621014901839502320a9406582e7181100c6026810b0232139c01882a501960fcc194843106060f42065ce0f072a046409b80cb08120a9461680c305de216c32882330b8e405455c42ef95d2184c3b242a5801600bc09b8e0f054a26a45308ae915be184c5628ad3151e0ade33983a903fe157a152c02f0016384c39e886b10ce047c9878a83150229fc21687cf0f8622c485089351b89032e40e8fd51132017439e886b083e11bc1ed83f3044900c630a80ed00624a02026c01b0216139c101861b009a119417780670a76167c15287310d521bcc19482f71faa0e541a180cb075e0fcc224846d056e107c43587508893002c0178fd515ba2b4457e911d1ab2047c7188d171dd23712152c46505de167c29d804d0c36080c00d83950686139c328868f0ab2032c1d784490a1e12dc15b82a489bf1dec529444180162f4422042b79faa0adc26f4449875e3f5426f82b700aa219c3c18e44856f002c09b884f056e26244558ab92256063431b42b7801600bc4278449131a2b1c8958bfd031a0adc7b444df801626a457e8ac515a611044274499802e3ec2232c89516e10bbe30d915724060134101801b09ce0e54a1580cb9faa1fb417780cb01f2054c0618465162e416c55c446597a2215c2328a83207a2a32232c02f0016356419c873d1fe2015459983b685df002c7ea89a915be2bf45628a8f0cba348c3dc8c8f0f760ce41f2847f1a35032e72c90631505013630d82030196109c8ab8c0f24661bd400d82ef093200342ce872909be2f8c232804d1ab215b480f44df8406032c30d84270f5912668ab81b512ca1196017800b17c611945468a8f150225f453f8bfd10ae347c587845f17fd1196005802f0c560e5419c84651cb23fc42128e6b09323722232c46515f90bbe30d82030196109c8ab8c0f00360e5404590d7007e0e54101861b084e455c23e92330dea042c2738be305de0134398850d0a061d02177c00b005e0e548ab847d05de18ac26f84f30672396473584251b92407c24cc0f9170e408c0a988bf00fa126407488e7120e20340348219059e1e74289c3bf078e06340df44f3801600bc1778a8d1502292c53f8d5910ae347c3bd88b11276)) (q (ReplayFast.packedGroup 6 0xe8c3a8880f022e1f24372473195a22acc8b78a448dcb2044409880f022e006472b86e504a631f47ea88670e162a9c51c80410e861b7e113827c8c1f1b7c137880f00322e147ea88970c1e045c40988111cae013c10487310ea32b2c56b89b7147d1cc672b826f105e1dac00c880f022e204c40882530df21c2c4c68ac7154e28e436287c9070a35143ac8d9d10d210ac26a871981f61d4a38bc319227611ba389c4b322751c2e58f87098d7e44c4381cc5f14751be640786f39972045a36fc019101e045c40988110dbe1b965298a5512c6296236fc60f112e377a166c103070a0de2017c02f0599002e005877680e7002c03940fd801603f236ec00b1c451b6e017800b16351b66017800b1c691b56017800b20451b2e017800b0f9919e6017800b1819114601784508ceb00bc00587f08ce7002c0178f1089ab00bc00584d48c8b00bc005893e808b00bc00580448c73002c017887a8c63002c01787e0807b002c017803c8107002c04145d1801617420e9c00b03a50ef6017800b077918be017800b17310ede00583b68c27002c8e646078016229a1a0c02f06810be6017800b05f117d600586788bdf002c80545eb801600bc62145e9801600bc78e4161805e002c0b045e7805e002c3ec45c1805e002c75745bf801600bc62645bb801644aa2dbc00b224515be01785b68adb002c85b453f805e26ba28bc02f1995145600586388a1f002c7c6450d8016288a284c00b1f7113ce017800b1dc1135e0178ee6894300bc749447d80163a92232c02f00163b1a22ac02f0016286a224c00b1e6d10ee017800b1669109e0178a0e84e300bc0058270883b00bc7014405805e33621e3c02f0016389a1e0c02f11590ed601788a4871700bc454437b805e2caa1b6c02f00162c3a196c02f0016340a195c00b005e2cca181c02f001622c2177c02f001622fa03ec02f001601f2114c00b115d086e0058dce80b7002c02d4207801622f20fcc00b165d06860058c54817f00bc0058d988177002c5aa408780162c5200cc813102202fc00c92c503f2021c8d9860f0dca43440d08f0d1172113c05e40878032204440981f924c202fc96286e5101e045c86884b3043650a46d6899f01761e9c3fa905d040d017e54c832b152900664088813017e395c00c805f1026204440781172852091417182eb010e1d048fe83d1044b107c87e4087803250a412082eb05c6091402f88131022203c08b808707ae2fa413c9228810f204c40880bf09560064a1482410476091440780f51bc1006602f8813102202fc4078117222e0064a148087236612cc255806902e605d411b820793d62fa200cc813102202fc88b8813102202fca14823d010e00648d984ab02e62282043cfe10e81017e4098811017e50a4043911713be04fc196852b00d2017c077823d045205cc1e18f3280bf204c40880bf010e445c09f832d0a56277ca14805f00d2203c1238de1262205d44d8814c810f50a44078241048a0b8c11d82eb1652021c6f0405f80be090411b83c30c8a01a407280c083f319f405f41d19a76154c30c4149801600bc2608514828740747ec409b83b2265a026c339151500ce41e8cf08063018c103401b80363724542401b987a3724541400f80622064018800f0406182c00d86d1084e455c1c5401b8062003c00d83f3013600cc385838a8067003c2328031072a006c1f9809b111e3f5410191a90c16042c026859f11861ca435486d9001a10c4019846d15be2bf40e8875105c2275a026c3952856006a019c6a90dba1b64663886b001a0b0c627401b8062003c0199157003601341c5409b88ca080c30591a902160e540fc8148809b182c38487130291006e01891a9001e119404d820316ee006c019915702160e540a1804d0d521cc42b2837a8287006c42782250ea23d0c6154033801e119404d8031040646a4305810b0b3e2ddc00d80330e521aa4026884f19e21d42026ccf114c22b7c5478af103a21d4431b8339076a4bf2019c0312352003c232809b0406167c5bb801b00ce042c1ca8651109e0f6c4bf91190715006e5468aef1e862bf2007c0312352006c08584e70066003c02683db22ae0fcc29d88190286026604c8d84828700bc22d884f15ba26945618ae7151a2bbc73185ab0672231c40685c502861cdc0538e3282870a441bb8a5f04a62bba026c39506ba013401980310c16042c1ca881d047a12bc06584cf0926153c288835f02860c1c40b889883ff07dc0878152816709141ae404d872a4c72007c031103a003c40c8260801f0e5400780b322ae00c4305803303fe0bbc96481390606003423e91a9009a0db21bdd15b00d10db61779157072a0d7c940920f1a0d0c0e8d486e3083a4a02177c10f0dce17ea0ffc0310c160e5440e81fe8167003c019881d004e00c4305810b072a019c44c804d12fe0fcc05981ff89ae133c09c8261259104e606f803902a502ce03285fb25823354284405d801600bc19c8dc90e7a109472c8ff1203e15bc713807d016602bc483880d08860f1c169879c801f00c401991a9103a013463c800f0c1620642fd82610272145a007c3950062207400784d704c20d7c6b29156809b00c46f186a9004e00cc40e8899072a0bbc40e802700ba2f8c40c8cf0801f207430581430262206413081ff009a003a177c3f321e507fe40c82610c16) (ReplayFast.packedGroup 6 0xf6c5cf84b30e92089c9d582370a52177406180e10bca0d5a090d1451c8e1adc57d8ae9156a2b7c5158a7915e241bc5698131148e0e3c090865110b60f6c6c48b9e82434514099811b8242054c3db811b228a1adc2f292db0262383c65c8cb115c104868a28e4715f62ad49348779023734148a286b702aa2ba455a8adf151e29e46588e0f0262291c08d80c501f6059c2dc80b882372ba455a85950e0a2b7c65886ad14f2051c08d8121050e0d4a0aac6b719e2006c75387c91865054e72386b715ca2ac46908ada828f2ba44d48ab515be2bc465888c70d62021c1bb41339c56384c54741319772451435b86030266060c6a986990d0e21440a9813124de194403a8a7d150a051c6584153857a27fc73e8ea10a5e206476041339772180c8a286b71c8e05548f183f91aa61a643438619057a04cc070803907a2116422981528267180c25184cf03fe40d49c28731026614420aac60302aa451435b81e515062a3c542883b0d5e206465c8a868307451435b8e4710b617648f183db018604c403a8db0826304c442d8d7d0bad04c61cf81e5228a1adc5dc869b1aa61a6430c8851064e060c2ea80e103fe180400686ef18a64c8c9e68579026217ea300c10f19b6077c2fd8491903212420ffc4d91ae5060e1cf903503fe060c2558c1e82ab0ebc0f286b70c020e7c024815510b63e8c5cf41558d3218649c287cd206a055425180388f9b0384267908c8c03451435b807483cb1a1c0f286008f6f1dac3dad1450d6e391c3a18741096612ac5cf8d7b1d42216c1718d52830b1a646a98687226e061463f46198d32354c34382bb0c310b2e1cf82ca8f5b3fbc6ec479d8cda1d423ccc7cf06d91e262158f00892312443c44797933e34623c7c32b061d1e2e3d78adc8f13136493547879016201400c47238e421c8c1834089998212cc0444781973e47923becdb506d91d56496832c8e9f016c49347319fd21bba168c78d05a11c2e3c682d11edd1c2642d82ed1aa51c0e92d936a8df31a4442d46f381da0e6412183608a6f03bc29b462384861e345ce461fa7561d2204fc09f0e91185e25880f31d390e8e74083a28c1f08bc1f3907c88bb2bcc1c18a7287471f0c579439781ea19321b7c3f9153d0c3e3db87b503410ace5728acf1fca1aac0138ada839738540e58a5c807708f47da402590120e1c02285171b1a0cb200cc36f0bd9004600c8e11101e00640128fd5022e204c01d80111c1e20443c4403b8022009401d8ae7101e0064408862280770acc4078019004a3f5440980111c1e045c187860f0076185c1cb8a3c807700ec40788130032004470783a30662045c15985b1142e187c408845d135a2fa42d8880f003200947ea8117109e0f6c80a461f8c1e0c3c15980190022194461f86570bb2175c51e80eb1e1a12cc75080e10c3b0aec034460f8566203c00c88130022383c45143a3856616c44078019102600447078c87101e045c008881115c20acc00c80251faa204c70783978cae16c41d482a4861f00ec4078019004a3f5440980111c1e045c408845b061e2b8455e8c511ab20a92187ce0f0de500ee01d82b3804a006456e881100222b54407881318d900ee008880f022e204401d830f072e3a9c67a82b30f92185c51f43979022204c4078011004a006418785b11c1e045c3e489990f010c3e0088025101e00647ea88131c1e219c08b42b3804a0e5c40882b3147e369430742b3a1a617c4076878f16d108261c5832c80ab14a43d2403b8022203c0128a77102229bc87d8116804b00644078117004a20ec5d68e12804b203c40980190022383c08b881126a600640088893007600947408e471c7a1e2c4b7403b9126203c08b842517822fa2012c80f102600640088e0f10de045a008c7311306204c407801900aa0acc01d830f04de013c1048117004a004437c83a31faa1bca1d1c1370e122b1c5358a390cba3122187c03b04de00941874011807609bc40780250022187201dc0550e6200941d18ac314d22944146803b17d10e8e159873110260064012813707462b1c52a874f155213043c58e5b0e050e8e02a8731112e009400c88130e161d3c5248a5314be32fc6288a2d0746187a385c2b300aa203c40981170e1629ac53386bf21b91c2e39888130e162b44529878b1cb628e4069903c8e171cc43858ab3149e19746288a350f16396a385c80f022e1afc86e82b380aa00643988025102620445658abd185629c46288a3f1cb60acc3c58a5885672af45658c2b18a228fc13783a315de2af456b8897207a030c7ce902b009d015640780250e621df46d2804f04121d541a180191faa204c09b811710221e1c4f080550e1626345638a390cba1f243dd8dc90fe60aca3c3c8111026203c08b80191faa1e1c3c4ccb915951e1e4088813101e00646d280250e621df40278209026e31723c0cfd515ae2bbc61585d08413082439845d18c6e18cc39e85d08eab203c01287310efa369430ec811004a2af43988813003204dc027875504131874104477d8e9e00423bbc7b90ecf0dec0d047659d122b323aaca37156e33ec552475186560682398c0191c211be63988a5e8dcb0af41d0d05d03ad00965c288110742203c00c8fd5022e204c54d87c90049183e72b8811101e00647ea81170e161be21d0c019101e045c4098811170a183c1be88270742))) (q (q (ReplayFast.packedGroup 6 0x203410c88cb04b611e413780b71ac6030c13983531572089c9ba80e0837f004456d8add083e0c2c53686f51b4e21ac5c387d10d520cc480f8c5b0daa273c101872d104a1cbc30885648317062c4538adf1ffe225420f83f9173e112c0998695176e1cb20c5c8a715be107c0088adb061629b42cd83310ac62a0c0998fff07b60d44221901f13262e1c62d818b0e6206fa2b1c4310ac5166e44a859b2311229e21a8a831286004456d830b14da0a2456e487b8f721d42412c33100222b6c4c88bfd10d61aa4396901d15721eec61c8c5b203e21ea3f8c01115b61dfc3ba88a715510c2e4138845104a2b7c7ea88a915ae22c437a8827104a2b7c4228fd50fe20c2c20f88ad15722ff44c886d50b52117c3dd8272915b209456f882711522b5c4228fd50fe20c2c20f8a830dea17c451d88ad11633564457c819158d22b61488b8717fa264436a832d169e040c0178fad1157238c55447f1904e209456f8291108a3f5437a8991075e109419c8e590fe22e1c80f80f9072a080c614889715710c2e41388a915ae2a0c5cd8b1d200a0af440c91bf00222b6c413882515be22a456b88451faa2b1c7fb8bfd1ab20cac4c887bb0f7206845d7818714aa117c55c88e30be222e480e830b155228ec33b85dd01864382454c01115b6209456f8827108a3f545f0876d0f92219c0e486f513222ff474d8a83175e2954022825308c217aa419c1e703d920964138825173515d61c98574904b20944198a82914f238c56b47f19506004456d87f106723fc2452c94d1c0121fe34791870bad1f762cf89be8523004456d87dd070e295414891a515ad0a4643f87dd152e2a0c1488e9b104a2b7a44bc99306560eda43fc7dd10fe2ebc54b487f802221fc56d429180222b6c148887f870e2952148c7dd108a21fc55c845b04862a5c5d7829107b62c8c8dc487f80221f7456d83890de628ea3eec01115b60e0c5364661832e17ba16ec7ff05ba151c0fc44e58e6e0e2a158cad7066213940088adb15be21147ea83311fe236bc61c85bd132221fc12b82b106da19845a38270856322044c8801115b62b7c4228fd505620cc47f88c390fba2f943dc88938c0e1ffa440c0110eda2b6a43fc99100222b6c56f88451faa0cc47f88daf187243bc43d876d08c121ee2de832b06da0bbc0d0866111be347c5a3854b1a5e0422158c3311fe236bc61c80770b7a1dd4307825319ca11841b689010cc20ac45a38ca704e120de06385c8904b009c0bf8add106e004456d899110be205c40a8ac7104a0ce4154874b25fa21be21189bb109701143e580248553009c42f83931982090c0448361092a2ae432082a8906710d44478baf07e6401416182e1105f37646e887e9001920b68c5802715aa2a5c413c94315b92096578802715ad208608383750993072464c43458b924cbc06b427390622f5c68f875082570cc44188ff1101a38fc61c837706ea04ac51c8d1f0bda142464c412b8662034c4a385c7025609cc1a242a391c6139c56288190c82291c569810314f2034c08b8afb0bca1d346a187ed281241dc2f681c9065a24b415184c8903f10bc1778918903b0e7c06e814e851711c41458472902708dc3c28d26854b345415247e18cae32c2185c5d3096612ac75082bd058a0c2c034475b85c20f52202c8311a561bf442784050a8e16ea3a5ca55004e2982000c00700021d3a330c74b0cc219744c481f88e97264455c866f03f10d16338866f06a60d4410983e704233ce4103420d80222b6c55c80d3071e171c106884d06ad08360088adb1572034c2e38991071e08342e487e101a6171c338866f071e1eec103892311ee07e447681a1068a0d447d4821106f50d16069838f0b8e0834338866f182217241a2880d042612741188c3709d7262c870420d900a212c1a841c19572034c0088adb071e202c1a982270f8e0f9c60a85af0b5a201c4c887790f72204c33981f9040e125452a838b041a1d2c3c28ad70eb61d6427581c10d95204e0088adb1572034c2e485cd109a1f1a09ec609040604f2408c32b03420e1c885480f87223af23fac0770b7e29b23f8ca3b15060e2493384250672406c36a47ed86623eba3f3c07d121d1f86198847e8fbf44dc42d8d4d0e851f66403921b0b8a171c23f849b04c21cec39b8aea8627029c1ba4015802a00e2135c26904d60c4c6f845cb8046007c2e5474f8e9e12723e6cf4f17a224c464547b794ce034c51a40a98152062c0b4473197b60db22bacbab1a1212bc8ab4447888e15542ba470982ee0f4a377c11f06d918062cb805b12750c2e0b880c084470c2c11145799efa11c2247c48f0e81128e3dd84398f7207e21e0c7bb03f10a1e19587bb0341098606680d50ecd07fe1e08d0083e710e40f941e5918e184a0aac11b0812054e207885a82430e54440411b82360fe409086b702a6354c15e81551d4e3ef496541559c8e1adc3db812102360fe45fd81530ca2354c15e815515522b5c2ca87c90ffe0c6438487b504821e420aacd2102a9054e35b811b228a391c8f1411b82421adc0a9811b14de3bc461e8a6c8237391c35b812102a6079470981470ca2046a0f2ce1315ca2bb456d86af197105565558d1d155904860a981211c8e451435b91e31aa61a6415e81550f221ed20c1c1f905f10556120878082a7391c13087b4828f391c3da885b0f22) (ReplayFast.packedGroup 6 0x51c0488add2822369a090c0b715aa2f645634091828e04840e884c90c32216c53683c90121051e0a38a8283a3105456b82e903a22a0c2538a6d08b208f440b8ac7016e2b543a484950962344455444a7952e451403b8adc83a3005c00881d115b50ba600b801115b6051c54181d1858a362c0a683db03460ba40e8806705622fc486c8a6c828f2b7c71584a715ba051c264c619047a2fbc97f414795be38ac2538add082a18641d780b700222b6c53680750e8a051c54b44a7882a2b5c05b8ad51322230488980e70656143a22cc41515ae004456d876b0fe2268c3a28a54889703cc5544449a28a2a5a20ac815115e02dc56a8adf082a107c61086b515065044436412180222b6c1c4838707062a5c51d8a5514da102411a8120882b2b7c20a8add002202dc2248a83016e2b5461088ae88930b145d090071139105605b8ad5132220c418a8a831be2362ca0988c90f7e0f6c35c8869109e10ac3dc87bb0f390c5619c8291016e2b544c8873d0d723fc433a40b7816e2a5a185c2bd0d2d0b560e284c8856342f4259874906b61772106c5fd1171077e1b1835f048610520bec4a701c102de05b87bf02fa1aa40ef8adf041a22547d98866841b077c56f80b702fa1aa43df8867026642bc7ea41df82fa02dc37a885f12da1fac56c87af105905f61858a6d00222b6c1c1817c838316d4406417d80222b6c1858a6d03822b5c3b6817d15be02dc3df899112862b7403b8817158e508c19881df0fd21fac00681b5041a200404b8759098a096440f8612841b02dc0be8adf061629b40088adb03822b5c4a18add102e2b1c0ef87e90fd600340da89910f7e011452a876d1b3a0cc4a1187bb1ac608345548bc7100e1ee4317420d816e05f456f830b14da250c56e8817158e077c3f487eb001a07ec15889530c1a186c1068a3a856305f456f894315ba0c2c53687bb111e264439580f30ca22ae464087b904c1077e4a18e8a838305f440a8ade82fb02dc3df830b14da26444a18add1f661eec3dc81c11ba607e46d380b712862b747d987bb0f7207040ef817d15ad077e0088adb016e1efc1858a6d13221db45f08867109e07241f481f90342242c215853f06561ffc230825302f105f63df842b02f907064a18add1f66077c0e0830b0f5e2b6416a87b90f761bd44c88651056216f430884491e1a061c174806711710ba692b8ea085632ae405b87bf12863ecc56e8da713221eec3dc867103f20a4442f830b14da10ac158817d903205f20e0c01115b60c2c53680b705221ebc56c82d5062a1ee43dd86f5132228ec0e082e907b644ec427844b15721fbc405820c889716f425984490e92089c6af41c1816e0c2c53686510e3611640e0901d057a27fc1ea857d2126382a0efc30b14da02dc4a18fb315ba1ebc56c82d5062a1ee43dd81df0ca2112c22c81c1203a1a4c34782bd13fe0f54750857d212606049748749011607ec8b387a8838328ec4c88ab91c32171c2d681c10b9a30e43a744598ca2327a225c1df0ca20c2c05b89431f662b743d78ad905aa0c541018c9f08e611c4184839f2006459c4ff857d21261d220efc30b016e250c7d98add0f5e2b6416a831503be0ba4101872b0e5a11cc238861b0aee0e7c078806720050ba60088adb061629b405b87af15b20b5418a87b90f76264451d82e9157238641068565187216b43e3805b109a249c24e85cc85d30c2c1744315883e158c5f087e515ad0ba66c5844b062a12ac75082bd05d1112e25983158bba3afc1e941df861602dc3df894315ba1ebc56c82d514da44ec1fb8da7083e077c18a8aa90896161c2bb854f0aaa1ffc3d5932306320f3400681fb0e5611d40f081411dfa28ec2ee85648897250c56e830b05aa44ec18a8aa914da3ecc1ed884f0f721eec14886f513221cb41018a3b0aca16f425984490e92089c4904315861629b42cf8727137e18343028a3b026e08320efc94315ba0c2c536801115b61de43b68aa915ae238c40c859f137e077a16aca6d051301dc54141df957204dc14889910cee04aa0dfc31503be160c006418b86623fc205bc827061629b44c88845173602dc56f8fd50fea2a0c0df87bb031506fe148818707d2213c61c819915720d5c11387491cfa221a05bcb9b016e004456d830b14da223c6ec8fef05122a0a0c5cb9b108a062c05b830b14da26447d987f5150637c43d287a7058606fc225884f07b60f4c035c2c3057a01ac00685251d8a0b52225c9910f7207e44228fb30dea1944426844917fa0c2c536836d0aba1f3c006817d118644543048a3a837f00446d78ada8317250c56e8b9b061629b44a18add031606fc390871d089611622b2c1c10419116614887af15b21e942b8854f0a6a3c341588ab8837f250c56e8b9b037e2b5c225c7a50ae2153c8498e5101e106fe0c58adf00222b6c4a18add061626443fa8a830b0e02dc3e4876d0ffe1ebc18c8ad90f4a1e9c2a782bd2276371c034418b80222b6c4a18add016e0c2c536888f1bb20a245418fef173502de0088adb061629b41c180b7114e2b7c0c58add083e0c2c4c887f51506369c2b18e790ae21e9205bc0b7114e062c7ea81bf15bd02de0088adb114e2b7c0c58add1faa107c1858a6d0dea2644229845917c21fd454187bb1b4e40944358b871cf21f44198901f18b60dcc19686d501f209245c889cf0bc6)) (q (ReplayFast.packedGroup 6 0xdc452a8e6709aa2aa4093855d24d5049e4c8808708f205c409940bb80222b6c3b68adf0f9202dc56a8d9d07a20a9c1e989910d761ae405d9151024e1d6465982590b6e295496f846505b2216c2ca81a5155204ce3c68456824f004456d83830662264440087351fe20db442d92e3076902ee56c873315be02dc56a86b915b216943e98d331d761e844f9921f05f6120c28e89330a2901c605b805300122b74038912115be383c016407180122b7402983f9030a2b1c04b8ab9016e2b540088adb0eda0b5402983af017e508c269899110be3894038880101761d6204bc1271002002456e805322422b7c3e4801115b61db405b89910eb21d5c25b8097158e383c2619315017621da04bc127012e002456e874d02aa014c8908adf003629b409885ff026600b420f91511aa6253a099c01115b61aa443182f50bf5049e0048add0e9a025c0aa84e700a6448456f87c900222b6c3b680b715aa01c42ef8be110ce072435c842b065a24b4073825301e62952073c7590eba1cd4263409780222b6c00d8a6d00122b7402991210b4a2b643998adf0f921db41d780b715aa26441988383144e42d45f086bb0d7210ac03e8d9d11f21ec43d9823103a501c656f80b700e1014e029800915ba025c4458b8f0ca2039c554812715b221545cf8b670ab2187a093c01115b602dc56a8ab90ee6217c00d8a6d15060ccc3998b27101a16a42ca87c1199e2cb4658941f0e0a12fc17881bd0d9e0bbc4a540e7812e014c541800915ba048456c89e901cd04864458855173e2d9c257861e81cf004456d8ab91102002456e8b8f1116006c536833313221ccc40685ad0f82039c52a838d1d463c2c761834102371ec40d040e7999e12dc0048add003629b419988550f1a006c536801115b60f6c5cf87ef095e155c7378a3a812f006c5368a830666004456d80b715aa2b7c0998075012e2aa43c689ab15b21db43e98733101a1d5c89280e71182444c3aa83de812f006c0088adb016e2a0c03a826f02662b7c56a877301ce2304889807d0f9216544878eaa81030b6418f40539506002456e874d00364514029811b15b23a1c56f40539506002456e801b016e014c7b78b8f15be04cc038ce0f1971014e6a982d10816450a004c01b14da0a243dc801115b602dc56a801b14da1db40298ab90f76211422d80711322002452a8081024e06840fc8849015a048478584a0810326440088adb016e2b543b687bb0522049c0fc8071168e1d34040884f069e02b4339847b012d00260088adb003629b414880b715aa014c55c87af15b204dc4228fd5086a116c40185c50b8e30441378071024e1db43a68991040e22dc47b804300120984118847b069e025c1ed83d307a21efc6c584148013081c49181f90012095424e86070b120be4a0f413780222b6c05b8ad5003629b40298ab9108a116c03881270eda26443dc87bb03f2068405681211b3a1282090c80d0b8e1cdc39a8260815b1f2c17c4071900a276c4274053803629b4198801b14da004414880b700a609bc038812115aa264409b87bb028e0d44427834f0ca219ac03982070342203446a88f70159051e00d8a6d016e1eec09087cb15aa26443dc884d030504de00d8a6d00e204843e580b715aa26443dc87bb108e060a090c0b705222b546ea866d07d21fe409b407180a609bc00d8a6d052202dc56a80710f721eec0908dd50cda0fa43fe8137900a364c1a8412180222b6c3b682911322181c17882f319bd01c605b8ad5283e112a029c3af14aa004456d801b14da0a443b68991066248c4129860f06e60ddc56c81c500e202fc6ce8a2710021cd46b187b9040e0e2c05280a7095634da00dc0b715aa004456d899100362b74148812115ae051c0e883af026e17c451d82e914aa094c029881715be3f5446491130f9232e4513875d053e20243a980fb0b81014e1298a3b016e2b540088adb13222b1c33b82a9008a014c05f42e9811204da154cb4f06f22024405833b067a1e1c12c83a90a1904de0e883af0242051c56b801b15ba004456d8291016e2b544c88ab908b62ebc52a82530552205c5638137079201144e783a9017e0de2154c25315ba004456d80b715aa264456f8fd51192444c5fe8cb9109e1ee4408829f27a50a06215828083a32a0c19c801b0132048456b8add00222b6c14889911d362b7c40b8ac7055229544378b4282431d3400d80b70242116c40a82e8824320540e88ad900e2006c56e80b715aa2b7c7ea83151506206456381211a7e107c3df9005163a105603587a4803710245b9801b0e9a216c328840f05d3206455c8adf016e2b5456381371c1e32046bb8c871962140c37f401b96e62b7c204801115b6264456b81470f92006c52a838704a6365c42d8cb31b3a1d742158651081e200440384870ea62ae465c85c70a2a029c1da401b96e62b7c56b87c9016e2ebc00d41d1816e0ba45638ad50f5e2b7420a8a831842074220ac7af15ba02dc1748ac715aa2ea44458cd315bd0f261f98845016e0e542f8835f1572116c65042e985d23a245418baf14aa48c470e42e98f1607462048185977e2b7a0a3c88115ad024634d818480e302442248add012207440388147150501c6148801115b602440e8841f082a2b5c038833914da4bf41ba823d14aa205c8888676828f0b1490287e90f4d02460e8841f15be) (ReplayFast.packedGroup 6 0x440ef445d802211722bbc01124b9072e00881ca85670044159404d80220132005c0110015159600892248abf00447cd451d80222d7a286c0112511140e0088e5c89fb004490b44d38022478a1d6c01107591326008889a897f004452e44a780222b92243c01113411196008889c88b7004457943ab80220eaa22cc0111131112e0088af88893004455844158022189a1efc011159d0f2e00886248793004431443c780222b021e1c01114e90e5e0088a4286ff004440d436f80221e4211ac01115d9070e11a9316816b18cc31d81c301690d5e53b865714dd07c60088a9e8033130400c416d8022453c54f415fa0de2a52013c011004e002456785b10566026457c8e090c6504fe0088f44813302645ac802723810266008836f027e002441a8fd502be1f8c04c8b45087a2bbc3df8af910020d5c0f883d307a205b415e806909521d24121895a83e30d5c09f8009106a0dbc7ea815f01322d143f4880314ee0dfc24a9093095612a44ff8c9100d23e540b68a4503e217142e48651018606ca1bfc13f1faa205c3a4813f001220d453b836f002e3f540af8099168a10f43cb8227002204fc004883515a22be41c18fd502be1f8c5a28aef0eda06d43df89a5100a20041a9875706f2099c06680f315850d5e09f8099001220d41ab837f00220f6c1b7813f001220d40af8fd50fc62bbc57c876d0f7e200440b8397094a099c3ab4397827e002441a8a77100a361c3a4437f827e002441a809907e62a821bcc8010eb21d5c6ce82590a190dbe008813f01323f540af8b45087a0dbc0a680a507a6002441a87e315de2be43b681b50f7e26944028801102e2b441ab837901f21d5c6ce8faf0a190de609f8099001220d47ea815f168a10f41b783d306ae0f6c0a6880510060304061835114ee02141ad885919210dbe09f80991faa057c5a28177002204fc7ea815f0fd202640048835168a10f469d90931b160f6c57c8749044e08f427e435780222be41c18aa107e629da18fc4150f4d057e09f8009106a057c550430581ba03020afc011027e002441a8fd501321e943d3815f00d62ed453b843515f20f4c1ed913b20fa154458541bf838a02fa0c1c88f1bb1057e09f8df1013104fe0138be302be060c07a82c50f4e057c0138be3030603d40bd8175060a4ca409f8069001a36e46f9418382be0c144ef415f804e060c0af83788307009c5f181bf030615ec0af831e8307009c0af8aa1037e009c5f1913b0a562d940c141bf804e2f8c0df85310f460f642b180271f922a820dfc64f004e2f8c4ff8583113e0e5c3289049222e06fc1ec82c31bc60f0c060835702bf20c40af8aa2860b190c3d2802717c60dbc07a864302f60f2c0138be306de03d432181750b020c121b7c643004e34ec5f1431f863e009c5f1836f01ea190c5b2436f804e2f8c6f8836e863f009c5f1831f06f3005c1b7c18315410c7e0bd81750a6627fc99180690a420032182c9a70ab227fc0344183804e2f8c18f830503060dba182d1ef0c9a158c182436f958603e40138be306de158c2988bc30c9e3274568436f804e2f8c07c83d9269e0b0c2a9864f0d52378c99e431f804e2f8c18f818306de030c32888030b8e2b0a1b7c0c1004e2f8c1b78563174a0de41ec82c31bc50de618f8ad11586009c5f180c10a662e94354836f0ac60f4c38f8493096e3d3a1b7d04d17490d5e5618ca115a10c7e0138be30c9a14ac2bd913b15410c4e5518ed31b4e2a8217cca470c062bf408b89a905f229e4198926906262ba455183f902622bdc18a83551caa40d47c58ab50ca212ac004877919621ab435888190122280c5788e6d014a021c90f43158186216c2ea8d36862715cc3488c1a85f317c455142f58022321c56742f38af211d2174c6b90ce90b56013800884130dfc19890ef20361fb4125820885a32b849f492868553088435942a7952a33d4519429191462b22144c489071507465498653153107065d088511b1e354a0dec5830aee1ca20c2cb45205d060e342911722760af41eb417d95c62b845648733268105c600f802106ad051e008836f10b504de5f48a8a822f045c57d413382fa1762093c50d066e0702055c0ab062501765c3833900ba00141e340b790b60f6c8d7405390b60f4415e8d52805b1d4c2f6401b866e0e2a004ca9700122b5c40a802d15ba1ee405b805315aa2b7c35d802d15ba006c5368fd50f7627bc6ea8991017707e45fe836c80a700b405b800915ae3f5456a8adf00a6412c68a8c031156116a029c0b7005a2b747ea8adf023e006c53687bb15aa37544c88053083a07e433586fc80a700b405b8ad515be3f544f786ee805b002456b8053102a2b7c39e8a8307f200b4029800915ae02dc56a88e310b633cc554402d80a6006c536800915ae205456f802d158e02dc56a8d770e7a2a0c1fc8ab91926305c42d86511962157a04bc2e108d901c683d851280a7002456b80b7005a2054707402d9c3a00260088adb003629b405b8ad51322002456e805307f2025c55c80710bbe02ec20f84350ac62b7c2ae83310706316c1b98259005a1aec2db832d11ba216c3288b4718920422016c41f005902ee0048add00e2004456d80971572014c1fc874d003629b44c8881707a60f4456f815b0f921db46ce80bb224a21b44338ca315b210b44008d8b22a21d5c3ac8cb300d6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x159602484a50aca0c8a0cdc19b05be081a262c7710eda12fa07ec34311c603cc005838d0bc601d44b8881f01fa07d466387af23f103f6412926f15d229845788ad3148e39b426987750f66333c3d8873328461a1c262905702021aac07e4825a39620e44bb933709a61a1c84c8c60903f2bdc5668ae32566472c84c86b51a7e15ec40ec68709a5178e079800b11c6250c8b285e315ee472c84c87d38cfa159a2f1d1930fa61ebc4d2804514bd0e361a1838d0bc51f4e3e98e6c870317941e18381072d206e5388a7314f229ac97b8a6e82370dec08d48118ca24004340434181ea192219fc33f06811fc633f868300d11b9e0bd83d2874f1a045fa40118d521922005c1f1001604fc4a1844a8017004408b813f08960e9c008811700160b5422d883f0dce08d439990ab078d0c1672184ab0c06390c86985590c5647640d2823d06091fa61af836304860eb2373c011102a045a1d3d14503e100de3a18741133e00dc2ac88510d3a06941eb4011874e0042326c4a508ae15960fe881c874f217c22d88190c9900460f8800b0fd21fc4373801108b608d442f83c7074e15941fc885b0d421a343458069048244b438f86e3057200ac20f9066805700ac3a1874902f603d4321878d091a4a4400640118022203e6e481368dcf116c11a86e7078d202e42988550d1644da1d3c3a707bd1fd6877894702111fc625f845b046a1dc467247e98fd215923f5c2531f751fa60f8845b1072129c3f583f910b6194434386af12ee129c35788e30fd11fae22d8e89026d1fa665884488fab1e1458847c788ca214a38dc68d0fa917fe07a80c0881f4ad43e6424d8bfe12c4784929d1396103c12680670c55002e00581f082371ecc08d464d8566331408b400b809a002c19883c31f6a0fcc1ca803b2856032c03285652242216c38d87c70f99002e19883c30016193420785648fc72c24042464d809a0cc432683c280170cc41e1804d001619365fa856488f31abc202433da6ca1952005c04d06620f0c5d784bf07e6129c22d800b08962dcc08b833d1032334c1ef433d88b648c411a400b878e0cc41e1833d06760e5c253845b108a193416a81170fc6206411a91250d761ae4833841f08560f4c00592b508f2195407a47e387be0acc64947d58d1601a23e6c3d7061a0aa238dc08b05521c6a3e3c1810d151b9e2d58a168dc71b9c371800c8f532154429868b173d1e8e33487f28f3b191c85680088f2f0eec6a0924d0c911e465688f4f15851e2e2638787925624bc1da8255060518b62ca8c030c5a1c123c0c1e514c91d5639987d5172515a632e85ab0ad110de3a087490f1a267a1abc5b118950a2e2f492fc83cb205c0f28a6f12f20b54535806d19ea415c3aa809914ee0d5c695884f05be122a0f2c81705161e0416a8a6b0b6207941e1843712da17944bc84351b82298c68288430e9e299c40687350c711d3e2ce861b1c35079640b82d514d625e43aa828b0132107c21a8dc11a0a15740f28780886f072c4478437064a1d3a3bfd1211a091d5644582d5171e45143288a690b56171424a877f0eaa29cc42a8749173e0fe45b393aa8eff2f04682475585aa451453485ab06021e02145c9430516205c535428b94ee026444783c312f20b543bf8755110a1efc40a8a710c32508c31c8a6723a22d140fd828b07b6213c691865114d24a2c583428b83f6223c23886cf05160a543a1477f911e0f0c4bc8a490efe22143df80450f011dfe52481cb12da1dfc3c0c81514e11dfe04c83c312f248c4129804514e61efc3e58fef14c62e244dd8761820e00923aac96d05aa16c435483250ec20e7c3aa476192da10dc44782d50b621aa423a82030eab321c517474f86fa3fac2f247458f5e11722a3c5470ffd1a961ee8e2e85bb1aac16e46a38132304a05ac80b016910ce35a8432863f37c418f462b8c561a8a34fc62b0d491a76315869e802718ac00941818c560602326c62b0d3914d631585348a7318ac29c40098c9a0022323c64700111926324800881eb03d4004417382e60022296c52d00111a1634280088d131a24004468d8d1a0022321c643001105be0b7800882eb05d4004417b82f60022343c6870011149e29380088d171a2c00446e78dce002236bc6d700111b4e36980088da31b4400446838d060022340c681001119fe33f80088cfb19f400445318a620022371c6e30011148e29180088a6714cc004452b8a56002236dc8450132375234ac8450132213a01ec83b00790b7632987cc803f007c36d41718cba3552058c8350161020e0b88082816b201405a417d8d2a05f20c5c3830315008601082dc888f430422346ed8cba1bb2019c3af00651cc641a8e208e5f32f422545918b22112a396ce7f07bd05ae306816a8e431dfc4074391872230d238fc0670f01098600f82608e3b1dfc75c471b90522242339c0210ce50c8e3c683228c431dc431046ef85aa1d82039c02100e51b3e4478dd08d671e349ff41518c220542035c2c500d51ab634c8fa289bf137c1ef469590e6129a1cdc39b094d1a4e8a083de8cef4b6c2244675a5b20f1a327d1d3026d192e93481168c53467425346279bb6121a312cb97090d186658283c28bc7385425f45a5894a3e9a2cdc64b0011162632780088afb1db43ac457b813232e4577430580720c122bcc389147d00460088f2683bf) (ReplayFast.packedGroup 6 0x29dc04c840d070204641528df9037b1f9442c401587c619dc1c1803514de1e041f68a77002a0f6c2bb837d08b2165423881e3109a1c1201ac40d09a20df42bb81cb070200541ed82b70cea080c1c18781081a0fb404c8a770762298c1f183ef279a4074236832514f200d4373800d0bbe184404681bd21ae0a5c1428769096e30ec2bf8dcd0c8d0fbe53c841f0ac62064535886b0d521afc33e8da70c8e14c477742b787060ec41f68a77081a005415b84d0850f0a1c3d243e38706072c20683810aee0df41f1832f14dd0f8e20683e311c619d21f1c383081a20644b9878114f20fb453b89790cce1012197c2030c360cba1d8c3b10cea00541c183ed14ee0f941f1878114f2026420689790f722ff40fc888709a10ec619c83830f0229e421283ed14ee026420683ef14de369c39e87bf1dde1aa440c8a6b20b619f432483b10f4d0fbe1c1878114f2103461084d087db00541ed81cb07061e0453c83810aee209453783ef07da37246108eef02621a4a1f6ca7914de211453183ed09a62454343883b0f1223244f782ee87df072c1c1878114f215dc1c0801507b62094537840d0cea20642f18a6a87db0fb402b83ee881b0e0c3b88a7708ee103403481870f0229e4538801512f21ee474d85ba8ee311dc206806907061e0453c8ef1002a0f6c2bb894310b629bc61e868c881b0e0c3c08a791de218645388771081a11723b8c3830f0229e4778801507b615dc3b8894310b629bc61e868a8ee30e0c3c08a791de21864538801507b625e404c8a771b3a3a6c140886914c6107c1b3842d1b1615f43ae8461065a1cd425b838b014a12a4294849288ef072c1c1878114f23bc400a83db0aee0c9c12082ed08ee117415e8dc914c511de1c1878114f23bc430c8a71081b487c1b38d32850f14ac0344015850e072c1c1878114f200543c28ef0802b0054143838312f2072c3c08a79070204642bb9195184e03847778ef10fa21ed43ea809914ee1d048b184b314de01a40c387b90f76232421d4287850e1dac00a81cb07060e04206809914ee213c3289195184e038448e87790ced103614380150ed6103434d8770881b1dac2bb885b081a1dc21a2c3f906231a1c42d4287802a0e0418886110aee080c1c1878114f20df46e48a631286026453b886710d20a1c354841f0e52161c3ff8319105211b2188c01507061e0453c857714de3724531831114ee0fe442d8c3d0d0d0c461c181cb0f0229e4537826f1062213c6d388670dee1f9a143c78114f21944623401587061e0453c80151de22064143401590ba0e0c00a8a770aee1e0453c8dc914c60fe423b8a6f068a0e0461e831102ea1a3432480dd0d52331422e43118aee0e0c0e5878114f2372453183f906fa216c613868b00d20c9c9e687d50622163a42ec38308ee29bc3c08a79187a21723b8c381039615dc3bc87710ced21762bb83810706005453b84770f0229e46e48a6303fa0d1442e80690d16134a42ecb11039511de2bb8383002a250c53b43458706005453b86750aee0a1c2ef834508ee250c537447783960e0c3c08a790f121dac13789ef11920cb403e892d121e22045388ef110d202041b380e6868b0e0c3c08a790aee2004401883d1076298c1fc847714de22047788383110229c43b581cb0f0229e41c0811904de21745f9886d0d7615f43ab8259065a01f446a892d121e0204263800708f60d12040c5950102507a440c785039521761c181cb06ce15f43c28a70850f0e0c00a8a770f0229e433a857714d60a1c41e883b14c60fe423b8a6f0bc701b471285e306d221b223bc8950d022172143c383002a29dc1c081cb0aee0df44408203112a0a1c205832708ed22061c18a6b0f0229e4537806d0bc6219a143c383002a29dc3c08a790aee225434b885d07f2341453184251d1237241df8edd08b900561c1878114f219d44bc8831112219bc338801514d616a45eb8bfd1ab20a1a00ac6751122197432883810aee0e0c4408a6f0406182436887290b0e00543b58675112219c433781cb07061e0453c897904de2ff43dd86070f0a3bc43ff40158cea2244338865d0cde19441c0857707062204537820303961e0453c8831108a25e41be91d117fa1eec0fc88870d26182436880150e52191c2958f7a910f215c6ac836c802b080c30d8d470f3e221c00a489187061e046238a78910f1674087488187061e0453c88310cea199c4274813885610b421d45a5801a451c84844d190321a4a06ec175127206cc06e853300110cbe0248d47065e204c99584d10b49043e305804910e6043c0ac800d002a06b4049410f821e21ca0a3ce89028e04da439c60b065d21be024878d22351676024878d0b3a186c6a38e071b75218e4b188e50d061b4c298859b02ea04da42cc5310f49214642d86470a562e7a424c06902ea1922423c7f1106b14c4416c6d30c8d20a63088826828722e40758142904f0fd41fb88b8904b2254998832712bd1f9e35d86b910c621943ff82d921721f9c0bc42a58d5e195c152481f8a56191a0eec15703ba1caa3bac40d08ad16be3e4876d0eae203465c85ad0b5216bc2b586bb0f15005688380148ee31acc22b45e38bca046433a85e30b521f2446787d107523d3c64c85a9065a0e0c08288d5125a50641a245e3a1421ad43bc8595033a300c5f58c77193206e436e8b5b084d)) (q (ReplayFast.packedGroup 6 0x12f435e8dca8ff7416c54a47978f2e17623cfca3119ea2a023cec095168a39f2153c2a715310eee84c88670d5e2b22004c009077619223ccc70115451e5e3ce87970bad1dc621e81808e8b1aac3578ad28e1f33d456947099d9e30f454c4701953a345c54a452d8a5a20b2373cbb320b62b2204fcfd307fe12cc04f85dc8dc314ac3ce46b7882a176233ac1c921bd19ae3358ebf001219242a8918e8cd717642ee870f0aa2191a274c6b710be2b8c27491cb187a1a1c42d84d307b62e7c54484b3273d13a6274864b99c21f542598d53241513a6571834310be4acc26986510d0e20ec3578cb112ee238c55740ab815603621f5c0691aa644f42ec431197661a1c1f58311173e0fe46bf886b10d22f6435486470a56472c40c84d086232ecc18844d1a04a2b321f5c68710be1f1a1c0c5310c8d0d2e7318ae6864b453404241dd8a561eaa0d7c31f163904f61f981bd014741c42b186e70019026e3df83a30f920c9411a40278a661e9200ac09b002a028c08b802705aa112c33a865d01320f0c1a5903c821f0b5402482030c36223c6a3810f03ba435c0d7869f0dc2167c70d410f8c36080c6a3810f0279009e01380f30395028e00a80a30015043e0d784d08147005404d844b0702072c01380490aee0df427486a9014619443c68b070cea199c32e84a707c6080c30d879f03aa1922051c4e90136009c00a8381039615dc1be80a310320cbc15940a38f1a2c1c359844b10be026402483c306fa08d43e49135026e21a420f810f094e116415986af0c160fac0fe832300d2028c2cec52b24d50fae23883f709a1043e3c68b070d660124101861b07d60f8c03489630b3a043c1ef44e9802a026c04c84e91032192a274c027070213a40e5837d0aee005404d8099065e192e65c823489d3072c01380f3002a129c1ef809b089602641e186750b52199c2e3834b8696213a0ecc0f507ad026e2bb81d9173e00540e58381004e026c253837d0d6601a40fe885b0d1a06bc6a38da90c1603e482b83de83b3072c013878d03b113463058049190621ca0ecc06700ca115c013409b912a209459f89bf0b3e2e7a013c015004e026c25389430aed051e0de852b1f62002432381d90b49026e0138015070215dc37a8147078e13a4268885b173e19ac22d81310a561e94004809b0c8d1346268864b002a1bd401384e909a63cb409b44e9804e00540a383c709d2072c3ea8d52828f1344325801509d2009c22481cb08ba051c33bc68d0d161f5403445e3857a27fc2b18643198511763578e60828f13a42688027039615dc2f1802709a2192c00a814708b9178e37a84d310b62e7c205852b234e3ec2274c4d10c96009c00a84490aee13a444a84a70bc604dc33b84d28d2714c42b14677802a072c2bb86510cd6116c65886af0cdf1a3434583ed00d119ae3c9800a8cd319a433283f1045224522f1c0151d3608d22f0c6650a961732274c015046a134432580270aee13a41fc85999d3604da274c855004d1346013857722420054013857711162e3c5df8b9f16ce0a3e2ac861f0015078e21a90bb08e211d44b6913b10ea3684274402783c613442bb801508960e040e5837d0e8a10d485d80270b32080c447896d08ea11c4147913b10ea1d222ccc2d5089611242538657191a3522013c2d50896112440b83df004e2d140fb84e90aff129c29fc657191913a685d8435111e25b42388183a27621d43a04027a17610d43d2851b0306009a268c01508960f0c265c077026d0d9e6ce825f0e6a0e2a12fcd9d0eb21d5c12c84d483c700541c081cb0c96078c12f87bf07461f2411a87850f4a1d0494784cb053b1f5480e425f83c6192c00a809908920e040e5857706fa097c32883670ede08d4265867510d2112c32e8425053a04da265c6110bb21f54265440da76e191a1b3c25f03c6005422587bb0c9619441c08577040600542258099090e072c1be878910ce21a46e486a9083e04dc20683670b0e0adc39481f90c2219c433a4367883e1034243826f06ce224a206c2030a7619bc89d83c7279a15321b3c66305390ade3c488670a7e21a212fc1e3002a112412f87fb0c96026443380150c960adc2c383c3089644d409b83810aee080c0e5837d0d521afc1ef86090e5213441f6901d0cea103427483671b4d13a62d584e90eb9134600a800a856f00541e1844b226a04dc1c0857703960df414ec3e30015097e00a83c30896192c1c0857703c6026422481cb06fa0adc3b7840d001508de11b825f0539103611a844b226a04dc04c83e3081a219a23bc23704be4dd2206c6bf080b20641ef42b7a26a04dc137800b07c61e2443386c50d860ada1f6c32707ea0af42cc43e384060e0c2b180dd07ea4f3206ec2030fe20f04295913b01ba01a21e0d323001a1b5c32343838a6227fc42342b78f7601f4487935683c7192c00a809907860e0425381e3056e1aec35c83830f120db21d8c5e10eb90e0e00a83c30896129c24387b90f761b6c0fc41e182f60782192d0711be21e9429885330a56158c006913b0e110ade22484a70b2a112c24386db0e0219ac1e084a701320a1214bc7d10f310a163c488c90f32219a0f1c4a708961b6c253844b090e04640f186bb0f721eec36e41e3894e026408c80358f12232443387cf084d00561c183b114c615dc00a8563006a29bc3c08a7907da) (ReplayFast.packedGroup 6 0x150c319863503221274421816911d2249a04ac02105aa1a442d582eb102a05fc1a183af07fe2fd485d879d012a2c043de8651168a003411e82430b8e1e9418f852f0a4a0294061851b17aa01a43f4841f030e046406b88d111c237bc05a8fc106c21bfc0db863486c31aac5658b4314a50bae175881700410bae19f869105d627a454e8a7b152a494454d42eb86c20cfc34882eb00420b541ff8e630186410412187cd02b62a7441f8c010ae50d86010817f15310cfe40a802085d70bac01082d5013e0742175c17f0041071e33281c684bb34b406b40298b5600a20d8c71b10b502a606f83608053171c0548f688043097401084651546027c014885510a606c419f87bf1532299461e880b14f6104c92782eb0e8d0cfe429885503621e9c3d282e516ce01a2190c7a70f4a267c947874886173a5401a86fe85fb152c2e242e38c4e25e216bc83b08350976270802108ca2a8c384880a82c729cc0b18a6e848f126c24b833f034106162d5865f117505360bd86d70c91008601081f082672a1c13c8a7080ff2af453887ef147d008609980211032173c55185230821008601082e30742091c12e930b030a0b5c190807f10b6454434b407fa26e100c257807f00260532171caa305c60bf409985df0042139c04f91cb13022a4c5a98a9d153629945f087330eda0cc42168b7f208a16b45fc878b0ead0bf640c813285c700840998819179e4ce48e58a9d153624f452642d78f1a35943ef41a78a8a18020d1c59f095e0c2a099caa305c6148c2e781a70042287c5b187bf0d521e943d381a302661e0c3a188c5091e0bf4047853483471e9c3d2868105ae14ac172806903461922171c2e31545097673e87a70d2e097421b43a786622df446387370716041401642e3834e0e84190883b05c50e8612380210f0639443a184af226e1f7c4cf83a0834f008404f8a9315463b3c5a98a9d152a16a468b8a1f074e299419881a716fe2a6a2a4c5490be9069e16b81a71ca11f1e10c825a8cd7151c335430b8a56156a171ca9512c22a6a010c02103e1091e1ff8bf506160e82010c021154508863c293b48043008411085cf00422a44190809f152620ec12388670d8608840e485ab0ef22604215832d05c62a6c1b387c7092a17142e48651019a2fd453247c7813e2a4c3a48741044e0dbc12185771a162992171c0210642091c84c8ee4850f1e4c24a84970e922334113800504321fd2123c09f15260c842d5883b075e08843e887c7152a37741234221813e1fec291886910d61efc76986a90f4a1e9c947874905c6088434b828720b63b923fdc09f064220ec82d8869152a1f1e3df87a51cfa4a3c34b874910b6089c3e342478642107c3c987bf0f921f3c14b8df10f4a0c7c73e8933251e2f5434b87490e82216c12391370f0a14ec02a8acb014a00f23f9c6d700191f1e1ed8bf5103241f47784287804e0a1c0b986488cd718043ff4523907a34321e6c6c9282d0c861c1868105ae0f04295913680432a740108aa285af1a0442d41538cbe1fca010c0210f86287a010c00b153a2a8c33581530642027c549809f198a1aa41e6801516f2331436185ab204a07243e187b110722994198818b087e280c1b6832d06560e2c5a380cd1a16197c1a8802105ae06821e6c68110b6191c3249137079a4a3c0bd85230a4e2064006834117461be61b7874082a7054c348c09f15250c860058321154519ae3bc8a9086431c045a98a9d152a027c5f5868110b60f6c1908a931fee16a46629025039200545328331031610fc2d9835106da03341da4321813e0c840a98ac486430e9c04f80e102a72fd434b8811048a0c82070cabf1a2e2ada04fc1f1013e15dc0a9878101c212c4335874901e610dc1138a4d0f4e1efc4718a9b130201145fb8a9501860d52335c0e111c62a6c54e80f324bd03863358a9b02a6038454c8a9105aa41bc40b8a948cd720540a946599b062a1a2b9c4df0a0331bc28043dd9cfa354c05b41ad844e431a0a9c0e11546054c53d83dd15323c5c34381ac8a17031407d812880370cd400d40b790b644dc25980b6869b19647f642ff90d6107c02942c5832e0d3a05bc331016d002620a8ebf0012175a0d6c0e10f8d054e0708465174104ce82d883b17c22b2a070c691178a0382078c8431a1903864ac81530c221a4404f80e11caa03ac0d6885b0266354420982e510821eac3fb853501e21b44394934d0c9106b655181ad0b9e03844f4866a835b1a440a986110de10386285869102a618440d686f1013e1a4442d8d51108218441a683eb01c20aec3d387bf143d04ce348885b226e184409982c510fd06b60a986110d222a8c37887010f2d054e4ac81f10d22054c37c82ff0ae617f42eb885b1e1a12cc0d6806905ca1eac3ccc7f70a690bfe37c81530d22216c55183db013e0bfc41d8d050b9e287c82d87bf1eee2a0217fd1370ff612f454a853b075e20ec3c985b121321afc6ee87bf05fe0a5ca098933007a35bc3d246f982a6027c00a86910f3215cc2fe80c30bae12cc37c83db226e34144f485cf06a229e4335c81923fd054e04f86910cd6216c0a98aa31afe2d8c50f86a90f7e19243d381a305ca104a335c09f0df2054c270c5cf09c22a8a0a9c691226e19ac739409f82a63f4c34c809e8dc31a643cb86e10bb1209651c905b148d12f67188ab515a6))) (q (q (ReplayFast.packedGroup 6 0x1ae435d86a901fa20643508c9b0a8a194408884e7016a0afc5388a730e66180215fc2bf148250b451f42bf81a631242e685e1100616b424e87890ef904462a2868b00420dbc08885a3133e1d04803928f0b4e13d42b1420f998a114455f4163806203c40048033108a0b4440c840281fb00c407880090066058c3378abb030a20ec6fe897115c628f452b8abb0662406c3c480d30f6638c45018c8508c900c6004803301e201d4010803101fa1c6c345817d0b1600cc00480f100ea008401880fd0e361a2c0be8a4b1462298c3288819247604cc3e482530afa201c624417d8bc614c44ff40fd90b615141ed82be80c3216c1138651164100c6004803301e201d441d80310d5e219c3df83211c960a146db403181e228f45378abb150a034c2d58f7909a500265e980f1004200c4030800911c603f440d400980c200c4078841502aa1a1c00485d882ab20ec1dd83a50f8620ac67a8acc80c300c40198dfd103201843438f6f0ac213a42a28e892185018640c8031006603c441d91cb02c60b5c52b8b491aba2b82018c03301e20084030803102aa12c421b87a70f7e279c046868710a1023641d83ba806300843da80f10f06105403a817d0622107c01883450c6900c620a83ab004220ec1dd87bf0f4e1e944cf8749161212cc5cf853507d6025c046803082fb28f45648a850206418c1a24061804220640aa8f6f09620d5435686170d0e1a6c21b90f50f3100ce247826f01e2211403082e3006605f420186810d5e1ad435d86b912e62b3451c8ab709a210ac74488390f86034c88a894706560c0c16d88f3126a19a411885cd0e76083c22687a088070b8c7de8a3d074a29bc5648cab15760eec0699115128e32047fc82db0a9105f601980f100c2005413780f311061de42c191cb21fa13a40be8627198900ce07880610cca09b420184850ae600cc2c5448590761abc19f8cb92011100e13680210f0a1f5420185730e364ed4209c77510b5100e010883b0d5e0eec19f87bf0f4a231428d8b9f18d218ca136c02101e6192c0aa406181e21604030881923961a8424282d70d021aa4136841308061db46e48a8684db151413682410e35100e2c08061090a206400a82d723961a4411382410e3615146828403196a3724518469181e2160403084850d021aa440c82d70d4209bc13689e923fe1f9c2ca8bcd0b1f2ab474d8a7c84db008440581110f1a151438d868b184e0c9c896826d0056114c2c7411187920dac3458749096a4a3c24681108d031a0401044858b02206403085df002a09bc078870b02960b8c18884e9107233144f786bb0fce165437d8aad14ce28d42858ccf06621e2c24285c089d300842748a728d0334a439e8451051919be3578c3d0e7a114420040618b02177c078899515c63ef41d28a6f066201841cd8ae110ce1ccc5f08b7f039210ac6ce8bf9065a15bc2f5406181e229bc1988a3d002a1e142c180611575160e32580208b03199440c86810b06160411382410615160e5348ef11b9219ba185c01506620d3c1a983db032e216c328871b107630f4357830b1b6d160634080f10e921d0c3c683c9251e49ac3d287bf0b06160461e8111822217ea340c0210e160552337c2850ae6298a332c0f1147a29bc3378665073519be0788331147a3ef44ca80210f1236bc332854315c23a9c1f6857309a6367471888c70ca2354c1968abb168e0e2a332c0210f0a192c3a18d91157518d634386e12415149629286870c061e5a318c6af17661cf41428b168c4f16543f346018c022922309c6e307010a16357883b0ca623241428bdb005118067788a2714e10a461488a3c8af33a6c2bc4071907a3a6c7358e590672109403845f58eca162a228c2e3002a21146628a4114e60cc437487ef196a506c16d866908a10e061c0864902f60032207c021081230242078c2c8b174cdc93a4033907a3724019886524811246299849109250446088858886d7191c324836b1ee115ce2a2866f004115165dd80208a872a147538dc88a4b03c469484e10a4a4cda2a0cd290d5e1382297cacb0b624022292c42506210d161a280208a4703c426944e19c822a12261ca5b19662baa247c02108f7102460340b9867216ac0b380fb018e02e2232c32d06da0e2c0fc865b168d0cbe1cf832e88370bec390441394e63a245314411959a3a24540400380061f1c73543f1908a0334685835105b60fc2201cabf162e40921bcca690b5229aa19fc5ab0b150746082906281e3250c010409f957a2dfc55f4095907e2aec57085ab16fd00860f8809f012a00843c0857701e21bd416a8a930b5607442e284950b1a2d1c74a833f1536260442283310e92089c1a7829906f229ec42186a5118e0b741ffc73707430ed40e3437985aa16ac1d792df1d2a26041b081c7122640821b0c3310eda41b416e91290986184c05f837881e3025401087810aee0b5404f8a93153216ac44490af10aa03c453d83db066620347e282270e922f1424a8e3885d7071c14cc6b103ce1bfa0e3c8db06da04243f641b9918e139440641b78ca616342e286ab20da32345b681c70a8105fe6c68630812b02540f840b5957a294490d9403144d0256010881700420b5434885ab05d620540bf809505322a643298e630b8a125430f87490a36090c1b78a9509ce41b482b8c8b0d56308c23d81b9014e) (ReplayFast.packedGroup 6 0x1abc68a92f9023e1bfc7b481890b1a109a015cabb0b5606a2014c0f1005601d40308029193634a440c933680530274029803901e200ac03080290012148c328871b059e00541718111198a334c0bd816302661dec3b684df103229620b1ca4900da48c47ae4133907234544f78cd30232058c5a3813313de1e240e3841d01aa4b7c64284d682f72ce405a416399a64094662883914a2294c3f38789083a206496f8a590b6e2cb2088c01505c6139c5398a5b157e2d1c3bd81110d6a1aec35c8acd1032472c2618aeb0e6a094c3c380e682230cc437e86ff0dd2079c116841c813b014c01c80f1005601d40308015001204642b082e3013a48ec4f492b3149629f453189ef11921e243d9859506da11f4099409d807203c4015856100a6018401480090232148c328871b0d16168c08886a90d6a1aec35c81630f86409420f817d18c21a841b7844f0e8609a44cf82e7013a0c5c0bd864301ea003426c858482fb03c402980610a461944088817d103201b20bec0f10056014c2b080150072018429186510222002408c86bb0d72058c81281bb05c601d40be81330b2a206444141bb8c4e293a0bec7c3107203c42b088451a1e2a9452883310f121ffc3d881d3065609dc48f8dd682c700545398a5b157e394c099c3311ed61c141168426822333149544053805601840788ae305a203c402984d30ca21ecc537833100722aec7de87b1103219ec5648233087e16cc130402b80c200e4014800901e20084088802b0d661c6c0998d290d521ad4208860b0c92191c6ca8c6305960c8c437413380520024010802b0d661c6c291402b822209bc0308039005200ac69486a902c619dc09941639a5227a40a5858f0c4e47fa099c785081900ae00a803901e20b8c088802100120e7c0308029051a148c328871b0d1a1a2c3ea8241064e335c350871f27060ae414d803f005629cc5a381328057331481286a9083e00aa099c14b23962abc7298aeb066232c43ff84f71b3a1aec6cd84d482230184014800901e2008408886b30e36134c270411181e229bc1988039157601841d28fbd132a00540148aab0ef2138480f84d30ca21c6c5a382cf0faa2b843ec825e80c300a404a8d05002a00e400480f100c201d491d80531496298c4be877b0222139c0aa885b0ca22d1c0b181330f92094c0228a2716861d744008735085a27bc3c541639ca2125440c92dc82ab00841ed8b9f069e12bc5854111812a0c849da875f06dd025601085450e361a2c0be406180420e7c04a86b30f1a018204ac57300421ea49da87850b1e150c2ca80910066216c38d8241064e4cd49b090e681231dac01f8293192a13e2029ca6f04f22a1201cc029006e03c4004881d0a4900de343802104da216c5cf84b30a563a72014c02900a603c401c8075006e1abc6628285157d00de048802980a603c401c8075005200dc04986af107632e41428abc81271e0c7258e510e861f9425784a5133e14d43d5403786421efc61e4029802a014c078803900ea20ec4ca8a6f14ae18a454283310f1238c42698037203e0cac196830305de244449688e70052139c3c18ae124223a9c02280e680530cc40788abb0b5620ec406899500522aaa01cc03900a6002404982d7023220ec357809500921e3440c80e104ca331456640958222219a049c0390123014c41d80f115c60e9453783310776206404a4039804200241cf805301220554359878d0092309c3a0877508ae1934252885b03fa34e401c865101260cfc00687f7202a0b1a0aac0910d5e014c41d88670f7e1e94947874925d23384113830b1de10246029800901e2008455d80910d661e340248c270e821dd43268495094a216c01c8651191e2b22048c0f114de0cc40298abb132a005441d8aab215638c43c4901f06da0cb41818bdb122600a41108542805323740c285ab066220ec1d784d307e219440dc80290b8a1afc14340538122014c0b180090232055447182d682ab1abc41d815482c720ec07883a5077620641684053812220ec00480f1004204c41dd86e70f7e219420f87a7133e1d2425984b1173e216c0298651261e01d46588a7c812309b4078854101221abc13680f31076002408c8155987a04463e887cf19a2300c658886b03760654213409180420fe400a826d01e620ec004811901e2265457183a514de2aac1dd83310ef2177c3018e3110ce0c5437885db0d8a02442558a03103202941d08ae10e6e097a068c38f1f0d018638d8412806700845cf840b08c60774295853d27560a6a018c0d3222a251c1ed8060801303c4019800900620344088816302aa34a435a85f5103239920aac02108122ea4207845302a9058e010840915c61384812841f02ab0f4c95a84d309fe1c6a088c15510320b5c16840d1804200c420480f110b6034407ec71b048a1ef2068c0210062002441d80d10d5e2ecc433841f0f7e06bc31840d190760084018840910b619440788009006637f44b88a3d14ae2aec31487890b5638c42e285c7092a031c0688749044e03f47288aab195227dc6968497063a092c3b340fda1d62b84753827b17c2367418e842d04e100c60788009006637f44b8884500ea00c40b1820f0d761ae407e86b509a225cc5668a3914a62adc21580d3222a251c3d98c8506da089c33484d7192d03f60b180f1001200cc03a8031041e)) (q (ReplayFast.packedGroup 6 0x4860188216823f19f40a6811d837a1112089c00915a229142c881131bfd046e4fd8a988223080401b40db808207e410388ed11aa03c406d4109806216ac0dc40fda83e039a078c0311b7d03562d48bfd012102de01885a910ae069c7b580908143002422584a70cce31441ef409d80122a8204cc6dd0e0902560188c38812700c4664408380620e3c61c8d2518923e544068497066a0cdc00d837b040e0f9c041409180623774139406f8062062a030c03116f9014e3238533068100de1fb80908063002404c4021946226dc54040098042250c0188bd3004200c4204885b01fa00c404e8009022e129c35780370e7a04da01bc009078e129c018809d022e00842d5840910b6194480a40318042014c8a280530062129c0378117016e00dc357850d00c20d12029c03100de0084029888b0126025422d8815014204841b7409580620f1c02982d50b560f0c198883f16fe205411a4093a2420082029c031078e129c0378117016e014c1ef809508ba11244b18093046902de018800a813f17a45a14095801201bc04a850c80df0084004806f022e2e3c5df8b9f07f2154c147406f8012002c004809f078e01bc1ef80211286129c15980b7046a1e146708c271c4a324c07c83970aca11249da845d0ae502de010894300de002415984a7013e0f1c1ef8e251926437407c839708921e3461385650e81027e004826d001502765b980208123158c23940758b56312432f865b128e445416d821080df03c440b800900a6002a030c83b00420fe417f40538012045c2538819046a1f2461e80950b310026010800916e600c2019c501159900c6004807500121e04019838d006200844458855014205541b74033801200845c7894300ea451442f80330c82005401886510f02222c16a805300c201bc3558acd06022b2a03ac77f004101be37e8593196216340378e95030a17145a386ff0532109c0f58faf11d623b446c8db519de0422037c28d13d2027a030c015004245143c0888b10aa44843a383db1a0a361a029c99515c23f045648331118e18e442a8155155500ce40b800880632054004402980de28d2004c0f1004200a4204800901fa216a00fc39503fa03a40ac4009801200cc5308387006203c43bd8ac500522ba401085ab0ca6398c2e2849500a62bc412987490e82089c1b7827d04f6003c18e8a470f460474063812306ee2e2438288050676164c00f405395d22b142d5874d036e07a2019c02108f600a2018cbd300530024078802100522bdc019805314c249bc1fc923115e200c43c18e5110b61d0c252871b133e08ec0ec403181e2002401480310066014c9378af714c2005453c881d158a00841fc877b02320cc457489a9156a16545a587b310b61944658870503ce018424a849b0e921b7411380d517ed018627885cd0ad603542134053806600c4004802915ee29e40788ae913520084137839f00a62b140308af11cda1db43eb8b2d1b3a092403a8ab50d661e34024871b035a0a8203ac595283e1ec404082d91212181c25092de80c31e140048a7900661f543a1871b0359014e0108031006600a400480f101e6207437786030c96140a01cc4ab02e500ce0188119001200a457b8a79002a03c457489a9108a00e40198a6124de0be456987450b620ea49188af111c62ad43d987b11806067436e4039907e0cc457489a9158a16ac7318653019a280c21f880d076a0b742c682ea806700240148af714f20cc400a80f115d226a40798ab50ef2160c5788e6d06021f5c6678d9d0c5a16e40f384d4806300240148af7002a29e40788ae91352211452380310066298403a926f24622bc41518ab50b2a010438e87b3068a2b1488a8947093619a44a68455189100ce078800915d229e45238029135209bc0198ac5222a034c4a3822705b6468c5788e6d0eda36742f0823111e623e425092df043500ce137803101e200245748a79148e00a457b801513521a1c0798ab50ef216542c18af11cda1f5ca0f82d90f62181c2698c57151d00c6078800915d2291c0148af719ea2b4c0188a61246223ba018c00901e22ba453c8e95158a0cc40148af7140626a40798ab50ef216541a6803115e239b41808d9d0b72046a018c0f100122ba40148a791d2a2b140798ab50b2a1de4137833115ee280c41f801513521d343c28ce1232a1d0c6138495014a089c27c8bf70246047431687ed06ee10fc0ff4029801203c4010803324de0254269865100522b142d585c5092a1d2474e899f0aa61fdc34e8563213500a600480f1002a29e40198a6124de02543bd803102321e4c1988ae91352008409883dd15a600a43df88e3008a2bc2019c0310232002453c8331002a03c4574802104da0e7c562803900661acc0aa81b0806700843d4809501e200241368ae9156a4ed42ca8785012200cc42d86510e361a3465892e90d524a3c2d38b0d0b124c2c88f4039866226a40c285ab1cc6194c2e280cd0b1a0a6424a8ce10e822bc47c2878d156a165424b8c8d0e0a0e8412a8426806300540048a7901e200845238031158a00dc136926f07560fe405b8d530d320af44ff87f70ac614d40e08b091af20b9c236402995a616c41d4874513522ad425e859520de06746018e7b02fe0b6436e400980120084014800f072a102408c80f110b62f4c328803901661c6a01cc83b0056) (ReplayFast.packedGroup 6 0x7d4225845308fe09c46ce8cb30eba0db435483370e6a12dc1da85fb014e182c5fb81cb86de397a07ec0490232072c07e885f05aa0794132899515c20e6c52b92110f72183c19892fd00ee024c207821b00b60ddc48d892f038a02fc21780450eba01ec6cd8251098e0b7627687fe84cb046402480fd03ca0b540e5865704ca266452c833101261ee4307881715960a6436e8c2284cb012408c80fd03ca0b5432b885f03961a543dc87bb07d20f8413282e30436016c0fc891b125e02b4245858d098a294c198825325fa0a64073842f1b36507a132c0490396046407e81e505aa195c262869507d21eec3d787b90bbe0b8c2c6805b040e07e449a80ad0662367420782990ade0e84057c51f06da08cc0578fae81fb072c0fa80fd14de26547538ae10736295c908827104fa0cc4307842b01261d743dc850881fb03f44bc8ef10c3229c45248d3f04e209f412986bb0d7210ac196836d125a1eec3dc80e703f2165433692a30d2903f60e581c70f9234fc07e41c794b20cc423f80930c1e062c17f919881fb13143e4827d04e21aec35c86db0f761ee4171843b00b60b2c17d892f01f9012608c801505ba0b540f281c704ee07640f38331081e01241d78265051a16ac3298b470536163414c836107fd099616a8817036e03cc83781ba80930b5440b8048838f0b740f282d5002a071c132899515c21ee41988093081e1eec103857b051a205c56480f30c722aaa2bdc65d168e0422132c1c7075e0b740f282d5002a09bc08c865705c6135439886950f5e16343dc805b0452081c0fc81a1124e24bc49a88e7116e010c29d828d04ca03cc0a583c5154e122e355848b20ad14ee2d58e6313b61714180847b0a3d09962ef858d0b7a03cc0a583c5155a02b412cc0e706620a6412c832a838f0b740f282d50232012413285df1a0a079416a80150cae0b8c03b84d50e621ebc54382990b1a1ee4207805b03f224d41b681c70a3e3ebc2dc80af04650b76137811903ea0b7429d8277089607fc0ec81e70ad21db413e81bb066210b421582710f1a1ae4583836d0fce367414686f7168e135c39a83b48a77046416e83af03ea09bc29d89791de218645378a711a7e09c413e8a6b0f721f9c31385870dee299c437869501e612542dd81970b9a29a229dc11905ba08440fa8015073e09bc2bd89951d4e2b841cd827d066210ac20f80930f760adc29d87170a8d0ade0fc8607056e1ffa2bdc1f505c6046436d87bb05fe15ec5fe818b084e3a7c505457b84fa1ee440942dd83ea152416e8573864209f40f3454994e23a6c53142dd84ca34140fa801500ee0b8c543827d01261ee43dd8812809301240ec81e7034e06dc19986ab0b620a6c1ab81bb05ba03cc0f440498a920124132c077150901263c6804901e6140c03b8265150115a60f3876d03b207d420984150fce126a2adc685096614ac3ed855a80331dcc00c45658cae2aea267c4cf11e9152603b85458cb22a12281c50314d115060e0832107ed14f61ed8d2315250c3e20f826c843b034c10e85c8837306e41874535826601bc22c4525864209b2291c67d0bfa1b441b5451388662a5221fc43f081218ba283c96b1459140e0f4807714fd1406254849289fb1a2403444f98cae0a643c744f78d8a3e0a27ac65707dd13c6147832a8373179c195842b04d900c601881b8848f00c412343a780620e9a15bc031056d13a60188886806b00c401a44d7806216ba152c03105490fbe0188c00869700c41f7400980120d2a182c0090609043e004810e89ab00c46fb44d3806215a2268c0090c551326004869e898700243c8449f8012459224dc0090af5006601880188627002418941278062049a02ec03100b9123e0188d14890b00c4452443f806210fa23fc0310f1111f601885d088f700c423f42678012099a0fac00903e905e6018817888c700c4289445f8062117a230c0311fe1116601886d488af00c45fc44538062444a228c0311bb9113e0188dec889b00246a7444b80123912222c0091c9110de0188d62883b00c442b441980121cba20ac0090d45104e0048ce68823002463d440f8062231a206c03108c1102e004863e881300c42d9440380124bca1fcc00922e10fde0048b6a87e300242c843eb80124b9a1eec031093d0efe0188cf0877700c48ff43a9801243521d2c03128250e0601889ba869f002420c434d806231621a2c00920d10cee0048506866f00248fc433580124a7a191c00924550c860049080863b00c49204317801249fa18ac03116fd0c4601885c08617002427e4301806237ba17fc03113dd0be6018912885d700c465c42cb806242e2163c031203d0b16018904a857f00c47fb42a180622e1a14dc03110190a4e0188d2a851f00c46ac428780622f62142c03117c909f60188be084ef00244d242718062219a136c03110d109a600484c884bf00c431b4241806218ca119c0310c7508b6018863c8443002457a4217806221aa108c00908b1083e004844a83ff002453b41eb801229120f4c0091585079e0048aee83b3002457341c180122bf20ddc009156506de0048ad08363002435341ad80620efa0d4c00914bd069e0048a8c831700c446441898cfa05f41c0852b05864ac20bec67d0c8d05ee298858882c7376419486cf1689055601886c5085a21aa099c0311b5d04c619882c517ed)))) (q (q (q (ReplayFast.packedGroup 6 0x235c10d88f903f2245c11881c501020d4c05380aa836b1eec3b687b909aa302c0fc8917040e1bd41d780bb15a60cc46ce840f0ade0c541f38acd168a06d41b882531b3e1d74217807b1b36094416e83e286e3081c1c583310452235c10d88f903f2245c46d823107362fdc6858e8f015702ac7d7842e86af098401281e500fe02ec3df87c107ce16c426a87b90f7607e410386cb06ae0dc444784351bb23fbc52d83310a2e0a6a1b8ca61020e138a1abc6cb0d820d5c3df81e5004a0e9c44784351bb23fbc7348ca506e10f9e5698acd111e10d43d643e386da0c6c33540798b6201e436081650a3e08b21d3c7bf25a61b2c360835709a62ad41b8c0f3051902ee26a87b90f761f2413e89631c6209c40e4898d0175098616a807f06fd071610d820711f2006c17c873704c208c41a9407f80fe071440b8af104af0cc43dc8e3101261eec5fe81331415071601281e5102e01fc2ef83af0eda1ee43dd84d504ae0dc453084e31352094c0fc833106e6245c49581c5085e02fc03d8d9b04a21d7416e80e686e313543dd87b90f9238c413886c506620a045c5875084af13543dd87b9102e09bc1b889a9040e0cc4207839b148e095c2bd8ac484af1824413825687370cc40fc876d0092020212bc5bd04de04641788817083e26a410d8229066223e446b83730156095c1188bf686e309bc26a87b906c31eec1b042f18bfa080c1cf93cd028501fe2ef81e5004a1bd416a82f115e201fc52c860f08fe10dc0998459083e0fe43dc8a0b0aba49ac295913b07a201ac1e9434187ea178c6c5834080ff0bc419882d515e226642ef80250dea09bc1b8817f147e01fc55e80d307d20f9c29a842d08561ee413288b511da0a5c07882b7025e1de4023437185e2079401280af07f10bc601286d103ca0b541d786f50eda1eec178839b13522984271837104a60cc497e843701f2071420f80bf031232cc785875d158a1cd425b87b904ca17ec0d088ed0c120dec419850b148d0e6e3b685df0dea1f2413e8271083e0f841d3839b02fd0f8613e876d0f9209c40e487bb0f720254198842b171617ac12c83c584a610321d3c1c924fa103421585ea8737182433e81430bee33aa178c7bb0eda00940f282d504de0bc44d48331086e0dc4057817f148e2b144a387b904ca086c0248b2486e30b5460c42f184de1eec178817f051a1ee404a836186622e2c12c42f18f5e09bc3dd80af133a10dc1b042658f761ee404a81f884ab0a147cc41e583ca1e042a48a7883cb09940f28077171a2a1c5258a811a0a06fe12992fd008a06fc87741e584ca09540f287b91a0a01dc20780930f762e345408639040e16c453e83a701e6140a12ac26f04aa0792132c02504ca01dc3dd8b8d150e292c17884d50f7207e4682825325fa205c8778a8f038a1c1c23f836c85e301dc543876d1496177c37a82d5151e1f2413e82710392094c23f82ab881a17aa132c26f03ca34143dc809300ee1eec5c68259102e2a3a12cc76d0f922ff415b42559a0a0b543b6809300ee1eec5c68265151d079603b8a86838f053441a800c82ff19f42b3852282470b541bf40af873e0f8a021c6c908523e0a012c025008609dc0ff81d903ce07ac1c78331015e06a412983f121de03fc07d8123024b205c0e0412385d6114c14f8310815f010c01281eb03b209bc05782d519ea03f640b81b68103086c10388f9010102be0f381ff071e1db40ec81f5089610542b482eb085a10ac22987e70d6a0cb437d88b7125a011c1b880e6808700942f28043015e29bc4ca8ae10736295c9088a3d066201dc30792fd01260ddc07f80fb017e32cc6ce87350eed02be02180250bca02bc4bc878114e228bc53c8a4905d6180412986bb0d72201c4048125062102be021802501fa0b540578a3f19ea205c56540af804a010c07e82d50cae179426287b90d2a1eec3d783e905c6163402d820703f224d405683311b3a103c14c856f015e0e2a07ec5e503ea071c175827d05c60cc435d86b90856024c251836c808700942f2826f01fa0b540f28043132a2b841cd8a3d0f720cc420780930f76086c10381f911f20124040c23105560e2a024c2571b3a0ddc07f86ca808703f40f282d504de00942f2865700860b8c03b86db0f761ebc2c687b90436016c114820703f223e449a88e700922b2c3b680ad06623674207856f0462147c1808352808703f416a865703ca217c01285e5008628fc19887bb0f5e1ee474a86db0b1a0a6455e817f141603cc6cd814b20762ab2021c2e30bbe03f416a865703ca09bc01285e50eda1ee434a87bb0f5e0fa41f0858d03f2068410d805b116a242c49580ad11c2105c47c89270a7609642ca941f01020f1438282f104aa010c3ac82310246433a1ffc7d70eaa13e207ec26f004a17940fa80fd1de218645378a71145e34fc138827d085a10ac35c832b065a22cc49686270fce011c07386fb06e30dc409640fd83ea09bc01285e507fe26547538ae1073609f4198842b012603f21ffc1f504de0b8c36d87bb05fe0d845fe818b23310d863b682658f9209f43dc842b056d03f63dd87b9056d01261f790571c5a308a012c04901fa09dc0ff81e703520e34198825325fa0ddc0e2826505aa0d840db85b116f6009414d436181fa012440b826583fe0e340d481e70662094c1bb80f925fa071426281d904ee) (ReplayFast.packedGroup 6 0x349433a907700a20342039c11f1831007603880ab030a006c3c2826f00c200740398075023e01e203ac0750ef245a203ac7bb05c610dc3dc81f900e901ce3dd807705c6341453e8a3115024b9423082c722061de463b8c1521de01f41b68249121e07e46e181790a8d007600d806104de1bd427388e305c61eec039828d04ca1ee404a88ed003a03c498f81cb147101ce03b8a7f25ca48240954071803602ac030832f00e625e453c8a6b14ce31dc23f828f060624d403887b90b7e345c82d81d1007901c6039801b015601841978a7914ce29ac23f8c77051e0bbc473832d17221de44bc826f038a01c41bc8a6914c6349422f80af1dde0672039c01b01560184197826f031a26a45698331012601dc3dd8a8f041216c43dc84bd089e01cc0fc805b034224d4470815d06da3ebc08287af02d221347b9823284130cbc55a8ad3135207140578641051a2bdc6928821087d063605581850319079623b829d19d5063600d8061065e09bc0e2807705c6063414687bb04ca02543dc80750ef22a9c0e5c47f09d101d6099847f00e9063653e8779031907161cf87850cfa33ac11b83270a9906fe22f8090836b0b144ae419d88fe1eec15b412f808210e414b836d04aa09c203cc7bb05c6018437a826f00f21de451a8aa50f6e0cc460a82650f7223b400e80f1025d01e61378077031a01e4146418d94fe01e6099847f086e01e20c2c7bb09aa302c23f813300fd059632e85ab1c62172c132847f02660db2089cf47042d034e06984eb197501b66c68ffc80c3059400d806d03b207fc13b81f5015606dc19b8d7705fe11fc138832d0f7e24b403081bb180607bc0ce80350232040c64381130b6a1e1410481a880c306dc3a684e711c607a42618f3500c101b60368165902a006a07dcbbd131101b600a80ab03ea006c07d897914de01b45358293194610cc53488e314ce300c16287bb017d049e5fe8133086e0afc43d40fb815607d460580fb15921eec1988bfd0266049615f809310f503ee0fa8c0b17fa04cc066c7bb0db602fe17f887a8157206400d407f9c6221ea03cc7bb04ca1ee403ac297056d0096129804505361f2c3b083768037006c0f3807f004a06a403a881704a60fc203ac01b004a06a40f381ff00fe07ac3b6827708960704138826d03920e3c1988253053e1034877806f81f60c42012c01b03ce07fc03f81eb071e1db405583af004a06dc03782d50b62040419883f7053602fc08187531ad901be00d807f03d600940db81e703fe0e3c3b682770896070420a82710392040c0378d9d1ada1d4c093402584de006c0f381ff00fe07ac1c7876d04ee009437a85df102e112c0e0827104da0724198806f1b3a01d40bf8707081e0db419583b511d6142c7d4819301e101d613681ff03d609c40e4827703d2104488a807505b617ac118828511ee243403c40ab8036079c0ff807f03d6069c19980ab05aa205c0db85b105360fc408193ee8157006c053c44b0a4a070203fc01b03ce07fc13b807f071a06a405383af0156205c19881bf036d02ae00d81ff00fe0e340d481e70eda09dc012844b038209c435480ab008a06da055c60904a60ec487740a7803607fc03f81a903ce09dc0d3831706664bf42118817036e212c1c0407f8036079c0ff8277004a029c16a8817066201fc09281b6814f029c00d81e70eda07fc13b80250896070405581b704fa09c419881c908561b1c35f832d015e508c6ce838b044216d418a40ab8036070422580a70232079c3b681ff04ee00942ef801504fa09c4198841f039210ac6ce80ab03d205942078e31030a0e8423280cd1a160b6c1a841658dea02bc2f5856b080502ae304882705e1029e00d81e703fe09dc01281a70666029c0db80ab03820b5403f81258376043e20786388157006c2b940a78036079c74d812480ff0e7c079810e8037005400d407b8ada097c0b3837a80f30b640bc87fe8037009437a801b12f21e0430c8a7114f23bc43d7827d04e2072403c87b91c620a046ce836d065a15bc49987bb000e07e465986630e6a1a5428f818d0465001e140832b126e24241b68933065a36742b787b90f5e09640bc86630ffe1a542cb818d06ce08cc003851e80f3006c53880250f0229e413e86191de209c40e4897903ca01e43639423050236741b6832d076a00bc2da8105005b00b414d407984fa09c40e486f500f229241408253055501e613e841f0f5e29cc13886a9031229a43dc81c912f21bd413780af145e0a042f5828508ae0b644038d4b056d006e0f283af004a1bd403f801b13322b2c13085b100f22bc444784350662029c52c877b0c1e0a6c3dc809303f202ac0ae807b0d7a282c1f182390636139c0e5827a80f726640ae82291232239c1038a59066216c40b2807b085e316c1b98105049605a4144822c82cb26640fc8a590ef60cc450583e304720c6c7d780bb83de09ec0828672815726640d087bf1b1a37644428fef0d522bac3e2873b0e721e6c505837b02ca08b2053c01b004a079403c8af1086a223c130807f04de0cc456585b113321ee414d80930f7607e403983db097628fc8048103220617b47d7851480e701cc83e40798036095c130401b80fe07941d780250eda1eec13087b909aa02ec60581a1040e0d5c20b81b50b62508c00d8031062a0a6c03c8517000a302c103801b0452)) (q (ReplayFast.packedGroup 6 0xacc0508095006a1bfa00ac8190029007600184a7002a045c107881907be34fc00183c3002a2064159820f022e129c03b813711c61124658820f0cae026a00ac003094e045c10782350f9200f400180150a1a045c11a87c90422129c107801d00b20f1c33383ab0d2a09b41ed841f08e211bc6bc875a80b3007400180150a1a045c11a87c90422083c1d5826d083e01641b787af08b601841798d7907a61c4c3a040619fde0b0c18483d91af211d202cc003041e0d542588ebf1e12194434a83db07aa0b84237401d800600542868235022e1f2410884a70786121c107826d083e007402c836f0e861d044cf84b325610166001820f06aa12c47b186510d2a0f6c10f82e107aa04fc18f874905ce400a01ecd3f07bd0056001820f090e0f0c08b84a7046a005400ec3c704ca062c23f845306d9006e32b8d20802b000c253823501e6112413781170ede16543e482710fce09b2001c01b102a005400e81c103fe000c0d48279015606dc15f813308fe0db401e81e906620a0c02c827703f208bc0e940599ff23aca01ec01d0382000c0d480ab036e0afc0ff813308fe0db449988d3065a09e400d82770b7a238c0dd80610d7e26dc82d8d1703a207bc01e838b00b23792030c01d0036070400181a9015606dc15f81ff026611fc1b68331062e09dc030867d023e088422690b508121ec43d986a903f21924098815b04560ed42da81050191000e00d801d038207fc13b80610e9a09bc19880ab036e01c40f482f9079a107423f836d00fa24cc47e8003034e01cc1108075065e02bc0dd905b03a232a401e407588220fc4109825a80e70cc4204873b076a096ca104071803a06dc00d8061038201c44db905b1a2e07ac19081e5044101c600e81b70036238c0dd81c118ee07fc030813308fe01f447e836d12661e14137874d038a07ac2a083f107ee040c08f824904b6370c7d68221043208541a6401d802a0072023c42909ed007603086f500360074038804714f2291c4d48a6100e62b14132809511da034c1518ab480e7011c53c80ab15a601c452387bb003a29843bd8077151e26a400d80610dea238c55a87b900e612f426a810103f223b41b681ed063630dc4fb80c5069219cc25c844e808f01c400e801b0156018437a804712f229ac5178a490ef6014403a8a6680a31eec0208079129a1a540ca81990721011e0c2801b00c21bd4055801d00e2014406889710f7602dc05d8561079602040238437010502ee15f87bb12e2139c3c18331026611fc1b6832b04ca23ac51b8a511b5633dc8818c150ef609240788dc3025a09d433540b79472294c26f8ab7066210dc06789470f721e0c22a821c810725c403c8a370b5202443e88ca3059604846d386a90f5e161c17d8a4104fe047427781fb1bf6323a03cc2bf00821ee403c81f9016d011e0238aa4810328b45278a511c0a020c5e48d1f012a20242408cb504260202028d14b00a202ea068c071003a006c05588e30ac225c43dd8127019f1eec4b88a39154e294c198901b08fe10dc09740bb92e209e48a58a4b146229f43dd82bf008201e43dc80b703f20fa40678695032a0e4205bc29706da369c165841a80f31b24089407181560184038807912f229e453585b10d7e09c42df87bf1dde298c1d284d314d233ac328847c80f301c4055807913522b4c2d880770f721eec26a805b045224d447380b7158a197481e8d230f5e323c180834708f6147c35e8170816f01e44d4801d14c21eec038877b0f72135411488e7040e23540fc807701562b4c2d88119003616f447184bd06620a6c0ae836d1f5e366c127810504f605a433980d909120d44426823280f30614038c0ab00e225e453c8a6b08fe01e41bc8a6908be1eec048407980e229e40558a6b057e006c147847f06da24045ed80610c2219f42ec8ceb01d6082c45c82cf047601e41a590a480f3341453184251d123964157846280eb238c534845f0f7602da038c0610406007400d80ab0dea01c44d48ad314c21dec03b8a8f066210dc03c8ab501a2190456280751a4a0994410836d12923ebc6cd824f0d9a02ea068c07700e62a3a03cc01d14c21dec21b83310f7601dc54780ab15a626a400d80610dea139c4718ac504ca208403a836d1b1a0f8a03ac0ab15a61904030801b0aba41dc2b180f91832047436b81e080e30074055827900ea1eec6058331026611fc21b807100f2452c91d9209012101c621b847f0266302c3dd804f04f20184101801b0c2219f42ec85d719d6030c07584b317ee01a411380d1029a429403890d681a3452c53e8c7710f501d6030801d003602ac37a88e30f76302c198813308fe01d403cc12508fe04cc03086f5156e1164132841f052e0db4138855d0d52127c06e89ff00ce14cc1a0407580a2452a038c2630da6403a028c27914961eec3bd897d09ce238c91d8047812a02da00ec0ab00e2007453c8a6b145e26dc5358a2f057e25e400d878504de018437a874d08fe0a3c081926700fa0cb41818a6311fa24d40238a671f5a00bc5a78377083e092412d8dc30432085443b82f9069a1aa4534818914e5011e23f82bf051e0cac47588b30206139c471804714d204b422f80f0803b01c400d80ab00c2007452389a915a601dc3dd8a8f0546350c55a8331020630543f6805100e604043dc84bd0ea101465698641158a) (ReplayFast.packedGroup 6 0x35c205bc00311421d24121836e80bb000c25984ab0e7e033201cc0030cfa080420380ef0366177432a8038807f177c01f80b701e2011c1df86c3067237242308e5900ba36dc1958bb1076d03c62ef803f01e21bd404940f1800602dc01f83bf0d5203c44b8811d0226019403184070242301c025811f01ba1be2090c003047a19548ec92b50c91047e0018065270a018c7d885330a62038c0b99285018217cc2fc8cad2425044e0898017079206c41b5411d89c219e41fc411380060414257929d01c90416001806903624f648ae864909f614147b840f1800608441ca800f10fa03ac031840701d207f48dc897e81d7005c05940e580ce14ac7d840dda51e126425a40d991820176212805d1b91005e00180670a564c8c7d886e3002e4a742d386468167000c8ab80b300d1034e1ae8002816f00fc05b80bb12e216fa068c003096214dc1aa40c5849a000a00ec015003902de05d803f00ee148c05b8971147e2ab457087bb13260bfc17484f2816f02ec01f89710cf2150a044c089000500fe05b803f150203149048a7f08a2117c4be87bb019f2ff413940c595022a1c062896315022a1c3e980c994fa1f24392827c818b2a1c99b82ea816f1db4543403f92fa02dc53f803f0103197469185ab05be0bf404a403f800602dc06286f50bbe2a1c3e487af04fa09c454481c9010229f414085eb050a103431082550ffe0924525803f063234c2040c0030dea177c04091570502301c2f583c51495031600a8a7f12fa2a1c54283230d2a0b7c3dc85ef032e064c2e38d350e0a201c2ca84d6816f000c4be8a87018a2a142fe886111720b3c0648707016e0efc3e486c5000e09bc1b788a0819b021494240b7816e000a064c5fd01761f4c368867d06d5031600a897d003a2a1c03b8a7d04fa02ec518897d150e165417586270f763dac35d8041090a02fa05dc003072a180c5e54077800612c41aa80770a6d02de258915c815f2a0490481bf14fd02ae8fb8f6c814719c41f286948127109419c873d08c20a8404940a1962e0ce41638458812b005469186612079024e16385ea80ef1a147d14059831e110a01ac6850dc6207a00ec65708f100561a18003802a000c0f84015802a00d4001801d0aee01640c2881515450166001898100b22a4c132801d05aa2a8c23f84e91dc90166001857700b20614551881500390166001801d00ee29ec4c082d504d22a8c23f8133019a2a6440c867d029a2a5402c811d1d9d007600181f1000615dc00e878105aa027454d898106621ee404987bb040e02542bd8a92812b007440b801d0f02000c2bb8a9b06620b544c08a950b62043c0128a9101e6293200ec003003a07c202cc00304e24264354867d0fa6191c3249249040a1c9a00ec0031546000c2bb801d0dea005401a8059153626047698a930142011468f809506c10286001857715362a4c0b283e080b30284001801d15362a54769831300b218343928a90814300742fe8059800615dc01a8015003a09a47698271030a1aa433e87d3253205f200ec01d006b000c04e401d83ea000c2bb80150f76302c1a28a990db61aec5fe80be802b2994001c015102a000c11a801505aa0f0c107881707be16c4198801d207e116a00ec003006a005400e843505aa205c44783c3041e01c402c83c70cba028c10180a1217625b419480ab08e60dbc0c140ab8c36080c44782d512da0ca43a7872b1c3604442ab84c881470f1c1ef8c51072d02864478203073e078a02cc01d002a10d4001803500e2205c1ef901d00b208d203cc88f064e07cc9988b451dd5016616a85b1111e159c22484c118be0e5c10186110a9a019c1ce40358006005416a83c3041e129c32b8059006a0f7c64682b307be0f1c2d5820f094e121c82a92df0f721eec02d892719dd0166001820f027e000c00a82d5094e016401a83df00f2026e67a839680f3000c00a84a7006a0b54107865707be323422480f30c2a12c47b189cb09a2019c2a987950e91016600a82d50006083c25386570abd00d640b80158006045c1078059006a0f7c35f8015078e1ebc22d807904e1005602c8003022e00d400a800300eb42641ef40158006016408b803507be1afc2d8801d002a1efc1d18e7d203a01d46f88cea80f31efc269407585ea0e5a01ac81900690166001800b006a005400e808322760e0c05140358006045c11a805907be258c00183c3022e00d402c8075026e08d400a820f00f204fc1ef844909821dbc3e4809b1a8a12fa041c67f0105026e1ef82eb0d52083c05783ed07961fc404180690402218c8b540838a560e0c1e040798006083c09f84e700060f0c08b8035078e016403a813707be08d43e480150dea121c1078079097e131404a826d085a1eec13282bf07c5020633f81a280f30fb43f881a3227601a40ba830d038d01d603b820e80b3000c11a801d006a0f1c00a83c300b2000c107813f00e70184039869313fd01ce030807187ea23ea030c6d10fe2207c4244059841e045c24380590d861b1423f826506d901661758116806b0dfc0018235002a045c10785fd003a209c02c813f0f9200d480e830f11f501660018235002a17f400e8827022e1f24107814304da107c47d813e806b17f47ec8f0d1d7e24e41eb80e5057a22e200ec0030786132c10740158006129c107801d078e199c08b83c3002a))) (q (q (ReplayFast.packedGroup 6 0x1a200cc00111c6006403d805f067e102c728849525a1027e8d2800280f7000c000878327b200642e7800300021e0c7288743095e129411e806901c605cc0608c7514f600660008815003101b619e800280532b142df8a7e803304940008029003225c402f833f1ca21254010906b158900862df802080bf2064000402d83ea00742df8a848053000c00081250f0615d4728874327b212bc252823d00d2455c40c817301c603046f5811503b6073c324808b0d06459c1088472804b019c34281468033238c000c001003200a40db8025034e07ac16a85b103ce040c0164019804a00040f381a7013a09dc16a8125102e06ec02f81b68003000401282d50f72006432e85ab1a46172c3d78a9b05be01ec53d4031974e000a00cc00100322a4a014c817004900060018019004a0b5442f8029000225c403688170c82027c32e903d1a46171406183db092a46e437c4001800600a400c802505aa217c2738031102e190460e80490f76029432e85c70f72348c05185c501860f6c02d820700020d8c49393ab024e146c08483b9206d029655e8ab71b5600b619c802c8063009400c802905aa466c3dc87bb1aea19742d585cb01461ebc1038a4115d60ce405c80308053000c0128029111e006416a885f072a080c092806d102e3074320809f0cba171c69180c307b646e46d1409f957a2a94043c05f156d01b600c802505aa01263dd81308033009416a801900da012440b8a9b12e229ec5488a9500bf0ce40874049800600640368029004a0b54379836f009e2a440248a950b622a6c67f80f902a22282024c0030de6034401440198052009416a806d00be1ee400c87bb102e25c40248a3f159614bc19c810102061af47d78a0b0656198c2b640498006017c0a5881712e21eec16a87b90672103c043808906de22840c3840701de06840fc865500924654052837a810f28d40878a3880330094014805f05aa2a1c518881700322a049728807021901b601480030962457480e856680bf000c30880ed072a080c0ac823f009d00a6012806d0052069c0f581e703b209dc16a805f03d216ac32980090b1a031c19c840f00620a6404384210659017e0f381d905aa017c0dd906f01f9017e0ec82d519ea03140db4029804a0b5404f802900da017c40b865714662a545498e291901027e0148a9880bf00a401282d50cae02c443c881700bd00a6036802505aa02b44b88029013e2b845428a3d15562aec3dd865d0b56352c2e282470e6e191204fc0ad004a0b54014806d12e2195c5ca82df0262281c2c687b903f204ac04f8c8d102e044a014c06d015a25c401282d500522b845428aab0672043c40b8ac88053000c03680ad12e2009416a8657172a0f6c16f858d0f72039c1b788a1102e061c2a2802903f2323408940e7800646e4121839316120c92056c06d004a0b5408e8971015a2b845428a3d15761eec1db87b90f5e16ac6a5903d082e081c3768339006102b600184e705aa195c5ca83db05be301c0988a070f5e143c2c687b91252105c0fc82071246049c3b680ad01ce508c2d886ab0a3e0902093cabd067216ac2e2847b0939039e2c680ad01ce49f42d585c5099a45fc24e411d80da009416a80b115c22a1451e8339018a2b2404487eb14ad031607980c48163000c01282d50cae01b45ca82df0c46093408e8971140e1ee42c681f9022616c4355906d07de02c4120900909061cdc0b041138bd21cb2036c113013a000c08981e70eda07640d38119004a0b5409381e90ca600242c6800f067206ec14c84130e0a01b40c88426824f000c08981e704ee1bcc05d8133035206dc0a481ba8227000c0128127025e05740a5836f1536057c9648a911532189408993d902cb3ec43a0855101b9057e00182d5060a2a440af8a9882bb04bc01282d502662a6c54c8657172a1ee440b8c1d152a017c1f780b103363c3c39a84e48267000c07686151efd04be0938119004a0b54092836f025e1ee43dd813102662aec0abc65d0b56438a099c657140e163404f86250b2a1f8438286b10db9027e5568985149e0ce40fc809e826325f453f87b9012904be0018125024e0dbc1ca802505aa02ec2a28339025e2b844ca8aab021e2b22097c00325922e541ed91950195049e001802505aa04bc12186f3024e1d22097c00304861bcc3a48495004a0b5409585c3157504ae001802505aa2e541ed8c0681ff2f3c0014087867238341ba80ff010d044e01282d5153629ec54c8a07153a044c5484127892a170c5494125801e000a08ec79f1509044e19c83fe80332a0453e85b10031009601293c8807f30f40ec4025814e00fc57889a9151e044c3dc87bb18321e4c0128ac50cba16ac03dc3b70146105c1038339081e0a6c084873702ce01ec3759036804b2bc40fa89a90112298419c80d115a616c401240d1800617f443088a1016e03441b74113807e2a3c4d48af10eda1eec19c8113158a028c3dc83b703f20474569882102431b2c1de411d807e2a3c5788113158a028c4d487bb0f72081c0fc83b70672047455a812114c21884145412183ea1b4408f867f103e306208fc00322ae301a08ec00312461db44d484e7001e291c02484a105361cd424e88370715044e00181f50fa619f490c852306fd03c60018203072a18240ab40b78966019c0b580b6807f00fc1bf40cd895e) (ReplayFast.packedGroup 6 0x37f4008800100f6004400282d500020df401280630b561974010888f0406171434a849507b60c1c3a4402180060004008802500c6003c03e800505aa19742d5864f023200842e287e10b2a1a5465480230d621eec1f28098804b004400282d5000204cc07e80bb004201f41c3853f14a50046001800505aa0004044801100b200a42d5865d0486325a008c089000a0b540088025005a205c04f80030406223c121810b03ce099c66782210e9201e494780dd264625b443a402d800607a42d5824303b2194c64b4025813e000c08580050112090c40b82d50092325419f802520d630740438abc804b2a94553865d191d00465f68002800b00040028c73000646949e48005800200140088dfc803f1db48ba401180060094002800106fa193c5a8807b001e00b403180430f76028c3dc8993002230740fc838709d2294a008c003009e1824008801f0cfe02ca03ec387149d018e1c38a50808701ec61285be805b01ec5a880210e7a03ec05640278006080c9ec92c90c12007c4d98138804b00140008dfd000a000403d800106fa0014092804f004a07d432780211182281c4c987bb017e18944c240258006080c74240058006469400080a7000a4dbc2bc80270001001604480250296001460e802d15e22a3c5698641158a2ad422f91e11a4a0edc3dd81f9020e0482016cc1d005a010c5658abd076e264c14782bf0655010e74d802d950e03245404005800200141be802d1832479c1dd402d800618241218203023e1d242aa855909521ca405480f70582070a00bc043112d001604f81f50002005c00283bf0d6a00b41c48a38805b000c0fa8001002e00141be8025077e1abc121808900fa03ac032806301ba1d22012c003180e03348ab4017800607d40858017063a02ac2128024802f000c08586f303ea0284016807d077e1aa41218749251e024c00b930b0b12483c95e40a183ce0c8420a409383ea1e9403ec87d07d501ee1c381a880b30e240f540578da61fca014c389146d009e1c48a30804b000499b8a8114fa085c1b48d5a80430e1c52b4005871228f2000c001102a00140d38001038200840dd8321004a206482d81b6804b070440c81b718ee264c02190251cd63964177807d11ce241c19c8463042a0abc16980571911008600280010382069c04e8003001e07ac9338019903206da002c001102a00145518019004a00a432e80050b56172c01040258002006400280250dea2a8c40c8a1f0f7630743e88a7b01262a4c22f8090804b00040028aa30b9e2a641438ee4803300640028aa3004a26042df4025800a29ea010c5bf14f5006600c8005244d006600285cf1546000c00080050032469401281bd018e12ac40c8da726be13743df86a90f4e088c3b4873f0a3a009c17283a90c91001600088150009004610186d10c1201ec39492490b35001601080050052348c16f81310f5e000c00a801900024694051865d1a460b7c2d585cb0f7215b42df8417040e298455a88d50b8a40f464b8497048e1bb411380af0715001606086f50042001460c919b1a523724049828f0d8e10045f58896800b000401087930f721eec008884d00b20f9440c8c1d000600540108019000246943a6856d040e23540508a61156a2b1432083390b8a171c14d8c97092e232c1138005015f086412e40a18042030437a89930142024c048c5a9012102864c98b1701423fec27840598042000440c80b88023000c00c8001234a013c06086f5004237d43288819183a02bc02c8a61156a2b1456980a30672208411488f103da00446f48a468023000c000881915a62b141ca820301b2053c07c91bf0022326206cc003018603a41568495253a4574072806880b3264c0498043057e0cac02c81a0815f008460e8a8f17fa02ba060c001102a07d401080d912e203042708d292336230435c8dc9112e1002060c02101b225c401681f5000203043dc87bb01e220642c540f193260f9439e82e903f22aec274809281b3008401681f50002046407884e12336308406c40f180060e548d2821103ea03041ed80f100c607f44bf40f1800606f41ca91a50166019c072852b12fe07dc2d240c19bea0c8c6e4842506721efc7ba81ac805b00a45bc802c8043000440a8003018203f40008019234a25c40788021183216fc8cd4021800603f407384b3004240748608e4e8043000c259849501fa04047ec92850042089c5308ab5148e1c743fe89f68203000c2599157095603bc2e9808500d208f4925835d08d2119c4c740e780064a743a0874922ba40742ee85d7010a14dc1ac835b0a52039a07ec2f7000503c60018001018200e416a867d24321bd40718c192336372472c8093020620aa073c7231f49038e00188a1004a031c034805d05761d8c62040c18002205406080e3023207d401682a51329038e4b8802c8183006400082d503ea03042708d290d6a206424f40c1800600948ab80c1018e017432a876301de187462040c78006457429b84fd0bb903060018743232a22849ec823d010a1a2440c92810d6d02e600a8a7f08822a02058c0150d2a19842e640ad93260ba2014c9890051029632e856480f7000c1ca86090406075407840278006009c3d2852b0f4e01ec034834f057602f41b1407b804e05bc96681728033000440a801880bf000c3a08743095e1294122823d02e6)) (q (ReplayFast.packedGroup 6 0xeec91380ab083e003c16b80d105a1003e000800900fa02ac08080a305c205d4014817f256a01b406b80f50fe201a4293800e805308441e7400786fe001c0fa8009000200540148061014e2b12030c02904d2001c0fa8009000203442fe808d00c603cc0498749088e0282014c007000207d400a87b913520ebc05580d100222b1200ac07300c2024c372400786fe02bc00a8007068a1b140048a93146626043dd847f00a601fa003c0af002a0d1436186c50d5e3b4c54c8a9b13021eec003826f01a100560578001075e02ac00a80290cba0362014cabd131236dc718827d08fe10b4060832c802b000405580af001216f406880c506de25c400e80e5005228f455581870f761ee400a40af800202c41a286a9016602bc20f8312816714ac2ce8d3b0b12148407a40b1816616f40008009075e02ac011807304d6184c37180dd0ca20cec4b8869505be1ee405c80b1030e1254248806901ea14ac2c440b3819a2a4c00080b30586077405a905c819b000400480ab004601cc309865112e202cc6db8abb17fa0bfc247832d157a03065288009146e49f45138d9d0eba1cd438c838a81670004309800900ee00d404b90c1018d02be05a83d307a205d492b40a79a460f6c6338114811b17f4074820c80cf019c03d80ae80b7007438740578012291c51f85071481014e2d5815280930c3402b8648808b0014000402d80120a9a015c00905222b2435f8ae88053298400e8a56804710c41618100801b00245518a33136e2a52004c009013a00ac006802300120004016804500922fac40a80090052003401580450b621eec3dc87af158a102c02d8d228093029c024806700f60302024c10b203a0432022c81515a500b60168029001a008c0048001014e1c0454a90990f7e1462016c7b9005200340048001075e102c54a8a9301ee1a52014c00905aa2a8c004800d004600a454987bb183a00b422f80d4805b00240068a94805700340248c1d005a0cfc01587af0f721eec34a805b00120124549402d8092002401682d50f762934551800d183a00241a28045152a117c36485a9019d011660e8ab7157a36dc0224049805a008c099836f01da1532016c00d00020124083806301fe03bc066874901861254254928f01be34ec9509278803f052c07f801e801b00040048023001a00b43dc87af00561a5416f8a930b56172c02d400d8c120b543688269001a19fc3f880b501de01ec38180c103ae04d415c85fb0e92123406f400d8da218240078649029a1cac39381750a9e15c405a80ef00d200340a2807b056a0384176402380a603ec011881900120b54551811f00a70024029811300462054551808d0ff2046a029c0a70002014c04bc6850d12030403d806880a7029c2ec85dd021a12ac05980f9028217fa011c05301b6043c052833f183a1a543dc87af0f76008c02dc1190b8e065c02d8207126a23543768096823f0094011410f85aa014c1bf40db80a6041c0918133021e265452b80db15c1043e099836f014e195c34a83db232a03e408790571d060fba087c0091529014e08f805301f7029400083af0046036634a85ab05be171c2e285cb032e152c06c40538012489c000810f04d6037400482d51546047c1a286a900a6194434a82df00462a64004869500020ebc07d8a4d15361ee414f93d301b1043e08f80010092043c03180ff01de0f6c06686950e921ebc94784a924b234ec06f411f820e029c09981131caa0dbc34480e481b72b240a48aaa802b005406d4003a53a000a08ec1af000504563f4800282270c14001410f8b42000a086c2b10005042e0ef80028213005423e41078de6000a01dc03b00050406802800281f3195400140f7802a1102078c13b000503bea1580028197032c00140eda7b2000a075cbb500050216042800281bf037c00140e990c2000a072c8a100050386917800281bb50cc00140d9802a17ba06bc4ff000503368878002819317c400140c1a506000a05fc51d000502ee8ab8002817300542dd40b5a17a000a059cfd7000502be85f8002815b4b2400140ab975e000a054c0ef0005029e076800281472c7400140a186c6000a04cc35f0005025e00a80d681270fec001408787fa000a03ec3f3000501ee122800280f308f400140638486000a02ac393000501261cc800280870e54001402d800618240768e43028612cc70b402b8012102a014c0030cfa4862012c5131531008e0048a92801f1b443234009800600041f98395285600ec2d0835f00ca037c00482d5176a10d40c0900503ee025a004c003072a00041f9835f01861684a15803b01be17c401181e90382003c0048203004a08841858d170031008e001839500020fcc1af80c30b4250ac01d80df0be2003c0118203207a2b1401280b510320382012c00300020fcc1ae905d00aa459c3df830f08d9008e001800f00020fcc2f88395023207d405282a50055003e001839500020fcc1af803b01be50ac00782030cfe0534296856308d60032007c003072a00041f9835f0076037ca1585270b42019c1ae84a9092607d4108897f21e6003c0fb9167001a11bc26d852109b20892008c7bb0129001609e800280030004008800502d900863f18002800b00440008c730022027400186f304860084001800505aa1974000837d0d2a0f6c633836480432a4c008c0010022) (q (ReplayFast.packedGroup 6 0x1f421a802300e2058a006c103070a094c0064013911e010c10180f1002602ec25787dd0aa6187a009c30701a5004600082d500260f7c253809b05aa010c008807d01d610d4011803b01de019c04c80bd0652019423681f70301004600084a7026e0134000800700060f741e3865d0f761ee4008873702c20fba009c00107be16c400981330566321c1cb4015902e002a008c5ab0535003e0058001000602241e382d50cba018c02a80d307b61a52005c001002208d408b87c900ea000400582350892004400a836f01da12fc129804f0ede045c3e48019078e003c22e807d094e006c18780a28037006c04c80272569006e000844906fa010c1cb92b500821b7c05040198002000c046801b094d0056000811701561662008c001000604fc1bf8001046a0044005836f01da045c3e48015001e01cc01182110dc6184c19480b3036206ac0d2817b006d003e000800e802b039434480190046184a008c0010156003e08b85990469002e0008003027e00040078235022e1f2403a80030002002c302823501fe003c08b87c90f761ee40088023002a012c136801d083e12bc2cf811d1eaa144200ec0070f9211fc383826d02aa107c1b68071229207e200ac07d008600ec07780cb0a52133a009c0f30962039a007c001046a002c1bf80030002045c3e4813f002a0062005c001046a045c3e484a7187a000400184a7046a045c3e48009007a00040078235022e1f24009801900461b8c30980b3020a069400586930b110066000880e8027000408b82350086004401180ef0dc602ca008c0010b31003e0018001094e08d408b87c900ee00f2006c001171204da005c0b507a605d495a80d700d10026000800a800f00042434003841e0006001876b00021dec01881a88003000c3b5801302ae002400380010766003c0088819003e007400640018012001c6fe801300020ebc4b88081001e000403e80050031007e00380030ef61d2a00cc0010006001c2b0876b00be1f343a140138022001c25680028023001c007800311c61582007c01f0005001e0318f030007001c40a8003013a000c0f38001000e10d4055810103520b840088221088a2232001c003001e001c16a800900260454061903d1525004e0078007000614f416a4003803200040038025001e002416a802b022a00a40548063005a10f4010801318fe000a016c025001e00040048019005600a4031811501520f449c180212152000e03484b3000500ae05a868f021900a6000800700120eb403382d5022a02fc054807900521f343b880bc80530b541e883d3059202f40458180804b003c00480010032009408a80a9016e0394034807b057a019c1768295017d009605a8087016d00660078007102e00b416a400f8002001c16a800900fa03ac21a80ab0202012c1708025256a03e405080d7001e0aa46ab808f0116006440b888f02220cfc2398885030201a435487150e221c3429c8fa5219a3174019400f804a003c00080ab000e10d408082e100fa008c014888f105d00a600382d50f72000400483af014a25c43dd8695017202540c98197146e04a440b8daa804b00040558007086a040417080eb00fa0b5400c888f0d9e11cc0cf80130302021406b901d210e01a200cc019000202ac003843502020b8400880eb02b60b5401984f505a1006640b8006802310d4075807d023a2d1443881cd1605001e003809d0012001c0f581c1004a00444db80188023000403e8007001207ac00881e9004a070440c81b70206414c25b80050442409420f80a3256a05d407c80d700d203d42938500804b002400381eb038209dc00081e700b2112c24d8415013a10b405581a904a60a7c513840d0eba202403787528023001c04e80070012016400888e3037607040f58277000202ac0d4804108fe06d40128221198a1ecc3d88255065606840148103003100a60dd81eb03520104096819108310096000800903d620640db89b700090046003809d000e000405581a903ce07042258011007e009449e8220804b0004055837f04d6039c04680dd00ba03b2008c007000202ac0e083350002008c1bf8613006a025c2ea80c6800f001c007800902d9003e0008009015637f2006c00912e22a4c54e8a95083a117c1e681b8800f001c0068c18800f001c40c800d001e35d424f845f001225c423f87bb0121003e0038819013e0034004897111c6127c00787af14b60144557400f801a00248f5400d801a2a8c0088007103200340048a47000225c41d7805b00561ee40078ac51a46014c05c400f90322b4c0048a470002040c2d89409013e2984471800f156a107c7d682cd169e093c01786d88023001c0068045154500360038011003a2064006401d90320024000801d013e0eb4033802501061fc405a806902ea0122012c025152500760008009013e0eb4033801d010e02a408a401d81ca01a43af855a8023001c40c8001001225c41d780450f7200740088009156e26dc51b401d800e011440c8001001225c400e802b1c621ee404f85bd11c6003c20f88251b4e085c82d87d10d8a294c55383030082249c3fc8dd6801f01f41e880a300d6362c04f80e70f4a12ac0bb8822800f001c007837e800f001c60c400f800e00041d783bb083e489c055800f00ae00a46ba865d0b56348c02985cb0f7202e2014c001000e) (ReplayFast.packedGroup 3 0x2400588150002045c0f880070006000400883df000a1afc2d8800d078e1974084400d8002001400883df001a03244db8396800b002c002800d8016205400081f10002045c09b8425001e003400983c70006001c1508047112d004e000800b01fa0e5c4db8404801b002c000800f022e04dc40c83df00260f1c15f800c8027002c01c80e2801f00042538117026e003c008c8190015003e61083de801b000c0038016801700040f88003000204fc000800b05aa08d4007801507be16c4006844906de33ec0768397008602b4008888f01fa080c0788164802300042bf8002801b00041ef84bf0022223c0098397001a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471399 : (runProg 6 (evenMask 217) (s2471399,get4 s2471399 0) p2471399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z764 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h32 h44 h54 h56 h58 h59 h64 h91 h114 h120 h122 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u50 := (R u114 Z2541 114)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471399 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z2923 57),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z781,(R Z3989 u32 32),Z781,Z781⟩,Z1516,Z2252⟩,⟨⟨(R u71 Z302 71),(R u123 Z3256 123),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z977 u148 148),Z4080,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u1 Z1650 1),Z2358⟩,⟨⟨Z481,Z3519,Z481,Z481⟩,(R Z1132 u151 151),Z1837,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R Z628 u69 69),(R Z3913 u32 32),(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1378 27),(R u71 Z2003 71),(R u114 Z2675 114)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u123 Z3084 123),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u65 Z824 65),Z4009,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u27 Z1545 27),Z2270⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3317,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1001,(R Z4100 u32 32),Z1001,Z1001⟩,Z1720,Z2378⟩,⟨⟨Z532,Z3633,Z532,Z532⟩,Z1190,Z1879,Z2478⟩,⟨⟨(R u70 Z664 70),Z3933,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1419,(R Z2060 u120 120),(R Z2726 u181 181)⟩⟩,⟨⟨⟨Z161,(R u57 Z3123 57),Z161,Z161⟩,⟨(R u114 Z884 114),Z4027,(R u114 Z884 114),(R u114 Z884 114)⟩,(R Z1582 u91 91),Z2306⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3378,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1043,Z4120,Z1043,Z1043⟩,Z1754,Z2395⟩,⟨⟨Z563,Z3743,Z563,Z563⟩,(R u57 Z1235 57),(R u54 (R u6 Z1915 6) 54),(R (R (R u114 (R Z2588 u113 113) 114) u118 118) u122 122)⟩,⟨⟨(R u7 Z700 7),Z3951,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1451 u157 157),Z2124,(R u56 Z2807 56)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3226,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z931,Z4047,Z931,Z931⟩,Z1627,Z2337⟩,⟨⟨Z451,Z3441,Z451,Z451⟩,⟨(R u70 Z1086 70),Z4141,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1796,Z2418⟩,⟨⟨Z590,Z3866,Z590,Z590⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1967 7),Z2627⟩,⟨⟨Z735,Z3969,Z735,Z735⟩,Z1488,Z2181,Z2832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z2927 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z789,Z3993,Z789,Z789⟩,Z1520,Z2256⟩,⟨⟨(R u71 Z310 71),Z3293,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z986,Z4085,Z986,Z986⟩,(R u1 Z1659 1),Z2362⟩,⟨⟨Z496,Z3545,Z496,Z496⟩,(R u71 Z1146 71),Z1842,Z2463⟩,⟨⟨(R u6 Z635 6),Z3917,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u27 Z1385 27),Z2016,(R u114 Z2687 114)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3096,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z846,Z4013,Z846,Z846⟩,Z1550,Z2275⟩,⟨⟨(R u1 Z373 1),Z3321,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1009,Z4104,Z1009,Z1009⟩,(R u114 Z1725 114),Z2382⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3642,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R Z1212 u120 120),Z1884,Z2483⟩,⟨⟨(R u70 Z673 70),Z3937,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1424 u91 91),(R u57 Z2067 57),(R (R Z2750 u118 118) u125 125)⟩⟩,⟨⟨⟨Z187,(R u54 Z3167 54),Z187,Z187⟩,⟨Z898,Z4032,Z898,Z898⟩,Z1614,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z427,Z3385,Z427,Z427⟩,⟨(R Z1053 u69 69),Z4124,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1769,Z2401⟩,⟨⟨Z568,Z3752,Z568,Z568⟩,Z1277,(R u6 Z1923 6),(R (R (R u114 (R Z2592 u113 113) 114) u118 118) u122 122)⟩,⟨⟨(R u7 Z706 7),Z3955,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1456,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u56 Z2811 56)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z948 u91 91),Z4052,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1631,Z2342⟩,⟨⟨Z459,Z3449,Z459,Z459⟩,⟨(R u70 Z1097 70),Z4146,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1800,Z2422⟩,⟨⟨(R Z601 u5 5),Z3899,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1328 27),(R u7 Z1974 7),(R Z2643 u113 113)⟩,⟨⟨Z752,Z3975,Z752,Z752⟩,Z1500,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u123 (R u121 Z3027 121) 123),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z800 1),Z3997,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1526,Z2262⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3302,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z992,(R Z4090 u32 32),Z992,Z992⟩,(R u65 Z1679 65),Z2367⟩,⟨⟨(R Z521 u91 91),Z3598,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u71 Z1153 71),Z1847,Z2468⟩,⟨⟨(R u6 Z644 6),Z3921,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1395,(R u56 Z2023 56),(R Z2698 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z3106 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z868 u50 50),Z4018,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1562,Z2283⟩,⟨⟨(R u1 Z382 1),Z3328,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1028 u5 5),Z4110,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u114 Z1733 114),Z2386⟩,⟨⟨Z554,Z3661,Z554,Z554⟩,(R u57 (R u27 Z1220 27) 57),Z1892,Z2487⟩,⟨⟨(R u70 Z679 70),Z3941,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1429,(R u57 Z2076 57),(R u56 (R u54 Z2756 54) 56)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3200,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z905,Z4037,Z905,Z905⟩,Z1619,Z2329⟩,⟨⟨Z434,Z3412,Z434,Z434⟩,⟨(R u6 Z1063 6),Z4130,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1775,Z2409⟩,⟨⟨Z575,Z3767,Z575,Z575⟩,(R (R Z1292 u58 58) u154 154),(R u70 Z1938 70),Z2607⟩,⟨⟨(R u71 Z720 71),Z3959,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1476 u89 89) u125 125),Z2156,(R u56 Z2815 56)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u123 Z3242 123),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z952,Z4057,Z952,Z952⟩,Z1636,Z2348⟩,⟨⟨Z468,Z3472,Z468,Z468⟩,⟨(R u7 Z1116 7),Z4157,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R Z1820 u44 44) u164 164),Z2433⟩,⟨⟨Z612,Z3903,Z612,Z612⟩,(R u27 Z1339 27),(R u71 Z1988 71),(R u56 Z2654 56)⟩,⟨⟨Z766,Z3979,Z766,Z766⟩,(R Z1505 u32 32),(R u123 Z2202 123),(R Z2855 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u123 (R u121 Z3039 121) 123),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z808 1),Z4003,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1531,Z2266⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3311 u120 120),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z997,(R Z4094 u32 32),Z997,Z997⟩,Z1698,Z2372⟩,⟨⟨Z527,Z3610,Z527,Z527⟩,Z1163,Z1851,Z2472⟩,⟨⟨(R u6 Z651 6),Z3927,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1415,Z2038,(R u54 Z2710 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z3116 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z876,Z4022,Z876,Z876⟩,Z1570,(R Z2300 u173 173)⟩,⟨⟨(R Z391 u137 137),Z3372,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1035,Z4114,Z1035,Z1035⟩,Z1748,Z2390⟩,⟨⟨Z558,Z3690,Z558,Z558⟩,(R u57 (R u27 Z1229 27) 57),(R Z1904 u69 69),(R u57 Z2505 57)⟩,⟨⟨(R u7 Z691 7),Z3945,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1434,(R u57 Z2083 57),(R u56 (R u54 Z2767 54) 56)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3208 u118 118) u125 125),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u27 Z916 27),Z4042,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1623,Z2333⟩,⟨⟨Z443,Z3422,Z443,Z443⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4135,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1783,Z2413⟩,⟨⟨Z579,Z3816,Z579,Z579⟩,Z1309,(R u70 Z1949 70),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u71 Z727 71),Z3963,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2166 u105 105) u122 122),Z2820⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3246,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z972 u148 148),Z4062,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1640,Z2353⟩,⟨⟨Z474,Z3495,Z474,Z474⟩,⟨(R u7 Z1126 7),Z4165,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R Z1825 u44 44) u164 164),Z2439⟩,⟨⟨Z619,Z3907,Z619,Z619⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),(R u71 Z1997 71),(R u56 Z2664 56)⟩,⟨⟨Z772,Z3983,Z772,Z772⟩,Z1511,(R u123 Z2216 123),(R u56 (R u54 Z2862 54) 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u57 Z2924 57),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z784,(R Z3990 u32 32),Z784,Z784⟩,Z1517,Z2253⟩,⟨⟨(R u71 Z303 71),Z3257,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z981,Z4081,Z981,Z981⟩,(R u1 Z1653 1),Z2359⟩,⟨⟨(R u27 Z484 27),Z3521,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u71 Z1139 71),Z1838,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z630 u69 69),(R Z3914 u32 32),(R Z630 u69 69),(R Z630 u69 69)⟩,(R u27 Z1379 27),(R u71 Z2004 71),(R u114 Z2676 114)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u123 Z3085 123),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u65 Z830 65),Z4010,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u27 Z1546 27),Z2272⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3318,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1002,(R Z4101 u32 32),Z1002,Z1002⟩,Z1721,Z2379⟩,⟨⟨Z538,Z3635,Z538,Z538⟩,Z1191,Z1880,Z2479⟩,⟨⟨(R u70 Z667 70),Z3934,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1420,(R Z2061 u120 120),Z2742⟩⟩,⟨⟨⟨Z162,(R u57 Z3124 57),Z162,Z162⟩,⟨(R u114 Z886 114),Z4029,(R u114 Z886 114),(R u114 Z886 114)⟩,(R Z1583 u91 91),Z2311⟩,⟨⟨Z421,Z3380,Z421,Z421⟩,⟨Z1045,Z4121,Z1045,Z1045⟩,Z1760,Z2396⟩,⟨⟨Z564,Z3746,Z564,Z564⟩,Z1269,(R u6 Z1918 6),(R (R (R u114 (R Z2589 u113 113) 114) u118 118) u122 122)⟩,⟨⟨(R u7 Z701 7),Z3952,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1452 u157 157),Z2135,(R u56 Z2808 56)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3227,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z937,Z4049,Z937,Z937⟩,Z1628,Z2339⟩,⟨⟨Z453,Z3443,Z453,Z453⟩,⟨(R u70 Z1089 70),Z4142,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1797,Z2419⟩,⟨⟨Z592,Z3868,Z592,Z592⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1968 7),(R u123 Z2629 123)⟩,⟨⟨Z739,Z3970,Z739,Z739⟩,Z1490,Z2183,Z2843⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2928 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z792,Z3994,Z792,Z792⟩,Z1522,Z2258⟩,⟨⟨(R u71 Z311 71),Z3294,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z988,Z4087,Z988,Z988⟩,(R Z1661 u161 161),Z2363⟩,⟨⟨Z501,Z3546,Z501,Z501⟩,(R u71 Z1148 71),Z1843,Z2464⟩,⟨⟨(R u6 Z638 6),Z3918,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1389,(R u56 Z2017 56),(R u114 Z2688 114)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3097,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z847,Z4014,Z847,Z847⟩,(R u27 Z1552 27),Z2276⟩,⟨⟨(R u1 Z376 1),Z3323,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1013,Z4105,Z1013,Z1013⟩,(R u114 Z1727 114),Z2383⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3644,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R Z1213 u120 120),Z1886,Z2484⟩,⟨⟨(R u70 Z674 70),Z3938,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1425 u91 91),(R u57 Z2070 57),(R (R (R Z2751 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨Z188,Z3168,Z188,Z188⟩,⟨(R u27 Z900 27),Z4034,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1616,(R Z2326 u125 125)⟩,⟨⟨Z428,Z3386,Z428,Z428⟩,⟨(R Z1054 u69 69),Z4126,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1772,Z2404⟩,⟨⟨Z569,Z3754,Z569,Z569⟩,Z1281,(R u54 (R u6 Z1924 6) 54),(R (R (R u114 Z2593 114) u118 118) u122 122)⟩,⟨⟨(R Z709 u143 143),Z3956,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1457,(R (R Z2142 u58 58) u170 170),(R u56 Z2812 56)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z949 u91 91),Z4053,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1633,Z2343⟩,⟨⟨Z460,Z3469,Z460,Z460⟩,⟨(R u70 Z1100 70),Z4153,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1803,Z2424⟩,⟨⟨(R Z602 u5 5),Z3900,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1333 27),(R u7 Z1976 7),Z2647⟩,⟨⟨(R Z760 u32 32),Z3976,(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1502 u32 32),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u123 (R u121 Z3028 121) 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z802 1),Z3998,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1528,Z2263⟩,⟨⟨Z315,Z3303,Z315,Z315⟩,⟨Z993,(R Z4091 u32 32),Z993,Z993⟩,(R (R Z1687 u105 105) u113 113),Z2368⟩,⟨⟨(R Z524 u91 91),Z3599,(R Z524 u91 91),(R Z524 u91 91)⟩,(R u71 Z1155 71),Z1848,Z2469⟩,⟨⟨(R u6 Z647 6),Z3922,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1412,(R u56 Z2025 56),Z2700⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z3110 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z872,(R Z4019 u32 32),Z872,Z872⟩,Z1563,(R Z2297 u173 173)⟩,⟨⟨(R u1 Z383 1),Z3351,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1029 u5 5),Z4111,(R Z1029 u5 5),(R Z1029 u5 5)⟩,(R u114 Z1736 114),Z2387⟩,⟨⟨Z555,Z3663,Z555,Z555⟩,(R u57 Z1223 57),Z1895,(R u57 Z2499 57)⟩,⟨⟨Z682,Z3942,Z682,Z682⟩,Z1430,(R u57 Z2078 57),(R u56 (R u54 Z2757 54) 56)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R Z3205 u118 118) u122 122) u125 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u27 Z907 27),Z4038,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1620,Z2330⟩,⟨⟨Z437,Z3413,Z437,Z437⟩,⟨(R u6 Z1065 6),Z4131,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1777,Z2410⟩,⟨⟨Z576,Z3769,Z576,Z576⟩,(R (R Z1293 u58 58) u154 154),(R u70 Z1940 70),Z2610⟩,⟨⟨(R u71 Z721 71),Z3960,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1477 u89 89) u125 125),Z2158,Z2817⟩⟩,⟨⟨⟨(R u7 Z293 7),(R u123 Z3243 123),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z954,Z4058,Z954,Z954⟩,Z1637,Z2350⟩,⟨⟨Z469,Z3488,Z469,Z469⟩,⟨(R u7 Z1118 7),Z4159,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1821 u44 44) u164 164),Z2434⟩,⟨⟨Z613,Z3904,Z613,Z613⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),(R u71 Z1991 71),Z2655⟩,⟨⟨Z768,Z3980,Z768,Z768⟩,Z1508,(R u123 Z2206 123),(R Z2856 u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u123 (R Z3050 u91 91) 123),Z35,Z35⟩,⟨(R u1 Z811 1),Z4004,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1532,Z2267⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3312 u120 120),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z998,(R Z4096 u32 32),Z998,Z998⟩,Z1704,Z2374⟩,⟨⟨Z528,Z3611,Z528,Z528⟩,(R u56 Z1170 56),Z1852,Z2473⟩,⟨⟨(R u6 Z653 6),Z3928,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1416,Z2039,Z2712⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z3117 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u114 Z878 114),Z4023,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1575,(R Z2301 u173 173)⟩,⟨⟨(R u65 Z396 65),Z3373,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1037,Z4115,Z1037,Z1037⟩,Z1749,Z2392⟩,⟨⟨Z559,Z3696,Z559,Z559⟩,(R u57 (R u27 Z1231 27) 57),Z1905,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z694 7),Z3946,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1440,Z2086,(R u56 (R u54 Z2768 54) 56)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z3209 u118 118) u122 122) u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z921,Z4043,Z921,Z921⟩,Z1624,Z2334⟩,⟨⟨Z446,Z3424,Z446,Z446⟩,⟨(R u6 Z1074 6),Z4137,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1784,Z2414⟩,⟨⟨Z580,Z3823,Z580,Z580⟩,Z1312,(R Z1952 u118 118),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u71 Z729 71),Z3964,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1481,(R (R Z2167 u105 105) u122 122),Z2821⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3247,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z973 u148 148),(R Z4077 u32 32),(R Z973 u148 148),(R Z973 u148 148)⟩,(R u1 Z1644 1),Z2354⟩,⟨⟨(R u27 Z477 27),Z3501,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u7 Z1127 7),Z4166,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1828,Z2444⟩,⟨⟨Z622,Z3908,Z622,Z622⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R u71 Z1999 71),(R u56 Z2665 56)⟩,⟨⟨Z775,Z3984,Z775,Z775⟩,Z1512,(R Z2218 u105 105),(R u56 (R u54 Z2871 54) 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z2925 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z786,Z3991,Z786,Z786⟩,Z1518,Z2254⟩,⟨⟨(R u71 Z308 71),(R Z3261 u125 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z983,Z4082,Z983,Z983⟩,(R u1 Z1655 1),Z2360⟩,⟨⟨(R u27 Z490 27),Z3522,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u71 Z1142 71),Z1839,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z631 u69 69),Z3915,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u27 Z1383 27),Z2005,(R u114 Z2677 114)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u123 Z3086 123),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z840 u89 89) u113 113),Z4011,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u27 Z1547 27),Z2273⟩,⟨⟨Z368,Z3319,Z368,Z368⟩,⟨Z1003,Z4102,Z1003,Z1003⟩,(R u114 Z1722 114),Z2380⟩,⟨⟨Z539,Z3637,Z539,Z539⟩,Z1194,Z1881,Z2480⟩,⟨⟨(R u70 Z668 70),Z3935,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1421,(R Z2062 u120 120),(R (R (R Z2747 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨Z163,Z3158,Z163,Z163⟩,⟨(R u114 Z889 114),Z4030,(R u114 Z889 114),(R u114 Z889 114)⟩,(R Z1585 u91 91),Z2317⟩,⟨⟨Z424,Z3382,Z424,Z424⟩,⟨Z1048,Z4122,Z1048,Z1048⟩,Z1763,Z2398⟩,⟨⟨Z565,Z3749,Z565,Z565⟩,Z1274,(R u6 Z1920 6),(R (R u114 (R Z2590 u113 113) 114) u118 118)⟩,⟨⟨(R u7 Z703 7),(R Z3953 u32 32),(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1453 u157 157),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u56 Z2809 56)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3231,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z945 u91 91),(R Z4050 u32 32),(R Z945 u91 91),(R Z945 u91 91)⟩,Z1629,Z2340⟩,⟨⟨Z454,Z3445,Z454,Z454⟩,⟨(R u70 Z1091 70),Z4144,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1798,Z2420⟩,⟨⟨Z593,Z3896,Z593,Z593⟩,(R Z1321 u122 122),(R u7 Z1971 7),Z2630⟩,⟨⟨Z743,Z3973,Z743,Z743⟩,Z1491,Z2185,Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z795 1),Z3995,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1523,Z2260⟩,⟨⟨(R u71 Z312 71),Z3297,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z989,Z4088,Z989,Z989⟩,(R u65 Z1670 65),Z2365⟩,⟨⟨Z504,Z3547,Z504,Z504⟩,(R u71 Z1150 71),Z1844,Z2465⟩,⟨⟨(R u6 Z641 6),Z3919,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1390,(R u56 Z2019 56),(R u114 Z2689 114)⟩⟩,⟨⟨⟨Z88,Z3098,Z88,Z88⟩,⟨Z850,Z4015,Z850,Z850⟩,(R u27 Z1553 27),Z2277⟩,⟨⟨(R u1 Z377 1),Z3325,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1022,Z4107,Z1022,Z1022⟩,Z1730,Z2384⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3645,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R Z1214 u120 120),Z1889,Z2485⟩,⟨⟨(R u70 Z676 70),Z3939,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1426 u91 91),(R u57 Z2072 57),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨Z189,(R u54 Z3178 54),Z189,Z189⟩,⟨Z902,(R Z4035 u32 32),Z902,Z902⟩,Z1617,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z431,Z3388,Z431,Z431⟩,⟨(R Z1056 u69 69),Z4127,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1773,Z2406⟩,⟨⟨Z572,Z3756,Z572,Z572⟩,Z1286,(R u54 (R u6 Z1925 6) 54),Z2594⟩,⟨⟨(R u71 Z714 71),Z3957,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1462,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u56 Z2813 56)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z950 u91 91),Z4054,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1634,Z2345⟩,⟨⟨Z463,Z3470,Z463,Z463⟩,⟨(R Z1105 u118 118),Z4155,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1806,Z2430⟩,⟨⟨Z609,Z3901,Z609,Z609⟩,(R u27 Z1334 27),(R u7 Z1977 7),(R u56 Z2652 56)⟩,⟨⟨(R Z763 u32 32),Z3977,(R Z763 u32 32),(R Z763 u32 32)⟩,(R Z1503 u32 32),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z2853 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u123 (R u121 Z3036 121) 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z804 1),Z3999,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1529,Z2264⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3306,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z995,(R Z4092 u32 32),Z995,Z995⟩,Z1693,Z2369⟩,⟨⟨(R Z525 u91 91),Z3602,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u71 Z1156 71),Z1849,Z2470⟩,⟨⟨(R u6 Z648 6),Z3923,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1413,(R u56 Z2028 56),(R u54 Z2704 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z3111 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z873,Z4020,Z873,Z873⟩,Z1564,(R Z2298 u173 173)⟩,⟨⟨(R u1 Z385 1),Z3352,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1032,Z4112,Z1032,Z1032⟩,Z1741,Z2388⟩,⟨⟨Z556,Z3670,Z556,Z556⟩,(R u57 Z1225 57),(R Z1900 u69 69),(R u57 Z2502 57)⟩,⟨⟨Z686,Z3943,Z686,Z686⟩,Z1431,(R u57 Z2080 57),(R u54 Z2761 54)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R Z3206 u118 118) u122 122) u125 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z911,Z4039,Z911,Z911⟩,Z1621,Z2331⟩,⟨⟨Z440,Z3415,Z440,Z440⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4132,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1778,Z2411⟩,⟨⟨Z577,Z3773,Z577,Z577⟩,(R (R Z1294 u58 58) u154 154),(R u70 Z1944 70),Z2613⟩,⟨⟨(R u71 Z723 71),Z3961,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1478 u125 125),Z2161,Z2818⟩⟩,⟨⟨⟨(R u7 Z294 7),(R u123 Z3244 123),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z957,Z4060,Z957,Z957⟩,Z1638,Z2351⟩,⟨⟨Z472,Z3489,Z472,Z472⟩,⟨(R u7 Z1120 7),Z4160,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1823 u44 44) u164 164),Z2435⟩,⟨⟨Z616,Z3905,Z616,Z616⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),(R u71 Z1993 71),Z2656⟩,⟨⟨Z769,Z3981,Z769,Z769⟩,Z1509,(R u123 Z2213 123),(R Z2857 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3052,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z814 u145 145),Z4005,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1533,Z2268⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3315 u120 120),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z999,(R Z4097 u32 32),Z999,Z999⟩,(R Z1716 u50 50),Z2376⟩,⟨⟨Z529,Z3613,Z529,Z529⟩,(R u56 Z1176 56),(R Z1874 u5 5),Z2475⟩,⟨⟨(R Z656 u142 142),Z3929,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1417,Z2042,Z2713⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z3118 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u114 Z880 114),Z4024,(R u114 Z880 114),(R u114 Z880 114)⟩,Z1576,(R Z2302 u173 173)⟩,⟨⟨(R u65 Z399 65),Z3375,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1039,Z4117,Z1039,Z1039⟩,Z1751,Z2393⟩,⟨⟨Z561,Z3697,Z561,Z561⟩,(R u57 (R u27 Z1232 27) 57),(R u6 Z1909 6),(R Z2511 u50 50)⟩,⟨⟨(R u7 Z695 7),Z3947,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1443,Z2117,(R u54 (R Z2778 u50 50) 54)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3210 u118 118) u122 122),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z925,Z4045,Z925,Z925⟩,Z1625,Z2335⟩,⟨⟨Z448,Z3425,Z448,Z448⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4138,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1794,Z2415⟩,⟨⟨Z583,Z3825,Z583,Z583⟩,(R (R Z1317 u89 89) u122 122),Z1958,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u71 Z730 71),Z3967,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1486,(R (R Z2168 u105 105) u122 122),Z2823⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u123 Z3254 123),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z975 u148 148),Z4078,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u1 Z1647 1),Z2356⟩,⟨⟨Z478,Z3505,Z478,Z478⟩,⟨(R u7 Z1129 7),Z4167,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1833,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z625,Z3911,Z625,Z625⟩,Z1375,(R u71 Z2000 71),(R u56 Z2666 56)⟩,⟨⟨Z777,Z3987,Z777,Z777⟩,Z1513,Z2250,(R u56 (R u54 Z2875 54) 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z2926 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z787,Z3992,Z787,Z787⟩,Z1519,Z2255⟩,⟨⟨(R u71 Z309 71),Z3291,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z984,Z4084,Z984,Z984⟩,(R u1 Z1656 1),Z2361⟩,⟨⟨(R u27 Z493 27),Z3524,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u71 Z1144 71),Z1841,Z2462⟩,⟨⟨Z633,Z3916,Z633,Z633⟩,(R u27 Z1384 27),Z2011,Z2683⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u123 Z3087 123),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z845,Z4012,Z845,Z845⟩,Z1549,Z2274⟩,⟨⟨(R u1 Z370 1),Z3320,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1004,Z4103,Z1004,Z1004⟩,Z1724,Z2381⟩,⟨⟨Z544,Z3641,Z544,Z544⟩,Z1200,Z1883,Z2482⟩,⟨⟨(R u70 Z670 70),Z3936,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1423 u91 91),(R Z2063 u120 120),(R (R (R Z2748 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨Z164,(R u54 Z3166 54),Z164,Z164⟩,⟨Z892,Z4031,Z892,Z892⟩,(R Z1586 u91 91),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z425,Z3384,Z425,Z425⟩,⟨(R Z1051 u69 69),Z4123,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1768,Z2399⟩,⟨⟨Z566,Z3750,Z566,Z566⟩,Z1275,(R u54 (R u6 Z1921 6) 54),(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩,⟨⟨(R u7 Z704 7),(R Z3954 u32 32),(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1454 u157 157),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u56 Z2810 56)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z947,Z4051,Z947,Z947⟩,Z1630,Z2341⟩,⟨⟨Z457,Z3446,Z457,Z457⟩,⟨(R u70 Z1095 70),Z4145,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1799,Z2421⟩,⟨⟨Z599,Z3897,Z599,Z599⟩,(R u27 Z1327 27),(R u7 Z1973 7),(R u123 Z2638 123)⟩,⟨⟨Z746,Z3974,Z746,Z746⟩,Z1499,Z2188,Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u123 (R u121 Z3026 121) 123),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z798 1),Z3996,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1525,Z2261⟩,⟨⟨(R u71 Z313 71),Z3300,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z990,Z4089,Z990,Z990⟩,(R u65 Z1673 65),Z2366⟩,⟨⟨Z507,Z3550,Z507,Z507⟩,(R u71 Z1152 71),Z1846,Z2467⟩,⟨⟨(R u6 Z642 6),Z3920,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1391,Z2022,Z2693⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3104 u122 122),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z856,Z4016,Z856,Z856⟩,(R Z1558 u32 32),Z2280⟩,⟨⟨(R u1 Z379 1),Z3327,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1027 u5 5),Z4108,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u114 Z1731 114),Z2385⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3651,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R Z1215 u120 120),Z1890,Z2486⟩,⟨⟨(R u70 Z677 70),Z3940,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1428,(R u57 Z2074 57),(R u56 (R u54 Z2755 54) 56)⟩⟩,⟨⟨⟨Z190,(R (R (R Z3181 u58 58) u64 64) u190 190),Z190,Z190⟩,⟨(R u27 Z903 27),Z4036,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1618,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z433,Z3390,Z433,Z433⟩,⟨Z1057,Z4129,Z1057,Z1057⟩,Z1774,Z2408⟩,⟨⟨Z574,Z3757,Z574,Z574⟩,(R (R Z1291 u58 58) u154 154),(R u70 Z1935 70),Z2606⟩,⟨⟨(R u71 Z717 71),Z3958,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1468,Z2154,(R u56 Z2814 56)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3237 u59 59) u191 191),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z951,Z4055,Z951,Z951⟩,Z1635,Z2346⟩,⟨⟨Z466,Z3471,Z466,Z466⟩,⟨Z1110,Z4156,Z1110,Z1110⟩,Z1812,Z2432⟩,⟨⟨Z610,Z3902,Z610,Z610⟩,(R u27 Z1336 27),(R u7 Z1978 7),(R u56 Z2653 56)⟩,⟨⟨(R Z764 u32 32),Z3978,(R Z764 u32 32),(R Z764 u32 32)⟩,(R Z1504 u32 32),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z2854 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u123 (R u121 Z3037 121) 123),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z806 1),Z4000,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1530,Z2265⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3309,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z996,(R Z4093 u32 32),Z996,Z996⟩,Z1695,Z2371⟩,⟨⟨(R Z526 u91 91),Z3608,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1158,Z1850,Z2471⟩,⟨⟨(R u6 Z650 6),Z3924,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1414,Z2033,(R u54 Z2707 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z3112 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u114 Z875 114),Z4021,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1569,(R Z2299 u173 173)⟩,⟨⟨(R u1 Z386 1),Z3353,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1034,Z4113,Z1034,Z1034⟩,Z1746,Z2389⟩,⟨⟨Z557,Z3689,Z557,Z557⟩,(R u57 Z1226 57),(R Z1901 u69 69),(R u57 Z2503 57)⟩,⟨⟨(R u7 Z688 7),Z3944,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1432,(R u57 Z2081 57),(R u54 Z2762 54)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3207 u122 122) u125 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u27 Z913 27),Z4040,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1622,Z2332⟩,⟨⟨Z442,Z3417,Z442,Z442⟩,⟨(R u6 Z1071 6),Z4134,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1780,Z2412⟩,⟨⟨Z578,Z3774,Z578,Z578⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1946 70),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u71 Z726 71),Z3962,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2164 u105 105) u122 122),Z2819⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3245,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z963,Z4061,Z963,Z963⟩,Z1639,Z2352⟩,⟨⟨Z473,Z3491,Z473,Z473⟩,⟨(R u7 Z1124 7),Z4161,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1824 u44 44) u164 164),Z2437⟩,⟨⟨Z618,Z3906,Z618,Z618⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),(R u71 Z1994 71),Z2657⟩,⟨⟨Z771,Z3982,Z771,Z771⟩,Z1510,(R u123 Z2215 123),Z2858⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u123 Z3083 123),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u65 Z821 65),Z4006,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1534,Z2269⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3316 u120 120),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1000,(R Z4099 u32 32),Z1000,Z1000⟩,(R Z1718 u50 50),Z2377⟩,⟨⟨Z530,Z3632,Z530,Z530⟩,(R Z1184 u32 32),(R Z1875 u5 5),Z2476⟩,⟨⟨(R u70 Z661 70),Z3930,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1418,Z2048,Z2719⟩⟩,⟨⟨⟨Z141,(R u57 Z3122 57),Z141,Z141⟩,⟨Z882,Z4026,Z882,Z882⟩,(R Z1581 u91 91),Z2304⟩,⟨⟨(R u65 Z405 65),Z3376,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1041,Z4118,Z1041,Z1041⟩,Z1752,Z2394⟩,⟨⟨Z562,Z3742,Z562,Z562⟩,(R u57 Z1234 57),(R u6 Z1912 6),(R u114 Z2583 114)⟩,⟨⟨(R u7 Z697 7),Z3948,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1450 u157 157),Z2122,Z2806⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3211,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z928,Z4046,Z928,Z928⟩,Z1626,Z2336⟩,⟨⟨Z450,Z3427,Z450,Z450⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4139,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1795,Z2416⟩,⟨⟨Z586,Z3854,Z586,Z586⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1965 7),(R u123 Z2625 123)⟩,⟨⟨(R u71 Z732 71),Z3968,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1487,Z2170,Z2824⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u123 Z3255 123),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z976 u148 148),Z4079,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u1 Z1649 1),Z2357⟩,⟨⟨(R u27 Z480 27),Z3517,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u7 Z1130 7),Z1836,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z627 u69 69),Z3912,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1377 27),(R u71 Z2002 71),Z2667⟩,⟨⟨Z778,Z3988,Z778,Z778⟩,Z1514,Z2251,(R (R (R u56 Z2884 56) u64 64) u184 184)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471399 ok2471399)
