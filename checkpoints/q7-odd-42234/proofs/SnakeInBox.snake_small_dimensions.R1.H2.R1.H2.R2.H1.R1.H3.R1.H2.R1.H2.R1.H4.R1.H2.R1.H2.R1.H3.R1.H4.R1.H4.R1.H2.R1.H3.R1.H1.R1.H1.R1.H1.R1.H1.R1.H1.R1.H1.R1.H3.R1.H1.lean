import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1153054011731837136) (lf 286739) (lf 286739)) (node (lf 89462576903014139050622984) (lf 3375473) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 864796144299262110) (lf 136903762026697)) (node (node (lf 117110136283283) (lf 141304224751809) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449485359) (lf 136350717116456) (lf 7449485359) (lf 7449485359)) (lf 55531042021443) (lf 193520556818464)) (node (node (lf 12550660251) (lf 3244321) (lf 12550660251) (lf 12550660251)) (node (lf 33538661720085) (lf 123159530176596) (lf 33538661720085) (lf 33538661720085)) (lf 119311039013061) (lf 1612349146650951718)) (node (node (lf 1335331) (lf 3227975) (lf 1335331) (lf 1335331)) (lf 855787295844221098) (lf 62128917192781) (lf 139104396091565))) (node (node (node (lf 13423149193) (lf 25233924152) (lf 13423149193) (lf 13423149193)) (node (lf 792726454291169416) (lf 3449251) (lf 792726454291169416) (lf 792726454291169416)) (lf 11806208975238779502624) (lf 14899822746)) (node (node (lf 118207768879251) (lf 3219847) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040583343) (lf 139650057355316) (lf 16040583343) (lf 16040583343)) (lf 125908377215173) (lf 15101206689)) (node (node (lf 12684894365) (lf 3457321) (lf 12684894365) (lf 12684894365)) (node (lf 828761849185206420) (lf 125359358771296) (lf 828761849185206420) (lf 828761849185206420)) (lf 13758980291) (lf 109411845445267746617638954)) (node (node (lf 12013887651) (lf 3342673) (lf 12013887651) (lf 12013887651)) (lf 35738221977629) (lf 1080987069898670284) (lf 62129856897071))) (node (node (node (lf 1204243) (lf 141304224653501) (lf 1204243) (lf 1204243)) (node (lf 129205167038635) (lf 3441023) (lf 129205167038635) (lf 129205167038635)) (lf 141300197728433) (lf 1135030265628426396)) (node (node (lf 88520954929301) (lf 3178765) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751783081) (lf 116560715481146) (lf 106114751783081) (lf 106114751783081)) (lf 56630687948871) (lf 15772459235)) (node (node (lf 10805829787) (lf 3424565) (lf 10805829787) (lf 10805829787)) (node (lf 106115288703145) (lf 138553901154406) (lf 106115288703145) (lf 106115288703145)) (lf 15906480331) (lf 1941613)) (node (node (lf 125905424130211) (lf 3277151) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021037) (lf 14564368533) (lf 132507192058063))) (node (node (node (lf 1220629) (lf 140754603065534) (lf 1220629) (lf 1220629)) (node (lf 7315365933) (lf 131951596797976) (lf 7315365933) (lf 7315365933)) (lf 5033746499) (lf 123710025162959)) (node (node (lf 7969822190145161576596) (lf 3277077) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3959840787) (lf 128655746220096) (lf 3959840787) (lf 3959840787)) (lf 1035945575865450695) (lf 13134568224772871192612)) (node (node (lf 53330676293657) (lf 3309887) (lf 53330676293657) (lf 53330676293657)) (lf 34638710399019) (lf 14027448523) (lf 68726792429613)) (node (node (lf 1324083581899038754) (lf 3539301) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 35738356244527) (lf 999917878962077846) (lf 9372022478413690945710)))) (node (node (node (node (lf 1335443) (lf 1153054011731607728) (lf 1335443) (lf 1335443)) (node (lf 10920724719606218129416) (lf 3482023) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1144019321196232862) (lf 123709622395033)) (node (node (lf 117110136348821) (lf 141303956250849) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243495) (lf 102266661453876) (lf 4228243495) (lf 4228243495)) (lf 55531042086981) (lf 15101321433)) (node (node (lf 2214830107) (lf 3457315) (lf 2214830107) (lf 2214830107)) (node (lf 11363464594523139899412) (lf 131955623329876) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7969930299079227113608) (lf 130857387704518)) (node (node (lf 2886000675) (lf 3424585) (lf 2886000675) (lf 2886000675)) (lf 855786745484361882) (lf 12396716473473078771788) (lf 9298240007368016167084))) (node (node (node (lf 147339658756124) (lf 17181909176) (lf 147339658756124) (lf 147339658756124)) (node (lf 1400875) (lf 3187075) (lf 1400875) (lf 1400875)) (lf 106115691421857) (lf 1843357)) (node (node (lf 117657945956498) (lf 3293443) (lf 117657945956498) (lf 117657945956498)) (node (lf 62125695688745) (lf 1736788) (lf 62125695688745) (lf 62125695688745)) (lf 1026937276696404162) (lf 1859683)) (node (node (lf 1548445) (lf 3195179) (lf 1548445) (lf 1548445)) (node (lf 35737953542185) (lf 136354475212896) (lf 35737953542185) (lf 35737953542185)) (lf 15772246211) (lf 131407546245323)) (node (node (lf 29139809902627) (lf 3375445) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810925) (lf 5704933395) (lf 61030076833871))) (node (node (node (lf 5570207763) (lf 2089087) (lf 5570207763) (lf 5570207763)) (node (lf 129205167022243) (lf 92369177608216) (lf 129205167022243) (lf 129205167022243)) (lf 141300197630113) (lf 53332690001951)) (node (node (lf 101715094462601) (lf 3293453) (lf 101715094462601) (lf 101715094462601)) (node (lf 132503030833321) (lf 126456320278586) (lf 132503030833321) (lf 132503030833321)) (lf 118210990497987) (lf 15504007363)) (node (node (lf 10671579287) (lf 3227961) (lf 10671579287) (lf 10671579287)) (node (lf 136901614280873) (lf 138554169589866) (lf 136901614280873) (lf 136901614280873)) (lf 1679557) (lf 62129722712109)) (node (node (lf 99517413531813) (lf 3408225) (lf 99517413531813) (lf 99517413531813)) (lf 139101174472885) (lf 1761367) (lf 140203773485287))) (node (node (node (lf 46732801122323) (lf 141304359002361) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218155) (lf 98967321215016) (lf 15906218155) (lf 15906218155)) (lf 13356277955) (lf 140202833862815)) (node (node (lf 1269787) (lf 3277079) (lf 1269787) (lf 1269787)) (node (lf 12148170899) (lf 139650862661696) (lf 12148170899) (lf 12148170899)) (lf 44535120453641) (lf 130307497435301)) (node (node (lf 106113677910173) (lf 3473729) (lf 106113677910173) (lf 106113677910173)) (lf 11584834534455804051482) (lf 13893198023) (lf 139104396091627)) (node (node (lf 127005338443943) (lf 3457383) (lf 127005338443943) (lf 127005338443943)) (lf 69823350956063) (lf 119311441764553) (lf 62129856716849)))) (node (node (node (node (lf 1122313) (lf 679987) (lf 1122313) (lf 1122313)) (node (lf 101716705222823) (lf 3424627) (lf 101716705222823) (lf 101716705222823)) (lf 35738356228145) (lf 8265118743802991411352)) (node (node (lf 954862087519273109) (lf 9482770506747171700960) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 11879702695) (lf 117659824472116) (lf 11879702695) (lf 11879702695)) (lf 112713432342723) (lf 123710025179297)) (node (node (lf 4093911069) (lf 3326245) (lf 4093911069) (lf 4093911069)) (node (lf 103915996995749) (lf 123159664394326) (lf 103915996995749) (lf 103915996995749)) (lf 972891882211803272) (lf 130857387475110)) (node (node (lf 87650737709102135901454371) (lf 3162443) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 35738222026781) (lf 132505178595529) (lf 9298240007367613317292))) (node (node (node (lf 13691617436) (lf 2072701) (lf 13691617436) (lf 13691617436)) (node (lf 10994520702001000833058) (lf 3416479) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197744825) (lf 2072781)) (node (node (lf 18143619768341) (lf 3449251) (lf 18143619768341) (lf 18143619768341)) (node (lf 62126769446957) (lf 1884262) (lf 62126769446957) (lf 62126769446957)) (lf 47833655337027) (lf 6778806307)) (node (node (lf 4228128799) (lf 3178801) (lf 4228128799) (lf 4228128799)) (node (lf 66524279119913) (lf 128658162139236) (lf 66524279119913) (lf 66524279119913)) (lf 7315497035) (lf 131407411962027)) (node (node (lf 55528357437477) (lf 3490133) (lf 55528357437477) (lf 55528357437477)) (lf 95509714816837451367415836) (lf 1744981) (lf 69826438291535))) (node (node (node (lf 82814444134824463330082835) (lf 210015244501054) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1053944579064422562) (lf 105563317338136) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9445602264933595480224) (lf 69825364418591)) (node (node (lf 101715631349909) (lf 3244303) (lf 101715631349909) (lf 101715631349909)) (node (lf 1080961229026328744) (lf 138550948364346) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 127008023060679) (lf 8634112179769926238370)) (node (node (lf 14966579351) (lf 3440955) (lf 14966579351) (lf 14966579351)) (node (lf 136902151184537) (lf 139654083887216) (lf 136902151184537) (lf 136902151184537)) (lf 5436465223) (lf 68726792478797)) (node (node (lf 810742502202319010) (lf 3514795) (lf 810742502202319010) (lf 810742502202319010)) (lf 139100905971869) (lf 1540282755446358038) (lf 140203773485231))) (node (node (node (lf 46732801187861) (lf 141304358969585) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992677) (lf 109962437656616) (lf 12684992677) (lf 12684992677)) (lf 15235342531) (lf 17114587343)) (node (node (lf 1270046982769172498) (lf 3490073) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 1482805) (lf 125357748158536) (lf 1482805) (lf 1482805)) (lf 1477224663142154248) (lf 1062975421309026468)) (node (node (lf 106113677893785) (lf 3391811) (lf 106113677893785) (lf 106113677893785)) (lf 105016045559987) (lf 16040714439) (lf 130307900350669)) (node (node (lf 126455515512999) (lf 3391851) (lf 126455515512999) (lf 126455515512999)) (lf 11732696719070832476190) (lf 136904298930391) (lf 1657386792661942320)))) (node (node (node (node (lf 145140367032329) (lf 2039929) (lf 145140367032329) (lf 145140367032329)) (node (lf 101716168319113) (lf 3252619) (lf 101716168319113) (lf 101716168319113)) (lf 35738221944865) (lf 1827019)) (node (node (lf 47830836371475) (lf 9482761497348356702400) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819226795) (lf 128654940913716) (lf 12819226795) (lf 12819226795)) (lf 125907840311491) (lf 15101272273)) (node (node (lf 10537361557) (lf 3309863) (lf 10537361557) (lf 10537361557)) (node (lf 101716973625493) (lf 131955757547606) (lf 101716973625493) (lf 101716973625493)) (lf 1486230763086635074) (lf 61030211084331)) (node (node (lf 15235063971) (lf 3342667) (lf 15235063971) (lf 15235063971)) (lf 68723570860085) (lf 132506252353741) (lf 62129856929871))) (node (node (node (lf 1433759) (lf 208915598770236) (lf 1433759) (lf 1433759)) (node (lf 102816082665643) (lf 3539325) (lf 102816082665643) (lf 102816082665643)) (lf 106115557171377) (lf 16980385997)) (node (node (lf 10330428900450345598996) (lf 3383707) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11216124835161333678124) (lf 2064508) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 56630687899719) (lf 7181459523)) (node (node (lf 6375596059) (lf 3227955) (lf 6375596059) (lf 6375596059)) (node (lf 66524816023577) (lf 139653278580836) (lf 66524816023577) (lf 66524816023577)) (lf 12249124497688531386436) (lf 1071986469458690218)) (node (node (lf 10773348923201055662114) (lf 3473751) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 139101174472891) (lf 1531270608053633044) (lf 140203907735787))) (node (node (node (lf 10403111059) (lf 141304358887615) (lf 10403111059) (lf 10403111059)) (node (lf 3288703013) (lf 123155503644696) (lf 3288703013) (lf 3288703013)) (lf 4765294659) (lf 15101321431)) (node (node (lf 101715631349897) (lf 3490067) (lf 101715631349897) (lf 101715631349897)) (node (lf 3959857203) (lf 117660629778496) (lf 3959857203) (lf 3959857203)) (lf 127008023109831) (lf 59930162274341)) (node (node (lf 53328528793625) (lf 3277117) (lf 53328528793625) (lf 53328528793625)) (lf 1116998273120764056) (lf 6375989323) (lf 62129722662957)) (node (node (lf 1368103) (lf 3391845) (lf 1368103) (lf 1368103)) (lf 9298023808194401632412) (lf 122610110881991) (lf 9372026984762366017710))) (node (node (node (lf 99516071190675) (lf 141304358904001) (lf 99516071190675) (lf 99516071190675)) (node (lf 1433647) (lf 125355600674856) (lf 1433647) (lf 1433647)) (lf 46734143692867) (lf 9371954918370892693662)) (node (node (lf 10537361555) (lf 3277083) (lf 10537361555) (lf 10537361555)) (node (lf 29140480991253) (lf 136352864600136) (lf 29140480991253) (lf 29140480991253)) (lf 110514274869385) (lf 61029808136231)) (node (node (lf 864779649745649816) (lf 3293509) (lf 864779649745649816) (lf 864779649745649816)) (lf 105015911276715) (lf 53331750412361) (lf 139104396091621)) (node (node (lf 31339370061863) (lf 3309933) (lf 31339370061863) (lf 31339370061863)) (lf 140200686117039) (lf 136903762043033) (lf 141303419363537))))) (node (node (node (node (node (lf 548883) (lf 1153054011731837104) (lf 548883) (lf 548883)) (node (lf 10920724719606218145828) (lf 3408241) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1144019871287689390) (lf 119311307448473)) (node (node (lf 99516339658901) (lf 141304224686305) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 138549740404776) (lf 3154468903) (lf 3154468903)) (lf 46734412161093) (lf 1585320401457250336)) (node (node (lf 12550627475) (lf 3277089) (lf 12550627475) (lf 12550627475)) (node (lf 11363464596172608782372) (lf 125358553464916) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 114912455598217) (lf 131407143526599)) (node (node (lf 2617548835) (lf 3342663) (lf 2617548835) (lf 2617548835)) (lf 855787295844221082) (lf 62128917192777) (lf 139104127590605))) (node (node (node (lf 368669) (lf 25233924152) (lf 368669) (lf 368669)) (node (lf 828755251310133384) (lf 3473785) (lf 828755251310133384) (lf 828755251310133384)) (lf 11806208975238511067168) (lf 1843413)) (node (node (lf 118208171548823) (lf 3227907) (lf 118208171548823) (lf 118208171548823)) (node (lf 8781505959783715651750) (lf 1523770) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 125908377247941) (lf 17248821409)) (node (node (lf 1319069) (lf 3506473) (lf 1319069) (lf 1319069)) (node (lf 846776247694688404) (lf 126458870415456) (lf 846776247694688404) (lf 846776247694688404)) (lf 15772262603) (lf 13355938164705535279146)) (node (node (lf 15235113123) (lf 3162451) (lf 15235113123) (lf 15235113123)) (lf 68723839311925) (lf 1080987069898653896) (lf 69826572574799))) (node (node (node (lf 1543675923) (lf 17249050813) (lf 1543675923) (lf 1543675923)) (node (lf 102816082649251) (lf 3473791) (lf 102816082649251) (lf 102816082649251)) (lf 141300197728417) (lf 1826911)) (node (node (lf 101715094462613) (lf 3195149) (lf 101715094462613) (lf 101715094462613)) (node (lf 132503030849705) (lf 117660227125306) (lf 132503030849705) (lf 132503030849705)) (lf 12027664488512367419458) (lf 15369789635)) (node (node (lf 10805829783) (lf 3473717) (lf 10805829783) (lf 10805829783)) (node (lf 106115288703129) (lf 139653412798566) (lf 106115288703129) (lf 106115288703129)) (lf 14027432133) (lf 62129722712165)) (node (node (lf 99517413499043) (lf 3318163) (lf 99517413499043) (lf 99517413499043)) (lf 139100906021021) (lf 119311307415701) (lf 132507192058031))) (node (node (node (lf 29138736029715) (lf 140754602934462) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686315) (lf 136349643374616) (lf 11879686315) (lf 11879686315)) (lf 5570617411) (lf 140202833862871)) (node (node (lf 7969822186296669536392) (lf 3162391) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11289668610479358230546) (lf 131954281152576) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 1035945575865442498) (lf 1603340847750348836)) (node (node (lf 10625612834976808796184) (lf 3350935) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 33539064487979) (lf 14027448519) (lf 110016382146554406048989228)) (node (node (lf 1324114368627269666) (lf 3359079) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 35738356244511) (lf 122060287959190) (lf 1974385)))) (node (node (node (node (lf 1597587) (lf 1153054011597390000) (lf 1597587) (lf 1597587)) (node (lf 97318121824421) (lf 3506545) (lf 97318121824421) (lf 97318121824421)) (lf 1581121) (lf 136904298930329)) (node (node (lf 810733705035423890) (lf 141303956250817) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 7449468967) (lf 105565196386356) (lf 7449468967) (lf 7449468967)) (lf 11953868503918762827842) (lf 15101321425)) (node (node (lf 1946378261) (lf 3178789) (lf 1946378261) (lf 1946378261)) (node (lf 11363464596172608667668) (lf 136353669906516) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 936859236700815496) (lf 130857387704486)) (node (node (lf 3422871587) (lf 3457353) (lf 3422871587) (lf 3422871587)) (lf 1548349) (lf 114912858317001) (lf 8855504637150434525356))) (node (node (node (lf 1417373) (lf 140754200232120) (lf 1417373) (lf 1417373)) (node (lf 32438613270563) (lf 3219847) (lf 32438613270563) (lf 32438613270563)) (lf 141300197744829) (lf 1745101)) (node (node (lf 117658348617879) (lf 3326211) (lf 117658348617879) (lf 117658348617879)) (node (lf 62126769446959) (lf 1753174) (lf 62126769446959) (lf 62126769446959)) (lf 1026937276964839618) (lf 6913040483)) (node (node (lf 1302559) (lf 3244331) (lf 1302559) (lf 1302559)) (node (lf 35737953542169) (lf 138553498501216) (lf 35737953542169) (lf 35737953542169)) (lf 1053955576194228418) (lf 131407546245291)) (node (node (lf 55528088969251) (lf 3391829) (lf 55528088969251) (lf 55528088969251)) (lf 68723570810909) (lf 5839151171) (lf 61030076833839))) (node (node (node (lf 1812127763) (lf 69826438225983) (lf 1812127763) (lf 1812127763)) (node (lf 837765199746654370) (lf 98966247473176) (lf 837765199746654370) (lf 837765199746654370)) (lf 7121298999747529801888) (lf 69825498701903)) (node (node (lf 119307280507017) (lf 3326221) (lf 119307280507017) (lf 119307280507017)) (node (lf 132504104607917) (lf 128655343566906) (lf 132504104607917) (lf 132504104607917)) (lf 127007083520195) (lf 15504007331)) (node (node (lf 12819095707) (lf 3309881) (lf 12819095707) (lf 12819095707)) (node (lf 136901614280857) (lf 139653681234026) (lf 136901614280857) (lf 136901614280857)) (lf 15906480325) (lf 68726792478821)) (node (node (lf 125905692598437) (lf 3440993) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472877) (lf 52232641470535) (lf 131407411994831))) (node (node (node (lf 29139004497941) (lf 141304359002353) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686309) (lf 1376296) (lf 11879686309) (lf 11879686309)) (lf 13624713411) (lf 14967038159)) (node (node (lf 32437673615379) (lf 3408153) (lf 32437673615379) (lf 32437673615379)) (node (lf 12550824099) (lf 116561655005256) (lf 12550824099) (lf 12550824099)) (lf 44535120437257) (lf 129757741859012)) (node (node (lf 106113677910169) (lf 3506497) (lf 106113677910169) (lf 106113677910169)) (lf 11584834534455803985946) (lf 14966972619) (lf 132507057873101)) (node (node (lf 127005338427555) (lf 3506535) (lf 127005338427555) (lf 127005338427555)) (lf 69823216705583) (lf 136903762043093) (lf 1657386792662171728)))) (node (node (node (node (lf 40134926082057) (lf 203416228479026) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121824393) (lf 3473779) (lf 97318121824393) (lf 97318121824393)) (lf 35738356228129) (lf 9150593986187843240088)) (node (node (lf 1237015) (lf 9482770506747171569856) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 123157382692916) (lf 12819243183) (lf 12819243183)) (lf 117111478853827) (lf 141302345490641)) (node (node (lf 4093878293) (lf 3162407) (lf 4093878293) (lf 4093878293)) (node (lf 99517816152213) (lf 125358687682646) (lf 99517816152213) (lf 99517816152213)) (lf 1663051) (lf 1071983720075411622)) (node (node (lf 11208532131) (lf 3195211) (lf 11208532131) (lf 11208532131)) (lf 68723839311931) (lf 132506252353743) (lf 1957999))) (node (node (node (lf 385055) (lf 25502392428) (lf 385055) (lf 385055)) (node (lf 10994736874783114616866) (lf 3441021) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691323553) (lf 2072733)) (node (node (lf 18143619768329) (lf 3482023) (lf 18143619768329) (lf 18143619768329)) (node (lf 62126769446953) (lf 1917034) (lf 62126769446953) (lf 62126769446953)) (lf 56629748359235) (lf 7181492323)) (node (node (lf 6375612447) (lf 3211569) (lf 6375612447) (lf 6375612447)) (node (lf 66524279119897) (lf 131956697071716) (lf 66524279119897) (lf 66524279119897)) (lf 5436448837) (lf 131407411765419)) (node (node (lf 55528894308389) (lf 3359063) (lf 55528894308389) (lf 55528894308389)) (lf 106115557187765) (lf 46734814781461) (lf 69826438291503))) (node (node (node (lf 10134659219) (lf 1720444884026638398) (lf 10134659219) (lf 10134659219)) (node (lf 1417261) (lf 109961363914776) (lf 1417261) (lf 1417261)) (lf 9445602264933327044768) (lf 12913153249393488019486)) (node (node (lf 119307817394325) (lf 3260687) (lf 119307817394325) (lf 119307817394325)) (node (lf 1080969475564880044) (lf 139650460008506) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 118211393151171) (lf 1876069)) (node (node (lf 14966841503) (lf 3506491) (lf 14966841503) (lf 14966841503)) (node (lf 136901614182553) (lf 138555109113976) (lf 136901614182553) (lf 136901614182553)) (lf 6376005711) (lf 68726792478765)) (node (node (lf 1026915284316102818) (lf 3539297) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 7084401006900703232156) (lf 1540278906820018198) (lf 140203773452495))) (node (node (node (lf 10182836931263069331474) (lf 141304358969569) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 15906218149) (lf 116559507521576) (lf 15906218149) (lf 15906218149)) (lf 15235375299) (lf 17114587295)) (node (node (lf 87421711769747) (lf 3162395) (lf 87421711769747) (lf 87421711769747)) (node (lf 33538930286643) (lf 126457259802696) (lf 33538930286643) (lf 33538930286643)) (lf 1477224663142137864) (lf 129757741613220)) (node (node (lf 123705863938201) (lf 3178821) (lf 123705863938201) (lf 123705863938201)) (lf 105016045559979) (lf 16040845519) (lf 130307900350637)) (node (node (lf 126455515504802) (lf 3441003) (lf 126455515504802) (lf 126455515504802)) (lf 106115691405487) (lf 123709622509721) (lf 1657386792527724592)))) (node (node (node (node (lf 110512261243017) (lf 3080313) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716705222793) (lf 3375481) (lf 101716705222793) (lf 101716705222793)) (lf 35737953509409) (lf 1826971)) (node (node (lf 1252017190694215698) (lf 3162371) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 16040452267) (lf 131953475846196) (lf 16040452267) (lf 16040452267)) (lf 125908377182403) (lf 17248821465)) (node (node (lf 12684861595) (lf 3375401) (lf 12684861595) (lf 12684861595)) (node (lf 103915996881045) (lf 136353804124246) (lf 103915996881045) (lf 103915996881045)) (lf 1486246156383649867) (lf 61030076801067)) (node (node (lf 11476983971) (lf 3391821) (lf 11476983971) (lf 11476983971)) (lf 68723570860077) (lf 132506252353737) (lf 62129856929839))) (node (node (node (lf 1695903) (lf 208915598770236) (lf 1695903) (lf 1695903)) (node (lf 129204361732267) (lf 3359103) (lf 129204361732267) (lf 129204361732267)) (lf 106115557171361) (lf 16980385949)) (node (node (lf 10330428896601853558792) (lf 3178761) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11216124835161333661736) (lf 2080894) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 47834057990211) (lf 7181459491)) (node (node (lf 4228112407) (lf 3309875) (lf 4228112407) (lf 4228112407)) (node (lf 66524279021593) (lf 128658296356966) (lf 66524279021593) (lf 66524279021593)) (lf 14027432139) (lf 1071986469458493610)) (node (node (lf 10773348927599370608674) (lf 3490135) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 103916399665325) (lf 1531270608053633044) (lf 132507192090831))) (node (node (node (lf 12013723795) (lf 141304358756543) (lf 12013723795) (lf 12013723795)) (node (lf 4094042157) (lf 125354526933016) (lf 4094042157) (lf 4094042157)) (lf 5033730115) (lf 15101321423)) (node (node (lf 119309428072601) (lf 3522835) (lf 119309428072601) (lf 119309428072601)) (node (lf 3557187619) (lf 123158187999296) (lf 3557187619) (lf 3557187619)) (lf 963883583378350274) (lf 1603340847750594628)) (node (node (lf 53330676293663) (lf 3162431) (lf 53330676293663) (lf 53330676293663)) (lf 1116994424494424216) (lf 6375989319) (lf 68727060930637)) (node (node (lf 56627600613411) (lf 3424613) (lf 56627600613411) (lf 56627600613411)) (lf 9298010295745849426076) (lf 122610110881943) (lf 8855513644349823500462))) (node (node (node (lf 117108257235091) (lf 141304358772929) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719403) (lf 126455112319016) (lf 3288719403) (lf 3288719403)) (lf 55530236715075) (lf 1843297)) (node (node (lf 12550643867) (lf 3440925) (lf 12550643867) (lf 12550643867)) (node (lf 33538930286629) (lf 138551887888456) (lf 33538930286629) (lf 33538930286629)) (lf 119311039013063) (lf 1612349146651181126)) (node (node (lf 1008894837821505688) (lf 3342661) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 105015911276699) (lf 62128917192783) (lf 132507057823949)) (node (node (lf 31339370061861) (lf 3342701) (lf 31339370061861) (lf 31339370061861)) (lf 140200686117023) (lf 123709622493385) (lf 141303419363505))))) (node (node (node (node (node (lf 548899) (lf 1085498367919390896) (lf 548899) (lf 548899)) (node (lf 10920724715757726105608) (lf 3441009) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1144019871287689374) (lf 136903762026649)) (node (node (lf 117108525703317) (lf 141304224686273) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243499) (lf 139649252048936) (lf 4228243499) (lf 4228243499)) (lf 55530505183301) (lf 1585320401457250336)) (node (node (lf 837756402579759250) (lf 3293473) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464596172608782356) (lf 126458065109076) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 119311039013001) (lf 131407143526567)) (node (node (lf 2885984291) (lf 3375433) (lf 2885984291) (lf 2885984291)) (lf 855787295844155546) (lf 12396644407632502292552) (lf 139104127590573))) (node (node (node (lf 630813) (lf 141303956054201) (lf 630813) (lf 630813)) (node (lf 828759099802173576) (lf 3506553) (lf 828759099802173576) (lf 828759099802173576)) (lf 11806208974138999439392) (lf 1843405)) (node (node (lf 118208171532435) (lf 3260675) (lf 118208171532435) (lf 118208171532435)) (node (lf 1450033) (lf 1572928) (lf 1450033) (lf 1450033)) (lf 954875284611965122) (lf 123709622460577)) (node (node (lf 12684861589) (lf 3522857) (lf 12684861589) (lf 12684861589)) (node (lf 846777897163456660) (lf 128657893703776) (lf 846777897163456660) (lf 846777897163456660)) (lf 13893198019) (lf 13355929156955920744490)) (node (node (lf 8338730055520019054755) (lf 3277139) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723839311917) (lf 5839167571) (lf 69826572574767))) (node (node (node (lf 1812111379) (lf 16980484285) (lf 1812111379) (lf 1812111379)) (node (lf 129204361715875) (lf 3506559) (lf 129204361715875) (lf 129204361715875)) (lf 106115288670369) (lf 53332690001999)) (node (node (lf 119307280507029) (lf 3244301) (lf 119307280507029) (lf 119307280507029)) (node (lf 132504104607919) (lf 123157785346106) (lf 132504104607919) (lf 132504104607919)) (lf 12027736546106405347394) (lf 15369789603)) (node (node (lf 12819112095) (lf 3506485) (lf 12819112095) (lf 12819112095)) (node (lf 136902151184565) (lf 131957099724906) (lf 136902151184565) (lf 136902151184565)) (lf 1712333) (lf 68727060930667)) (node (node (lf 125905692565667) (lf 3342687) (lf 125905692565667) (lf 125905692565667)) (lf 106115557138605) (lf 14295802005) (lf 140203907735759))) (node (node (node (lf 46730922074131) (lf 1153061708313116862) (lf 46730922074131) (lf 46730922074131)) (node (lf 11611234469) (lf 138548666662936) (lf 11611234469) (lf 11611234469)) (lf 6644359235) (lf 123710025162911)) (node (node (lf 7969822190145161576584) (lf 3211543) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12550840499) (lf 136352327729216) (lf 12550840499) (lf 12550840499)) (lf 1646665) (lf 130307497681093)) (node (node (lf 10625756950164884652056) (lf 3408193) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 34638576115755) (lf 14966989007) (lf 110016824881924623227781164)) (node (node (lf 96218610196643) (lf 3408231) (lf 96218610196643) (lf 96218610196643)) (lf 69823350956091) (lf 118761685827734) (lf 62129856946257)))) (node (node (node (node (lf 1597603) (lf 811091) (lf 1597603) (lf 1597603)) (node (lf 101716168335525) (lf 3359091) (lf 101716168335525) (lf 101716168335525)) (lf 35738356260921) (lf 136903761928345)) (node (node (lf 954848893111279762) (lf 141303956119745) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 7449600047) (lf 109963242962996) (lf 7449600047) (lf 7449600047)) (lf 11953940561512800755778) (lf 17248821471)) (node (node (lf 4093878299) (lf 3195173) (lf 4093878299) (lf 4093878299)) (node (lf 101716973740197) (lf 138552693194836) (lf 101716973740197) (lf 101716973740197)) (lf 972888033719779464) (lf 1071983720075411622)) (node (node (lf 3422904355) (lf 3490121) (lf 3422904355) (lf 3422904355)) (lf 35738222026805) (lf 132505178595533) (lf 9298240007368015970476))) (node (node (node (lf 1679517) (lf 16711876792) (lf 1679517) (lf 1679517)) (node (lf 58827831894059) (lf 3375485) (lf 58827831894059) (lf 58827831894059)) (lf 106115691389105) (lf 2072789)) (node (node (lf 117658348609682) (lf 3350935) (lf 117658348609682) (lf 117658348609682)) (node (lf 35737416605737) (lf 1835104) (lf 35737416605737) (lf 35737416605737)) (lf 1026937276964864197) (lf 7181475939)) (node (node (lf 2214846491) (lf 3260715) (lf 2214846491) (lf 2214846491)) (node (lf 66524816023605) (lf 139653010145376) (lf 66524816023605) (lf 66524816023605)) (lf 1679437) (lf 130307900137643)) (node (node (lf 55528894275619) (lf 3424597) (lf 55528894275619) (lf 55528894275619)) (lf 95507501207548606221221916) (lf 5839151123) (lf 69826438324303))) (node (node (node (lf 3422740499) (lf 210015244632158) (lf 3422740499) (lf 3422740499)) (node (lf 1053937981860438178) (lf 1245208) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602264933595545776) (lf 69825498701855)) (node (node (lf 119309428007063) (lf 3162383) (lf 119309428007063) (lf 119309428007063)) (node (lf 132504104607913) (lf 131953878499386) (lf 132504104607913) (lf 132504104607913)) (lf 118211393167559) (lf 15772442819)) (node (node (lf 14966579355) (lf 3359035) (lf 14966579355) (lf 14966579355)) (node (lf 106115288604825) (lf 136355548954736) (lf 106115288604825) (lf 106115288604825)) (lf 1941709) (lf 59930565189709)) (node (node (lf 125906229469349) (lf 3473761) (lf 125906229469349) (lf 125906229469349)) (lf 139101174472861) (lf 52232641372183) (lf 131407411994799))) (node (node (node (lf 46731190542357) (lf 141304359002337) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685025453) (lf 102265856147496) (lf 12685025453) (lf 12685025453)) (lf 15235326147) (lf 17114587351)) (node (node (lf 1270031589472165906) (lf 3424537) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 12550824083) (lf 117661166649416) (lf 12550824083) (lf 12550824083)) (lf 1477224663142154308) (lf 129757741858980)) (node (node (lf 123705863954585) (lf 3522881) (lf 123705863954585) (lf 123705863954585)) (lf 11584825526706189451290) (lf 16040714443) (lf 132507057873069)) (node (node (lf 95668787273890) (lf 3539303) (lf 95668787273890) (lf 95668787273890)) (lf 69823216705567) (lf 119311441764505) (lf 1657386792662171696)))) (node (node (node (node (lf 145138219417609) (lf 1859763) (lf 145138219417609) (lf 145138219417609)) (node (lf 101716168335497) (lf 3506547) (lf 101716168335497) (lf 101716168335497)) (lf 35738356162593) (lf 9150593986187843141784)) (node (node (lf 47830433718291) (lf 9482770506746634698944) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040468655) (lf 125356405981236) (lf 16040468655) (lf 16040468655)) (lf 125907571876035) (lf 123710025113761)) (node (node (lf 10478020867438799962132) (lf 3211559) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 103916265447589) (lf 126458199326806) (lf 103916265447589) (lf 103916265447589)) (lf 43435877294147) (lf 1925227)) (node (node (lf 11476967587) (lf 3244363) (lf 11476967587) (lf 11476967587)) (lf 33539064504365) (lf 123709085556937) (lf 62129856929895))) (node (node (node (lf 647215) (lf 208915598770236) (lf 647215) (lf 647215)) (node (lf 10994736881380318609451) (lf 3473789) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 141300197744817) (lf 15101239501)) (node (node (lf 18143619751945) (lf 3514795) (lf 18143619751945) (lf 18143619751945)) (node (lf 11215908654132681343016) (lf 1966192) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 47834058006599) (lf 6913024067)) (node (node (lf 2080595991) (lf 3260721) (lf 2080595991) (lf 2080595991)) (node (lf 35737953443865) (lf 136354743648356) (lf 35737953443865) (lf 35737953443865)) (lf 7315529805) (lf 129207851638955)) (node (node (lf 55528894341157) (lf 3408215) (lf 55528894341157) (lf 55528894341157)) (lf 106115557187757) (lf 186922681647172) (lf 110620845065368920025317422))) (node (node (node (lf 10403094675) (lf 1720444884026638398) (lf 10403094675) (lf 10403094675)) (node (lf 3288703019) (lf 116558433779736) (lf 3288703019) (lf 3288703019)) (lf 9445602263833815416992) (lf 12913288357932668928030)) (node (node (lf 119307280490633) (lf 3293455) (lf 119307280490633) (lf 119307280490633)) (node (lf 1080969475564880040) (lf 109964048269376) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 127007486173379) (lf 59930162520133)) (node (node (lf 8191210140627843104918) (lf 3522875) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 864792845361676440) (lf 139654620758136) (lf 864792845361676440) (lf 864792845361676440)) (lf 7449747535) (lf 68727060930661)) (node (node (lf 1026919682362613922) (lf 3195235) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 9298023808194401697964) (lf 1540282755446259734) (lf 140203773452463))) (node (node (node (lf 10182981046451145187346) (lf 141304358969537) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 15906349229) (lf 117659019165736) (lf 15906349229) (lf 15906349229)) (lf 1017924579749298371) (lf 140202699579599)) (node (node (lf 10671595675) (lf 3195163) (lf 10671595675) (lf 10671595675)) (node (lf 31339638579237) (lf 128656283091016) (lf 31339638579237) (lf 31339638579237)) (lf 114912455614661) (lf 1892455)) (node (node (lf 123708011454621) (lf 3195205) (lf 123708011454621) (lf 123708011454621)) (lf 105016045559963) (lf 8781650092566125297862) (lf 139104127639757)) (node (node (lf 1384489) (lf 3457387) (lf 1384489) (lf 1384489)) (lf 106115691405471) (lf 136903762043081) (lf 141303419363565)))) (node (node (node (node (lf 11275534473) (lf 25233924152) (lf 11275534473) (lf 11275534473)) (node (lf 6789194545579406164104) (lf 3408249) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11806208975238779568176) (lf 1663131)) (node (node (lf 1252047977422446610) (lf 3187075) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 12819226791) (lf 136351522422836) (lf 12819226791) (lf 12819226791)) (lf 117111747322053) (lf 15101272225)) (node (node (lf 1286299) (lf 3408169) (lf 1286299) (lf 1286299)) (node (lf 846777897163571364) (lf 138552827412566) (lf 846777897163571364) (lf 846777897163571364)) (lf 113813212455107) (lf 13355938164705535475786)) (node (node (lf 12013854883) (lf 3178833) (lf 12013854883) (lf 12013854883)) (lf 68723570860061) (lf 1008921229322191048) (lf 69826572574823))) (node (node (node (lf 1695919) (lf 208915598770236) (lf 1695919) (lf 1695919)) (node (lf 102815948431523) (lf 3383707) (lf 102815948431523) (lf 102815948431523)) (lf 141300197728441) (lf 16980287693)) (node (node (lf 10330428900450345598984) (lf 3211529) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106114751783085) (lf 105565599039546) (lf 106114751783085) (lf 106114751783085)) (lf 56630151012419) (lf 106993846205060452603936802)) (node (node (lf 6375596055) (lf 3375413) (lf 6375596055) (lf 6375596055)) (node (lf 11511056563710483300376) (lf 131956831289446) (lf 11511056563710483300376) (lf 11511056563710483300376)) (lf 13758980293) (lf 1062978719843958954)) (node (node (lf 95119098552483) (lf 3162463) (lf 95119098552483) (lf 95119098552483)) (lf 103916399665309) (lf 186922681532436) (lf 132507192090799))) (node (node (node (lf 12013756563) (lf 140203773386943) (lf 12013756563) (lf 12013756563)) (node (lf 7315267629) (lf 126454038577176) (lf 7315267629) (lf 7315267629)) (lf 5570601027) (lf 17114603743)) (node (node (lf 6789122479188201341064) (lf 3178773) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3557187603) (lf 125357211287616) (lf 3557187603) (lf 3557187603)) (lf 1035941177416278210) (lf 1603340847750594596)) (node (node (lf 53328528777241) (lf 3211583) (lf 53328528777241) (lf 53328528777241)) (lf 1116998273120665752) (lf 7449731143) (lf 68727060930605)) (node (node (lf 56628003282983) (lf 3457381) (lf 56628003282983) (lf 56628003282983)) (lf 9298023808193998979228) (lf 122609976533143) (lf 9372026984762365821102))) (node (node (node (lf 99516339626131) (lf 141304224751857) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719399) (lf 128654135607336) (lf 3288719399) (lf 3288719399)) (lf 46734412128323) (lf 53332689952801)) (node (node (lf 102815008776339) (lf 3178785) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538930286613) (lf 139651399532616) (lf 33538930286613) (lf 33538930286613)) (lf 114912455614601) (lf 1612349146651181094)) (node (node (lf 1008911880453079196) (lf 3162439) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 105015911211163) (lf 53331750395977) (lf 132507057823917)) (node (node (lf 26940786647049) (lf 3285391) (lf 26940786647049) (lf 26940786647049)) (lf 140200551866543) (lf 136904298930389) (lf 141303419347153))))) (node (node (node (node (node (lf 141841429446674) (lf 9445818464107209818288) (lf 141841429446674) (lf 141841429446674)) (node (lf 10920724719606218145800) (lf 3457393) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1144019871287591070) (lf 136904298930377)) (node (node (lf 117110136316053) (lf 141304224555201) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468971) (lf 1474612) (lf 7449468971) (lf 7449468971)) (lf 55531042054213) (lf 193520556703776)) (node (node (lf 1286173) (lf 3359011) (lf 1286173) (lf 1286173)) (node (lf 11363446580124630417428) (lf 128657088397396) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 972891882211819716) (lf 131407143297191)) (node (node (lf 3422855203) (lf 3408201) (lf 3422855203) (lf 3422855203)) (lf 846779546229620890) (lf 12396716465226540220488) (lf 9298240007368016167116))) (node (node (node (lf 630829) (lf 17181909208) (lf 630829) (lf 630829)) (node (lf 828759099802157192) (lf 3539321) (lf 828759099802157192) (lf 828759099802157192)) (lf 106115691421873) (lf 2072801)) (node (node (lf 86871620378770) (lf 3285391) (lf 86871620378770) (lf 86871620378770)) (node (lf 35737416622121) (lf 1638472) (lf 35737416622121) (lf 35737416622121)) (lf 1026932878649893058) (lf 9445746397715736690848)) (node (node (lf 1286293) (lf 3162411) (lf 1286293) (lf 1286293)) (node (lf 1515577) (lf 131956428636256) (lf 1515577) (lf 1515577)) (lf 15772278987) (lf 13355938164155175485482)) (node (node (lf 1351717) (lf 3342675) (lf 1351717) (lf 1351717)) (lf 68723839311901) (lf 5704933443) (lf 69826438324327))) (node (node (node (lf 3422724115) (lf 140754468831420) (lf 3422724115) (lf 3422724115)) (node (lf 129205167055019) (lf 3539327) (lf 129205167055019) (lf 129205167055019)) (lf 141300197695649) (lf 69825498701911)) (node (node (lf 119307817394327) (lf 3260685) (lf 119307817394327) (lf 119307817394327)) (node (lf 106114751766697) (lf 125356808634426) (lf 106114751766697) (lf 106114751766697)) (lf 113812943986883) (lf 15772475619)) (node (node (lf 14966595743) (lf 3522869) (lf 14966595743) (lf 14966595743)) (node (lf 101716973658265) (lf 136355146301546) (lf 101716973658265) (lf 101716973658265)) (lf 15906513101) (lf 62129722712141)) (node (node (lf 125906229436579) (lf 3375457) (lf 125906229436579) (lf 125906229436579)) (lf 106115557138589) (lf 118761551593620) (lf 140203907735727))) (node (node (node (lf 46731190509587) (lf 140203706269886) (lf 46731190509587) (lf 46731190509587)) (node (lf 12684992683) (lf 139648178307096) (lf 12684992683) (lf 12684992683)) (lf 97322144410151951708749891) (lf 140202833862863)) (node (node (lf 7969822190145161560200) (lf 3227927) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12148170915) (lf 138551351017536) (lf 12148170915) (lf 12148170915)) (lf 44535120453701) (lf 125909316706469)) (node (node (lf 10625756967207516225564) (lf 3440961) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 11584834534455804051498) (lf 16040730831) (lf 132507057873125)) (node (node (lf 127004935774371) (lf 3424615) (lf 127004935774371) (lf 127004935774371)) (lf 69823350956079) (lf 122060220711062) (lf 62129856946225)))) (node (node (node (node (lf 13020446866) (lf 811059) (lf 13020446866) (lf 13020446866)) (node (lf 92919941079177) (lf 3391859) (lf 92919941079177) (lf 92919941079177)) (lf 35738356260897) (lf 9150593986187843240136)) (node (node (lf 954862087519248530) (lf 141303419248833) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11879702699) (lf 116560312827956) (lf 11879702699) (lf 11879702699)) (lf 11953940565911115702338) (lf 123710025179345)) (node (node (lf 2214830101) (lf 3227941) (lf 2214830101) (lf 2214830101)) (node (lf 101716973740181) (lf 139652204838996) (lf 101716973740181) (lf 101716973740181)) (lf 972891882211819656) (lf 127008761233574)) (node (node (lf 6644129827) (lf 3539273) (lf 6644129827) (lf 6644129827)) (lf 35738222026797) (lf 123709085573321) (lf 9298226494919463764140))) (node (node (node (lf 1679533) (lf 140754200232120) (lf 1679533) (lf 1679533)) (node (lf 58827831861283) (lf 3391869) (lf 58827831861283) (lf 58827831861283)) (lf 106115691389089) (lf 1745053)) (node (node (lf 1253401) (lf 3416479) (lf 1253401) (lf 1253401)) (node (lf 62125695672361) (lf 1867876) (lf 62125695672361) (lf 62125695672361)) (lf 1630279) (lf 6778806339)) (node (node (lf 2214846487) (lf 3309867) (lf 2214846487) (lf 2214846487)) (node (lf 31339638497305) (lf 126459138850916) (lf 31339638497305) (lf 31339638497305)) (lf 5167996997) (lf 131407411962059)) (node (node (lf 29140078370853) (lf 3473749) (lf 29140078370853) (lf 29140078370853)) (lf 95509714830349899919622172) (lf 12470386349580669698066) (lf 69826438324271))) (node (node (node (lf 5570224147) (lf 210015244632126) (lf 5570224147) (lf 5570224147)) (node (lf 1053944578930204834) (lf 102264782405656) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 9445602264933595545760) (lf 69825364418639)) (node (node (lf 88520954912905) (lf 3211535) (lf 88520954912905) (lf 88520954912905)) (node (lf 864788446912544936) (lf 136351925076026) (lf 864788446912544936) (lf 864788446912544936)) (lf 127007486189767) (lf 15772442787)) (node (node (lf 12819095703) (lf 3391803) (lf 12819095703) (lf 12819095703)) (node (lf 136902151184553) (lf 138554572243056) (lf 136902151184553) (lf 136902151184553)) (lf 1695823) (lf 59930565189677)) (node (node (lf 125906229502117) (lf 3490145) (lf 125906229502117) (lf 125906229502117)) (lf 139100905971885) (lf 1540282755446358086) (lf 140203773485263))) (node (node (node (lf 46732801155093) (lf 141304359002305) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906250925) (lf 105564391079976) (lf 15906250925) (lf 15906250925)) (lf 13624729795) (lf 14967038111)) (node (node (lf 1270046982769180699) (lf 3473689) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 837768498751226002) (lf 123158724870216) (lf 837768498751226002) (lf 837768498751226002)) (lf 1477220814650114056) (lf 125909249589412)) (node (node (lf 123708011454623) (lf 3547567) (lf 123708011454623) (lf 123708011454623)) (lf 11584834533905444192282) (lf 14966972615) (lf 139104127639781)) (node (node (lf 126455112851618) (lf 3359083) (lf 126455112851618) (lf 126455112851618)) (lf 11732417495893935505438) (lf 123709622509769) (lf 13577312605488510795824)))) (node (node (node (node (lf 145140366901257) (lf 1851570) (lf 145140366901257) (lf 145140366901257)) (node (lf 97318121808009) (lf 3539315) (lf 97318121808009) (lf 97318121808009)) (lf 35738222010401) (lf 9150593986187708924056)) (node (node (lf 47830836387863) (lf 9482770504547611443392) (lf 47830836387863) (lf 47830836387863)) (node (lf 11745452199) (lf 126455917625396) (lf 11745452199) (lf 11745452199)) (lf 117111747289283) (lf 141302345490593)) (node (node (lf 10805813403) (lf 3227943) (lf 10805813403) (lf 10805813403)) (node (lf 103916265447573) (lf 128657222615126) (lf 103916265447573) (lf 103916265447573)) (lf 58829040083011) (lf 61030211084387)) (node (node (lf 12013838499) (lf 3293515) (lf 12013838499) (lf 12013838499)) (lf 33539064504349) (lf 132505178579145) (lf 69826572574827))) (node (node (node (lf 148439304618014) (lf 25502392380) (lf 148439304618014) (lf 148439304618014)) (node (lf 96218878664867) (lf 3506557) (lf 96218878664867) (lf 96218878664867)) (lf 141300197744801) (lf 15101239453)) (node (node (lf 31338296188949) (lf 3547567) (lf 31338296188949) (lf 31338296188949)) (node (lf 11216124826914795126824) (lf 2031736) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 56630151028807) (lf 6913024035)) (node (node (lf 4228112411) (lf 3309873) (lf 4228112411) (lf 4228112411)) (node (lf 66524816023593) (lf 138553766936676) (lf 66524816023593) (lf 66524816023593)) (lf 7315497029) (lf 1071986469458690250)) (node (node (lf 10773132750418941878306) (lf 3424599) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 106115557187741) (lf 186922681647124) (lf 132507192090855))) (node (node (node (lf 12013707411) (lf 141304358887647) (lf 12013707411) (lf 12013707411)) (node (lf 3020251173) (lf 117657945423896) (lf 3020251173) (lf 3020251173)) (lf 1597507) (lf 12913288357382309134366)) (node (node (lf 119309428007061) (lf 3326223) (lf 119309428007061) (lf 119309428007061)) (node (lf 1466419) (lf 116561118134336) (lf 1466419) (lf 1466419)) (lf 127008023044291) (lf 55531981545509)) (node (node (lf 1318945) (lf 3178813) (lf 1318945) (lf 1318945)) (node (lf 1116998273120764072) (lf 139654889193596) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 5302214727) (lf 62129722662989)) (node (node (lf 1026919682631049378) (lf 3375461) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 9298023808194401697948) (lf 12617996332616565440534) (lf 9372026984762366017742))) (node (node (node (lf 86321931657363) (lf 141304358904033) (lf 86321931657363) (lf 86321931657363)) (node (lf 8707709976289488486564) (lf 123156577386536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1613893) (lf 140202699579551)) (node (node (lf 102814874558611) (lf 3244315) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538661834773) (lf 131954818023496) (lf 33538661834773) (lf 33538661834773)) (lf 119310502125765) (lf 61029808365639)) (node (node (lf 123708011454617) (lf 3227973) (lf 123708011454617) (lf 123708011454617)) (lf 103916399648923) (lf 1712209) (lf 139104127639725)) (node (node (lf 26940786663461) (lf 3178861) (lf 26940786663461) (lf 26940786663461)) (lf 140200686117051) (lf 119311441666201) (lf 132507192107185)))) (node (node (node (node (lf 13423018121) (lf 25233924152) (lf 13423018121) (lf 13423018121)) (node (lf 828759099802173604) (lf 3424633) (lf 828759099802173604) (lf 828759099802173604)) (lf 11806208975238779568160) (lf 14966939803)) (node (node (lf 87421443301523) (lf 3195139) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452263) (lf 138550545711156) (lf 16040452263) (lf 16040452263)) (lf 125907840344261) (lf 17248821457)) (node (node (lf 10805813397) (lf 3424553) (lf 10805813397) (lf 10805813397)) (node (lf 846777897163571348) (lf 139652339056726) (lf 846777897163571348) (lf 846777897163571348)) (lf 13893214411) (lf 13355938164705535475754)) (node (node (lf 15235080355) (lf 3211601) (lf 15235080355) (lf 15235080355)) (lf 35738221977645) (lf 1080978823360118984) (lf 62129856897103))) (node (node (node (lf 13825851550) (lf 17249050861) (lf 13825851550) (lf 13825851550)) (node (lf 129204227498147) (lf 3408255) (lf 129204227498147) (lf 129204227498147)) (lf 106115557105825) (lf 16980287645)) (node (node (lf 10330428900450345582600) (lf 3227913) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 132503030849709) (lf 109963645616186) (lf 132503030849709) (lf 132503030849709)) (lf 56630687883331) (lf 15504023779)) (node (node (lf 6375858207) (lf 3391797) (lf 6375858207) (lf 6375858207)) (node (lf 11511308769138242289688) (lf 136354877866086) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 1679563) (lf 1071985919098699946)) (node (node (lf 99517145063587) (lf 3211615) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021045) (lf 14564368581) (lf 140203907735783))) (node (node (node (lf 801725406134829203) (lf 140754603065566) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 4094009381) (lf 128653061865496) (lf 4094009381) (lf 4094009381)) (lf 6644342851) (lf 15101321375)) (node (node (lf 7969714099905612644488) (lf 3227925) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3959840803) (lf 126456722931776) (lf 3959840803) (lf 3959840803)) (lf 1035945575462789314) (lf 1603336999258325028)) (node (node (lf 53330676293661) (lf 3277119) (lf 53330676293661) (lf 53330676293661)) (lf 1531963) (lf 7449862223) (lf 68726792429645)) (node (node (lf 56628003266595) (lf 3506533) (lf 56628003266595) (lf 56628003266595)) (lf 1564735) (lf 122060287959238) (lf 9372026984762097385646))) (node (node (node (lf 117108525670547) (lf 141304224751841) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228259887) (lf 131952670539816) (lf 4228259887) (lf 4228259887)) (lf 55530505150531) (lf 193520556818512)) (node (node (lf 10671579283) (lf 3211553) (lf 10671579283) (lf 10671579283)) (node (lf 31339638464533) (lf 117661971955796) (lf 31339638464533) (lf 31339638464533)) (lf 119310502125705) (lf 1612345298024710182)) (node (node (lf 1008911880453062808) (lf 3211591) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 102816351084699) (lf 62127843418185) (lf 139104396091597)) (node (node (lf 31338833158153) (lf 3309935) (lf 31338833158153) (lf 31338833158153)) (lf 140200551866527) (lf 123709622493337) (lf 141303419347121))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x36463e181eb0e15363e31c8c91108e18ec6364d8d90be218c1fd8c029a7f136469f4d8b8a9212926c4c00d09ae361e3848d858e1e1f0c0f64d839b062bbc2f88aec9b0717d43038b109b0315242554d7f8f8620226becd731af71e146b64d798d7e1bba6bbcd731aeb1e046b64d73908e0f2c6b64d718c42179c02c8633020935be0a1814f08a135b63198bba9ad715b42b088089ad31f142c888089acf0d340bb80e49acb18243534d6387920c7a6b0c4cf0e112fee3e18bfa9abf0b342264d5d865a207a6adcbdb103535664058d57852a20026aac2c7044d354e0df8d5183ca088a6a7c5b91a9b26ac6a5c8af1a93287440d4d4790a235165208d43996a206a6a0ca091315313e627881a9a7f1f043844d3d8e821baa69dcc5b143934e613880309a6f18cc5c24d35869620aa699c34b105134c662d85bc9a5f22e44d985ce9a5b20cc695cc4b145934a62fc882c9a4f1ee45f84d258c8e3364691cc2f0b9d348651089b69a3f2f2c2e74d1d947a26ca68dc583135a332433f4d198566082268bcc1913ad345601b83ef12bf234c4fe895e9a2707343764d118d66343e25c86fa9a1b1b0440b4d0b839a1b04684c7670dd933062a98cc09a0f17141914c7d868231f24deca291379270617283b30639235e1a082cd089522b601b88ad11ad229e46988a71382194a682c39906d1340e4f18a3d1309340640a873899ff040c3104ccb999616f267ec9ab1462272267dccc9131133e623484dc99ef040c1c44cf58ef600c2492c8b7124933ce3d8884c923f288448f4cf19896275a677cce5106d33b66328c1499d7192c4294ce989421baa673c77b101532de3bf8cb699cb2dbc4a04ce396de26b2670c79d19bf1aac37d4cdd8d561bfa66dc6ab0f3a1bf266cc64710a1335e33a8cd58fa6217a669c4d10e1133464268ccf9896271a666c29d007d332e4d68687199322c44e54cc7936220dc45a8a36977b2ef451d4cc5927e2592661c64b0d0a33062aa884c997f0d14415493f946224fa65ecc3b109932ee32c85e29973261c4ecca3113b132de3c0803091e3274447846638cc6218a65ac8b1143d23ce51488f29967287c51089669963259c657c8b1143e2072656c153080d32ae428855f109d32a6172838291eb28ac47a4ca78eaa304a652c5cf0aba2132651c8b914762142650c2cd08a524861df83829167248420e88b312d1327e2518030993b16942dc4c9b872620da64cc8b31241325e409893d147a283264ac66b1927149c3104c918f0a00c2647c34f1051323650e8c8b946228ba644c5f1190f22344134c858bd620b2641c3451051320645789e498ff19bc2f34c7d859a115263dc7930e1531e61c6836698ef14a43104947916e251a63ac5f1183d31c663889aa98e722e451d884e98e322bc637ca1d103d31b61e5803098d7208450e8a31127e0c1a634c8b51361319e440882a98cb16e44eec9dd141226ba631c30718c326c462fc9d1128931764c38c5b946226aa62cc3491059315e5e6894298ab0d04629c1cd043d31463ce8823189f213c626ca1b189728f451d4c498df6311e60c8a1a988b287c5108a049887205418e4c418cda179a61fc4b70df530f635586de987730ec51d49179432245a4a6c8b9129930ee45c8a1b104130e62688c22924726344914c31806e30c4467498d916a263261bc76f108d30d63008826986713042e7855f0df530c645088f501d930be4db8a21148130b61a28c2b911620a2614c4d10e1d309e468898194322602612c4c10b9d308e2f485e4984320845eccbd9127d307e4448826983b23e4496c9fd1259306e16c83990605306651e89e2982f15240184c15890e1b7a609c6ab0db930461918c0f878e30361e28030981717ac2f14c0988b614bc28c848d132228a44b94c078dde1bb42a5877d0061301637786ed0a961292601c57117e530063ea8571007d2ffe124873e97fb1ab43a1871e97f71f0401f4bf98f6e1cfa5fbc6ad0e961c725fac6ad0e962dfc38e89ef945a28f44f74bf3854200fa5f8c87110bd2fbe356872697db2f844334beb8d862f9a5f4c79516452f9e362800e97cb040401f4be384720e125f0c3ff07fa00fa5efc6cb102d2f763e2886b10bd2f6e4ec8bd9946228724f4ca0913d12dd65ba800697af01842db4bd580b6205a5e9c3ff0cee219a5e8c17f02a92f3e24086da979b22cc4ee4bcb977a26ca5e4c54d0e6d2f1e3198030978b19cc5e1c671007d2f063638816977f227c0034bbd917226a25cac007036a2e525ddc63100612ee61c38bb785d62ed6176800e97671ce439f8275176315040184baf8bee17925d6c52300612eae081800e9753233c5d3c029174b22844614ba3853e00fa5d0c7950df9226e44d8006973f1b34294873c973b1b34367800e973701a45ccc071172f001c5cac02911362e4e51488c09723001c4ce8a2911352e3e434885e97132e244664b8d91722e2e50d881a971328a44ce4b8793c61bea5c2c7770eea00c25c1c2e507660e0a5c0c75516ff0e8c41a4b7d89a2177a5bdc48715dd2de62638b778a4a11d25bac037113e28ac4674b73919e00da5b8c83316df22c45194b6d941a28f450d4b6b88da11ac39b4b6983ce1c3a5b3c0870b8d2d960e686ee96c32d845ac4b63865a2a925b0cb5b039a2d7e5528b5d866e29aa5adc327063a2d66552832d150d) (ReplayFast.packedGroup 6 0x21327a9c58717132e2401b4f5184920e027a7c4c90bc93d3617283809e9712543754f49839a2702755c2ed1d553d1e26485de9e8b19b44334f43854a076410e4f418282045c0bd4f3f82de04040aa4f399e721bea79ec75510693cee3aa8f3494031fac4f1ca0113c53ce640685d29e6f223c2cd88089e6b1fb4799c8351e63322c5014f2f893e1baa796c3890702046c5d94cf5806e233445d47898efa33d23c3c787005e1e22795c037119a24c24beca2912f937c66f88e089e53213c793c3e515493c96016802b0f1510160a781531815100e202803908053c8e25c881b1c26175275eca3313963af441b4f218ca2214278fc80f1d72213a78ec4db0ac615c44024f1b8c7e18f401846398c7218ec01842198432144278cc6450d0a3c5e2a885ce9e2b00b401783d29e27160c3ca87450fd53c4640e8c470dfd3c3e190831d024a0232786cacb07262b82785c5470b3927fe35589fe941f283c4094f0989ce19fa783c1c10dd93c163e38f0387fa2182780c2c30f8e202277fc5f5104d3bf616c8aa29df70ca45524eef83663bbc71e4ef9829e179a77bc00b1deb003474f4ef38d561ab459d4ef185b2320625c881319021bea466ca2911993bbe62b83029ddb11ac2954eeb8df6345c36d49ab902626ac2e74ee990ce217c1fb88989dcf00dc04d88d313fa23a2772c2d9060527762da89dd0dbd317624384ed18ba16d2771c1a718253b860588e049dbf0e6441dca3310753b7643888269db71d2c4194ed983b21bfa76bc2b30fe522d603788b5146d3b5643a84009da71d542438ed190663b3e67185b4935b28844d6437f86fe205a766c7c910bd3b2e2e684f0916322c441949db9442276a476ca2111d93ae675c8a429d9321d44154ec79116209a762c35510593b0e39a86209d831d546708e631065262651089889d7f17a45be4ebd82221a0275dc081063d312640d86ab18913ae64f486fa9d6f002c02c8df89d6b01740824eb38016135c05385e69d631aac3aa8db29d5f121c2de4ead869a112a749ca311d253aae02c83829d530f7c2114ea78b063a960b086869d4721ac3df885e9d43173c37d89e913713a7e17788169d3b281c4b44e9b99c238c44284e999c62213274bc1e70e15262e504898b09dd3a561728d0c9d2728bc4194e918fe2281e5048a069d1f160c2764e8d903634ee69d85b49d170ba440b4c5f8d7e2d924d8c9b118be0c12744c3e5109d3a1e25c8cde9d0b1d0c6fd4e838f3a12e4691884c91a3234401b4e819892206a73fc793100d39f666786809cf71a1c4e7c9d1139d39e63a288329cef002c0818df89ceb171c23b86da93df27bc38f4e73991a20f2738c529173e0dfc3104e6f8eaa1b6a736c1a70db939ae1cc88369cd31d046cd4e678f261d044034e65903a1d545b84e63983228b2730c7eb147728ec500ca3d1401397e04380e69cbb34ac41b4e5b90663966695884c9caf2dc440e4e558f3a35144264e538d0220dc728cc8b1391393e3ca86b30df539361ef88609c9701847204e4987be1fb43c988609c8f02041914e45881e1a02721c357010e0d72720c4770b8d38fe71488169c7b06cc60947318e620e22613cc27006d38ee7198a1f943e206a71cc4d10bea143a71bc5f5105938d603783069c67160c33f4c819902283a718ca4113cf28844f34e2f83660c0c62b8c149b4f369c4104e2d8d8e1cda4d9c4b91173160c2e789b31172271c33f4e2b81ae033402f4e298012002c36849ab936a28c450748af935622bc4e486809c4f169425c8bcb890e173c5e585b49c4b11c4236850a9c47207c710cd3b1c09387e19c8e1d82c2386e40f8cc98d02287e6648a1e9c330e2c41b48b5916a26c47024d1f9a3e381270bc2b3040d38560b086809c27347450d4e1185661fb2707c793100938362d285b49c17066440b4e098f2e21326adcd5b1829381e1a488289c0b16942db4e0382b21a12700cd5b0db937fe4118bdb0db937f62d28b6d90262db44104dfb8d5a1b726fcc52b0c4137de02985e69beb21ac4234df39b66121c632496d948e107c45bc8b712d937c651d88b913ae1b726f7c7a70df522c651988b113b61b726f6c647109937ae2d285b719c620ea6f4c6db1bcf2dbc6e74de590762dbe5b789da9bc7160c3f54de18b061fca6efc4b90dfd37763d386fc9bb7121436d4dd988f612c42774dd78b56226a6eac5a70b522e5a6e9c6ad0e9a122436d4dd190fa20a26e7c74b106937363568dcb8e861b6a6e4c007122a227e515889e977f058421248a1914212045df4dc782be2ea65d48036972700a45c98912970f12e42c187eb140228f45c34dc58e4e1c7c29885189b871d2c5bf4dc180d60c1264ec06f19392e365c689e29b7f17041914dbd865a0b641c68302918323040144dbb87460cb46dcccaf106d2dc65b88a1e9b6f16946dac06f0b6d36ce24386da9b630ccc40f4daf85ba226a44ecc650db5226e44e889a9b5b12e42e74dab96e226b26d4c81b00de369e5128c690b6d32be6578a329b4b0e8c41b4da380de0c126d0c6db1b3f2dc44ed4d9d8e8a366e4198d4b9a9628ba4ffc4870db627742da47b5806e1ed446a89c313fd366662b86dc932328a44c843d788d614f425543d587ae00ac1ea4d97910a365c31e8c6c9b2f211c31f8cb699cf16646734d9580b6029a636c3cd18d9364e2a385430dd5)) (q (ReplayFast.packedGroup 6 0x60c0f1508785662692842c2b30fe1420e5a2858315e9410e2d28a41148a26b46909043121134be6978a1aa103273c33f4cd18f3a3344719507f88ee069c6bc507d83da41ee0068193180941e62d28e82a0ef22dc52350759d062bea839c579175141c6359906f89723a82836c2b306521072835c30506d23f2420f8109008a04b4834c0ed00ea237c47b50678d661e9c4b79065947e2132831c57109b5418635f8708a0bf2bf41598de0a0bb126c23a505b8e922e9a82cc6bf0dd5415e15487f0a0ab1b745b9874d174d414e1f683eb17514146198881ca09f27545ec8d5ca09b0c9c18248e5913e239404d504b8c0a40f2613c3eb109a157461384c4a09318fc31e9047970a31b442350458d561ab456487c91595410e4e785cf207619fa820c48d000e25ea81dc4650aa216dc2da806909ce14cc81d503f85b225ba81ec351105540ee246897312fa226c35b84c4a0730fac773503792de28fa81ac163206722ac4815031800e260a817c2d918b624fc4b783071dca1abc358807100d20e5444d88c1205b12242da502b91fa058a814c8f516e5409e8138337065a29a2813ca6f06622a2a812c81d204729ac1988a8693ab0e344ea502184761cea80fc5c708d2179280ec675203719dc01f50198aca15bc287501787261072796c2491e5940565948b4d14c61a0433f815d02b2404e2c0857b175140466468dcea01f02241e3831ea01b29ac19d8a4ca0172acc3a58aaea0130cec0098208a00f051c0bd500585360a7c0d2500383d61c4a800c2491f421ce27ffcfa10e6d15ae01e856b1ffb1cfc4d3824a9ff7298452e8f1314a53fe60a880aa9fef15bc2714ddd8d6637727facaa31fe73c9c4284ff196961d2c59c4fef956a3fb67048ab29fd71e5438e4fe99de63f9e3a586da9fcb1ab436d4a3d947a2d143a58b329fc7160c00984f09fc315cc3ef8fdf807219e27eec6cf1fb70b9c40b4fd98d9a205a7ebc4930a113f560a880ac9fa71b243844be997d22c927e8c2e7102e066418e4d8f863e0c9417381d29b1329ac19a8a4c947b1d143aa8b3094632abc5078a869457049c2e34a0d8c562832514c2d104de288613187389433021c0704a0980120ba45044a179cd620cc3aa8a94942b0e643aa8a0f19ca20d2509c02d0209284639b89a70f21268e0ca89a2941f06cc60d4a0d8c3218bc4d38030941302044fec321063e09c40e949d585b20ca40d9830293a31b0424d89c38a5211d24ddc6011059269e39b82690e7d26960b083350849268e13281d0933706c460949978d9236224b1c8871b1d00a64b18028800f258c003491192c6244201bc9c3006d22a64e188a89327270c4cb490593862412463c9fd118d22ae4fe88aa914b27f4452493593fa24d2171ca1905c5228e50c88a2929328644a4490f9432243a473ca1911cd237e50c88de917f286445f46bd94561af24b8ca2b132524a65158928921b28ac48648db9452236a4adca2912b5249e5148926922728a448948e39452238a484ca21121125be5188a0e8a7328c429c44679462119a4a7ca31129d241e51e890691a728f4469405192de01424aac96f12a9232e4e888ca927727444dd419194120642409ca17102524e650a8812921328444094907941a204a47dca1310251af64ea86bc8b5f26942d748db934616ba46cc9a70b5d14e64cd853888cf25c423342e392720b8a46ac93b05c50646484819091a7241c0c8411591f60452028c8db00a1232e46c8050806f235401b48c791a600da014c8cb0051231646280289157231c01440079156001a454c8a9000d229645280069147228c0034bff8d9e2ffa458c75511613bae3558eea9c7f017471f4d77910a35da788c6ab1e213e963608fa49f9f1e546884f6d86a63db27afc3531ebd248617289209b231b2c6c84bf98d8e2fe25b4c6cb16d13d9e1328f669edf22047b74fcd868a27027a4c3411e913bb629e8eec9f9706fc0e4824c9f930584195841e9f8f04a4320802f07b93f1600d80e49f87149c39e4fc1832607ca7dfca3b109d3ef629387369f7705c422a4fb98ae615944044fb79006159c4054fb58a4e1b1c3e587369f67149c2ba4fb19bda333c34249f5941227d2739ce73103d3ebe00d80e69f5b0764257870e9f57072c1134fa9987637b24a0ca2112813e9e0e586ec93e328c44f848cf84161c2a461cf930f5a00dc4678a2b118620cc3a9875100513e963b887370a7a1baa7d1c14d07053e863b5876d00613e7e12d825906053e765c288469f3709041c048cd919a00da7ccc26904993ce625c8f389f2f055c3434f9589e213cc22c848e9f270eac41b4f918c9a21427c7c06b07560c12453c8a7006d3e360ca8380919300a44e188c89f17203436d4f898fda3e1e6a18a049f0b1d1441a4f838d4a202a7c0c8030a8e2022730c5831cc237b27bfc2a5044d3df60a384529ef7322c4da4f798bf220aa799cf330fd53dde7048f759a5639e24afc95f006d3dce45e889f913e001a4bcc9c312f13dc615a8ba580522e944994d019a020e024bbca1912ed25d651589749edf0ee44234f6d8c1a20ba4dbca21136e17427b5c743160d3da602a8119011d3d9e0ca81d69ecb006c06e4f63833a066c1c04f6194761fb27afc01b0c1a0392517ca31145e20d27aec60d10593d6e3e488669eb30e14175824c9eaf15043c64f558f4e) (ReplayFast.packedGroup 6 0xc141b4836700d230c2613c35f14d63c54194832f154a18cc87c8c270c86191c6bb90e71ae5309e16c8a6b21f20cbc8878d73221643cc4eb89df1a3a312c634885107da0fac81485a50b9e241c2ae86f708ca1ac45b98c27113e121c03485b8a05318cc6bb8b8520521e5c5558f7914c143fe4e48e32a1f30c9c6b990ff036643cc4eb8c4b109e0f7c42290f8a21f06cc87f510989ce1a12879c7410c661b743568b85156540a658b8f7914bd3c56535902921e63c5488486430c8e35cc16c835f22161d043198d7721ce01bc8588307101a3662873cb851ada18c43c991110f2e2c5c3188d6d170a439c52f51099ae6442c6b991091aee18cc5c28feea2131d045208a3f13b6442278aca6b205243cc88786430c8e212c78a911512ce1e4c1af86310c6644641c68cb7223635b278ac35f0f26211c1c58f150c663b941e9893f04da099c4b288030f26446c57187970f3a2b8456f86c70e71446e7e4841d05664442887ca6b21e6443c88a8a4110a20f9431991188dc7121c3715119996e2e14876511593b62504772838d21e9443e1af884707163b9449e8c4b1fe943ce0d9910f21e606cc7f9864d222a440e6bd8633196e440a88ac1b3034e1e4c1af88471e2a18cc1e9826d222a2b7440186ed15c61afc88bc79d15bd4456423826d0c660e2c42586470c861e4c1af9115127e25947e4841d0566200c8885115908e09b4319838b035e06a43c982d906be4374182806900de200c88882b30f2e1e9420e8965129e0da41b3911381da3074119511194c2439c58c5101908e0e2c0378305128a31a44e78db50b7a1a0433f90af02ba14cc46050f38366443c87983ed2201443e6b9910b8c6635f46bb9103970a43f65998797166143ce52388b7147e253c52090f3154943b6570879715c540a653590fd0c9a192c323902921da213c1ef83eb1e520b646b99103128a23c48858d72a21b1ab458b510b908a35b4137844d08a242b40ab806f216202e446385a911d20272881c2d91dca0c1c1c5806f215a43e6226826f1ad93abe0378eaea1db290452189db1282281c86e908d1dca0e2c1c688470c6643d487c8a4112823b941c588470e820e344ed90f50c66423486e8a43140e1b7435687411aee2e1487b8b44a05329ac0d9902921fe3ca2814ca6b035e06cc87e864b0c9a29045218941140e43748148d730c6643e2814ca411282437451f894f13b606bc0d482d920520fac1f288d116e643d4423838b060a01a487690d4a05329044a090dd13b6440c81490f4a20729044a090dd147e253c16c884707160c141b4806901da23d45528a47116e10741538b72a1fb29ac16c884d148228fc52389db128222dc84690fd07da25248818ee5060e0e2c03788470e8243d488490431afa296c5898f7986a23de2884c6dd101a40ba881c3ed109a44040d982d9109a29144e790431afa2c4c6bb8b331c663bfc5785101948e22dc4a48aa4a1fb29ac4268a41147e253c52388b721e6250486e82d922023c9c87e8ee5060e0e2c4238633220543f642681b31ae618cc87e510194d621345208a3f129e291c45b90f31282437416c910107160c141b4806900de03b447988fd02c639f2883c9cf0d014406535884d148228fc4a78a47116e43cc4a090dd05b2276c423863321ea44048818306a20b1834413510380de1d0452289cf1482276c87e86e3091240d434051019482250486e81b321f943fe6be8aaea1fb290c50390f8a1f717d428850f98e8232dc6be8b3321ef1fb43f582a9202543d63a086331ada2e143c28ae115ba1ab40d986dca1e7250486e82d907ca0e3420e8ee5060a0da41b382a7055a06a4878c06901da43be47b88f9125a08cc876c8a321d7169c35c8908a1d301bc7e48cc50609439e2fc85e30bbe028c05081050c4215a4237852b001e2e14872c6cf047e1ce228aca47116e28fc4a78a4112820e341f28ee5129214e428a50df9aee29fc3cb90dea1c716942e84949871a24d60ad841e867f252419f4539872a0b640da825714f20d9c6be83e514dd1456520894121ba291c45b8a3f129e0b641f2838d205210741b483671dca0c1401a8045030a03b447b88f9121e228c49a88ab0372120415b85150eae160429c50e18b4a242286fd04714f9437616c839721b701c41825029948e22dc51f894f1482250416c83e5071a0da41b38305083a0114076827b205143660a38450a1af0c1408583688a631c7c2988726a12b1bbc37581932129435647a892904660db402280ec9a131afc68450d38d821dcc37850d1802613ca867c6bf0dd943363ab85810fd5415635687af20a9432e0d98c211dc943260d986e2a18f431455c506b948e22dc51f894f1482250416c83e5071a41aa862c62d1551430e02290c1821630c61438c30a0d3011483450478c6218cc82350bf951a38cc54d50bd8f6e1c2285dc331211b0b6484650b9860e20342d986dea16f117c24650b5835206bc6ea50b3895e3382858c32f18c701bc6318db4a15f169c2d4889aa15b0d4452650ab9c6629c2854c5830f2e1faa853c5eb104d429615c8208a147058405e4e4b93b224fc36f8e4b060d42860b18686a13f07740ed8b74a13b05644668972a13715f433f509982ae114284bc6ef0dd6425613981d0a1271de440050919b261672847c2b3083942361ca908b835e0c0a844c209040e))) (q (q (ReplayFast.packedGroup 6 0x308609f864516e5254609b9164816b02d455645159282254223ecc21060902d623e8515016a29ac5549175064e0cc4197917722f3456c42851778c8e2adc8b9882aa2eb45d486bc2d90732435a8bac2d9073239ac5198a2d12822534625830506d22144022864d01da23dc46f916f00e9435e7c98a33145a25044a690d69f1f3e4c6728f8ea2df192c32682d9073239ac5198a2d12822534625830506d20d9c4278063186102d605a8a6aa05f441c51b45558baa173c027809a816b11f428a80b5205e0f94197832707d60fb41ef883106be3c9c526914b0c8e39ac5168a371896273c2aa516b808616b42e8514d974e439c5b9502f8a2a11f481780b483c715e434240b5a2de45c40f1839905b2250418280631f1e3b940d4908d123e39ac51a8a2d146e27d44a68c4b139e145c42683e507d60fb416c839921ce1a0433f803716e602d48098919126e45ac86a451787d60fb416c83990c96212c4688b7311462e9c86a85170ea21ae438e41e392820e6416c83051cd628dc4e781e3021e1a04323914ca2e717ac3028a5683c739ac51b89cf145a312c4a683e507d60fb4873839912823b940d482d9060a423448f88c7006e23445b988e11206246449b88bf174e435403a816300921a1c48490130afa1acc15c801703c545c65198e6aa2df39ac87cca33196a43e28b6c4a10de545ae3d382b903c7078c103515f87ca0fac1f6915ea2d306a45cb51678b5a012c2e8515f903e287449f908d174e2dcc325915ea2cb0b648468305115601148b1c8f901d916be00080050b5d457e52089cb11fe457c5b95161984242ea8afccc102c61a1223ec47d15754566098868088fb145423e915915591c6e16c8a33145a2504484894d06d20d9c0c7871b0466008c0d780ed00d20c228aeccab22b7450c51f51599cd628b462588510c961934427839905b225341b3828706d228cc4a089ad2282231c5b988f901da01c418485b7030a448a8abc0710611455616c90dd060a01a4076515380e2454618485b70352448a8a0c5a900d216da23ec515228211f45564ca58c9e32928a7c55d0b9d348e3278d2319e511f65358f2708fa0cbc7358399149a28b46258a37139e439c5198d21128226b416c914f03660c24034914b0c8e169481c85d0a29f452c32385a50cfe173c81d8906a29b2934793914b9ef22aaa8a0d1411502352c7355141a2822ca48a4c331228f20748a2ca1d2287322c7355141a05e11f22aac681109a19fc0ab8555089e114c466826d11fa0f6c083816288fb39ac51b89cf145a312c5198941135a0fac1f682d907323b9486e908d060a06a4034847d21cf192c873447d919a11f45b945158a2a2a1a89fd0130cfd44f63568a98a2772a6c3ce8a96a2732a643cb8a9aa26f15dc33f51359af6211a033c8cd16e6448c6d385b5091212044608067113d44ce4668b732266448c6d3513380da019423ec8c108fa227a898c519225f25c45b9512d8d621abc44f512b8c8e438a28ac515155944a63d38b24a24f2c9c3cb8b248a2b145455c51259b6a448e2d385a9113d44864a28c6912862f34885511f88ee1bba88ec6c10dd9446e35f906109ae301288cc19b049540e61f69038a18f437c6de5029903e287449f908d21ba28944e78a1b189606a486f902907da0fac42590f08a2b1454863511588ee3a3228ac515157544461c690e8a21f169458f50a593623812613c0ed06d114566138515214a408c54050a58a2a309c817c331156d14e62fb84d10bc9145661382d90a2a102c29c902f156e207c50e8a231436289449f8c991896273c86e908d060e01bc10083ed07d643c432588cd117623f449888c102c61a1c2be8581002e4292878d0f102c61a02100c2d9103e287449f830700de01a484690dd144a273c50d8c4b144632644a7884f10a2193432591031e2a23345b988bb11fa24c446088f502c603b4343836f0afa16040c4801705720802885c4870b6a203460a510385020a2c101502f836606a40d7902f103e287450d8a25127e312c4e790dd2052437c42583ed07d6439c78ac81f143a316c78a50df903e286c62588510c9619344278a1d127e43744a78c5b03520b6488090df0b4e16d422f896ea1bf229445188f911a203b4881502f9afa2cd229cc2d9150235f453c881f143a276449f8539060e40bc40685b30dc21d046b94539903e28744a78d7d14f214e40d690df2051440e143836ea1eb233446084890b7940a640f8a1d127e437450d8c4b18b62134427864d0c960fac78ac8cd11a2230423e91011145145661385151e2a40a4326864b21ea2b9440f8a1d1e52212c88791032215443e49f89d905b206cc85c902ea217207c50e893f21ba253c16c884707160da41b38c31220316a40348da688fb169c23e85b4a1eb309c28a90290c9a192c1f28f15109e43d44a38a2721f3207c55b50f585b20f941c690dd060a01a455b881f143a253c1b48c3106cd43ce2da86a908ee1bc2814cf1505b221441f683eb07ca2b9440f8a1d144a276449f89cf21ba423434090f102c643d481450f191fa2334873ccc10cfd40a603783070352440278aca41196a3c5440f8ae49e2b29044a0908d21ba0b6452388b7147e253c1f2838d129210741b483671dca0c14153818521e1145616c8a8114de0f941c68515103e213c4288a1d0c9a192c49f894f21ba) (ReplayFast.packedGroup 6 0x1acc4b751d58b0a455e01489a0872f0b641cb9156a3a712243ab90c8a3571afc669410982720422861c13921853b2e6e08013211a194432791d3109e1e944638b73120646ac0b3857f1d9602f28e9c84b20a615fc3f5853721a147461c6908ea39f2b7c75f8ad896fb17bc5be51cda04e20728e5c6fb101a173a8e4d1c1238a23048e3c75b106547161ce8836a387272c75e909b118147061cd91bf8eba20d2770cd21135a3b848715177935a34844e78e0522ee438a8dece51106546ee46688d11262245c84482b904ba46de1cd8834a36b081c10282590571463e19a8161084546263ac87eca2f71adc0ed86fca2df11ac29e84a6845708ac543515187ca45ea86bd02f1cd542de25c84eca0d722fc4625069916e274a7c7d1b509d93bee33f81330d0d25d62c085370fd52546335803e896312c449648fd82be1a02153c6ab168508ae55d80b5816a2ab2100c8c9125e0e6416c895082132dcc3cb88fc816b29ac153839904020b6405a810904562aa47358a2d129a312c1b4885119560a1e4278139050d1c6e5168c4b109e0a1e16c8a2d129a0d9c14383691466250401b88c716e624bc47c871b0b52448c07681a922ad08ae1158f268a2f0cbc6d1422b911625d428b8aa9156a0b641cc8e6b14662504516894d135a192c1f583ed2316234447a915100d201c4076836d1df608ac89188a31212117c2da4efb9cd60fb4038864b07d6231c4818a37139e0f948c74ce599ca0c124bacefb1f1e39ac51b89cf145a312c42682d9073228cc4a08989135a2aa4834802500e20c240ff81a9036641ac4ba90e7231525d64d689752246242485b85baa0d746242db9123231541a61f283eb07da43c27c7ce6b146e273c5168c4b1f1e28ca815d18b21aa43ac44f4f8f87320b644a0830507ca0fac1f6902a9df70fac1f6839905b20cbc7c78e6b146628b44a0894d1896306c182908d109a06a40378b091c121e8c86a918a92a3306c4a891b682130a9c1cc82d90b620424835864d1e4e45bc77d90d71cd628cc5168941129a0c148348368a2df0b641978f8f22dd41ae2d88f2720d6214275cc7b1096e3ae467951738942171a496c5ab0b9d042610082a7016a0424496917283f707ec3f851738c8e45cc856882ca3730abc3ae87eca2b71d6c3f5492d8c9a222c1cc82d9065e3e3c55a85171cd628cc5168941129a0c1460d908d06d20d9c03181a901da23e44968c4b109e1e943cb82328a2f0cbc16c8f8f073239ac5198a35145a25044fa894d060a306c84680630352145a4a9ce6b1ca219fa084c201016a0a9c4a9915b021146d668e898482132144426888b08162ad470487a31cd628cc5168a37128225344e783eb07da0e648c58929236a1a0401182d9021e042418491b786da06a411951b5a18e1a028d9d0c70d09254e153915b04020a9c05a888b109a214455a8e090f46254c8b8c94122e1254e1978c1b035242341cc82d9060a0fac1f68f8f2316404c86a908112a546661959198854f29ac10080b5202a0a9c55c51b186a23d728d4c4af22ab16942e742a7910221f48d88a41147e291c4a788b7054e46a455250ef88ca1312153c94105b22c2457183e5071a0ca44a4841d060a3b941b48367211a0a9c02281a921de45528d8c2d9156a3fcc3268aa507ca0e3419482b3109e10743d2879712ce25944a0894f211a0c14772836906ce011408581a9222546be2c187f0a35b17d45be51ab865e37048468ba6a3530f94836c38d20d9469e1f28850a34b158c2d0506ba0d62a92100c201156d468e3b386ea840308041988a6a8403451c10051a18de2467e4d1873ca33b01c4702519b8d7e1de43765191968e1ab459a50338d0219fc09781630b0240ca8c6c3e522c30e347e4506b865241aa100c2011a8a2ada8afc57f0e8e1faa89fc6cf102d44ce00984eea1bf053402f50c782c6231c48150b18232015404550a181f2003a828caa5110a2ad2100c201202b18b455c420184022ab2618c2d9060a0da41b38069027230c247ec9290465080605a8201156e29ac554901523190806535820115522adc325864d22660fac86f420195522adc8c888fd0662414450e893f218e080247ec33120a228944e78cb50c9619341f583e51e4e2ae444288cd22be2ad447e85812141405642883e507d60fb41979015161a2c2c56b8db122c2221450e8a25161224fc4e78dc1227d4056197885107ca0fac1f6884d05b2466c5a98ae5110a2d343d1918b11ea40541ca81af211a42c449e85a922462534115836d004603b280ac32f00de02bc80a89cb135a250489281a9060d466e6d89133144a273c8734dc185b20e5c6e0519985b2444286fc06f065e0b646d88a1d127e437c183519791da272a899c06f065e0b646d89161143a316c49f8307035244ca8cac1d9144627a4380519384521ce28c6c85107ca0fac1f6919120a228944e790f0a05323348c64201866240a410051918662207c5ec90dca2c30cc48b0518fa02642828c6c8fd2141415e3d29056a3170fb41f58b72a31333042ae84f0a30f1d844cd518587ca45f205ac0b5150d460e42883eb07da20dc419867f21ce0e6c29a8ba8a3030d9c1b582e101d945fe29d859ca2fb0e4c8bdc161083d45de0588680a057439c3408135919a043c815404b826a012c07640b5816a2aea8bac27f040d459609d81310179)) (q (ReplayFast.packedGroup 6 0x156c37d52c3848e1cfa960c2a1080d4afe12383fd07114af61d1841ca1b70e8486d4cb3903e32cc20f52bb8f2e213a95cc3a3256f01bc95ac30525672504958ca331b4926c603789b11b6d44860379120a55f06cc45852ad911620ba955cce510694aa68918b72a54f07b438552a58f5a2332951c3a9237d384e70985d2875f0ebc4acc8ab12b14a86267850a9abf22146af529f88b614628acc64922b14a76455895907592e2e4838b8aa5370ecc1c0494987c6252294cc3ed1f2107ee19981fa99d71e8c67552978846044420e52958a663832949d291083e043c702529182263812947c5f70bc5105651289cf1446281c3f884150d0d4a363d1864b10994a2e0f482c105454a2632e8862a50f0e6473952859a9620d2941c06906094a0612387388dab322c36a8832a4ff1edc66946d598b625bc36a85b4a4fb0cc40d986ad1bfd49ee0bb8452a4f306cc6ff527782a605341c25275829e0372939c09302ae0372938c5f1197f223465f526fa15e242c0db526d931a25aa935c6af0d62226a890c1b322420c1a934c223044e0a441694c6183663182933ca070fd931862438c15060e2034630526586a620aa931c2b3040549863ce8f34a4bf20342dc525d940e378292dc0e701c6050c0be49b38b4a26ca92cc7690e6d495e6678e32a4ab05844578db6a4a7121c0d989dca4a30fdc43a8862a37b46f4719524f8dfe493604b909ea49745040da81ad00e249262448481172d491e4838a2ca48b055c34052438d663a82920c7cb1ff948fe0a58400a47b3f5406e923b828e05f291cc6471fe948de3b09235874a20f26fdc1b51bf548ce3b98771006148c6043831ea45f00b4015878e9a07340c278522d897e13045ba43d1879e0f440184c17908e0f3c1e88c16a457211c69cc6ed025234e2914c5a500de26c42dc52278b36143a912c46909c5488e3c98802a44304741c3521f8706099c1c4521d8fd6486e622881c85070a0c0c48230a43332a41c382991f31485e1d183290366484290ace112427276450151e78d5a479c742521193b62504907c6dd241b203c181520b8a5e122a904d1e70db5481e0e687730ee20c7419081250061480e35882db12112e560d68b94a17b1b1c85e4ec187521d8441a45858d620b6c4b744e79d821d54903879d241221342ad84e7109e480c09f86ab0eaa1fac46688ad133a260c6d0855b08b214cc26186470b0948263aa8d2c89cf139c3aa92079d26280a902cba723bd139e3ce86ab0eaa1fac2738da0a4071e743aa828904fe336c4f187eca4030d0c4e051ff8cea1f4c43351f58292029a8f4c6c923cb1b2c00751df8ab646ee09f8b72a373018c16e8304a2f3171c0948c9e981b403c606515d803614325d0c6b317413ff640a8ffca1970cc486551538f6e1c2a8a5c5ab113d43ae2f2856f19f140e6162803ea057128c3754ecb85961142639c05301152f6616588068e370ae41014397812a29aa100c18f06cd07ee0378db117b20c120c7c18504ae08ca084d1e5146902568f4822b0cf61c6c04a8ab5031e042430585fd0be2181c16c839903f60cbc52a8a57040219441cb428798e628b20fdc2d9073207ec1008e6b145a2534625828706d107ee0fd91431d9504268a981089d9725948fa410987320b648ae8e6b146628b44a0894d1896306c846836706d2478c42781a9021116ee03780ba8403193c2ad85531b06295c009851723be13c20fdca5515fe2bac7358a33146a28b447689411312281c6258eca831f025455a90d50cf608047358a33146a281c516894d189616ec3ae875b12820cbc425902b0c9e063c0fd502b9e4e2934446914a8b77212c3f58cc1031f0fb41f588ad138a234416c83991282212c8c589ad0ca61694484902b0a66063c2dd90eb0d7601a4451502b873246e481c418f804e063a100c84b07d60e6416c8e6b146628d45168941140e253462590dd18360c1484681a900d240ac10087eaa0570fac1f68cc1205543563118aa88d7b126c0074095a1aa182c2fe85f10c0e02548bc82d9073239ac5198a2d1282312c55485170d7a295a04ac39905b229845848b1915ee0cbc28b85a5012a004c4a1893d120e28cc5208c991a3a214442685cf07da0fac1f286f70aba46ea86ad179156a43548a9c327105943561f583ed07320b647358a33145a25044a68c4b18360c14846884d1c1206a43d18b73125208cc1b6810b21a9452601b892e936f09b4168471b936e47a21cbc71b1cd507ee82981fb072d40e68c582d922a6414a0c7c8f505b2009429985bb00d24354076818f06d926de8a48ab68d7b45c42d2884d1c121e743d186bd1cd601a45199039136d08063ad82008d7b462c1cc82d9061206a40d98e6b146626b448485bb08be1af28fec8f3009508063a282009a5f20742d28d2ea3f7255451c51f998d224e26d1c32b1b4547de2d28a72a3eb0f948e8516992862f34742409580261694037832f05b226b44768941121216e405d83071b824234241845f012a45a28f9c46f0ad2136a8f8c62715713a160d98e8498c331842dc51ef909a38243ce8b3a92c718ec4b151ed933a16128f5c6650cc200fa8f4cab90c4e08aa8f3cbcd11f5479650387eaa3c70fac648c7a5109d1e0e3c18c90a3c3121c6e651df931a25128eec81d1436476e6258fee87970f2c31c51d98412081413e82b8a3af) (ReplayFast.packedGroup 6 0x1faaa32cd330c21518e0c9870e9403160c3ca8a011f9d51865028ed6a8bf191c704545d8f2a1faaa2dc5f70a2151669ed8deca2ef28cc8bb8a36a8af0e6495554558c9633caa29c08728a30d1c190544f873220d2a26c1cd28970d0418e5449833a07b2a23c19d102d51160c981eca887222c81e504b90ea412a9d3c6ab274d51060ce81f292b306540e943b192b20ec225ec4bd0df550fe67a8014a87b404c3f9543b80c20c92a1cc2490e7150de1d1921710753e2e62d89d91f1550d6004808ea8670d1c30180871f5d3dce00a80691ee550c620f842504fe0adaa17c3f710c150b64378400a857121c6d054298d62060c36e4dc99b920782a13c7430fd94f3635693cca84b1efc38554238f6650864278289280d507e1c5941d9a9620daa0dc6ad0e86069c700497992f224da76cc9e71db15066005808a9f173e2c2da54179cba213aa0ac013066a058415985830d0a272c4e6891f1312281c10490d10db23782a09c6051059504632385a50b9e3dec419540f84ba0984212540d8a6a1a1aa05c25b056d078e32581e2a81322f400b54078d561bf2979c32b25e550163a586ad1b9e1b741c59403834e0c72a00c19303a54ffe19b881ca7fb1d644604fbf8f2e3efc70853fb844e08940c981d6a7f311bc26e53f78f4a1fc29fac057102d397e2ff8e5ea7e70b9440b53f185162dca9f7c851027617429f6c3a7106d4fae24185b4a24b0aac89253e98eba0ac43f653e78b4a3a329f2c4871d194f8e1d2875d1ce54f8604b86510ba1453e2af914e994b34746258ca4a7bf071c1914d1980260cd468c53dd8eaa366a9edca41147e26b464593990b694f6623b8d3ca7af00a44e253d5872620d29e9c3a508394f462a9855f0fd54f3e3cb8e889c93392420e53cd8e8638020acc1590d014f2e23884dc8fcf1f9c21053c988e2138a9e3c25d08392f6e40d8bdb0dbd4f161ef8fc8a787040c1c353c18e961b729dfc3990609035e06b8090a77b0e8c1825157a2ae161a9ddc99f0b0d36863aa8da09da31d1476853b99466279c37d53b793d2290c6f6506f8b4a41ba9dac82504494ece306860101214ec623684aaa75f07cc11053ad9e26280c6458e78a757160c24387eb24261b6a9d4ce31109d4e9e2438da0a74b273c71953a388da129a9d0c46d26654e7e7b181eca73b312c3d1884ca73711dc375539988ee4e5e69e8832a72b1d04402539381ca039c02980aca723143c9128510a71f11bc39b4919806e24640f0538d8ee2126439b857108e94e2e1c98aa2a7130b344014d99836636644ea4f4d877e3d329c3c7430e394e161598ab315761e541f2884f148e22dc20e5383824e362c9c0c00b01194dfe124873ca6ef0c8418e812526ed4df6172831d26f70eec1de8030a6f30b9c3628321063a1bb437781250a964dde13a8030a6eb191c42685cf0aba13129b9c03f26e3091c1c082a10e714dbe13f8c90a49f306468e91cb0b9e17543d8880d0b5616b492751cb983234748e5536d86920d2c00e536b8c224da600e850aa6cf0d148568db7150d4d96150840900761f729b1c2b3103a31143f653618d8a1bc29afc6c10d8e2abc2738ab0a6bb153409480308c770b9491846398c7618e465b935b8782211a906c9db1282483436f535983d21c2a6edc75f1bb5256e1cc83a907de256c4605357a13619fc340857902222ea233bc86f19ae4d4c01f867726ab0fec431535390de4d463ea934f87f221829a6c875191d4d2e44282cd10154d26173934785d2003a9a2c84f19564b941408b72a6870ba436382e7001e0b947fe846f0e114d06265800ea67f322c6d249fb805227ec3b1533d903a2f6c6e64cfd80e223f467e8e04a677160498f5339951a2a6c54884b91d424c4e3ca8a98a24b0ac45d4492d88b224b200cc06f02c24c4c05f9125117a006299bc129266b04741c2524ba49638125c6cb8d1f9d4cce2a584a6a0e31e5483853318c06037a997c26d05a54cb61968c6ea657099412553298d5a2772993c12302f546ee2a991baa64b1b1c3895323863e0c8c1a481d2a4bb49744b453218ca20fa4429531f8c8e19fa5cac48909022e52386c6c70f6e1c3298dc6ab26324c5c881931aa63b174c2ad85d0a62f304c4cd9316a637427c5b9820304ba2e9a881c1dd22061bf298cc1b1262f06ac5cb53158b4a16e40d9931309020c1c185880f05ba4a4436e88a304c22312989c1ad05b60c1a988c5a518c301bc6305171a2e2306a987c6c70f9a4a02986c7c910c14c2e435886098cb004c868858909dd31862438c6518c14c2630388269f2f19bc2f1495f8aee3e5a1f8c95f07e14c1e25c848722654c165038e10a5ef004c97b5303871a0b6477753018c9e33ca97fcd21225531860d98c61101e305297ec7a7109d4bee23d86af0dbd4be60b080b8a5ef12cc27752f58556404a979d2b9102236d2978c5fd10e620aa977c3e917514bb64358862a5d721d441452e9910220a2973c7cf0ce2219a972c13102662142971c29305a54b8615983a31e694b7e6458964a5bb04fc68a52d985124b6296dc18b03060c0a5c9cb9303c14b6613e841c8b1315442c452d78d0e154c2c3525f890e497c6d952d5877e0c8a969c87d104d4b4615991aea1170e7c84552cf873e0c0c966c259083901460348050a5971ee444c52c98bda171a963c86907b941ae8358014a58b)))) (q (q (q (ReplayFast.packedGroup 6 0x32c6658959aab93049c046458989de162427955c7803a143aae2c225044609ac16955c395e22bec6e78af4ab8309ac16855bf8ac6136aadec1c7064156ee6468c9aab731f5401f55b78042183c07155b585862012ad9c19d032e0882ad8c5a5135556be2a688812b5e1144226812306a200c413483850c4e3d02ad7c54d04de00c408e933707060a3c17582d10ed20932ad6c34f089a113c163812300614a9639d87370346092a722c7af2549384e1fd8860882f1694709881a8827020c18f440d8c8e104c41b840d103e286c5128c4b139e391466c440d8c8e103420b8e7d19b1104e3238a33145a28dc65a8c4b139e207c66c84130d0156ae20e8cc5060556a64458efeab4f17ac2ef55a587823e6aad1ca4d06722a92ad0c6011db92e5e1b7836b05be0b841ce839b172d567e2a6878aab3b07043774e998f4e3a646ee559b8566463aaccc1bf0639418e38590630e1d0916122803eab2f29d48438a56ab2b1f544304b6d8d662db2ac9c3b7076a00c2ac8c90302c90f0e1e183c10061390e1e1878291070c7472183228c73220c31c47b5909e32ac3da53c784c24f1a966c25f2599563e4308863053656362b9803eab170df4a9b55898f761ef401f558784c24a72ac2c1b51826098418155838f8256062678710aaff1da439d557d945a312c2058ff3157555ee317862b006155e60df800e96db0b641968b6c981b021c60653c18d5a4f02abbc27103ad55d619591b8aae71b24007557187a2211c1398322aadf19cc01f556d8e964e9aab5cf1b0f1955a60e68d130dde152c9bb55678bba3fe22cfc6a70a8a167a606d23106423034ab2c2712ac704a41ec556184ea09cc192555fa30a4b7c9ea555d81060d0c6c74da9903628944e78a1b1896287464586470b4a37b47c986811b52439c42892e5051a431aaadc67f11fa455aaacc15b0c9240baaabc6c3001d555628585070c1a0072aa9cb850e7155462ef85e70bee029aaa7c745021239e2aa6c56d2a9718846209549823a52caaa3c5e32a8b014c053554387fa0e0414d88669f47054c7d14579896e15e42785541902a1c3c7e9953f853e07b231ac6350c6e00c2a9ec73d0e6e0a6c125553b815205528c4c2b1231154e639b873b0d9e54de14c824aaa6b18c431983d11f3954ce093831eaa632204823552f89421bac3778a2b0a9a09cc018552d93d2290c3ce8decaa57191c7415529869e4ab286fc81502a2437aa93c6eb0de61444362801b03a154963148030aa471f5443354b3829252caa90c4cd0bbd547e3d38a98a9b3054ca6c490b836e0784489890aaa3b05dc353551b8a0e142ca8cc01b0c25545e3e2885eaa2b08a413b551387f65242a88c0a5001d543e51989ad1c1954360a7805eaa171d042bb8800aa13191c71385a5148228fc52289ad1a42322c4e78e0d1c0a173c4198837263e122408984c10ec2455aa83d3910437086c00e550586a63ebaa81c56122fd54063998620a9ff169476954fd813e003aa7dc16f007d53e61158a88a9ef200ca7ac263059d53ce34a81751f42201aa78cee10d0153be2d2866d152153b60ad9012a9d717d49d054e99512539e7448d2b27a953960f38222a9c717c42ef54e1890e3baaa6fce591db544c676d8a3513ea2ff45fb8a071466276c3a586ad1b42374c3f587ed090215ec13d9130a9bb15bc66654db84e20e022ebc65110a204ec2eb54d98cb600faa6bd3d529ab34ac8d34fe78d5a3f9aa69c5270a52136aa68cf8b130d533e2cd8607255a0d441a7801d0a22143c2348d80a99b121ca65c4b91dd527fe2d289fea993181c28354c78a7e14aaa62cadf15c62b7456b8ad90d561d54a61c5a5248e20caa60cac7036629b2518ca3114d552fe1948a6aa97b053c20054bb8c42047408254b980561902a5bcacd0eaa2b1aa5ac06f28ad52ce02c8104a91b218ca46885e9d1f121c74754b195362a3c54b8eb1151952be35586daa6272a6c9898a96a95b26242764b998b4e06b45cc54aba94e188408e94a98a8a1902a53c5610a761682a52c3d70c4204742a48640915f05844578db4a5f301bc19592f8a94704941ee51d193aa33148e854a18cea527e3e7885ea93b1f444304f8f8b4a12e424385831f1e36b2a4dc2a10fb5526627194978a1a143c2a184aaa92b4eb459854938e821cdc51e549187f200faa47c293044952360a78c02a91711dc28654898036089aa43c01b0449521655292b914994e3695c8a56a473485c53d503b901a40ea4adc3a312b502560fa8094a2430cbc8904fe9881648e21cbc849072d02d617880b49c3b0cdc70e451d8d9a14726fdc7151fd11f663a78dfa8faf1f5c01e87d892b70eac4ad4095909202521cbc2f1072d02d642480b48a3b14749c65279866249e288dd1ab22354e1e3569386a6070ca498152b986564ae2845c329211540ae3bd902a8ad715cc2b54def8d6637ba9fcc7c326b1400e3659002a6ff1b3c9bf53258f924c92905c45b24154176361905ca2330a5c88c53a18ad24fe2372c6e527414cae0ca932aa3eb01648fa548388ee141aa40c50d0ac61442a3fcd61007d51f65868b5722562c72a3dca1b1896517aa3cc061063d51de00481c71e1d51d603085bca8e7191c25c84ed23962612a38c2eb102d51be0ad8dc6a8db20dc340826125ca4d5aa35cc5b1c1951a60318306a7ef4dbc9fb54679f0e) (ReplayFast.packedGroup 6 0x5d8e40d8a1d1446322c4f497552df75d74b7d8832aec32c342d28b1caebf4d24bab5759960e5d64587575d9cd65d6e54d8e7915315d6697e8b04aeaf049c0948322ae5f00ecb975695ad2a2a6abaacb4915f62c745a08fcf169d5d4e607962eaea30a8442f574f9d6a1882217c42f08621a9aba6cac1161e0e5c547574b90de35f2638cc711c1932c619c8cb0aa3b21eca8e5749950e0e645605731966a2cfc3559730ae8f191c72d574584562a8aba1ce8b001d5d06745973f9fba003ab9ec39907262a2ab9dc05f001d5ce68138d8915c95cde5638c9b15b95c962a49724ae6b303c18f55db8542576ab92d16f2e4a129a5ecc88b17b15cce01d814b1dda1882b98cb3516a636845a6572f807a1022b96c8811ef15cae1e88e9eae532c0c9f38b34ae4f277c5e68c691446206c5858e0d16355c9600597238c425c8608e814b02095c7e24a800eae3b4dec191571b8926003ab63cb3516aa2d4cb638b3eae330a848109538ae2f38c497e5715981e391e1748e46ae275c3c55d5703ad021694b81571196962d5c57e8b5116864eb4596570f950e0e5c55151fb85b247eab86c5e70bbe17e48fa5139a2722a8229ec53d08d61292b85cacf168e2d3454e82d90e8a47eab84cacf16aa0e5c54e570795a22d5c1cb8a9eae0b2b0c1cb8a90ae071d1458b570196962bf45a88b1f168612e42d286b30f2a3a82b7fca9f2dfb466453255edabda2beab7dcacb0e8a2b32b7ccb4b0e8a2d42b7bc05d001d5bd6b238ab8ade72b6456a8adf1f9e2b8ab78c2d9071a0da2b77ca9b152e2a3454993ad15315bb61158ad2add70e340fd56e995c24bf456f56e7807a1002b72c46b001d5b8ea608a88adc32bc45988b2121522cca65cccb921a1547ea8f8a96adbf1d2c73956dd8102003ab6dc46909b55b665a487a716815b5e1a3831eadab075413b56d38f4e41ba5b1cb63156d5b4659c8b0f16962bf45ab8b510d5a50aab67c885100d5a8602a96a0acaf2c2c5a98b1b0b4a595a6e5cb371692372c5a756cd947a20d2b65cb6f27a95b2659c8b0f15fa2d5c5a18ff1274d5b1e2738b4cad8b2b4454f8ae713aa2a0ab61c02d005e0f62b60cadd07462a52b5fc1c304ed5af61d18e7299e333c49e0568f954a2a8c5598a6b07265a3ab5dc5d909b55ae657d8b4916822c745c68b4ead6f0acc56e56af947a5abc59b56b5906a2b1c1cc8a94ad67090c0d256b187fe00fab57cb490e862d3ab56cab72d57568c40e53ff94ea4ffc56c56a990a2213cb33879d2cd15a9e15082990e715a964478806ad4729acacd8a4cad430464082569f952e2a445498aa1153654b4b4a569d84562b426efcb1f1686377c57e5699966e5a645a7569b85b23412b4ccdcd16915a5e7e789e393c63c4ab4aca9715222a647e78a8cad27511c389569194f62b2456f906d152d5a3e15987950e8a3cd2b46c0e301ca047c047568b8d661bf2b44cb2315922b7c54b916114b95a1e5668ae315362c9c8cc8a60ad0b2aa4b41c5a515555a0658485a5163159fe58386b31609598eb318b1eacfb08acb3dcac30b4a2b02b3cc03d0076101ab39cef32ce559de5988b13165e2bc4b3ac4b91bdd59ce36f8dfb153206cc53e5231868648c2b38cb310f4e2cba6d4c40d1b5159be1a49598acdb0d2418e566b96ae2c743238b2aac9b593458956699646191c58a566796a22c643238b26accb41dcacd524396322d4459e8b452cc21e9c9215663965a2bf458789b316853fee7fd8a5eacc32cf425c8af6acbf33c4a2f4ef39de62cc43598b2eacbb1b6c557565b83e20692b2cd659163d595eb2b8b4ca8f751ec40d56599c1a2c3ab2bcb471da22c2ab2acb1b0c8e2ca2b29cb4514fe2ccc5a6927d153559463cb8e60ac9f2d249e68b36ac9b191c590564b863a0c8c1a3808cac932c4c58c8dcd162d591e5119645940e590e5538ab515662ac47898aacac831404b1fc543094958f63a08832ac7719bc01f563985ca1ce43b58fa124434dec9105637853a101a0a4c14900b202b2b1ac6ad241158ce25c85a509da263449c5631911e5472b10d621280d58be0e68341064958b635f85e50bc615bc9e5562b83ba1eac37e471b83b61c6ab14c2cd04492e6660a91410b7a2e642da5627879e1e0442352d585ca4b52b12c4910a1614ec23a44138062303c2095623837e5392b10cc47104135962cd8d64ac3f0b84483561da692205aaa7c5832a9d586e40a8320ac3301bc5435617814a179ab0ac6bf2c270704602521b866e0acc90d561185d20b9caf053d9940e35043f593d909d9583e7ed800eac1b581c04385491e360f44b05c1c906495826051803ea0d7057c0b0906aac0f021c96454eda9da108a90dd21b1bc1581605085e6ac071afc385508f866e423ab00c4d10e2157fe14e81ecabfb0f5c28555fb8142017aafcc4871d9d57de0378a4cabeb1afca3f55f38e8a4b82af8c6bf2a5d57be7428743242957b65418fe394ca2d3c7f18b2aa3f70e64a2791fb06d14c2e3e3930aaa4317a4a9055eb835a226a045c5c71456022aaf4c2c10439579e8cc8a5cabcb1f4cac055e38a521cdaaf0c4d7001d577e1d1841e9f2b004c7ca55dd93022312aedc293100d2fce2b9815317e557663e687cb007d575e404880104de0b3aaeac90f1189574e3df887910c95746294953cab9f0acc79a55cd89b200faae5c89910c5)) (q (ReplayFast.packedGroup 6 0x617c42658eb8e8663a635687972755639e54781b314e56386c708af4b1cb2a645838ae1164a4be452f58e3a6f60e028edd1db14590af61da8239057963865838b3b162e637e2d28dacb1bb290435989e71a1d634e16098d2acef2c4c5998b392cee54b459058db96762d2c57a8b17164a2d14bd8952d1a1d3c164388f04b1b31eac5d45849b09221321bfc37f0e793d461758f50b1670bacc5958d7976e0e02c6ac15f2861634e0f282a2b1a329ec3d38a7cb19f5ec442658cd968e2d4c6f38b34b19700fc0808388b193003cc63c2ed102d631632f803eb1872ed4686514b96e616b48a54f619c121e5c7b058c18d9651c2c5fc23d034962f67428a6ab1775ec472c552b95ea2d14a958b2493df1d144f78f84af735ee4541527d966e2a0c54f927d169162e64f8871eb16f2b7c59e98b587463e12c59c249071162c617283b3246162be7da8dfba61e00fa6f3cde71bf562b6a118ba8b15701846a758a98f2a573ac53c79715695aceb59803eb14b1cdcc0587deb14708acc299855158e29b45448abd0f2e57ba7efc03d1fbd62862738ac6b13f22dc55a8a6b20da2a92b80d701161d627655c8abb307a29b45648ad3159a2a2455e8acb0f3a57cac4dcaa3072e2aeac4ccaa331322ccc53f8a9b036645c2c4cca17312f28cc4a08a30b12b2cbc53d8adf13aa2a5ac49c7c7007d62467ee96dcac8b591451a568fad1e2ac2c47c5a513b962365398ad7151e622e3aa9302b113280c3f6588786460c741a5808ca51321cc9445885afc6003ac41c8612b7319ccadc54d5a9aa326ac40cc8b30ed61fe64d8d2b1d1161f63ce8e88b0f756ec40d587996822c7457d8d11169161de41b973d1512369455e5875958639ac5485873ae7a608c5445871906e20cc786874530df2b3464d8ae2b0db206cc35ca1b189661a67948aa2b0cf469c88b884cb0cb427c37f58639d122a2abdecb23158a5ef456d5861957e0f9456a585f90a25eec3d39846adeb5bd440d585d8ade1372c2dc7450fd9616650396431571615e607944ab08b2ab4c22884cb0ab2b341cb8a9ab0a72b2c1cb8a98b0a308ac562584f9036286cc26cc4b30975e0442658498f4e2acac23cac907ca2b7ac22c64715555956b2a8b54a21f443c58758439cde2132be8cded15595dcebe88e892ee62b12c20c7cd007d60feb8a800eb07b0e5c54357dbafb62a8a15ec2bd04ed60ee56298398c8e2b0a88bd11715c560de4268abab06b046c75a5833803e0d6410e5831958a2c8c56d8a9316da2c92c17c81b1446350485b8ab4b05b1fc412e87eaa10f2954539908715ad60ae1b68369050a08cac14ce6b1585609e25c8700b04b5fdc018582387462af2c10cab7154e2ad45588ab3171a2aaac0fc7b910c942de5538aad1556160c85b581590c6605443055b98ce256e2c0ec35701b9606e5538dad156142de55390b7156160667068aa8b02f2c1457f8dad15d560563e88bc4b0271f4401f55d5abaa06dab5bd6b714f1604601f9003001d603e1ae89fcb01b0d0419057e596065f94586580b8e6e0a6c39e580986662932737cab10f3a2ad2153cb39054e39bac03c73b007a092ac02c7d12041600e99880e3069a05f2bfdc0390fbd5cc655c97311036287464597fab0035aac50e97ff99165ff641b8ab8aff75fe450b93dd158d5fe65668e6b15355fde3e8823b0e715fd607f800ead6b5abc40d8a1d13b2322cb4c86db2d695fce3ea81e90e255fc60e4831cafdf19642ef57ed955e5fae2738ab4afd3139c57157e785821132bf2cb0909ce2c12bf1c2e717bd5f862b68eecafbf099c19157dd9556191c55657db87322a1abecc5e52faf014c00757d58d9e091439c57d38d9e08fc39e57cd81ea03fcbe657d195d25f3e56c8ded15b55f3601890e5001d5f2e58e8b411b5a2beabe4cefd150d5f1e58b8b252f7633625b1cb63150d5f165578ab320163f926cccacf166a2d1c5408b5315ca2a74356874b1b315f0e56383e515b95f062a484a6af7f2b441f28ae6af7b1e9c74457bb95960f9457057b983662a7abdbcf4108a15ed63118d80af675cdc41b8edb1e1938c6bd8884f1c625ecabd8d7b10f3a1e5c59d57b3909e290c50387f1167a2bdc58c8d1116895ec659e87a716895ebeb4a8e632eb55eb64288abaaf5738cc56a57a9868a0c7a67fccff001d5e9e4a895a6af270b94bc957a5af4221642ba57a385320a4c13b579baf425e6ab94c74515c55636236846b0e7a5a9c5b5837d0c42054cac65727ae4e5ca45818b091b9a2c1ab94d7272c925ca49f38b471b9a2d32bd0c3fd17855e7e56e8da515295e76120873caf3718841bd88169cdf2ce45a88e6f16ad5e663cb87451cc15e5e58b864716495e56203973382a65cca886d10d16255e4e17581d4af232054367973aaf1f0b949bd971d04ca070cbc4578d8cda5e1c601885eaf172edc40b4fb38ce21f3c7d9578997560e1abbbc3f707fa0b54bbb57878cda177ab8ec2e52e395e16b5382410e721cf429387deaf07213cbc0cab32eff1e9c558577d90665dee559874515695de66b683c122695dde1b8881686f339e4571437186f20dc413b5705ae0a2c7abbac6190e6e15cc3ef57739bda2b0abb8cacf1cd62a72bb7c31d064a0ba4046576d801614a4b91576b910235f2bb4ca851542145c533576782a619ac666803f05421c4abb2ce0d1555) (ReplayFast.packedGroup 6 0x5742d32c03f0f7a5f52d31c88f18f969865628e6b1525697e0de823f04ed69760b786a12b125a92d2dc6cd0a52269ad2ccac919362b7ad2bcabf19362b52d2ac52326fd694e291997d824e00c2a86c2ed32fa543401f5a518d9a14a4cb89281329554cea998030b49f03ec310522185ca48840185a4d87760b241209a4b839209dad24c8fd348f19fc5d38551348b267c3415a43848235b2af1c6cd2bc5690608182ed32fa32541c49a3f8cde091c01f4f2d8d9e0bac7965a3da6fe3d442919592b4770bb4cbe52ef87ce4bba701c029174e26847015a398f62130437d4e0396e6161c7015a37a30e1d846cf468396e6161c0ad8682b46b1b34d19d3c3001d68c69bf8baab45f1d7c6cf9a00b45b461c5b79236ad7f08fcb5f59898d9a14a4cc45a2b8eda55ead14c07b001d689e1158ac6b44b154437d5a23873a414ad10d1c520a5687e22a9a1d85965492d0dd37b05ca68461c1838101f66842d0cca25139e28744ec8161281a1a1c29994aeb42f161c34349c38d9a270ad0ac64b0c9a2dcc9f68ba6b42707743d99406b42309040185a0f973e003ad06ca1d3417322c9f65a099916681e3af8832a7a70ab49e95a058eda549249acba7076224d45b9495984ca2562977d3ed25dd680e9488836b40312243af86dab3ff057c34345598ab24a7acfed9f3143950164ec8c8b2809172e2ad85cb08c6130acfdc88f33f305dc6b259f785ba4c6acfac1b3278167ce6458eda9b872a5c56f8dc3165d67c650e99ef99162abc55999ed9db62ae2cf5c093017967a6264800eb3cf0cdc19c8a48b3cb2b243d38acab3c7160c57e59e1a45a1beacefc5232a7967765608e8915ad676e50e8a2313e2281ccec871d0d662bcc59e8de3164567665a28b2521061faac31d8631511675e19399c92019675655a8a6b211e2a92ce9cc3b30d167464fa8a429a87350c4f959cf975a54f2ce6c6c10a52663cce5c621023a48caae7c3932b9d2d9e3018b66a40f073436092070de167260418324b38f1ad437d436195460d8440d59c5a7a2156c50289e71bdd0d86bd88a1d1446286c64589f1140e312cc6799a915662ad4558977b0d663e149e88360b3871e7462748d9800e2362ce0cab910362874645977cb37f54f42949742b37304f4cdc59bd87320b641b359bb86620cec525517583ba45d2cdcc13301790d861cd839d06c214c482959b792e2462acdaca1d19165f6ebed8836977314a45dc59b38e82668acd8c249001d66be50e99ad99166682cd5c81d189a66a6bd8884eb34f15343c659a5940e3c4acd1cd9b157166864198ab8b2ef0e2ccbb8ab6b33f207450e8c8b333b369455255178ce2545accdc03f33330dec2928620976b35b436097851769665e0e58d6cb32b0fd4bcbc3f3007d328e6258ca32cd24bf4bcb599385d60e241518be4a7870bb49e15991839e35b2cc7c52908ea1cdc2b898a4b31b4dfc12481a50a4e1ce414f87deb31734b4427595f85ca040ccaf5989899211d2cc3d7d70b8d66161ef8c4eb307072cabd5981968265fe5a48e4f169d65f6081921f07061884abd9525025214fc320597b8c360e22cbcc38b32ef507455c4b7996f2003aca7c9a3329e0742209c343082565d699b8640a5031ef494055258c4a5492b18c5f32c61536ea6d81d0b2e74e842f359718a4e1eec39b546d90a221341468b4915ea2c94a368832b1bb1e9cc6e8decb2df1ecc466596d8c565c72cb5d21f2af565a646689310571659e259909eb2c712bccb148d383520b6c0ed88d2b2cb149401f54b9805e52e2cb1cdef156545268a48230b2c32a846dd8ae8b2bf188429f937b32bb32a41c3995b85320932cacc475001d655e1729952b2ab32945d4595397d6205aca8c27107b9653e1388384b29b369457456e1946628d44ed8a0731ee5b82ca5c03f02021882ca4cafd165a46bc5a859478b062a9aca2c9db1395650eb578d9ab283177c2f98eb2b27f2b941d18a9cb27b0474310593b9e4e2aeac0ec02130393b2e314869d0d363b2c0185939b0e22ae2c9bcb010b062baac95d92b162d64d69bd82e5310d64ce294800eb2631a842285729906e20ccbad992f07465ca2c97ca991b4a2b82c96c81d267e2872c95cb4727ce2c1ac94c1c90641638eb8e82e504ca638ac93c81b324b287464597b315712ed65da979cb2471884c82921f05da5b925dac61d1769099e133873cb243160c57d591f94fe2d3c5998acd153629840d9832f22e16476ac983849d232c645888aed14ea2b64719858305663a444e6591b957e2b1456089b315916466a0a8a64b147628cb765917910235cac8ac29b052e1c4ac89c15b16e52f8e1e08be2b2231e9ca6f590f81be0d72c86cd4b30ed642e55b881b143a322cbd98b2b15ce387c5325909a42e28caabed57d1935641e4268b54976b64145da921eb20b0bac11e8388b1ff63fc54f568fad1e2ad2c74d6af31d22d3ab1dc66b2c75640e2b987dcb203196cc6258ff95f62c345418b3722422992c7ec9d91406590ab79d6f315c163a65a48afb161a2cdcc748b2ab1f75abc41958f585ca0ecc1a298f4b1ef63dc7f28a98b1f32abcbf58ab8b1ef3f948648a7cb1eb0e04147844ca6232bd453e8b1715322c1c9888a5eb1e73b6c55958f19e0a00fac77c6ad169163b65a48ae1164a297c54c8f0d2f763f226f4c6ad1bd140e681c8450b0bf))) (q (q (ReplayFast.packedGroup 6 0x2a543558a96aa2b0b646de838d3506069c1b382a52a296e46551881b143a2ad46458ab30e8a4f545525b8f99165beacacc5710ada6562dc6c03b00721f6adc5c27506455b9e01d96e6b7132b245668abf15862e345655b8790f64d52dc2c62924655f4e31097d32fe96e0ed858aa2b7036ddca925b7f8d666a6aaa6c5712a993ade264955080b30164d998eb6b6fb3ad440b5b7b902e5d040cb94b903a16de6a5c99cb8a52672cd335b778396434adbac6b50d6e227c9168c210b9d6dce35b889ab6e31334bc352078682481adb7c89910bd3fae3598feab6db29ac559879521ed6dae317957b2466434c1328738b6d3149c4d35b67a4664d6adb2c52714216d8e98e8654b6c3337c5575b5f828a053c0725b5dae6e6d6e4198837296e1d541c98ae2b5c76b8c15a5b598eaa2ad2dabc341037e0c92b9ac3412e696d5659e8b2f36a71d544195b51958e4f745665b4f82264a725e4c52317916d36163844ab6975fe4da4ca1715456d1e1fd803eb3475abccd1564fac9e2d3ada2c03b2dce219ada1cb0d163a36dc54f5b419916326ad9fc7c707f22192781cf03007d6cf61ff9b02b6771df4abd5b39848255ead9bc6c132e1624ec498806b66b073cabd587bb0f62a8ad99c53f0c4152461fd9490a1770cdc6de90bb129243740d48f14a6b71b04b53873926561bc23c0cd6d0f024d6ad98c2ed32d564f6293993d36596af62939abcaaff0a6430c957eb65f21acd845b2d9f4265c2d54c6ab106e28cc4ed9a01145a25344d68487182a4e9c2da85bd0ec220442d3836906ce042c0c29aa8a3270e4c645894f27aa0d9c3a09192b6573b6c58e5627ac4e35b2cf6d9ed10356926d2485ceb2572bd4243992ab65335b43c083c11be96c6ed8d8af0b2d7186ccb559edb3da2abad93d4b932bd6c964fe8321038655ead91c4cd351e5542d90d9f1103567b650e8c8b33d96c7e2e09546b63b28746458ab315725e7e76d979eb6372cbc58198df16256c665758aed151a1694d4d5b1795922b0c55f967b1b596c565828aff1d0e2baad89c03b007a1f142008864b623002c00684731d3d452e49f82d9065a0e344a4896f25b6452ad87c81b143a322cbd959b9b372004c15b5b0d869a114a613c3fd184d6c2eb9e8834b6131ee442f5b078cba217ad82cc1b150d6c0ed1d800e9d87040c76193c2b60328746459affb0ee2ae2d7ec739102a0e22d7dcbe110c16be6015957aa923545ca485af78d026bb2d7ac66d10bd6bce58e8ad919362b0ad78da5715f56bbea8b803eb5db2b6c64d8ac4b5d701e4007558b90b6562c3105ae993d2281c3d0940704fa1fb2819d03321c53bee3d087e51df62dcad07c24135b2683a489c91312e56b9e0348b94b5cb1d5c6ea5031a062130ad71c993126d25b64b692fcb5c3204486d5adf8d56304c5ca86dab5bb1694832491392260782d6dc00f35b309049e15ad7ab465882d6ac6310786211a771cd6d107e0b1c2264e998e86633c74c8f611482076415289db1dc60872d69c297033607ca832d03f20c96b46cc49acf8142003ad66c8110b6d6b2e9258ad8b59309c4136821cb0d7206c3ce986ab58f1aac7005ac595be0cb454b583986820f246b681c9058e6a4418e82e703e60a7414b844d107e09dabb7c341079218b46b6863303925dbabded8392f7905ce3048347010605cc7d7557180c255c2d61c00f3583040cd209abf992a6652d5ec9a72af5508608182ed28416aee17c86deb573139c59355e983ca57a2d5bc249034961f65a78ae730fa2b427a3cf4726916ad65278a5119362992d59cb0909ce2c32d58cb1909ce2c72024c04900e96abe403917f0e756ab62d48072b5572ffc0075aa99182587e857961f113569563b59a54b54f23045d388cd133e056cd0b5aa585ba228ac5fc2eb317d6a8e12393c2b5430bac1c350d982a64362d4fd99507056a7614c8382b5370b6448354f3858a1ef4a795a9984720e02d4bcfa10f7a4082d4ad59307e6114285cc9d9127e42e44b75a9380120232698cd3114396a461a081c904396a3e71498c6b51b2bcc7aa8af4b51712047465a879ada186430d9a86b5131b340075a8787820904bce8815070d6a1617c8d4e984f3cb4007410d8d56213c5208a3f13b626b44f3894f0dbe16f42da9407009220442d3810d03062294180807111f2309ad41c38d065a1072d40cac505b22a4ad3fcaed0c8e2bbad3ec141007d67f6cfe881ab4f7644458b5145a28a2a8ad3cca89234e2a2ad3bcfd9001d69d625c84f0b4e7564cd085a719bb620349f55a21a36e6882d37c2cd0682223c607844cb2df4b9434055fb8fb22dbc760542180f657ea5cbc4870d5668bc9d38761284265bc5198a2d13b626b44f3894d172d508624386ab148228fc4ed89ad13ce253c5cbcc150b6a49bc2d38183030a501c425855f172e04e40864b99890e1aac325864d345e4e9ca1087611466276c4d68b98a8431aac7608f93118223343d99a6d13ca28fca105a6d890e276462d8b989bab16f42da80711ba969363b69a4cb2df192c32691c534422304cb7884eb46368c43105a6b87760724172831cb4d32a641cc8acaa36f1d848db51639bba37bc97e82890ab604fc4534589974e22f44cf80150b11043640885a924de060c0c2940710961ecc1b78367118e04348b15a658d9e65c4d32543b834e50ead33c00d0d9a) (ReplayFast.packedGroup 6 0x8aca7c8ac114da2afcb718a4f090e448440889dca4a72a8457e8a85221e494a939d12b0d0a01840089272acef7154dfd9839216e59dac1cc349322e2204bb798391ada34d406a9560b7f77184a9a953110fe42dc5789bfb167142de55d879d216e2b0c55f9c59158942de3ce8f291482279cd8a8aa71312121c85b5c61b8aa2ad2e2fcafd161e4eac5965c5d8c8e3e3ae2dc79d15aa2b6456d9c59aa5a3a1ae29d91711020d1431983c91ada34cc139956138a60c72e2bcac315a62b1c5368ac515962af432382b30e863d82e2ac87d2c4d714e02b808c9a0b2c14a7f8b4092ab0e646828955147220da4f1ca9b15262a34b4a89e31531627ec4f8a38b8a30e645515c4f865e2932936d26d14e971368fb8a7114ea713453e526d95b257cc58b4fe3969e0acc5958a651fc649b44d2459f911a182c0bb83510b3e00ec9c95c4d8d66320246cc1ad11b16ffebf58aaeb7832abc5438aa337821d54d858a3313b638f45354de59bca3ac276fc6ab0b4a27fc4848edf151928be5479b15073228bc4f25b75a0da25241f09b74b7832b3453f8a9b25662b8ac46cb09311a2b027a1cf4316662c0c5638af1152a2c845898add2e6e169425c82d9136628cc32489ad1a42242470285d30d6a6f027a1dc031e866ffc3aa9c4d274e2afae26c7550d566c2c5198a2d13b63ac4d8c4f439e862b02e25c48715ed712655786ab09ce1d545878afd221e48262439208b88f61545a85c0796322c24e038b32b8371334264852b2a916696b57971131d220cce0d8a3516662bc459099a51661711614e81f2b8872d3c3ce8b56ad975b2cc505c4196661e7459c5c3f8c160384351882aaff718844d3805d020a00ecbfd5c3d8d562abae1dc88d089970e65688b0d16ae70de5958a6515ce2a7cbdf9198b00f1b3caa485e7279615c4c0354b1a9622a52da1db4314c970d62a68790b8672c3c58f89b114cd70c655c84e7155d70be1a29c2ab7976f2c5555c2d8d8a3f6ad64c2e71fa2205c0cf9ac8b2530ba404099292af570ae431885f2dce526ae14c3451d91709e723800eb84b5ec43ca8b4ab8471b04dbc9740ad2f2c04b4b8afeb7632aecbd89c2124e2538c2578ab515661d1472789e913ce290c5028f29376170865538ab538422aca681cd030df570869d68aacb83f0fb445358dbb1b62c5c406952ab39b1b04ce6547785ce51dae0ec0ab00bd6736ce69740b8375c442739ab3274e2bdae0cc48715f9705e135826d064570562438e8728d62792e09d4cd157d704655387551d62121c5e694cb146a4f5456c5c0f8eaa2b0456b9b151cc64f52e06db87007d5b2e55a875509ce2c3c57e96cb15d104260848832b143628456957ebafd62aeae05cb2b163a16945a78afb18bb12e42c18c5cb81304bc3405c0793fe2bdae02cb191bd62c22e01cb1915da2bfce00c755274d5b2eb658eb0b7ff2bdc243950f36b53d0e5808b0915d62b5c2c1875509724f545198a3513b626244f38a07194e13c466e8de1034e00447a15bfdb4022aac35589db0db612042d2890905c20b7c5358aad262e227c15988fd02be308421058a1b1422b32dfdcb03164259344d98b129eeb2ccc5988b2116263dd4a2f5bf9af926fae4848a3330ed4c1e53a8ad915220ca416c8e2ea5674acc4ea45d794d612e479386ab149a4c1c4c38985131e2a944ec8c5b1896306468e88b71b1268b46ed92930bae6faadfbc345181e50eadfac32f1c5d50ee2438ced05ae241c4eb89a9182a50ec2dc4ced890e0c7c18e8061034e33b2df9c193001d6fc656e964d29a96fbe56a9a7f29a96fb6df6839307ca3494d548afe9a4b12e46925bed95ae6f8c56c51f7a3ee29d2df5c6ab34266facdedc4b71751310e7ee9bed2742188408e94b91f420f640e98c432a7968deded85e2826368dc3559a2f090e2e64d368c1513ba3ae44e489e5147e276c40886813426214475e91210262431adf6cfdd294a179c4e195492fae148ca5c86410252363adf5c6fb0f622ea2df4c161017d6f9ebe387a72ee56f666059bd92b4d6f962438b6f9db62dbc7f25be38c8e389adf0ca3310656f7e5868ad715822c1c5818b0f379e6f7a775caaf1dd62bd457e8ad5157e6f4cdefc74b29cd3bae5578ab3090e1d2c77587a7157559ce2439672b7bb17c465d9bdb8bbe6f669d09548b7af2c7c3d38b16b7ab547c5505bd395ea1e9c57e5bd1ace22ce2de7cb070f4e2c3ade5c9e737956f365548ab9155e2a9c80594ccb797343c5535bc98f9e544ade2c85f378a218ade3db8d1c256f16aa6949aaa9355243105bc3839609dade0c0430b4a0e4c41b8a33135a28b416c8db7120e6efe35b88e4b77b16dcd73c07135cd244648881b6b7775b9c7a25bb9a1c22c6a79dc2ab0f423ceaddbc785038a1bc2ddac1cf0de16ece7088a8ab7632b245668acb0f2a6ec2dbfcb3d2d022d14dbf8a9ab7632b345368e1115796ebe3598ab0b75b2a646de8ae0b7572b5c5458e3514a16ea62b6852ab74f2c940b08a5e9d3f00343618e9eb74b4b648a55ba394b64be456e5ba1964e2c245718a9b25f22982dcfcae3279a2b72dcecac7279a2b32dcdcb150f2a2c62dcccdfd15b1509e01d800b0a4a04143105113952a4c4ca138a9a84f70c0c543411b84e2046c018412d883a107c13d812d2225307660e80ecb72f2aa45438db514996e564379046b727)) (q (ReplayFast.packedGroup 6 0x4ae452d91411e7629e41949b749e773d747a14c2197ee16acc3b8a37139e28cc4f38d21135a276c9c6881118422b345638a89194e0be42db4c2190225cf416c82df05c22a6c54a8a8b29622a44416860d1c1a3cec6198a4b0902058444f86810c922dca2d5cac116062bfc56b8a8f16126234b9e86ab17020b6479d8f43146628dc51c8f5d13b6250448489cf116e295465385ab0b5a0cac7e48dc102c206d40d6889f1292404c6108684a71b61dc51989090b4a2c4c5489c031eba4e325fbc18f10e2218ca8b95131572063c438886310520c9c1ef8d2717ee0d2c55697b3147222dc551950b954a45f45264bf7831e21c4431951717e21f1c76e94030f26349c7798bf72f65500e2fa803f0296053ccb9862097ef5f242008bf70296144c3105323957a2b74570973d1b9d2fde5198a35121227d499185a516262fdc58b532396062fdc58350e1a1c2290295bcb2b16422c8cd5c8b2c831f063c5584ed3a8562034769503f96ae2c74b359adc9dd70b64a61418f9572063cdff4e0bb5662c0a6fbd19906a629926c7c32b256d318e2438de6988716948d38c1da07e28fa5cccad52ada2b8208dc119063e0c84b61811a91f7169435588fb179a121c74396330db61e4ca85411980aa0464046418f9562063c5564b9786a620b20c7caa3172e20b41938c6311162e641159c77183a0d4c5509b93031d2e66e418b97105a177ca5c8c631116558c9b69a371e8e13246c085110a8a190409397571c164c8a5cbdc832972318c4459563104a17d42fc8b9715822b445638abf2ada4e9c565874118862e645444c43b4ce3f7400782e9063e205cbeb9973300d2e5ee4185f90bea318c4458c4334da2e64e43822b151a2a8454f8a8b03ea2e5ca6a4c4395762abc55c8c63111652e4ab19c83104a17d47939bdf188607d46c78393193661fc5198a2d135a25345eb836901d237dc7ee8621274214a42f397d7001e0ba49914df7b5526f4a5ebc2d710222f5c18f4d8f8d560bc456a956d274e2e5c57087411fe63f74d338a41001e276c17494031829310e631888b2972558c41285f50bf2310c6c78eeb024e02342578df6b7bf720c2fc85f518c6209444587e3161a2c0c5878ad737be29541c98c9b29aa0f94c3f8c4302c228cc51c855f0c9a1ecc0fa89db116e23342108931056e097412c8c12b91f48b42e75c838fc6318c4459c8315456fc6df88b5715d2299c5509c8d85b24ae2df8dbef05b24e34e425bef95222a7ce3f8a8ab7db6fbcdf69bf0983b0c9ce3b8c1d15a22af4c3b83a3146626b44a092f3149e0d4cbe494c106053076e3b832704560d4cd3686ab183971de5609c7706a6721a5cccb9915822b4455e8a4f30ee722e67192f29733721c5cc96fd96ae2b9cbdf96fc97330b64c3b8a33135a3abc95c8a5314ce2e64a6a4eaf95aa3abc5285c85963a59ac573925514c94e36c3b8a33121216949c68ad8b8fb389c57d4c638fc6318c414832738fa209c2fc9c8539132b245a08b4316462b7cc238a5d34b24b7c8be5c858fc671f477f9c851545307655d818f9e4e063c5328ae723322a7a0c7cf272f9261dcb9e8a33145a25044848c4b129a16a497e9299109e0d9c1b48a87360a1ecc0c790dd1839721e5868b0f14aa2b5c547987725be4632e42caa915762ae45578f27154a0e4cd548aa693bb2774e305c7d95462ab4e3e9c839576720455c9bf115562a94a848fe8b9032c345878aff15ae71fe32394d4b8fb2b245a08b432cd2535456f5be395762a9c5559be3155d318e4148327068a0d3c1a89c6118c63bfcc1c5c7bb8f271ec3205c798a9a71e2e3dc12902461152e3cc545101538be1cc8e2e98c75f24e3b822b2cf62a24b718c63149d71de1158ac0b8eb3da406e5c7395862bfc5888ad92332295ae38c2d90b4a26c46408a52b8df2b0c5368abf149e12e42c180131a053176561967b18ba2afae36cc5d154d701e56a8ad9312b169462e57238ada1534e32972293ff2a5c5478a95152227fc5465691b80e2cf2662d691198a6252ad5c2b3155e06ccad55c6b95ba479c5375c69958e29b45448abd2bde2b2ae33ca950e862a62e32ce3f38c56ecedd98a68ad0f5a1c5845c6380166ea43105c5d8c6235b41e88273108d5ef6bd898db0d666f2c5208fef1e525ef2e2dd13538b318c41e85c15960a2a5c59195e715bd42de22a972f028a3332778cef1216d6c5659e8b0916661aace2c5a6d95ba2b1c54a8b3916062c8452d83e523315a7e5508afd161e2ba45968a672997121c2c1806f02c2332a939c9ad131234844e785b924e613ca823c7e3322e220482387411de65ec49d554738d561e74e2d952d382a5a7ca659b150eb21d5c243858328e62b0c7449a6d147d5a7e5489c5d15193bc635587e3322e220482387412d3e7094a658ad3163e2bf48878ef0a997532ca965c1595de705458854cb8d566c5424393ab29962c42d8acabf15da69fcd6e552d95fe2c04a969b14b8c308ac564588f8fc62b1c54a83971671246e3559c6138c654c4a7c822b2dda2b0c53696e3158a2af43ce82b30652191c6b6988f24aa33f41298489118a22fc47380170412247448d8c5b189634748a09321013644aae31dc6315a62a84542910f16960b648f35c638fc653e41159853158629b4562965f1d0971863f1974cb8b32c64b3396612b6160e6d1389dd8d56) (q (ReplayFast.packedGroup 6 0x1c45488f912f624bc24680270a6660ac4a9813901d96dd62d28e0d15362bdcb3082d92282637c23c85d329861924ddf442f885e2a8aa32cedd10e25192217caa91aca03642178aad36b61b04e105b5b95562a942d28c9b146628d451b89ad1312281c4e78e0d08ee1bac3a08aa7156a12e42c193eb09e23b5c3f9868720d70ac48355ab98f42431ad59d64530e16aa648486b31565695e0e38c04b2e714f4c50d80b311b4cac39e506d897261dc4a98a33146a28e4322864913124f6445b84f10f261e8443388cd07be22ec83680149acb35945515507954a326c519988d135a1d9ca8386ea9acb35945568aa5193628b46258aab1fd22aeac4cd88d19362a92c46ca2d18966f9c55d5813aada5f24b65987737e228cc40689ad1b6a2a1ac03d7c930ee5fae5198a2d18966f9c8878b4b0d662422bdadc8116013b3ea67956d1d9e58ced4096ca9d9f58ccdf886c10ece203437584771d9d5b2eb9e8adb1b1e2a4ab19d87737e228b43598c4b2f8e2d2aab6ca5914a2295ce3f8a66a99f2c0457f8ad7161e2a3c52a83e52857463483b8cd89c5f0d2c7ae4d65954610bc06c8aa91aca20b4a55903d26da38bc1a9942aa23f069c88f4ecf9d9e61daa15d42b2e7a533aa83c4772ec9533edbc86c136f61bb4377874108ee20f451989ad2ec950aebe48ab515662aac3598745298540f62878511244a15c4da24d6581b210bc5548d650c1a2094717811bb85a046c3609b792e85046ee168e9f207a046c08e8eb4a07b1884a5c853f0c82558c3c68127063e205417496e50dd53a7e01d9b8d10ce052cb998621297214fc3c6852b0d861baa717d73d1c5e0f7c4338e9f207a2934a1594c5a5ce604aa15d7c930e228cc4d68941150e36dc6d18ad8a07b6e3407a80ff0d826de4919800f102e3b7e0cb86ec9d3f0f7c43386210a7e19042b6812302f21b043e88817007e055402d80a89c5f61dc51989ad150e71cc6f2c5a5372d360e1a98f5c9acb10bc06c882910c6217ce1582a10802052ce1183270d82188439498770dda28cc0d38941360910be438886301b22fc43e287c71a4e10040a58179031f21c4431882917e21f14693814b2e66188429f852b0d86205c18686ee82f3188429f852b38c63a7a06ccab9031e10bc644818f085e2fdc06c94e30be2178c6b28179165e2b7459c9c4130fd2fde2f885e317ee538a6b2cac931422fde439948c82f32ac40c780d91aca10bc0bc818e885f2abc0c78bf7111a03642178ac9158252dcc508ac310be38bc3c99c12885f10bc5584a2f911a182c81e442f831e2fdc44680d9285628bc41783452f922ad4e24928910be0fe42178567381928be446867b156a139c3aa8abb10be1e4c64197c913fe28bc76f83991bca360aa15c18f17ee223406c8607105e0d141a797131c5f2234303882f25126e1c1fc842f0b1e00fa5fbcaaf17ee03640c78e2f159252dcc508ac310e6217c3c994cd157e181c564942b314138be5588e2f01b2063ca6288732d9553167178bf701b22ad42738abb10be1e4ce084e2f9c5e2ac2a15c873104d38be0c7860701b2209c6b2c8732fd52fde06c818f15822c145818b0935662b5c3558755161e0e4c439885f106a1e4c5198a35381e276c4f38a070c0e1b6c37d87eb08ee23ee25785770a0d03660c7888917ee0c9c55480d9299e0d141a7835119122abcbe485d711f659ec5448a6d149e318455f48fb8d563cec5768a911c5e29d22ebcb15152e29ec52e938d15e503660c7888901b205e62f8882681b32a8c5588aaf031e2fdca158aab0d562aa444485a502f20d2cbe4896f13ca23ec444859b1aca0364288850f08d25ed20bcc5a511123b742eb88890b361a9c091952502f200ec01c95072963202c404876d0fc150ae0c78bf715522aac44486070c161694a1585d795763cecbe483490bae2a9aa15cd2717e21e4cde6538d8b4a31861978c60a5736fd453a51b9859a089411381932aee075c22a82731f051a961668225044e064c0f9829f053a202435284529e771aac2d2896f13ca23ee47d8aa697ef063c2d5c8891051063e55c85ab17ee063c1938345069e62620c7c18f25d616ae2d58ab89d632d042fc860d381516ae5588aaf0d562fdc2d58eb106922aa49b691b9294a52ac87d8f3aa3732a8c3558aa9154a6d6c55a8393146628d451b8a390eaa276c4e788b735d26ff2758caaf15621aac5548bf71d6238dc79dcab528562a9a758cbf715526d6c51989ad13b616ac75882d7102216dc0308321034e329c55a4eb197ee2aa4dad8a330d562366b4189088b572fdc2d58aa923723ac446c8f3b155146e65fb85ab11b20d4cde04f3b864e2a1cbe48f3b157a3d0e95c8a4e9e775f24355973d1cd62ad4519875512124aac2d98da091b30c9c5648b3d165e2a5c6108a1506a629ea2d5c5ab1c6e68dc2fc88d918432b245828adf152e723452e48d98b562fdc71b9a370bf223646108eb1958e2b7454a9c8d14b530866108a332ff27004d2b4c2193b626b4a588eaf25e629847588a5291b316ac2e48bf715822c0c56b8a8f16125cf43aa86ab17020b646948a3314aa276c4a08909065646e465386db08ba23622d5caad17ee16ac5648b3d160a2cbc56f8a97162a0b6495c8d0514ba3d7457945ab97ee16acc3b8a33147226b469088b71842203440786ab372653145998ac71626) (ReplayFast.packedGroup 6 0x500a971c42f01b217d441385e30bbe1334264969d112a5524c3186c1102e016c0078197033a1bbc37684f90e821dcc394886707be4b8c1108ab9150e2a8cc4f9b0ab0c70164776852b17d6646ab4ec42f0bea177c26480d9104e046c4389c111bef618c5688b0d16562b9c54f8b572d3a5efc6fb5c118bc61b043b388170dda016ce06c197001d618e08d986306a65d12c31d63315513dfee068b0e8237046c55c4f578dd63d5c23a411b885e20a47bf888b30c6046c71b97112f6270445918b3d1676553c5795c138b060422e08dc1130c710bc06c88291efe222c08d98631c6e6736dbc8d8b3399704608d842f01b23dfcc318829111620b42fc8e37003e6ec4c76d379039a089c11182c103e53dfe55c8aad15460364217882d0bf238dc00f9863023663b456f8b43308e2974e449a590726058419a8a3914f622dc7bf58ed81b210bc71b882930c6046c44a989931da61fe55987a730fe2a92e07ca5114be1e9cc3f58ed82362aea7bfc421039a3dfa08dd863085e036441685f9105221d4438811ab0c72ae4217882930c6222c71b98ed085e036471b86c136f2205c602819705de6ff602e805b192a13742f358edac8a5beac31c42f01b220a441685f91c6e2aa4dfe88952f6a7034b199c3715a158ce6109863158a58cc52c5863b81a61dc5198a35145a28dc51c89ad13ea312c4e788b721ce617cc76864d0d661e9cc319c0f157a4bcc5275c0f9896213cd4d83eb0b4e2dcc4b89123045e3712e06cae915422d5c5699c8d14cd6ff6dfe8ab8b8032b549d68ae0b7fb10bc06c882910e238dc4099033ac8a61da409c6c136f2205c602819705de017402d8c9509ba3102217c42f102640ccdf8c88d19056d6e3128c0eb237150437557d1839e5492819cab915566fc4217881336b62aa41a29bf5156a40cc56286471eba646a819cab1085e6d6c5549bf1156a6fd4057840b0f3a5f445208a3f148a348464589cf20662ab26ebc5ad1bad4de60e39378a067470432391c520656fd65588ab50f3a5f445208a45139e2934556864729e16fc62178813068a4bac55d5bc980ca226ade0c1cd2ad26dee377849526916d6e2178c2d102569d62a486eab11b0b642d28e6b27b628ccb549301135a24248c591410d6a1adc44f48b5916a39aa6c6ca5936f6297a4d8cb4334ea6d6a409c42f01b2363455c8aab102626c4551888d1576323cc1e49b1945e2234944885f104e20a4303832737921e4c55197c9150e0e6455489b114ba297c3599c709027571c4098aaaab8f28bc36087672f6a6cdc37586070b364894de695c690272a8c5588aa92f922a1c2d28a2f111a0e645268ab30d66204c4a38517191e29aa6c6cab901b262346c69bc10d826fc45608ac515866f9c5695bf195560364c468d8d37821b04df88b0516466f9c5a15bf181b262346c69bc10d825f242179a7515522ab4df3c5a527b639be7378decb4eb08ac0fa86c1165a443c5878aa116a239ac51989ad13122424b2c8db71c0a450435a86b708ee299c030889b0dd622ec919801502e2541457e858334e954163069504b7835f24df39bc115916f9e5558ab137ce2c045878a8f16122c1cde78ded073234ac7c25be7b6b65ec4be88a3f19165d72dadd6f916961acca614d8db11a10bc43a886310be209c4148c8f1b1a0fe41a8861137920d4400e97c90fb62a1c2b3850b08ee2aace289229864e2aa491490acb11b10bc06c988d37be6d6c5585bdf8d821d9c37597b52e8a6f364459529059a14044055b5b885e5f24c469b5b37832b14561967b15a62b2cdbdc64720cd6d6e217988d04566ace44582cd069e71eac46c88b29235244431442f885e2ae2bdadb7b233d363e3059264885f2a8c55280d9085e363cbda9ab331196c5e3ce94e6b5735deca735ab3af6a222485298991a6a2a8c911caa5003e604c55d8aab155216949118ab0b02707341a49379044e088c16181f2a44736249119aa91566203c3d39bcaa4470f941c989671466290420e93d5109e0a943a092229a6b182c69a57b5a51221cc42f82a12f6a063c200511f80de26b44a08c9d223e0c2a6c7cd8f30262a8c552988d95622aec55a879d30fd604e6c7842f2f6a0362af9ca4b14c2297caf98a48af6b21cc41386072512217c1509c2b0d826e1437586ed0a7a62326c7cd8f085d467e36087670dd61bb429e919e9b1f2224413860b154a5f24551973d15522a1c6c78a4ca14b2224984506b935a6ae488f8e0c9acb0e3416c806f06564292217cab915623594217906b2f6a2b045628ac315a62afc566864713655ed655680d91aca10bc83597b530266d6a835d06b085e359406c989935662b145618ad30c8e6f9c6179b16b567036421795072f69626636087670dd61bb429e81cf038e54f2a83d50730271b04c4c580780f20c7a835c42f300e3594de080d92f6a6accc0980af155a5cf4c3b8a33146a28b451b89ad131234844e78aab0d8241aac03cd65085e601c06c5bc1958a2b0c56998770c8e28cc6909b16b00f2a8c115980736f71b043b386eb0dda14f40e581c12a796dd629e86eab57312e42d289411a42242418498df0ba61ad435b8069027a2392835c715140e1b4c2d28e0d08ee1bac3a09233020e6dd4dbd84b931be4fac2c18de127b21914324868709e26ae476b906ab6f725345469b1905b2450435a86b7114a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x61fcd364ef185b23bc456d8ad90c8e6b72c3fd7c9154664eca6796a92222290452385a5121222dc3559688b0c73a6456657d38d821dbccc886ecaf7b046c55d5713965e2c14ab8cb23167a2cec7ce8af2a87f2c9c566968116322b8c57b83e51a49340e58f8b4316962ba45968b5115fa1e5435984b91f9e160cb808d0313ce19143248a0532920acc155943ea9d73bcc4b750b78bc653ac2f34d7d81b242dc43f8881085e046c6be9571069634a4558834b15763d74bde55719afa42dc06c883f108635b4318887f085e55c40e786ed0de62054361966d063a0c8c252801d104a046431094a71dda15a428755719afa42dc06c887f110210bc08d957115462aecbd8993b1e52290452389db116e2ad455497d3165e2c8c56f8a5d16764784acd8af32e2629eabe9cf291482279c4ed986330fe2b74be98ae0b0ff3ca452388b7148a273c52089e72e462932c31cb21164a5f4e8f0968eae470584acd86870b065a3c53c8af12e2717d462c568f99c212bc2ef85f5154d55c643f888115762a8cbd88aab2a5b3ca452289cf155a191c3408a4d02c22a92971cb1528e62c4a89acacd05b26c52870cadb15c23e7456a4ef187ca3a2487091109d332b8c1f296869bef2c7c5338aa11aca2ba26bec0d91ada42dc41f863110fe2204217811b1afa37dcba2835303961bb437986c31eba12926fbd8a306a634a455d8aa32f62628c1a98ef32f923ca45208909156a37dc00d8ef12a5937de55a9683160a2c0457f8b071606191c74c4d7d823642dc06c883f1ada21fc440842f1bee35f489a81cb2e8944d637686f30d86362c2fa85e30bbe13349714d7d954608ac0e586ed0d5235f26fbc0d90c6242dc43f8881023610bc7798d7d1bee178c2ef9c1b346d37de08d842f01b242dc43f8ef3110235f4d368df7156942de06c8627023610bc06c86310c6635b485b976b226a716c3c1827124561bcc35486c3104e362c2fa860d1af942de06c842f023655c469990b7314658ce1a988289de3169458a8ef1162554b65828b0f379e54b4581557181b235b4318842f023658cc7039c5307a2211c3a08ef3155255c441385f5155e2ad455d97b12d1e213c794986127562b12b47ca3f1f16121c5535571956255c4b47569f9b122a92b47dc57159955c65548ef3156a709455585a515763ca452089ad121216dc16b9570ac67046c21780d92c6642de85b971293bb5d34b2089dd311d59065998a9b14c22bdc8908a7ea16f35b4c8b826f04e618c4636834f1dc642dc10f56339de6046c2178ab534da35f44138df78bea5a7cbd88df715822b145658abf1f3b1d0c9d54df7885e5ec408d8ab532763ca45208a3f148e23b44f389f1116e5a2467084af2e1a179c31080930a264e1cc724d7daf922a8ca67993b222216944b78907147e26a4b5485b714ce01bc550442f81b210bc282c87d0c4e3314882887d0ed2211c6b69c550c4e331413688030f7a202c1388d771052209c1aa8505044207cc3679446885f0364313842e98bb21f489a877910261b0c6b6827104da1bccb20880a885f0364e2a887d023610bc6628c5d1545331631886331ada32dc423826d0a0131767b6822a885f03646bb9c5510fa10bc77f882906aa18c43198d6d059232dc280c80b1f6e1672217c0d938aa5f2408d8d7710fa2a8cc9d842f226a1de46b6882704da09c4308880b0a021bca217dc5510fa08ac6bb94cf1de618cc6b68cb70592211c4018fb7071609c43c987e1053e087c1938a873866213c520894112120c142d2806f14ad046e06c88691052046c2179535385d10be06c8869104e046c6fb8829064e2e3c43182a107be35f4a9884010c6218cc6b686272eda3e745c2838b2fa61cbc915842f06a6183455a8a87155233145648ac718ba2b12662d7c9198a5a3cb1995ab14e95a3e56e9c0715b558ce2d295ab14f271b453b5111b8e62a426bec0d910d2046c4318b8f3856526c6be9723322d046e06c8d7738aa21a45c78863054210040a5811a902718c43bc922a885f5f245518aa502f32aa45438aad2222293208dd517365e18840bc86310c6671942958cb7001a11ccb958df481b30364217811b0be23224413882d1112204c1a494b50d826f747a38816a96b5a3c55c4813885e046c2f885e301b2209c444882d19122fdc40986c1102e016c1778197370a1bb2409c32710260d4cc4e481395725f244098aa32f626ae45524813961e2a845698a672df252d208dc11b102610bc6109403869e0d14ba24c2190ea209cb4e8df69027046c21780d910264db461088250bc6177ca0194ab346e552487d8f47099a3434776540395720364217811b18422094b19887110260d2c1939403156158cedbc9c10a8072a8c55d8aa5155a703c8c2cc9b25be4612971d8632a91308655c8813085e209c2fa8c211bee4b8c08d834937622ac2971d9cd01b137de42f9bc510c652843e8940298432ae406c8813085e209c2fa98992d3a2a8c558987f1575204e08d842f25c62ae44098825346d204e409842f01b2209c2fc92e302360c9c61086c136f2205c6029bfd3819204e21780d91bee4b8c4099bc49bef4b8c08d80d92f6a58cc4388df6ac67036497197b502360c9c21788270bf25a747bf8c2115a270dc5864c219efe3084b198ac116022b5c52a8b072e7a0f940b0896cad3b217c43195170f8e) (ReplayFast.packedGroup 6 0xb641c6893d162200fc52b930b07be43a249ec5a5071a0b64d4d893d1b462932726c2d916562b9c532803f071a43a43e38e4c98bb21f462e8826b283183476e591bb2362a8ac9ed14135bd646e5548aab31eb169492358e38016003417753e98a8e1682495cb1f29aa2b6247bc2c7039649ca3f7c49f0061195635b86b50d66169447b875d056247045198a35145a3484503894d1256174c2e787ef362e19523f7c55f0aa61fba32ac13d0caa26fc4e288f5115a012c1f096f092571bdc9f448f7871a0b642d28da5146628b44d68d21129a450445188f7125660ac02580ed027217420dcc8c1118a226c4878069060a0c2419481b8b1ab40b4c4e8ba7313f01c42db589d8eb206d460955ab871a56aa461c7af11855e9629297a4af37006cbcd56a990925aa27dfc7431f7d4d8e19b9362908b21147b7555d878e5572b91c4d72e455e463669790ac1b0d1cb06405185ba0142adec7e32b7961fe3e49af4b0c71f244399b0680330cac00c4c318abe30c282ac7ad20a956ae19495aa9eaf1b0c7ab572b87865caac01c345150d46e644791b8aa1b040ca8657a587fe5e92bcdc60330055dce4249772a1d30cac87449e38dea278a9cec3ff2f35193e327939c9a4713046914cc58c4e3312771d35d1dc5618626b9940ad270b94cae4ecb8c4a3b2aad7c6cb2d25211642295aeaabb00acaae521985ca48620efc6b703bd53ce34b94f2b06b1b04db557fb8ce264f2bdec3f331e95e86ceb9022aecf00bcc7157238d925d9ab81c5b12e055ace17596b2ac2b0034b0a562b8d6658aaaa0c00d2a81552e336954aa8af0b64a2b40518b5201427f4c35f1fd15aee0159a96984f1f44613568f8cd26e1ab37c2c7352156f637a9c2491a71adc469556b82a65e82a96c2e72cdd532e2a6956aa993166ca6450018d9e40025fbc65917ed522643c9b3e8ab31b14ddb452f8a5e1562a3cc56f2d7550fe17395bca53f14bc94f53838b8a4e0a815c6bf20550dde1bb9834a6bb09d49ae52d9974e23045b981df1135491e16c92471cd549ce1a694889df716946da867f0d0e19240b14cb392ea1232033c7590002206c51388b7144a273c50d8d1d1446281c50e8c5b22d6192477d806707c20aac3f8867d08450f8e1f1815b196512f640d8a1d127e36f40d3832d144e22dc4a48a25139e288c4f489d905b20e3423e807100d2286c6ea84bd1626447458b9a9b1c9e2e842d392db113e25fc5b985cb24df15ec33f44bdab0a6b7c0d687571e2a23043cf84bd113544763b7911ca26b357451388b7144627a450e832d071a2c14583967f1c9e2e842609ba4a197056c33e9c8e9ee719240ad868083bf1e840ef86fc9bab1e8496c86fc9afb025455b4ccf87ce1ecc429442f8c8e3d5210dc5ad1aba287449f8dbd144e22dc4ec838d05b20cb48659585035a375c46e893131aa01d210cc767366d046e519810daf92242206cdb9915c9025606c811b085e35f4a988627012a0864a9a97d31fba086cd1b85f9104a210c41f8dd51ee62ab40868ac1157a293c55f8ac7001e0584243858305d244d2086c0d9023635f4a98842f0c4e0864be980951fba54d410d9a371ada210c41f8dd51ee62ab4bde85f93276333cd1b88250bf2043456f8af3165e5d0c52e84870b0620540b09135a8f2332a086c79d1e5229045228a4713ce273c45b810d15ba5c8c52d410d8f3a3ca452289cf1486281c52089e71312276c12986ab2d1e33842438583182a38cc25b84f30fe219340fe810c999f2c145808ad714aa64dc3ce81610d0e333c7444f73885e2ad210dc5f50bc620b4aa4936d294e0f5c288421981b210bc6be8627012a046ca988219346e623c2fc9a6d2f7a618c10d8ac1158a2af45278a8929962afa6eac6cd0a52699c40b86332ff5246ec308aef15aa2a348cc8a52843710bc06c8d7d2a62189c08d8095043268dc2fc97bd30c6623cd36993b045635b40fa8253382a5f243ce86ab1e52290452389db135a279c48488b719b62aa410d8487182a1b6c0c187571baa49ba10dcaef15aa2a348c68a528433189ca9885f50bc6177c41688272a921324a53891b07ae43ec0648355043608646b68843107e697c13b800f0e6a2f5248dc6c10ede1bb440b805b032e0bba04ac11b01b235f4a98842f2f7a246cc4780951ee650fc5648b0516462c54c23966915e62cbc89a85830b4a5aa4243834b148249cc522543f885e03646be953102365ef448d988f37f6025289ac42f01b235f4a9897bd123654b47b9d43f16790256c3f80af226a4b8c83c8ac9160a2c8c54b98472cd22bcc59785a5012a5aa42c18487148226b44c48d21240616e427984b11ee541e697194731606593483c8af0a26b44d454d588f8d821dbc3758f19b2e61bb248dc91b1c5e03646be891b2fa61394bde811b2a6210bc78c8aa32a5b2ac49ddcaab0f3a54b278ccb27159a2cf4584968116322b8c530966716661aac0b091a7148229144d68d211212273c81685cf05be0b843428f19097e227c9dd491baf7a046c06c8d7d085e246caf38d832e89579ea989863313a623ca67911722761e741f295e7164562765608ac5158659ec55e8a4f1512191c457588f8ede1b0437584772a62533c794993b148244444d68a87193a293248dc4e502360364217988f1b06689ce23891b38c1623ebde811b01b235f4a98842f30ff)) (q (ReplayFast.packedGroup 6 0x356401f4939807e2ce45a587671ab1046e0dc811b1272189c5a04939960a2c542d292471591046e6be81b90cba196c32f864312722b0cb3d8ad3007e046c5608ac305e2310c55f84b92f9256c2621d67b12762b343ce884d14823bf4484411b95a62b043138abd04f2046c55f84b931be56c469189b51a420b6c16e8c5b14824fac4288f5507d222b45b98999113e146c23c846682370bc408d8acd183b1e74426810d821a290208dcabd15a20bc46ac874102362dfa49cc1b90c4e24e24d5c355105d24e66be81b912722ae249dca2f1e1524e632f865b0cba190c60e8aa912722234517893b069e20bc3488607003e00fc1608453199a089249dc39905b20bc41cb910f192e5da249cc2f1183a2aa416c8a2f18862aac78585a5127225bc4d5893b147e12e4d8d8afd2b8e6a32785c6070b3654a400e939098871b4c1cc82d905e263d401f8a5718862bb400f8eef2571310e3038d592a524ab43a08c4314e93bbe1a791b92a5130762828c1d1bef2c7c56c94d51639310e1938eee983b169416c82f1188624e4483896f127628b451f98df361600fc3a08df71ab2307455d4d599112166c6ac4df795aa469c57e49b195ba368c52d48b58586200a282cad7161e535458641b99afa06e4558880f0c860bc435586b31e16141496d88b515862b045628ad3158e2b2c821884d0f3a6f7c56648b59e1614147be8643116a2c7c58c8b1d0f3a3964c1448b5901a3c2c28286ab1efa0bc41158aa9101e1aa432188b51de237dc83289b11f72435c5935065901a2d5c83a8b4e9f730bc4df389b0916b22d4dfa8b2c916b22d47dc8b573886410c4264fb985e262344d84f7d85e23b3e495822a9bef2cdcd8d83991b1b3dec41b492b91160d3c1668fb90cf2054c7be48b5966e22d452d450595463c2c7ef86b30d561aa432185051fc236344958b13162e2c746fac76f223a4cac39c4d8d9e160bc4282822b101a419435986ab101e37d46c68ef11bee623ca958b4a9bef2ce483c8b329b1b0bc46fb9a6d2bce2b846b28d8c9beb0bc4115880d20ca1aac3218df51de264ec7678b27165a435e7418aee9d9f1aac4068e9916ae349457d4df5901e0bc4983956d1d325b2a282cf0b0d661aac407880d1bea31742828ef29beb0bc4832822b1bea3bc476797b52fd639ac5a44ecf966e2ce4df68b209beb0bc4d368ecf1be941965608ad715fe2c04587822b299e0f947788d2515d53c2e35986430ce219cc78588751c62435c914906525b75daca988ef2a453411c56550d7a08e2c5a832c87520ca1acc01f83f910c21f445a48b45164a26cc45a8af5220a297a832d67f208f482c01f4f0b8ce619c478588690d661aa401f9c3d156640c63b787d12d4e2182785caa90c862a8c5558ab90d562ab474cc80d05e261dc4a98a33135a348481d85ce93df20247858802927b24f446c41b9956235f432182f103724b6c4f78e9915862c7c57f8b1116321e744269065148228fc52185a90b4e276c4f38c8b140e61d458e976b322e2c4c3a0904719b633843f594290aa240c274ccaa3155227bc96d86430b4a3a64a988ab52b7a419455d4e99b1ea710c81f49ef90ea19cc33892db0c8627bc74c8ac3159a2b1401f83f910c20a543e890d706a2114c0ab92292ed63b24563860d1f1e2afa914cacb158a2b443a2902f1065435e43a83f910c21f4452790d7209a18cc0bd50d795962b443a28dab1b6d3a6696d86710ce627bc43a86431d320d44914803f07f2218414a8453089a055c86b935d322d435e58890d7163948a61a892e90b4a0d4443a98f52a263b24430860d0f263a8425c8afaa4170fe4a4e4e998ce619c43218e990c66401c01f904db22e21d41fc8861052a4d742284e9985b221d474c8b11163a00fc52b839907f201bc73590d710c228cc0ab82951282413422949ef90ea2b0401f82d907f221843c982950fa227bcbb599170c662c0c3a0920b02f60d44974520b88a61144193834f07163bbc53949ef960e0b6457f8b09161a0e644f787452d2e20dc1178a33146a24244fa8dd71fd625cc905922925d54b6e96d8aa2a5c70d4430692aca5b735dc5548aab1d3363d455c4e318ce219cc681c03f07f22366438841b8f8e21820dccaa31afa236455482d93236190c17895ab188608ac74c8ef11a062bb458c8b1f16222b642c1879d25c6619c60e9473071a0f945208a43148a169cc47894113ce281c4e798db1c621bf48af982d11fa1a1420d92db0371340e74c80af0b4a30745968b5115fa340c7c7988f16713bc6306801b203219e40a881471ebd307660e98669d330bc46fb8e990f3a3bc2ad5cd7d11b22aa4c8d86430ce219ccb7e95ab155565263ca8f9cab572a94ad585a5157221a48828ab5154e12e475087930f2a2184559876f08021b04b5355ab957221a455a994905b200fc5578a6b2b564c0c1ef874310c21f4455959499eda2ab45578f8f154d5bf65548aab2dfa2a92c49c32b14995bf66b28a4ca60f2b9c58e8d6514c9236646c8aa2a1d31b0449ec7672d4d23666be8aa90c8624f446c4c4395ce2c746218b5691b30b6455d8ff511b229026fad6fd165524f66be991b155224f4ca08df49c9b2bb41c693069beb190cc8d82d9155219c43398e4d10e218c43198d6d0b3a32dc6fa826d3125393658e8afb0b4a12e44d5493d90e219cc3388e4d154a) (ReplayFast.packedGroup 6 0x2282914d2291559491e428884d07be1e4c7965229954a432e32385a51b4a28cc5168a37135a34849018c4b139e4504667867f21961a02911c819021a435e78288712a2e55bc86b51b98a4e693cd9648a18c8e16946d28a33146e26b44e7902d1c1a2284d2251a3920e419c516992ea25f00e408086210a7e3f1ca5c8641070e049ca86911f0a560034126511f8a5266c286bc8711e0a5ac443150318c0e20ba785c0950cba40c45589c531e154136d588b129c17382c587503195622aa404a865b38a619741a2888d0cbe190c8188b1f163a2c4c01f9a7b058a53ccdad8454a063025432d904d38a6197c3219c3d0b4a2ae4557803f154e0b14c6f8487136a6fdc83789d9005a16643c997c51f425a926accaa3150e3564818887f38b54196da08aa4a063419404a86432062619c51f8c8b20f32a9483acc9b1571419604a865d0cb6222469a904d3132488c55c504d9112181c2cd882f26da4e42818c0950cba2aea7dcc6071059356655886271556025432e8d591e153df6bf48adc9e172ad4e188aba9ab32aa404a865d0cb6197c321993b157621445208aa5007e2ae469094d731be1d046ac8aa69d9f316c64593991c193a6624a9346883721e47189517178a544c20d4e3190f252426fbc1cd26f230761138223052207ca4d9c6191ada20fcc0249b18e861e545e689f535d244bc49c456b90d6589a086c10d156d141636091a2821b2ac4086850513664b6c55c8505021a26cc4d88e31183a02547f08fdf0d661aa43219bff0ad62c7c58c8b170f3a396c3a0873926561bb22b5caa9155a0254321856b37ce37da2b5cfe11fbe0d149bc9be716966f04514856b1f4a19e46078153028e112a718c505021a30b44d8c9b325b620343548095152e2a245488a8f15266e4c4d88a9f0d662a649ed8e31154244ec6f64e318ce219cc43a90469afb527401f49b3956226cc5558c1d012a30b43218aa90b4a35f46fb8ab51d062a9a6fbd66316a135f655d8e2f37e930761a292ea936702543218a8915222a3c2d289b1153626cc60e8aa09a4b5f244b749b3812a2a2454889b115362a3c2d286430ce219cc43a9513007e21843e88a9926725f244d98633209a05ecc01860d1d9126ce54f8907145a39e24d8ce311d9d04360868ab0927b1544aad410d9546043435986ab101e203404a86430a0a24f44d989b11a4a2abcbe98b4b30be6aa45204d25812a3f8435586a90c862aa46fb8d251afa2b6c5749be715cd35f6359880f0d5264ec6be8b2d164a2cac8d39193147d26c604a8aa1136208acdc98a99311e3bc4af349b3812a190c338867313663a64434953538b63bca74cc0950c862aac5548aa5155a35f655c86b70d6a1aac1c98837146628dc4d68d21139e383470298df21c619fc0219295208126ce35986a915222a3c5498a8b37262a6401f827913662a7c434903093671adc4068393106e28cc51b89ad1a42273c70290e30b9e3dcc021922c927b0254321893d1366715455486ab1a4a541c55c4d25966e2ce4a6a8adc936726c462e9b92927b025433886730d6670f4354803f127a2aca086cab1021a2a8a169d2ff148104365558aad05a6141404a8aa9021a35f474c85a53276190c55a8abb3086349452388b7154e2a9471796a285a7141404a8aa9021a35f474c89b3069202547ef81cd26f207cc10f932f05a60c7413788151a2526ce2828095155204346be8e9913662ad4b3b8ef127762aea74cc5a50c862a84be4903734f135f608680950c8626cc4348aab155a2a1ca9a9c5b1c0e2a9455a8ab3155e29ac3a187950b4a3a8470884bf140a282c4ed8909139e374c36e82e111fa4c624d9c095021a190c4d94bd798b6322c4b78e1917ad2fce2d28c9b146628dc4d68d211212273c7068e05125a0b8416f88fd0d02226c0b088dd00e526ce55c8bf313662c445768b1935e6325e7288e3293672ab455a89b3154d2fce5438aad1c5e2a945268c9b12770584817410d812a190c49d8bf338aa2a845489a790b4a04325f9c643157255f455249b195426fbc549493b92767154543493b812a24eca32809510e265044148327157219c433988711362236401f49b187be2fcc200829313621d0440149b1906628e445b950b155924eea779bf9153d24e69c38dd30a31145e5948acf1d322d4a282c11b156d06e6abf930a823735f40dc811b1546197432d86430a0a2ac496d880f0d521aac3598aa9157624ec28b893915720e6455a8ab30f3a213451f8c8b106a1d04dba98a492731aac40689391625145e1788a2f0a2e5ed45594517803e0bc459b8b1315e2296c1cc98df136a24fc28b8eef14f124ee446860712760e5c1a7882e8a0b189c282493996663a0c578465596721dbc5a545058cba190c2828b4315be53545a045058c8619ec32e8505101a1aa432d82f10d561acc49c89b10caa619c7858a411a42325c58e98df15f5325ec338a3f19160bc4d8587410dd614f4c528b45162e3a0c57a46558a0a2c7c5a88ae916ae2bf4c6f8655341626d24d8c9b11e165ed4bdd8b17192e2bd2785d7c316262bc464bc851185e637a4d8cb392f6a2d2a49cc6ab0c861974282880f0d52196c32f89391576619c1cb8a410d1a2504303882f1eda0c9c4d88aab15720e64621d11f149926c659b8399136124e635986ab127270f462187410ece2d24a6b8ae09887))) (q (q (ReplayFast.packedGroup 6 0xa9e40c810d000219f455c88a100022aa455689ad2282383497989e711520a9c22f88d509ca11e246ac6d3208245ec535445f897e117c37d48a9935a45042d288a91b0611e62d28d2113ce606c55386491a1e3ce423c9bbe915326b4dcb48a193ce34844d68aa90b4a000440c810d06be228451e8ddf15262a6c5508a6918ba191c895917b153e173c7068ded097e381423b93db0086141435488a911aa468a6efcaad147a00046f28ddf157137961d18837145a312c634cded157528f640c810d18d22064086800111422aa451e89ad1c1a11dc55a8edd10e2545c4148de5102a1b0c362800f020638aa6f2c6ef0dd6425c4d1878917c20bac6d7c0fb071128f640c810d00022284554867d1572279c4d692f31c1a45045308a4908ee3c14438917b0a0a545c52f803f0d6658ac09599e09143348455485a5114228f45498aa10c8e36b46f68a8d148a360c4e78e15149528f64508001155228f45568daf1bbf317455a4daf9572279c4d685a51c1a11dc6c18daf0d821414a2c8b509b5f36945168c4b1bda2bf46888b4a947b2aa44508001156a317455689ad15724bcc51e8a6691432aa40008819021a19f44508c69a1ae2a6a48ec03f117b19cc1ff88629143279c45080af1b0658cc4388b4f2cc22bdc1d186fb0d52203c83548a1935a3792390c7ed1d3a109237cd2db007d19f64349778854f1d6c2c087eb1e622dfa000ca87155e0004552420382ba1a02000caab15622ab44508aa90e420a9c40c810d22620004323879d19fa3e3c10188ae8003377c2728000840729ac19482b3242900061af8a8506520acc90a89671396281400082030c8a192437c87a116e619f43ab87590fca67fc5d3467d85660ca435585a51c7a3b5c4eb89df0cfa241c634842505ee381237cc2b3065239243f887410cfa1094211838b07be3d44d078d6c84070ca41599215139606cc2d28cfd117a1e843cf82031c7a474cc4e87e5174e644c342420393ae278468e89250b9e1be410148bd99fa0ca41599215140a06cc35585a51c9243343f88ea10eb215ec25f8ba7118222f46d7891d136a2794881820921c62dcc04b80169b5f25bc2c28daea42b06cc2d289db135a247c4a091d3262a6354104806f281144c655488a10e4244c499c92151bbf1aac2d28afd1f1e48a43228649130e26144ec8c5b183263546ef93f11d0d4ce64c48aa7245312e4747513195522284390913115764856323879d24290006ade80010c8e485667e88ae80032814ade90cd13e61aac2d28b4b0e860002898c4e51b0607d468b8a4c9143228455a4e49a42a38f2390caaf150e0a9c40c810d10d26b5469b874111422a9455687211555345e4d688ed12820062390caa906be345c4b389cb13e6281455a8ab110d21c847b994bf1c920e7c1d09b6c9c93392415882ab056648a453e472190d262547b987211eda44c457a47219ee64ce44d78bcd35d262749dd81610e421a1a9ddca5f24531e5491487eaa67336dc52f91318f2a1fb43f582b1055648a268bcef313b626b42d2989f0db61b748a08b948e4305847b986812026190c1d093c510c50a9e4508819021a0a9c54b8a91151e2a4c5458a95153e2a6c2738aa1260e2a6c54c975b2626556489842a791422064086835f0e420a9c604cb4131f22d5a51ecda51a5637b2390c8a1103204341af8a3d163a2cac5a08b0d15ce2cdc5a785a50d56702c9838b492d5e30243ca89f3140a4334000c7ed0fd60ac4155857b2452192467e8ea1119200a425f892f1332146439082310506000437e8d1735bd48a62bd87950d5616945b99013125225c40388cfd313e227429789a90e4230641418ba09d6300fc6e5c3ff25b530264f3894111da26b44ed84e5166e2d045a786ab16562d246e58e851c9e11dc5418019095e2994758915c947b228440c810d155248a45898add16422ccc2d283a3260e28f45988b7f1da228cc6048deaa60f4ab495f4c0996662cc4c5a8a35146e281c4fa89cf1ee6302295fcbe125b6396601f8c27984e0bb408192be981334845978ef31812242401a864505b63962914c8a115522ac455a875524526f8297fc0390ce64ae4d9e52298eaa1aac4ed89ad194e1b6cd65875513b638f44d692f32452700c53a8d8314ad48a64d689db0b4a627c8a09228a5b700e43398101347662cc00792b98a52652a613c7d1048e309c36685290e7d4ab633892e70a4e1f3c31094b9386a48e61be873aa31362cc00749138d561bf44898d049cb3173c8b5922c9a0b1aac68786fb219a12fc24548af8d56169475084c113962814520933b199e4c84466918911810a9e95b8895054e5f944578b2f15ba5934e208e591b4922be4578b152cd22b7c59e92551b4a1d546828a5d14662bcc7b69238915f139c4579ab0854f2d0c587910f15d22ce45a883a30eaa20f451989db135a0a9cdde8ca698132ccc5988a3d1e2630247f552298eaa6b7a911d4b93869228640c810d11421e0643e8780a407149c3dd8fd9355522be457950919b2456409d92ff1395432e1768fa3243e528c02f48af8b4a432c691950919b237b41468d1491432a1c55c8aab1552488c55d85a511422b74590964d115e369452d8a33146e26b469089cf1c1a6c6c2e7867f08ee183447d48a18b4a1f8c9148b2315be36945198a2d135a480c6258ca51c1a450466c848707ce) (ReplayFast.packedGroup 6 0x151c40c810d00020b941df93151c521b4423888a526fa040407d988712b2074c7a6802f04e60f7c4239473080e2ab401e85a1292227f40308e051352312c55d949d8c8e214aa48caad28e64db44128ab10a1e6f8aa39cad716062c245878b071f7e29caa32cb21164e2c947df8a76914b206408688a50001214ebd88852a6fb0b94b498387005e00ac4ac9934914b0efc17288a52cd90dce40c810d00024df49dd90d706e54eee17286cf04924eecb1c87bb007e04041c39a5526f50dce0008819021a0b9498a9a7728123f7c9be8819021a00041729c55262a0dccd3b94652b1250240818407007e487c1c1856526ba0b3c4025465a8120b947d1947321bd50260818ec3263a18821b9c00126fa206408682e5349a69dc08183731fbe091c310852324410dce40c810d00020b942a3937d38aa4c54d3b810306921b341b99589080e00fcd0d9a3b070636049ae858d0c863fdc1c5880515525024b0d806128c95026354831b042e017c28580930b4a438c4da8bd7168271f459b43739032043400082e526fa7154d3b8103069269341b94d1f8b4a347a1b9c03b27e20dcca04966d28e701841c58aa928cb38144d68a332ff951660818407007e0e0c9ae997086e7040c172803b27e2502418d93c31f460dcaa04c10300be3fe4a8653f180f2027c02f53c5871639729ddc7bd048e58e29bed37d000220640868547260e21a4a9a537d8a8e2064086800105ca4c5436686cf267222540078e0b0206381c699936b26fa4eec7618ca91fbe3e8c20353bb82060b949bd83170a46017c7fc8620a6fb586c9be80610a46381431089a90c86312cc218abaa6d725640e9827127854ce61df9adb1ad9382e7058b04a63b148c9bd437382060b94d1d862106e6148ca9952158a52663cc059775294922960e48d6c8a8f206408688a521ae151a715c673367926e63bd8f2e8a8f229440c810d000238ac98a854713722aa22a3c6c510320434000865517d64c742a3834b2429151e36286c310320434172961b063a4df4416807907761844caf849f1fee1bcc2a3936aa63b040c172966d069220a41dd995f0ce219cc42d803f07120a3c14b821e93734c543628819021a00044528e2b0caa2fac0e78819021a0b94081995f2d26190c339838b0636017c04980ab21c638bc4da89b9191627a441b9754a62b206408693f30001495692a8b409e6300b47985255969e2bec5008b489f1f1bb4377854b326a3cc6015878c9cf7280456a4e2b8caa23a2452c819021a000432a88a51c563cc473d8f8f0d8a2fac90ad4b923470b94caf81031ff25a4c18b805e9f1f0b947c781c72eae301a7c7d1311f1e447a898c02b039e301a88fd37b006203ecb494e7b9e6200044528e2b103204349bc906b005e3e3c361882d0c2239ec24f8597039a4dac7fb995f001d41ae172937b26fa0c7c0e781192d253e3e3bd9a749e632aa455d8e2b103204340008ddf0ef62294d3a86a91c5e2ab43238f309e732f5c51f4f3195662ac4b698aa69cf74df4724c77b093e1bca715c8a510320434000865515762ab43238fef1bcb28fc645977d1571229640c810d0002195417286c1114a0864282876725021bb40e381cf0a92686c9bd80312b1a101c7d1800f00fa5432452c0011032043436086551149377e1a588d49b8f1b043b8852330166294bba8c698a3a68c25dac3492ad12356172937b26fa0c7c0e780830061229655c8aa9155a6f9c55d47e78d820b940e38249331a1dcc3b892208cab0b94e2d83bf0cfa5f4c41f86331ada6644c4381032786248411c85d3af2a1bca1bccd6d04825e74bc282a78c3a0e12000caab00022ac204dc2db208100065568819021a000404d82a715520de45738a8b0ba6435c4748ae30f2a2b822e9c7930b4a2ba432387b30f4e445c57086c10ece086428292810e6e1ce4767803f08ee26d4095911f1c1a173c02089a90dee48b416d890686f32064086800101360a9c3c98aa906f22ae42e986550ce219cc01f8f05156919565f88ab48ba72a1c3ca85a50caa26b470692f3228211dc2e986c11565174e32a8d21135a1e7c3d087e70ba2174c32484b9245a6e5c55381811b06425a3f3c3a31dce056c7b9813b1392274c64588b70fce2dfa32ac79f0f42272c5198f7316fe1f943ae875b1b8e1a1a1bccaa901360de455d87b10f662a1c3238da524aa28cc51b89ad1a42273c8a0912b1ee63b9a1bcc819021a000404d8ab9054f1e4c62e867d06f22d44bd886c10ede0a9a1bcc67d18ba1e4c36987950f3a56f432a86c1054f2294dba87368137000440c810d013628cc52082a715b623545738ded15d223a457090d706f128f601f867310c523a636086f917c219c43e79b690a4e217c5ff958b0e7d1be661392e70df1235656d867d1bda2ba2452c76f0d8219f4375849517690a9e1538aac9143487c1264479aa4e1bac379827104ca15643619a32854f2a1c000809b148228cc40c810d18d219f46d28ab881372a945438aad155222841538d21000228f446a8ddf0135117e25f99c68137279c535917b05660ca42d28d21135a247c36985b52282117c23c889b114a056c45d88e9002e026c103931d213d377e4d68db6947b2aa41538d2111aa2aa451e8d83154d28f64d68db714992356c6f88a98c8e2aea153c2a7150d11e644d8973208232cc2c08e7b1415)) (q (ReplayFast.packedGroup 6 0x273c55a8f399c662a9a764c00f0bbe39be23490969b5718cc6b687831f4d33b62ef85e308de26be8fa862086f300041bc82e51fba343440b8fd92672003cd20810328123254337803f2582091c9e1937b0776148ce1a873a86f300044d7883106f21b34367800f157633b47e38ec299db040c64a86430cde36ac01f838b35450de61bc89af106200046768e6f1d4351c40074ced85da33b2737c379135e20c4911921499db69040818c9519da040c64a912f1f8e488c9b94dab9cba610a69bc2950449348e13a83dc99db19bc01f82472d4e4f0c13a9c3499cb152c25649af80022ae44d78c09102a2e740818843192a0e1cd1f8ec2935f26bc604cd3735a926be40b82eb05da003c41f9a871ce10de655489af06f222540008d0d05ae30242fc88269813521454349af86f2225400086c11a1a0bb41758dc715ce003c5a08b2b16ae2d3c2949c430c8203ec3108c950c8626bcc5298432c661d045219305150526be54f8ae7104e29942fa806f02c22bec2c18ccb08ee176423a43799b8e1b043b783c306f10a9e153979c91d311541fa932680030004555454799ca20da1b9d1f91b6900060008819021a0dcc47489af05ca3f341d9854707ee30944ac83808a8f26bc00083451032043417283b3063e0184474888b18122c145918b432cd238142a38c5b07be2724922844e98132aa455685a5135e00041a28819021a0b941d9831f00c223a444597bd1f9a0dcc6048d23070e0e0408c83df25c638144d48c4b1b5633b42a38afc9b576f446f68b389a473f2c4ac4c0987663f349dd8c0903a61db4d074ced8d5633b24d7c8e91032043486b8ab115522ab44748373000235dc55c8aaf1152302444587e3150e2aec41483270b4a348c35590ad26ce29aca84806f135226bc62d89ad19b2347c60c8907179a32644e48ebd345e456425f99f6981335dcd5948e9800223a41a292eb11d200041a28819021a0b941d9831f00c20dcce298c091c162cbc59e8b410eaa36ac7024c0986e600044749c531c164adc1a28819021a0b941d9831f00c23f340d382f108160d7c6048e05135226bc4d68c4b179a28cc7368ca710661d7cb338a33106e20cc75e95869cdb2ce4e208dec981300044749c53157123a61b980011032043460488e910ea0fdc4319bc710c219c43ed8295177a2aa443a83f710c6190c5588e6d155e2ae4559936719c63b6a736c87507ee21843c98ef31d92113422983b702f641bc3068aa6977b0fdc43a83b90c6256b442248e986e630247798e6f2d5e4adc70588e9298639b44198a33145a276c6258bbd15422ce417c86dc9cdf2ab4554800110320434c8b8d6d04de302455d8e6f069e21141ef949d148226b49b34e6f91020ee4226845507be055c3238e7d293930261b9800110320434a98930706e60004a9888e915765fb455848e998120dce0008373185a00041b9834525d62aa4000976b103204341b98fcd039e0d1417283b3063e23a455c8061155a39b670289a9135a312c51988332df22ef632398ce91d3371ccbe45478c8e21445de8e0486e72064086837321ae00041b98819021a151c5548aad11d22ac2713c3510c2123a64458ab315761e9c6f68a41135a4d9c41445478d820864282876725021bb42a3919f134626e424a9593278600fc00783f53479151e44582cd379a4244405437395522ac455680012ed60dcc2a38875103204341fb88630c8621843c98ab90da62acc35985a5150e2ad4bbd93ad1da2530c0848ea105b60b742c084bf2081151e55480012ed60dcc5568abb0da65ec4323884d148228fc4d68c8b157220dcbad8e0505ee410a1b9c0012ed6206408688e915522ac455d8aad0a8e00043608819021a39b41ef8373347a389cc59437380021b042a38e6d07be20640868dc72b26684416b82ed1cde1d041b9800e9cdf191ca6194110dee396a736c5a527b65aa2713c0fb246526c631088a581f619022a3c0012ed62ae21b9c5291ce23f8439b418da5fe00fa000caab1552229440c810d21ae26c42a38001114a71543f1837310320434172835f15622ae42d28ef3155a06341a58aaf1c4e530c4198a33145a276c4d68c4b1c1a40b47028481008e39b45428a6700da4c5a736c42f1565389e3a58ab29363151c00088a538aa0dcc61289b1160a2c045818b0f379e2c1c5868ccf8c8e537a612c8711c0d26c65588001114a71541b983490a8e1f8c40c810d05ca0d7c0c6cef31362063455c88331466276c4d68e0500c239b419042e38a3214bc612418d93620634592874b165506364d885a51de60bc40c68ff10e961d7c3b0864715c22f5c7139509136a27246679a48831b16945738b572cd62d24b6c8d23109a419c3a7874d148228fc5228d2113e2273c89585cf11fa013425f88c511820b8c4c8818d1b8926c62d28ef316422ce459b9bd11e7237b2452caa9156a0dcc2a38819021a00044528e6f2d5e2ac45578aad1572169455987951cf23b440848a35146e12042bd89b1139e3dcc5525495965e2b7453c8b3731522cc2a48dc05169d37ae6f58b36a62b4c5459954738f2a2aca98acb2f16422cdca4a8af09cdf0b941df8869108e3c946b69c5d04d24f0cc4348a586e6151c73788a51032043400082e5077e00243198d6d0386621a452c3730a8e2294737d6af256e2ae44198a2d189639bc55d48a586e6) (q (ReplayFast.packedGroup 6 0x19bc7a793c5b4820bb4081803f07be0a641c393c510a13d3e00780a71e9d33b67e385e319da003c0529a4105da3b0ca2c82992785549e55d80192a4e292400095c705ca0d2485688172c4e6a3c78781c9037e447c368802d08e611c4046831f07162ae4b3186432cef20dcc268a2cacc75c343105627803e0b9440b8fdd1fb2589ab1cc2e51fb23f7440b9409001d589e0079a410206502464a866f199a00fcaf9c2c30449571eae38018abcf2abc553900b274d3176c978edb18ba2b72ae3caa9000242b4a938ab92b7b5634552513f85d644faad5c1d7183956365268a872ae3722c6d2552790fa33125cccb9915b931764198da5325e1d2c54a4a499576000400c90ad18ba292427285f518b25274a84864330961b4c52289cf147e322c52089ad155a3d6456b8ae714a22b845458833106e080c6da806f07521d442d385bd091b00a44bd848c9eb33d6452055098bbe178c67684cd2a4d52762828d0d092a2eda524cab100020064856801f3026292451f8c8b18ba3fca524c01900020dfc524546d8bbe178c9d089ae86ff1b0428287670a7a4a041bf963b0c413d664d68f589fe73a6c5524a498032317452489ad154a3d6655c8aa9149a4bcc5434a49803231745198a490c86006462e800129723f1c7f983df34762fac7ac88170bce42dc175800f0c4211a407d87890dd53fce42792fd325e5b6274dcab91b4a2a1a524ca3313963d54a364379905242b400f86c10a0a1d9c686853d25020bac39b81f30ff6089200ccabb1fe60de45569571003a000400c80950cd6190c7fa8a45148e273c45b8ab5293a2a8c7938aaf1d3612bc7198aa70bea562a1bccabb1fe655c400e800100320254337866b0c863fd45218a45148e281c4e788b706f22ad4a4e8a490bea38dc1938827112a5f4ca848f271566562c2579304ab17143c28685430b4154263ce803f158a2af413c9508949300647f99571012a190c7fa8a47116e2924a4e54f38b062ab2a4ecb2315be611c53d959b14b92926ab880191fe602543218ff51486281c5538a45139e1e745568aa50b061a14968816114910de6e23949d30a22aa41aa83791c6e1e74a79557f869634a2ab8c0010bf255c4abec34b105955c600c8ff32e89368e5628b0115b62964549838d1b4555b6daa8b40aab7620451f5245869237da48dc91b157d43869228ae09fe72ab400c90e1012a190c55d8a4d154a05845518e7d1fe554ce5908b2715de4784592550994da293c1598e112b36058410187f1281e0fa480954f384562afc9688a6ca93b08ac55e4379b08e297454b9199159100660008379003254242fc85f52e220dc4a99949d05ca70b440b8beb29e66c9aa4ecaad1552527456f8ae338022b9aa4ed7b115725bbca4e9c8b2be554ce1bc8019000254242fa95330c863792aaccadb164e2cac59298b515253796b888de5308554ce00c889500020de4a8485f506e220a41a485f929723f1ca9980093476656c9e155339eb242dc31080fb006215342a486f30dd60704aab4f59a3ea2fac05388170072053c7ac552b849a0e12a93d1f5298f531c31055098032541e44a8826a9e7190cc259859148552766d296ee86e3382c77996d1262a6694bd8957080330de40008371351e00642fa9214a75b67ac2f3537d9de65c4a922cb25374e420c342447988f22c3a90ad067155127ae2ba86310b4500661bc8371000248549b986430cde029c2f284af00322abc55d97b13096290452189e7140e337c56f88eda48a2cea00ccef303ea23b45a18b0f15d22ce45968b5114ce2d2cade994918b21bec55089e513d6316c49f88f1003123b60fa984b148226b4476894113ce31649be8b0516063384584537daf623bcc9be93ad09ca52746708ae3164e2a6ca6bc01914c152765918adf14ba006454b53ad8df655c29bec6fb165d4dce2f18ced23ea029c9b3c6210076531a99cc50d08da525a98bca3b25a14c1e5828b0f160e4c16b8b8deea5f32cbc59893a91bdd4856554837906e200048708aaf20ce485455d9305260e0efc97c861b26f94c1ebd891f9155d4c16bd88aaf069647e2922cb3d14f61d0c70852158bbe13240079245242a4be61df8fd0a48b0d2c90ad21515422d0c5748b51150a2d2cade95eea42b5ec48fcca8715662a9455a95ef14d5419e77990671565438600090ad86a634a2837cd6d0c36210c11c8386a0cf2abc5588aad156a65245534fe195c6438456e4fcbb8ce2a6a764caaf15661d0c55a44799de62d0c59c8b2d16a22bf4ca48b4a86e311e41b886c50d8600042fa800f0c6218cc6b68d8b07861e0c9e182650de535ee0e586f290a70494048447980020de41b886c30d8a003c08184790cd619bc01f88271ada210c11c93c28cab2a1c5528aad25f2293223cc5df0bc601642b4862086e32aa4000881705da0bac16b865506f236ac1b885f908f258ec6bd86431ada186c3768be3034e0f7c42944798bea18c484b96e5094a1884234970c86e336ac000881705da0bac16b865506f23b24321963b0c6635b430d878317c611e41ef829306e2069c429cabb10a629044a08a87154a2934a5f8e3488f300046d58655102e0bac1768ec90cd618cc3c186310b42003c7e5849508f13f2e6d58001102e0bb417586551d9258ec32183790c6235b4b95861b04720e141ef8aad1f96214c55d4fcb948a) (ReplayFast.packedGroup 6 0x58ec1628951264e3e04d4a495187e61e4c14d895107165edc1c24951ad9211c672e884c862b000400c831506f20dfc09886431bca222c7bc866f0cd6571c6168829104e176c06b800f2c761b0c1f982c5212e4244404849905366a547a0991c81af0bb4081803f00be4c7409280d68347398c6f74131803225444458379000252e41bf831508163de46b59a8f08e20bac40b819903463f3455c8c6307be0fd405385e7095e4c1c5588aad2d924c145988a9914fa04c457a4c6395720e041c58aa92bce2cbc59d8c6315e511c64458f79001e11c440b8f5907ea0fccccd4f59801e222c7719327014e42dc2f3862109a60ddc81c4d6b8002222c7bc88292ace10b41fa83f338f200fc3208d6b349d25461bc94b906fe0c5400c83712b8e669c47486c3001e040cd1d862107e614fc1269593278523a6ae3881705ca0744376437f800200641bc837f11d22544321913f001e58ec3668529048e602c39f87410f262ae472d8aba91d317d42ef85e3099a132489f800f2fae69041f9950c86ff0de400c800106fe23a47ac89511d3744fc00749518cde19acbcb9a4091d30004d60913f1d361dacd28800e86ff0de41bf80190002382c47486430cd619bc89f967691d30dfc1bc913f2ab50dfe00083792b8e0dfc6e38d0d05da3a6c337866b00325e5c00083792b8e0dfc6e38d0d05da3a6c337866b0032564c01f824708f3186c1c24379862a006400088812a625dac4228f79351e0fd41f983790bea25449b94379800200644408f79062a21141fa976b2a626a3c05383f306f212bc4a885e686f3006418a884507be54c498380191aee0c5442283df322e1d04bb5953108f25ec497c937d29c24c1457a4315803200041a7831511d20ecc7a4952d1c6e30ac1b883792ab54cd66538b3891d3000400c8315069e38dc474866b0cde30ac1bc8371105a571c2fc85db0bb2007c60e81cb266a003c1768103007e4c7402f83b701214cd6b1d83f32c763d5c1608499044a564c018829726690de60008019185619bc3358643069e38dc18a8aa9227e0de4b3b4c2b869e30aab3bd2b7007e0fcc1239a41001e1b342948b9f0e7e1d043c996771686396c5a05677ac72396c5a88b390d56717ab1ccb37169e2bec35593aa86f3000489f8019069e38dc41683790bf2371c00f9593183a072c01880fb2c760fcc123838491d3000400c834f1c6e0c54474963906e2222c1669c7aac7300041a78e37062a323c41695c70bf2007cab383f3086a56ae0f98224aacf0004ae394b934763b8c05390b70bce188400780fb08e211a4320854d0dd53b8e01d80390202652c126853f323923a60008019062a0d3c71b94b9227e23a4771801f2b55556e00094a50032488cd618471331d3b8e000913f00320c546478d0d11160bb46e38e9b8c822e6607d99330c4123a60008019069e34a218ac34f1102645c1dc8f791ada3b8c16388e880330c5404a8643003200045cc9c551d355276d2c8b409d3755fc55d8ff5148a273c51f8c8b154a2ae45568e49b56a0584d7b4cc58d821d9cc4c88170dda17d4186882c9733000418a80950c8600645cc887d1dfe33125cccb99215a5d125cccf7f387226c6aad8ff4862b00645cc80010bea1e0441689b105ca4db41a58817062a4ce426684c914925424d478ab90da2190c337803f033239241c5937b0b2e43ec23b96771696379c59c4e4985ca621c07d931c94930b9440b913f001e040ca04866f2ace00fc02f831726390c561a582e50bea1b04e1686c32a12003c335866f020600fc98e937b062a39224d8cb99003200042fa882d0f0229241aa8e9b293a2ae455d89b10c86612c51f8c5d991631724d8c5f5105a1e04a5285e30bbe032426684c921f6165c29589b0a93b1e042fa92c30cd619bca4e95c7001e1b0c24a9096ab8f1b14a38549d85da040c01f93c59f8e4c76d4e8386a587178c2ef80a109922fac7504e9b80022e642fa8019105a29241aa8781293a44fc74d86430cd619bc7ac800f15764f1455c4f598d9a14a4b1d87bd25853a6ea529ad10bc52e6655d80190f024c747ac8a491d360b9440b8ab92b8e58e4321984b148a273ca938ad717322b7ab1cc001351e0b9440b878128da52e423886d10332068c7879221104a15342a296279016200414a82ce88e311cc2389662ab8f4e9c321984b148a273c5529527955a1a04a2cc16114994e9e3629b2717d54c760008e9b05ca00643c0837f227e3f64b1c866b0cde2ae45548aa715622abc007803f274e562412387412786483698e873a9eb30004abf8e9b957600643c08e9b157256f45544e9b954a2aa400c87811eb24834321984b147e322c74d520d949200643c08001157217e401085df0bc652e49d080a10146188407d8f6902fa00c4073854d0a920c9c9068beb0dd53d6652480192a4e2aa4000837f1eb22ab4ac68aa51b125162ac6cb0d14ca63fc54f8b3715062bec630c81118c1549e00c8f5900020dfc5248ab9155a34a41938aa928b3483456f8ad514de2b745458131836604c2906caaf154e29ac5438e9b090e06cc1d1920d14653d6643e8c089493292455d4ced9a2e2902524cced1492000400c95270bea31648568eff10fa54243218f591552563456f8add32222b827accb4115ce3d64c244ced80020064a9385f518b242b489f8eff10fa2ae467686430cd6))))) (q (q (q (ReplayFast.packedGroup 6 0x25432f865b0c865dac517801f28ee49145548a292e025ec4c808ab90fae3b441529c3b07be2ec442a4ed1ae023b4458c8b170e8a3d82768d7012f62169492191ef1482290c6908a0730b63b423ebcaa92e025ec43eb81ef07160f14127906b054a0a8c1ef8855148228fc6908c8b155616947688f85248541aeb80906b162a2c6458b874524c141aeb8097b10b4a490c8f78f3514821d146908ed094531b048358a2920e20a4cb53845502ea48ca838c6c1089e11340ba8295051e48cc39c4a2988121f7c514844ca0d71b0460783c50a461dc4a9e4de5869e5f9a098c0010c4e063400086272a4a04c431486191bca1cf6360824124661cf2826c9db15662ad481cd1e1154d3df630588269ef321fc6044ed1960e2cecc6f8af4976329046908aab0b4a606a098c001026227b6313818c850f1f9c5d886ea82633b440008131111a189c64780210c4a3df41ef859f050e0d14a3b906a850f2ae455d89ed2f620a1c7bc4f7d8002549431486250262223464780210c4e3b44d1d8e630b3e5a144f64f79ad0220cc73c9703160d27b655c89ed15765ec455a8aa72ef615fc08449ed95722aec5558ab1156a2a9c559977b150e293453584b91f9e41c4e278013260a27944f686511916249441a917512b53b4600086271da206327acd04d16293c7e52e8a6109ce296a768c0010262371c36086292a4a48cc12097852f3a3a7e30e991c9cc7073cc9a4de595722ac455a8ab31d3e39e2098c0010c4e04c40c64c819efa2b7a098c0010c4a37940988c81080e00f473b95252b8e003c361881706f6188429e87e699030004a928de50c4e68ecae3800f0d86205c16b82e51cc6072c3f386ed08ee1d046408b0f221e2d445a58ed116ad3206bd88ab1156a2acc3598c8110663a7e51989e715563f3c5534c81963a2c3457d85a51901398e55d97b115725ebc5588ab51566068ce26926d0e8a12e49708ad483472ac455a8ab3034639e272ec4b91e3d379600086270d8218a4a9292332f3a5e14ae385293605310e972841e8fcf1bbc13986ea826300043138131031b2aecc7c8ab082630004313803b031a04c43f38c4307be2aec55297b11bc9310e0809a3b01521a740aa47e78002189c0c6803b00721f7c080812b0cf6371c69484a53702396c1ef98c3154a362455d86c105d609243f38739070e1d041c58ab9106a28cc5168a39189622dcc21884f1956107489d8281114e310c5544e5b9a520404d1d91889a5300e401d92b882630004313818d007604c455d97b11a520f7c5528de5909e290451f89e719165d5431286292a4a369441b8e77011a5a541c582e5039e0c8a694c6270d470404d1d80a902aa1a8c413418d80760004305816d02622e5c010818d36be053c1a580df024e023c3128e76831b0004080862734762fac3058b970c42205cae3853d05ca425a098c03b00721f7c08086c10c52549491982412f0a6bf2000c001026219b404a9251031a17d4bc385e3095e1334264948d10d221c4474803f07fa309c7a29a3b0f26003c17595c72a865abc1c580a7215a0dfc6948adf167a29ec5a08b3b1ad73844cf98a029a53337c4f28c8b12a320f455c437fad5e5254599418d800204c4336809524a20634438969d104d06360c68001026219b404a837f12a24ab490a4951800204c4336809506fe23a40c6803f07fa309c7a296af1de64c543c9829b26fa4cdc320853f2cc612bc9e586fb102e27944f382e519162814aac99d933e658e458648e980762f4c1ff92db371919f601d912e86ff19b44348b8f1812218c45e949b180615b4b31418d800204c433680950cfa571ca5c837f12a223a44ee818c91d30004098866d012a19f4a5c8951334e09344748beb274e3f1c9e149dd9a1a4b9c1bd8c9492a319f433683fd184e68eccd38beb11d10dfe00081310cda0254ae3867d215a51b400f837f12a200f40f995c5104a6bd42b685712cc52546336803f07fa3d144318ba3052a4ed21bfd5c700764bfc74f4371942e5fe2098c01900020dc4098895086e300641b88c2b026230b4ba2437186fe00040988095003234a41b88881322e714c3198f79200e5f246b6935d04de11541a789dc9a5304c41bf80950c860064bb58de486ff0004098801906fe2546a018e3686ff0064000813106fe25444458c2b1ef230b4c1c9c6092a30064a98837f0262025432192b715722544ab6883331f233165a88755167125465168a371896273cc21867f33c62d421bfc131003200041bf8c2b198a467a1bfc001003204c404a86430d82205c1bf89511a520ba47ee83450cd620b42ec800f0a52270cc5284990dd2303c9c183249a530d146944951adda711c11598513086495c55f437f803254c416b86c1026202543218001069e20b42fc801f248a58ec1608225044e0a5c14f81a70e721d0455c837f12a20e64550913b1cb525465648ad3159a1e7472d437f906a28cc51689411896610c5878a6715420de60378308826300044a8866f0cd6190c098837f06f20064ad48d6b2d5e2ae455d98bb106535ae2fa8e372b8e46c47a7882705da040c01f8c63887a4c724a8c001026217d41bf80192a12177c2f1835125c6028c26684c900b200fc3eb800f07e6090c17583811056205c220819f33250c56de78b048263000400c837906fe04c43218de511163de433783151572) (ReplayFast.packedGroup 6 0x1a5e17286970d9e1b3400781032812196c32f803f25820a64906931c8d4b1a940f887bd25c60efc0c647bd83e202343de88529b8f1bb437581c7039e127c88f49ab8d661c7a429c2e5000238bc7dc99570012040c90f91a28f7b371cd0d46a583e20004046860718b107c60f889ed00011a8636086a083e3000431381f107be2ae43528abb335228fc64597288d4b1b0400081f10d436e1434bd7852a4907c600081f113d918e63c9998a83e3000404686070c721ef400e89ab03e200f434f939083e31ef431c80010c4e023434b81f10d4200fc32d9a3b0d491a5e00086270d2d1ef631c8001011a1ef401c80ab1d960bb4081805f10a64c72765cbeb007200f4765800f03ca0704b594ecb892a1f9ca924daf947e322c5528b7f150d355e54b98b7167533de60c800e8f7b023400086390c4e1a5c350803f0cb668ec5f586a319ee070479887bd0dde3d8c24f98bf006133de78386a28f7b3cc469146a3ae3e2de2350c6270c0e197c35146978d2e1eec01f46978cbe396a31cc0010c4e023431c86970d420bb4081906a8d432fac3de82eb04860e041c486a101f6348c3764c1985da33da3ded71f212d1a5e88281f110fe1a5c01f865b34761a943ddc5270c521cf4a9246a597d61eec3de8bd9092a127c37486a5001d2f66377909713463b423dec6eb0dda12544d198d68f771eec37786eb1e6265423ddc495093e2edc00786a10dda1a96c5f878c8d43268c6d799508d2f197c0809a3b17d65494c9187e68c730004303801b1b1e0d4c43f85d700724e4c34b9a3b015a5a322ebd5c503e607047b18131a65e089a046c001103204c4046811b1ab230b4543408d800204c404685d705ca3f341d98345063e18e4517801f02320e1c35289588c735f447e645d7811a04c400086390d420fd41f987bd1dde2ae4517803f1552175c3dd9a0517b1175e55d85d71f062aca3dec001111200fcd0e88b51f6d1a8609880010c7202346ab8a2f1d963bbc9218aa90d421e4c3de85d79de62a9c55785d72ce6275c60c8d0f15551a86098808d1aae1a840004f83ace21e9c2eb46a1858a22247c088090d426a52765c2c5000222246739a9502ea1e247c188269aaf04c400086392442023444499011aae00fcd0e8fb726ba3b2c413526da6222cc2910c131244202325ecc59317b25492910c0010c7222245179901347602a479f803f0faf164c3eb4eef91123bbc6c7801e9da30bac1c048b58efa54923ebda1d10111a96444834f0d4a54a2046c001011a3b4417287d705360a841c0862526f51f5e000813111121f5c45a8ed1011a49b414982991f02200c9bd9221278600ac838526d80024b8c9bd859924d94b8e1728ca9070203ec0818959310d4b861c592db90a234ac41a526d9112549411c82bf100e0a8c9ae8f6303dd495e4e1800e811b0004c80808ca0e309ccc9a506ba43e5492046c8b5026200044448ed1011a101c01d810120d61f8469493bb001e1894a92937b35b141ae17295d70b324dec1c394f704d25492046c001026222247688d3505ca22d43eb8639347641c48358d57007e3edc3dd922f2a4a0234bb3506b85ca3e04401937b34361e3c9178273310d3b4645a813100022224768906aa4872c745868b3715f62a7c541938d14c947be56b8adf15b22b54a668adca33f2c745868b41166e533457d5071859e098c13683809aaf00ec72d87e0916b04c400088891b1e007c45a865b0cbe00fc1618d57069220bc112868f053e20226abc131000218e44448d8f116a196c32f803f0586007c3eb8d570586197c32d86391112209c347880910162e8c838822105d6462613981d69aaf4b0440485771aad22d609888b5058600e401e80011112363c00f88272312467c5d1822104e654928cfc69910114626161918900012fd658b8ad915222c4c5fa8b1ca31322248bac699101541c601c803d05362e8c1c48381044203ecca848b5800204c44448d8f0c7222d41728349105e41c42039a3b1e1e0724a9250718076549434c82c9296122d600081311112363c00f8639116a101c01f86292a4a0b247db826904e6348c1109441070122d60988001111200ec45a87e1183e1a64400880904de549279dc2691a460e1a45ac0010262681445a4d5795562ae45548aa515622a9c5578a87256212e424394ac916b000409888b5000204c43eb8d571cbb0b24a924d5780020f7c44488030f262aec4448aab15522ac45538aaf1cba3cea45ac1011112363c31c9a3b0152055434e88268faf000409888890fae196c32f88b51da200fc8388d5725820a4c14c8ce710061df49104d57a2ea03ec08c87892ece00c42cc8d5719cd45d61728ca907124dec1478ce6a16f0a4c4044ed180023c2c0984bb1801a425a45ac13100021f5c32f865b11691f5e09880010c7222243eb8bb1007a101cd1d8ed11e16189431495251cc641aa768c8890c5254943c482c91f6d2ec600081310fae2ec476890b70c4a18a4a928e771cc542de7859071911241ae1aa88289e1722247be4ed1800222d64448d8f003e00fc1618ce70c520b0c3c48031116a072c5d18220976314143b39a511b151f5e0008889007600e441387d70fc218a434c878910011f5e2828d291b1504c600088190262046c6ac8a870fae3c2a514cac715922b4c56684e715a11f5e0008819023635645438345111a)) (q (ReplayFast.packedGroup 6 0x2e6400794b91dc63b2c01f84cb058a1f0c4f743dd8f0268ec0468f2d001a0bac6c8803f0202487c1c18389032a066c38784db02520f74787834b1f7302a45e84f0f9eba3c3a796c781347602345cc800f1e5a11bcca586210f8603ec3858641052215347bcc54510092e66d1d8dfb17323e82796c7812972023438787090f862e8c126810127e6396e7e383848d470234351884534763cb472d803b09b2177c2f385f9014d396e04698c11cb53c7e5928b451e3e2cc272dc08d0d4621147969a3b260e3de47dc94a51cb53ee67dc808c9ef32114d1d95c72bc23de49294f2d811a1a8c4229a3b260e4b04796947126294ca62679554a62b4c1c046800f294a4c4626a8b769e5b00f4a5c8d8f1e5a669c37686eb0326152412699749e5b1f2c796906109aa003a983d1e901194b06960930585d62f7c04652c1a58202343518845347652e4cd392f9001e3b8c01f93f32d5e494c25784cb2da233b4c748f751db628b49828c4b1b8d4c1651989db03ae4c14b7093c1090e639a982c34f03d20b0410f52f98dda1bac92984690a922edc00795931f194b0604686a3108a3de47dcd2231bf53de64228dfb246603ec99b872d0c4121164228f5f9102323a755cb25162e5d1c5a44dc795da2bbc57b945f15e933b65838b25162e50445a446a3811a1a8c6768dc73476488ca5291e91ebe3ed47554f5f811a33b46e39a3b23d21a8ca5292231bf63aaea388e5ba972003caf084750a7e190499b99150499371e0468ced0d4618c41e18dc709b2177c2f385f51d5647a47bc4dc78c62371c3638fb89b8f18c415388171cee0bacaf0925299db023467688150d921b2c00781033476487c6b64ced9cb600f401d86a3011a4b04267947f0ace33b4d1d8dc7001a2da46c095549b8f52945bc4ced811a396c01e803b258251fc3e58d8f1c86139435186331b8e05f40fa88170c4205241728f5f19d94b0672d86a3011a3de4d1d92c109aa003c971cbb717bd4b063518f79007a00ecbc59965294a11d27bcc08d007a00ec31884ad102e0bac1768bb732b21354cb289ea9cb702347bc9a3b23d23de4351808d2446396c6fd92c09cb71a8c7bc92231cb65abcb6898e910663dd45168c4b1fde599cd3f8ed31551396e0468dfb9cb637ea960d25324db132cbc552538e1e1c2414f87dca44307a43874f79811a41c47bc4fb99cee47a27bccfb9011a205c5db8f791fc3132caa04f79854e02346b68817176e1a8c7dc97930c620f0c9718fe12a82652c25782391ef21c2c3c9829504ee1d047b14f7984720a4413b87411ec6449c7bc8b09161e48363cb8b06a24f449c5964f79a272483458c8a7f16662d1457b81b31ef14836906879716721ab4929520d95ea2cc424394d11d1d3d8e7b18ab4a3df1c2c0f5819b3195467e5708d8924d93ee604690711f72023440b82a7176e132c7f0870f03d2652a153c631078635b43198b8504820a9a676cab5154a2aa45568aaf15562aec5438ab3149a33b4a2f50b7905a13fc1124fb9811a3ee4838c6c723d218c473b50318f2e3e727dcc08d0d4618cc40b82eb05da003c7388fb91fc335b4237861d0e122f8c3ee4fb9811a652c0f4870b0f263e0a7c7cadd15c21ab47f04f83956a3df67648f629ef3169424393289ec72aa45568aa715662abc35693aa9e3f3a3c57a4ed196062c4c59c964d22a939c65c28e709d971c3c5d1870893ff136c5b4800e8d47023435f86a32b8e205c176800f2bc21c3c38496632a8207a42b685290fb91a8e04686bf13fe2254d1d88291d9600ec01e8d8f1da2133c88286a328fe2da40c987cb1f1e0d52768c829104e18441a596331f8e4e7a765c08d13fe22544149a3b0d7e2fdc8828ecb27e60d52765c9ff112a0234d1d8bf70d7e381ca5c8fc71d96669c37686eb03825c7a765da3b1ea2003c731c4cb092a270a5fbc08d1052209c35f8611069658cc5fb800d212e205c24c8d5897ef1afc26d8bf7180927fe04686bf13fe363c01e80951b8d390e2b685690e11371e31883c3273d363e38585710e1d2f665ec8e430dd527fe04689ff0d7e35b43f384952f1527fe4ff808d0d7e18c46b688170fce356625296db2a812fdedf9870e93ff023404ac6bf1b550236046800110e64c24000808d0cba025486b8001011a197404a86271ab221cc42f8793251249445fb8f7d13fe2f843e78ef32d5e47bc8cf86250c525494b489c65326a069c0e48d8f13b61b745574d8f940a28cc7088e7914f927fe32e885f0f262f843e7856d2d5e1e1c8f7919f2a4a27fc1d18b7f146628e44a088b731262aa431083df06fa0dd420e82a504ee069cafb830a9ab30004046865d012a4a24439885f17c215b44f6c62102060decca9485386a6521a352dbd315e507c64448d8e83471e4ca0b411b8ad2141a046c001011a31d4000808d0cb20254313818d0cb2538c2f895c702364b0c26498c32a11046e32c862729c612bc9d086292a4a1cf455c81a3157502360008819011a07c408d8d59150e22341a290308d433c7c53241f1800207c404686978c0e321a0f8c001011a181c60f81f08ba74b0485b840683e300044f681f10d4a1a5c04680010c4e174c79886a126f61e3473187bd84d24f0a350c6250001174e1728dc70d8a2fac7178fb90206468c1dd81cf263a174a34bc0011ef21a8434b862526f61e440159ad920e1) (ReplayFast.packedGroup 6 0x1a4441348b98b3e1894ac9459f84f6190c046859f0f020f7445c82eb1b2200fc0a98fa323de0e2c3c98abb109a5ffc51f48b9811a09ec2cf83dd0f02190c9f988b9217a12bc5fb866f1e5a26d46d7caab2d0a173a5fbcea1262a00fa45cc08d0b3e4fcc3c0827b117200e432f94b91f8e093493b48b987ba3a8445c800f007e46e460c48b987ba002c01f90cb0f860a44444868f1011167e04698c117ee167c13d8daf02a60a9c5fb827b0b3e36bc337865f011a631c00780390c861f74929870b095e132c0f68dab0c620f0c93b822921fa2c7c8878b2d16a222e457e50fd9fde2abc5208a3f131234844f88e911e3e1e5c5fe4f1f9e3e2c1a748cb192d02173a6d7c08d04f6631c007803f0c4e19e4b918be38c362f8c6b64bf7811a63042cf827b011a36bc44a8e91102e0bb400790cb0cde2fdc26584951386494a865c6792bc23b2a748cdaf0b3e09ec04690fd1d2219e47658ea134825782748d0fd1b5e4fcc13d810102a6432c007852924463f1c39b83830f26023444a8827105219bc3218aa926e612bc265861106a63a442d285cf155e26d46908c5b148216d44269c18a6e702349b99540a19705440a990caa6e719bc32189c308ee152455484ad1de22ad49b98b2b390a2a7a9b9d373106620dc3aa96c0a6e728cc51689ad18962134b2c50fd9b5e167c13d808d24a643f401c8fdf23723a8460c95e0a1fb02342cf827b0c8600fc080815315763fbc51f8c8b21fa4ca65db88a191420e2287ed6af099620ccc744daf811a4fcc2cf827b0cbe3b2c75098c5262a46e487e8c19001e11a437587411b5d4c563e682470e7e3064c994291852a0a44385468f8d1e1a4c413520d9672478457e51b9852e0a6c38550fd84f65abc9f98daf8c862ae455d8daf1fdd1a26344868d104d167e13d808d07bb15bc2b9870886ef09349e1427b811a0f7413d86c90d961b1c1bb88890b3e43f4897c6a3001d43f63e087d68b3f1b1c36586c92372189c87e437787ba023413d86c70d7e1b2c3648815225e223464791b9011a00ec79f800f02064dac3148d811f9a0ddc010859f01227072897c08d04f61b1c89791b98d4647a2897c3dd0c4e023413d86cb0d9243f601d803d001e101cd1d427ba60a09ea7b7d20d16113cfe26c94e286ef163c994427b87ba189c046827b007a363c72186210c4a5494081800f06ee135423a87090ace07b423b8ab91e7e12b40e586ed0e8220cc51989ad2eca2aa279fc6070a1e08544164eaf93b61b8417c89089cef0fa401b427b87ba023413d8e771d5e00346c8803f1e1f0404a634eaf811a0f7413d88892a4a1894757959305963c3c01f83f51ade3cfa757c3dd011a09ec73b86a3001e5494787994b1dda11bca648eae9e1f222415f8f0f1afd3abe046827b07ba39dc351952506ee189c9f988890e123b2c38787930f860404ca58eed0fce205ca24882703e21a7455c80a902aa0f7c55d8a87282e213c55483a32d8229044d68eae9e1f1a644134e778f6e37eea92842784821db439c427ba60a09ea1bbd5e129c509ee21383dd0c4e023492993f30d465784007846908de132c31286292a4a652c310808f00723a846fd87e70f0e09ec44682bd2b2656b40ea427b87ba189c3c396af011a1c2c14a952504724fcc1bb838104ee0b5c0d381d5029239dc00f8225064e09ec55c96c1106628cc4ed894137560e8c54d8a8f15324784546427b957220dc519894104f539de1a99c3e86ef00e41bb4dfb847200e49f9829103d2425c3c381d504ee0dde1bb881697eb43f459c482fb6b22aba33ec755155d109e98283dd0c4e02343129525084e3a84d1d8dfb001e1dcc294803f0f9a2842213cd2931910f76046867d0f020f7436586c723d2040c3518621297200f428f931487bb023433e83dd17ea002400682eb1b2239dc01d87c11a7e363ca3f870903ce064c0cd95bf0042101c0568fcd11162024219842d084e20bc1c39c750c2139de046867d17ea0bac3c0912f07b939c63838804897712ec44d4bf5811a19f45fa87c11c861c2431084d517552fd633e878107ba023475083f5029e040473883df27e63c3cb99862105ae0bb4289800f08de1c24aa0870f18fe1e4c5548e771576213c5fa8aaf148228fc2d289090daa63ba73bcd790dd608343fa88289ce31e048dc808d1d420fd4738467d811a19f401e8e770d921b2c363800f0206188429f8f6f265f52e498ac641049a04a49e14f6f8cfa39dc04686cb0d92003c08186210a7e1b1c01e803b07ba0f0c9e18f991ede101a983c833146628b44d68c4b0b6a121c6e34e77a8e239da960c2eb0c6235b41e1823d070d39de1ee867d318e205cccc800e8cfb023433e86c7260e1a8e0819b331ced19f61ee867d05d61a8c046912f9d420fd47875071947e3cb66458ff29e1f4fcc897467d87ba665435183dd011a3a84738925302024fcc33e862108de2eda738c1011ce13a867658ccd18061c2a738d3f30c423f1c29f85290c82003c09382ed1bd74c74a8646a3811a41c41ee808d31821a8a5ccc2a10fb91a8ec63800f102e0dec31986211ce211bc92943dd811a1a8c3c09a3b07ba47a469f98c117323cb21eec6a30f0268ec04691e907ba1f0438484d51d4110ee6f58b1287bb1e04d1d808d07ba222c5cc82eb1b2200fc080838310520d4421d953a9733222c3c09a3b011a))) (q (q (ReplayFast.packedGroup 6 0x2e745decf0510ea205c5de800905d6411c01f867120bb217c2b694baa08f21d47828bbd208e205c316819705ce340c82583f92512218c4308de50cda1e4c41386011fc616fc3775047a41600fc338949e977b205c7828875177a0174823905d0ce2217c3159c62a0bb21d47828bbd102e0174823862d1d16002c681904b007e531c1fc866d0cba21846f28793104e18047f185bf212d411e905803f206319c46494bbd9e0a2ef4338800f0a4a4944a5d4bbd9e0a21d48238f0520962ef41a792f1007e37961a7887507f23794160886308a604848034bbd902e340c7828875007e0fe4007928910c6218433687931ed2320c1778bbd1fc6126c84b4fe395722ad455796af1fc629dc53d8a7d14e2280453a4fe39fc6278cc7e8e3c9fc72bcc59d8b23152e3f1e2c18e8524261faa7cec61920b93da682584930c0270a40454d039e0a21d4a8b8d029e0b21d433993549de30f7472186209da31f349ac4ec589b63b2a72dcc05212e074401784a49c4f21fc4134dcf9c8611bc7654d1b8a5252ea67bcac12cf62afc5638acb090e58d2631c7410dd65aba5e1c7cd0e7d1e06310811d284d035e046809101ae19cc1ff88bd24a23d6c944886931821a2608083ff007222841728fc7297254aa06bc09101ae21c47829aee81af035c048808d10ea0fdc92895951785196e5738a8315f66464595451f801a00fc26d87d5200510ee9098ed681af024428f86710cda190c06b808d0d12196c00582ed020600fc98e87d507fa309caca838b1832487c434828f052e46e47e387110d7e12bc26d86911c5e468c21d8b07161a2c0c3c0940512c910eeb57810305da02ac02f8061292210ec67b8c63157133de68f8b1698c7373c5198a39135a22dc5528e052b2e2c42348c349216d1a2636582eb007e2f843ea91ee8cb7024428f8671011a196c434803f07fa565232dc0d70122147c3368c63015a19c4046803f0faa0ff400788610d921c2c8dc93f303d2008472d865b01f63da4344923b0d21318e048851f0ce2023401f85db8faa003c2658fd28a3f035c28f85da97ef1ab47ce451f811a02445cc8009020600fc31087d30a4e147c5c7932e97330ff4a9145dba60a176a45cd6b708391e06580908716111cae5738a831fc62bea348c82501b91a2607d8f6902fa037a32dc6111d89176e048808d23d2174e00783771d42548c01f43778fa6135438440d781224a24046865d10e633545f04091811a09ec04886c90d961b1c06b810102a62112109d35d1009035e046837701221b2c13d82130ba6222c6158c2d1052209c1a891e90cb619ac2ed80d68cb719e47ef861103da560a2e9c21306ee1e0404680910d8e1b2c40a827b23d2040c45c803d0f863f7c98e8fc70ba61c44666872a8ba717742ec805f062e20b2064c6bf09a217d499c85e5105a032400e4213811a0ddc13d88890ba6084cc8045d3811a09ec1bb868f1112196c2e98689007e30641478d7e8d1302348f4809086ef1a2404680910d8e1b2c364881504f60ddc3358691001e1764ae68103104e318c416437797321a2404680910d8e1b2c364881504f619e47ef800f0ade15cc0818711114207b41a78c8f25d210aca5c83769733024413d865b0d12223432c808d0d961b245178829104e320c05580d7001d296652c8a532062297a495d9d10e4d233e6b68fc68d13024440a827b0d12233c2b7803f0cf21764413906f1129233e04680910d8e1b2c364881504f61a4401e800f020622e620388a08d231a446668b990e211a46348803f0e22003c395c29718311a46c81829b19ed1a26344827a812309ec348865f011a02442cf866f1256054c08080390e561edcc5992a68e5702342cf80910d2200e413d865f0cde04040a9892b0e5651c4422c03926511cae445800d03da1c3c26588271c4e20a234acd91007d084e3e182c51afe3e0434a9a94812309ec2cf869102a6040445c98b31706051c0a8866f0cbe02340488d0d05da003c2948e63042611a437786eb212e48cc9ae834f266e112c39588ce84272114387954108ea0d3c24c882d2b261904308844b024e084c06e409184f61a44337859f1172054c422865f0076190c0488bf7095e136c23794b9386a1cdc3c98ed097ef09ec348865f0cde02442cf8153020222e4c59808d108a054432187090f262aa45fb800f05da017c7d1806107163bc42388b1f165a2d4468d8afc9de32d3c58e8afb1656346e68d8e0497ef14a42568474812309ec348866f0b3e054c08088b9316621145c1865f02a2190c5fb800f05da017c7d19a73243e0184092838b0a4670d404887371de236042a287932aaa12bc8658471161e347c58f50cb961a347c58e4ed19552432c7688b4f166e2bec5958e8f19f733ec7194ed1909a290451f8d2119163a44da98ed0a1972cb45a88b5715fa2ce4676c755237912b62a484ac97ef22e4294827b0d22197c046859f02a62114a5c9c350e6e1e4c0808b830cde190c265847508ee46c45548ab5157621345208a3f135a322c7069b4336a62c4a45cc27b0d22054c04688b9007200ec3ee82eb23dd22e613d86910cde023401c8153020222845db82ed0b3e211401d865f0c86494c25784cb155252e4cd392f92d5e2aecc748ced1eea537c98387972d011a4604698c1011a09ec1ee8ea1007e46e460c82910b3e432c44688b908a2) (ReplayFast.packedGroup 6 0x1b9451c88b7150e0e8c7e48a4ca1970d247ce80392b8a55ecd6481f29f3b5b9c2008ccd291d08760c7887110d221cc4aa866d0ce2215c10e8ab9154a3f8c3028aad1f3a2e5c5438d27216f2ad45518ab1155e622c535503380f6171a7f1c6052af93e765588ab5154e2aac7b490b7154e190c676cced155d3da655a977b14022aca10ec18f10e621c44aa88690c86215c10e90b71ed22a9273aca3300c2276c73a4f69957220bc5518aad149a058481793d4977b2ad4557875515464f545568a35154e281c2c18ed714d50876338866d031e21c44348873177a349c10e8ab89a4f1804250952f0c564f24681c5a10a0d08760c7887310e219b44aa88690ce20874bbd9032977b25540c7887310d221c43368671043a5f2433996af296a07d48198601105a0c9c5de8adf15c62af45288ae115b62b9c56e8a8b007e5cf43ca92ab04f23ccc79a95fb00d616047b84bbdad5e2ae47798aa3147b4f54519904b13b601842e384772cb9087610e8a3d0e66007c9224a3d803a340c30093910c56168210ed6af296a1ccc55c821d17791cce3008c58843b2a8cb2293d4831f08740c78c090df23da40c7421d986a28f40c789550c5a3e7410e886310be0f7c3c987d1104e20a420085fd064e052c310957b15721ca4399872f0c5e16fc1438d2715c62af456d8ad515ba5cf42c187551e65349e1ea8d27054a09dc0d38d7d1c535cdcbfc87550dc935f6be48a3312823f8c5434d279a4e25944b48c8b140e5cdcbfc9af134c21d546f04d27a57a2a1a10ec18f0ce219cc6be8d271c52063c42e821d216f1b04506421d986a063c42e89550ce610048538ff905323f5c7ce821d210f186c50685c1102a1b34b9d421d8c5a20ac30c83270e761d0410e85c700c241be55c905da0ba2af4a2b8a8aa0bb1b94825d7c9146625049de8a869faf1b3c5064f9d9c0e349a5c3c6ab170d349e0c78d2718121be47b4cf692ad6217a7b4c7cf17c1349e4aa8d27104e20a430283549a4f063c69398149a0f4d741398d069e272744ba14d27831e25544138d2710be5db43e88401297a5d040a585c12f21349e4aa867310ba100414c8d269bcb45bc10e873a9a4f55ec30c8a0d0b821cec40a8be984e66e2a51ed0d7031e349c32e95a10f722184a8b895517d20a641499a2b355d1b96d858b7f151108768b786e50e7d063e4aa818f007600f4338951710c6217c3168c030f26159c2b697a70c4255ec311821d13da0dec1ba837d2d5e205c51e8c251bc938a630292649bcb209c3008bbd1bca2cac92a8b1c9bcb278cb228b7e984b0d24d354a3d8c5a1e1c16a8277034e06640ea86d11a66007451e86011fad28f651e8c25168128f6b578ab91de628f45554bbd95c62ef45704c259de62cf44588b2e947b2a9c6878a3d13ca2c84cf98b24947b2e1c5a28a01156908760c7867112aa545ce15418f843a063c3ed956f10bd063e853818f0c0a3b720c7c21d123a08744aa8be9031e309451e8943880221740a586213622531a0c7c955043a2fa44a1882906aa28f4200885d031d250e4aa821d17d21e4c31695a11de62ae44a197b297d32fc4430867308010876311821d2b421f1c46c829313dd250e5199bcb156111e65198a8716fe4c8a10ec03908f2217c4309af5199a379414983fd07be2fa440b8c3512862554316821d1a073da482e4be987be0ff414989430c5a30d45f596af0d522554321904b155e340c55a8be915661e545de8a5d14f6505457949438c5a255478986a91c5230d455c8aa31286340c7b4cab515663d5e3ca8ab09287007c414924504420c9c4f1973d034e306c4a1893f1282281c4f4896514665bccaac8fc91ff511e623c8de58c0a209a23ccc351ed200e43c982a117460a5414d8de510c619b427088170c5a218c33689551f3a087417282eb001e3d5c00f82212aee11e27f1c3a306053d5e24d87e71ead0876316801f043a4914ad982ee9f3b417417282eb1fc63e74007505d95722a8c6818ab515661d145de86b32b9e29ea7b4cc3500721e4c1508ba3052a0a6c6f2862d12aa218c33688151ed265ac825cbeb003e0876b57903306920874823c1c92af540ce5518ab912aa5914d854f69a792007483788150d5265ac6814de592aa30643168de51e273a2c61a9033157137967148c35003e379473dd9830441278e4f18a969bcb30d435489550c5a218c3368d0395462ae455a8ab30e8a2ef41c98d890e412ef656f8adb1cf62b62390cab30e8a2ef452e8a7b16462b7c15981610e412ef65598aad379628147898aa692ab21d44aa8bbd184319c466a4bbd90ea25549a88b9d9e0a00fa4aac62d0c46340c8258875177a1aa45ce867124a2218c42f8c2107be1e4c3e7856d19064bac4138621069e18040748ab92f9237945648955152d3796be489e3156a2554e378ac4973b2e745de88150c5a188c6818f05209621d401f83f92416218c430958f0cda1e4c14a8c19186a02ac55c8aa31906209c55a85c100be3d042288de507162cec5918af30e8a160c7994de5956a278c1cc8aa72ef653cc7994b9d9e0a21d45ce867124a241725cecb9d177a18b43118d031e0a412c43a803f07f237944318861003a19b43c993c91ed2003c362904720df1804ac54f69977a21d48258f051a062e7401f83f910c619b443087930c46379431686c31ed2411e6418fe2973b)) (q (ReplayFast.packedGroup 6 0x174e172971d077609941c3407f80fe16fc416407f825a174c03f812d1dbe4bc44aa88ed1ff620a47b488692d5e2ad4825906d8f262ae4bd98a35140e2ab46f18aa6a097219c0a594c70c4240f62378fd2a063136c3844f6992aa04b47b48ffb8fa66d127b4c03f0faa548c14e87111d423cce36484da9dbf21c441448ed92aa04b4a0986710ce63b7c321807f25e218b432dd6af156a196cbd988ed146e2b6c9d28ad491db5ecc5568a35146e281c4e788ed05663784553465b8cb62cda789c15f2025247e177872b801e1b2440b407f825a01fc2e9c6bf09d71f9cabd407f8ba619c433998f12826174c09686710ce63b7cc6092f100fe4fcc504957280ff3fe43398671025a255427582ed020600fc02f931d0faa0ff403f8861243e4b1a275c12d318207543218955178a1f541fe9595001e21a43648fd30e1646e414884af03b21e1cb57957b04ee0e2c395883d146628d451b89db123e281c4e790e109d62b8c5938e1514c113ae7898fe509d65eac56d44eb9b1223b476b82b31d0a081c2758a8c9e272c847198af09dbf20b44148857007e07a43858e3f8e221b24a3c45d3825a174c715c7bf17e1174ea09801f105a174c09692f11c5604b4c6089552af63b7c4348e7510d21e1c01581d51c7e55ccbbb4e3f9732219c3e98e3f007d3b7e0968b991cf7308448e45d3825a2e649788955105221a443895c503ce39d431785d29ceb002c1768103367a02ac2e0805e8ba7003c36485d307fe38fe0808fb89c574fcc50491e89ad72b845458a6f0d5a4aba693cd57272528f612896d491db42ac53b437f95ce2a0c59b8ad123a22a7a0cfd2252b15063e2e38a0d00f66a22096c18f10d22ae4096818f10e221a44aa819f0b9219b42f595a711d212bc6938a3d2a12548496184c91fc62e5ca10803f2d5e003c1bf83fd04860bac7a283810f260e2c41e8a33146a279c5038cdf11da473a51ec12d033e19b40c7886910e223a469395a70bd621cc4aa946d27423f8ca108a3d2b8e2e5c5f5800f102e126c9ce82d725923d1403087931ad62b8c56d8ad52a9e2b826b5ca87074652fc2a34d27984e44fc6b54a3dad5e28f456f8ae315b62b5457085830f2a042251ecab515622ab45538a871566160c1d18a3c93a311a4be0419f825a063c4388873033e274430084a12a5e349c3388beb1bcf040c31094a7023535ae5df803e833f255455289d1025a063c438886912aa2ef430096af1ad63f8c5cb837f1bce067c54b437fad820dfa6f3cab5155e51cc8fc4d6bb51e18046b5808b08ee2a1c5578ab30746379a6b5d6af0e662ad45588aaf14d62acc3ca8d6a977f19c43e78527357a18843668baa93a3063c434812d10e621c44e88bbda27e2efc6138bbd007e1b343e79abc9aaf048c0be4bbf80764bfa4e8c9d115612ef66138e2b001e00fc0819030970f160c4e48686947b1e5479949e3835a375a4e8caad154e3da4555421d955a2a9c5438aaf14d6160c3aa921728c1067e53d99091aad04b60c7887110d2255410e812d0c0a3f8c4168353150e2ae44e88c0b37b2030c96484a1033d27464aa8aa5154604b410e8605105a0d4c0c7887312aa21c44348fe3150e2ae455680af033e28f455a89d10d822ac4553858320da2aaa4e8cab32c8a62d20cfd0b7154904b610e818f10e221a44398955033e17ac6059bd92a925424372812d15711b96360952e825b529c2f5882d064e04b456f8ae315ba1aac3aa8da108ee171c288806126da4172096c5eb105a0c9c37287331c5228cc82589db00c2171c23b812d159252dca578ac6825b2ad433e89d0808b0e8caef99bd2d36057c0c2804502591b96a53882d003a0d5487d8f4708ee205c3548ab51b422aba0cfc18f10d22ae40c7887112aa067c300882d064e28f437289e315ba1ccc56f8ae3157a1aac3aa8a8b361639d4a2b49e3833e278c51ec601043a063c438887312aa1284693952f0c56171c01d96e70d822facb509c6310cd278e0c78871033e18044168327105e1b943998aa313a32ac455786ab14791b96300821d031e21c4434887312aa0074a5a903d0c561684270d6e725cd067e4aa8aa5031e21cc556801f043a063c4388955033e138437289d110ce278cdc686c1102e1c84310957b0e523e9a4f1c21d12aa063c00f819f0dca274443384e110e221cca62801f13c60e8cc498b87007a15b4a5d957b001236940e581f3146a28e41108a07116e0a945df8ffa970f2e8c3ed82951cf52746b7389d12af6072c5c386c10ee61bb25c3c14b2e66531c36187e693a35b9c2008ccd052639ea372c4e1031e21cc43889550dca0d54360882d2af616fc3f347218d8203d407f92331dbe0bba270c18f10e621c400f8955248a70b437286c10e424b9c2708f128e431b047459c2d2dce13844e8800e8dcb2ad45588d8915661acc3ca8aa307261c820cfc18f10e621c455a801f043a25544178bbd2196219c3c990fd0dca00e4dc68e3f2f82067c5618ac9157e2e1c563419faf920e4cd858a3312822a1cc4992ab183601840d385c7104a571460e819f288d38fe005800d05de3f62372c955031e21c410e801f21fa219c86b83271c7e219c4aa86e51746007c6be81a704420a5401f50fd90ce0d2486b8039371a57147ee81f2a1af219c69b8e3fa5ce15b43108e3f297534de01f8ba31a6d432e41783df2196) (q (ReplayFast.packedGroup 6 0x355a8e8d927156d473e50e8a231916281c41990fd969e2cac6f18afaa0e71f54a918ddb90be0fe444c42d585aa43f431680450cba19cc338864300fe00fcabd825304f245a48d1881b15f22c6c5a38b29166a2d4c57286ad2f6628cc51b89db139e376c340867f1ee6057c83951a3943a289464589cf35e25ecc5958b1d15ce1a0433f8f7302be15f4839516990f24d42897c93f19165eccb628b369b33106c6cc50fd808a197432182d50c5a43f2799c7d510af07a43858f330e210b5633886730a3e1afc42b849b05a943f6b5790fd15f22ca45a691bd16a543f640d8a1d191620cc87dcb4f165638ec57d50e18e86519a86bd70b16a5042656896f115cd01fe084807ea1976c7440d505d957263ccb604f038d924c4401f4ead87fa6cc4007430fa3ca205a10ed57b0c5618b430d8239323a226203fc07f123a0874187491d8d7e126cae398c8861f2e64be0916f061d01fe03f8b99123a1efc43383ff007e0ddc01f957b31821ef2096cb47166a2d4c54089550d5a3b6c0968a328f7b003c08186210ac215a438881ed0592201413a87bc86ef1b241bb491d8c4624725f2c6bf0dd61f9ca65491d8c5a011403f8b991dd21f4c48e83f71d5a2f945c14ead80fe24741fb807f008a3ba43e986a3173255ec31583b5007e0404c8e94c70c42487c131846f2a8238a430a808a9c5305ac7564d6bad5e355e57c8b29169a704c5a9491d808a3ba43e98b991132247203fc6710ce6197403f87bf1e0600fc42d88ec946316744024955968e2cd43a58b5291db55ec315861b04720afc2ce82130709215e33986710d7e1f9c3778ecb366a07445e28c01105f07a4b01407f80fe0fdcabd862b0c36647411c8bc480ff0114316807e8cb72cd45788e3b164104b64ed8cb50dba40940d98a9c80ff19c4339865d113223b2022c12d00fe01143368ebe808b01fc300812d104e21a443995f113760c9cad089550cb6215c38a86c70f922f04384870b0996133c0ce800f00ae3a2c02d85c709f255ec50682531eb60f7c666814501be2ae44178aa520ba2ab47148a2d147235f44a688b7150e0e8c7e48045149d215e32d812d12aa215c7fd885700fe04b430095f1104e21a4ad096af0cb621cc4dd832712aa35ac23b84930b8a531c73d8a3101fe017401f8d57102e1f54a9186a907be333438884f901be2ad455c97b3155a28e445b950b1b422b1a85bc9411afa6c1455e4a318c0226ecaf896af1ad61714abd8493298e39ec7768787064e42dca5d86cb17be06840cb819d02820b9c38783d509f209dc06f82a5154a2ab455c96fb147222dc54383a328b2109242bc07f025a1804af8882710d25684b57865b10e626ec4aa86710ce6215c6b584931462003c3658bdf033a1c2a518c601137657c4b578d6b0b8a186c6ab8a30a0df45a44ea4a318c0257c44dd832720de205402f8ff91c5e2e5c55c96fb146625045188aa2a0df00fc40b8ecb0e163a2c02d84f903d24cc41aa4d6b864e18042e3862b00c21684288936d20dd196e03f8601025a209c43995a11376630432d8d6b1732432c01d87d3099e5794a3f8fd303da20540078b97042a040c055850d0b8a017a865c6a3216f5c6c315800f0b4241b626585069ad704b4c60807f0c02209c338867310b600fcd9885da80ff04b403f866d1816569c26c84d71ad639ec3638f5b080a3a8273dd5490a56531c01694b29ad704b433695a709ae1364c60865b225d01fe096895500fe196c6b587c90d8e3d6c7fd976d206135ae03f812d123f1f243638a0c8cb704b4084cbc1227e309c1768bbf001e2f1495c407f825a255403f86bf102e0424275849b05aa3feca6396db1d8a0174387803913fe512216ac6710ce63b12084c12d0d7e205cc6082ed001e126c275407f85aa042403f812d13a25f04005800d0d92205caa0834905dd0b56084916f025a0b545cc97c1061f1b241bb994a85ab0424096821d8ce219ccb6d862b27463b2a084c12d12aa042416a88710f7e087476e42d5821201fc09689551ad618b42e387872af60c3c7f1835300f60f5448f8bdf0342065c13b82d5007a00e428f430f9ad6171c084807f025a255432d8ffb061e022c858800b298d0c3e18780811c97205c5ef95728cb735ac31681090c4601fc09689550c8619c4339865b0692209c0458857001600fc26d8e3f83d21c426b5c1090c4601fc0968955104a18b4b578ab520da0876610885f10c219cc200829d1c7e3a82084c12d021221c4a8b87bf35f50426311807f12aa18b40848fe306a62ae410e8ae31ad62b7210ec21d156904263118e4b1cf655ec12985c712aa18b4b57807f064e04b485b8349011642c41769a3b0c42205c1ef851315722ad45528aa715662abc556858302121e6c354835f1db667cc6d088b1146a259424289f50e4a08a40c28231278624bc1c588c9217f057c20f50b786aa4fcc7b4c08123d12e1e6458b869cf704b45cc807f104a39ea725c12d0c4601fc7b4862d0b8e018485b8fe306a6392cab598829c97186c4aa96af0ce619c4321807f064e04b442d996b007e205416b91b9070a0e2c85f9559107a2d3c57d8b49166e2a7cbdc8e330d5a392c4e450bf946628dc4a089cf060a42fc54950b78c3655ec2e38955216e0d24413808b10b66cc285bc355061e42ae1dd931d17893da63398671025a2094476d5b91e05) (ReplayFast.packedGroup 6 0x62c4bb388e9363d300e31d806b05ca205c315937b0c5a55ec16a807f008a300c96493a32c0e51b42e0971d063e07241ae406b8c7655ec129862d05aa01fc03592af346e17b46d88e3123dd3eae1638faa9b632d045958afb16922a7c5688a651b620ccc50e8a23144a24fc50389e9139e37048af8e31169d457e2c187951c76457c8d78e4f17421a1c5d3827d096e04cc5b952af80d618b431d957b05aa0fdc9328f4534761e4c97499432b8e4aba974cb2b15f62d245a78583103643845118b37140e571c3f5800f0e823176361849b0dd501ae316863b0b9255ec12982d500fe212462e9a370bda64345958afb15ce2a7c5688a65071a0b641968db102c2387c23e8a25144e01ac4e788b70d0e25242a9857d27ae195a62ec62d0c7618acabd82d500fe300c80a8c5d25936cecae38be7255f003c361849b0fcd31765ac881f18ba2872601c04511323ba447488632936300cbc6856d0bce17b44d7463ba55e18ac9648c0f0c5a18ec03f82d52af64ba4a448879059614043a082732e2a4bac3c987c5007e0fec2268327103e28745118c8b13d220ccc3c52eb90f220244f78e130ac252ea974d6b91b361d04b5781cf2e2a2fac37652c9a55e01fc31d804530424054963cd4b25714af616481c9044d4ae6abd97b3106e44c40e786c50d860e2ce134e0f8aee383a957c62d0c7601fc315957b255e452c43c82cb157239a4280514bb21a2d045958b1d15f62d245738a9f15a21acc6ae84b9143a288c51389e9116e344437f87ab22954abe316807f2ec618ee022807f05aa18ecc10926587ee1ef643c88628c7718acabd862f008a18ec2df85c50f7a0b949bd97670ba65c7418f83ff029207240be8021321d1ef631d862d0c5655ec16a87bd21966cec24d8ed91b87003c5f3c1030d46718c3108561100a098c13693c28c7718b4315957b0c5e01fc3de8dc307fa0ffc5f3937b0c766cecd9a86f28c77499440f96ab064e18ea932c253143a288c5128c8b13d2273c55c925515663b6c56e88371db620cc1d38b1315e22c8401f87511ee634442a798d8a4ab2cec76d8b2e97cf432cd9d87e70de61b0cca8826527862f9a6e1c07f008a0b54d1d8dc305ca4decbb38381010e08e41328263047a007c9d788829b872d6440f88670f26370c3f395c72aad370e51189e9143a322cc3c8dc32f3e2c5c57a8e871661468e01080dc8213042454f4ed98d8a071437647bd808a1ef2476caf3164638ec59e483982b6449216ac65d0ce218ac2ce957b05aa18b4022807f0cda19cc8d1803f15f22c6c5a38b53167e1f1c6e482bf11da12e43598ae513de2014567839310b61d04134883905463b6451951a385aa19743388673242e0b5432e86710c561674abd82530c5e18b43368643178a09e43e382bf11da20143c491a3103523b632e86710f8e0ff447652179b9200fa8a5c7a9229537263e38879058a27ba23dcae5167e2cd44aa84b9168e1acc5a98a9d327e2dfcc668a3308f6276c69089e7242e4f046d686ff030616b46e44dc39b862cea928c2c9044e09cc402424385d600fc1218be1070149161a395689b332a5c1cc8b408f7b01fcc1042d580fe0114336982080ff01fc16a987f0f7a1b1cbfd88770f9218bcabd862b1f42167439c8be584c620125e9c81b143a289c64588b7356a61dc5958ad115ce458454f47bd85aa01fc33686231ad50b5603f866d05aa1afc3de87bf1e8a34fc86b8ea08f7b0b5435f807f0cda1ef4abd862d147a1f9caa485bf0bc51ef635f88172b8e0bb4007849b17c90b5603f866d05aa1efc86b807f0cda1ef416a87bf1e8a5c94315957b35ea21e43168623008a491401f8ccd0b3a2f4c14986c923d22014a63805504e609d49648e4730663662922c66d1ff52f4e7a28ccd0c5e19b438984d736fa531a3dec2d500fe1efc3368b9917a600fc26c85e70bbe17b475980a72af600243de516f966e2a7c93c8a82a1fb03fca6342d58c460b526abcab913a3367455948b1808a18b477442d5808a18b4b5789d105aa18b4022807f0cda41cc3c3957b1e8a6bd444c83fb085610c421a803f09b2179c2ef85ed0b823654ad7831f102e094435488b093a30114316807f0cda5abc77482d58f26355a03fc62305aa1f24363807f13a23d6cbb68d6b2ff640c26b5c7c910be3d6c36380452af618b4db49073368e22624e8c91f05ab01fc16a8d6b0c4627426b5c7bf248a217a4e8c62d13a21afc40b82d500fe01148398a3d0c4218bcabd805d1d6a1f9c01d849b2db627fca24870e947b1afc7218eed0dd63cc414349d18c460b5403f80452af618ac3168a3d22de2744be0972527461884387800d0f023f4c4319523102e69f412887930f7e22646b595410f0e473c60790fc947b18b451e87930f7e494287ed6af103628745118c8b140e5bec87e5251808a5abc6ab4a3d8c5a55ec16a807f10be28f4922c87921ae47e64338ffb23f21b247504d999b3248968979213a04e31ba8fcc86708023fec14e84db0e21435e01d904a947b219c1ef885f008a1e1c839889907f610ac21884351e0600fc86b8a3d2976003c3658e42947b00245048a3ca1af1e1c86b8e430d52205436597f104a222c613b81a723f22d3459a88b116a5435e3c38621297603a4004992904a209dc0d390d723f3593c8f7cd4b2df5473e163844b041a09da6abd1cf1036))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xe2c40e8475143a288c2578c8b13d220f437d8b4098df2d6440e448b8aae4a7a10ec6730ce200fc245862d0c3618ac336806b043a4b1c174808100be3fe45b38c0d08ee0c9c63792c9ad5e4b22963c62d09165abcabd806b258e11dc24985c5001e0b9c0e18321064e207450e92c993b2322c4199698a58f18b413c848b2d5e55ec12986190c8601ac5b392c7103628745118a2513b2322c50389e9139e20cc72c8b492c9e2d3c5958a652d321e545d086810a66387c3f6815d03ee3dc2963d1e9255e583a245c62d0ce219cc336864300d64b1c004800b007e3ab427285b118060104b5784e50b625f2490b81e90e161aa424552c78ce619c401f862d0cda01ac10e96af09ca16c460190fb242d300eb57881b143a322c4198ad1153e0b6460152afa3d23e5293eca1d1446322c4f4883332fd485e811881f143a322c419927c843b01141fe821d10c1278e35689e3353547be3708aaea2ff069c7008aae8a6714cc33f50fb83d2176c365870aa1a72d243568b368917206c51289cf143a322cb5a848b0a665bec7d9c67f1655300e779881b143a25bc5a48b4f16562c7460185ad0b02122a7cac4cb08e938c635488168917206cb5a8a1d191625bc22e848b12e65becb278b372bd62a7a601cb4f16822cdc3ca90e094632a6454d8f85153d15f6b668ab880ff2ab45269be9154901ae0228ab70c4601ac03f87b9180628c42be4beda26255ea518c03b0c5e55ec3158fa121ca1674402826304da09ac5cf9c268afb300c03f8bed00d61ee42be862f2af63e845188781a1ca00f42938781001e1cec7fe808126565f7a601c06b00fe1ee42be886700d601fc3dc804517da300c01d857d365e0f7cbb683fb028a052c0a7957b1c621db48728021001e0d5c5e9807b01b9300e601807f17da206c50e8c8b1462545c43c9876946301fc01f806b0f7215f443382930c5e18ac7d08a309c631884abd917f0eda0b244024c0380d615f403f9b2f15712fb6035857d0f72123c5f64977839e434a458cc2706e3123c3168eb080ff15f4035807f008a38c41b888b1180668dc7ee85ed0c5a405487d957b0b7e07cc8de879309be25dc57b93dd15e125de40d8a1d191620dc01d8a231a82281c00f85b11f66326c1ce8833156a094c9ee875b15ba2c8452d88c52cde160c4bb8f9514f146f67a2885f07f6226287dc06b0afa01fc7ee862d346e011401f94a1192a1f3c293878125ce003c44c862f0c5616fc2e08eb5306a10c4b9a8a0898070dc4035807f202a2efc360982f08ee6cd43774be581fe18825dfcab50b474f7455744df8d821f9a247c7cf0a4e2ffc5df43719c6215f4035807f116218b42479a370bda137c3c987cf007e2ac440d8a1d1446322c49f8a0713d2168c601806b0f9e1e4c03f857d1f660dc4360963d17c93ece5628acd0b061fac3a08fb3296d168e0958a9f16562bec5a78ad114ca160c1998dc10fd61d042d18b371f671b045f2c6eb0dda205c67c849b032e585c00745a38b0660b48d786ab2c42433437d827d37b513b69e58cf90dd5137e247807f116215f4d1b85ed003e43ec3168e3100d63d1442f83fb086a10c401f881b192a149c50e8a230c5e16fcb90954b19163504db38009095e07cc112991f369257b2247d0fb081622c43168e3100d6212426f85a30f2600fc5f2881b143a288c6458fb31806206c5118d4113d22874645812b0f2616c48de881b143a322cd3097f91036287464591c5144a273c51189e91a82281c49f858323821fac8e487550eb626f45d388ff091e1b0450385830fd61d049ec86ed097212dc0d38a910cae306c342833302c5123e5898a950972117c24784eca37b1e4c5628ac3159a12e46878e870b0613b43549399158d3ece4f48b2b15f62c745a784b91a1e3a1c2c186a927b22cda2d1c8b10c5a01fc0358ab1103628746458ab91806206c5118d41143a322c5518e6b15362a445498583097213b423b9835142d137e2be806b00fe149c3c0862b09be168c7d950fb9162206c50e8c8b30ee4052458ce3100d618b445887cf1d6122c62be88b09c6315f403587d11c620fe44334e5990662d02718c04500d61f442be862d36dd372646691c88afb15f432e8671008a38c45e28e591b922d3272cc0451c622be432e8b2900d62f142be90fb16a6190cabd86191cb246f2247d1c1289e23143aa8977091d38c62be865d0ce619c490b8e30a1f721bc8244e318ce619c4718803e9cb31d04c024e318c861974035862d21f61f4440d8a1d191655ec30c883304761d0439d4c03951a39ac55f4be580fe2ac22bec06b0ce219742be87b90c5e55ec31586191f421674474cbe50e7515f6022857d156d18ee9ae9c268afb1974321862d0afa2a9c87d881b143a322cd768e3b30dd15f633986711cb201ae311806b05ab011455b406b85aa01fcabd862b0c5a18ec03588e9346e16fc2be8c031c6236c6b57881b143a288c6458a0710662d045958afb16922d3c2c1945c9807073ce1687e70d8660fa2bec63b00fe0b544749a370bda01acabd82530c5a011460187e3258e2d045958afb16922b445328ae70d660ce441181611c3e288c5128a2713d223c44e788b70d0e154c2be8db10df61e4c3d58f4507be107c2118391174e24cccdc8b729b6312bc27493ac98072264de248e980d618ec316957b05aa01fc60183f724ca) (ReplayFast.packedGroup 6 0x12843e380450a8e1b445ea83708a8f151c9128a81153a2b3c59a8b5325662b922a3c2bf03d213ac388827309ea2012275c1e900360882247ca9d159e2cd45728b3f26062a020bdc0d102f6123c17480812af62fa411b448f808a03440bd818f0ce219cc01f87c700160024321862d0c5e55ec7568789057e1bcc4028803039615dc2478879239a28745128c8b139e61dc7d9417b831e19c433980d1007e1f1c035862f2af60afc0bd887907f2200c9ae84512066401a247cb29153a2b3c4a98b5282f719c433980d1007e00240058ead0c8618b403580452066642a068c6730ce200fc035817b093a124c25080d10ce619c43368643031e18b402287c7001e0b9c12185c50c5e55ec15f81c317d23044402923b1faa140c998990a82f719cc338817b007d08de0e786f282f76be40c7806b02f62fac3c48ce882f70344d7c867300d62d9c0bd80450c86063c316957b057e0694c85887907f20f14228421d8aee087440f8b2916a619fc72897b2843b28745128c8b139e5ecc7d941bd891e2ada0d2c3fd180503463398671007e01ac0688493094201140c7862d0cda1f1c007862f2af6186c2e282bf046e08740d2916910f20fe4c698ef310061d0455b902516e245ba0d2d23b034a0d640de912f143a5ab20dec2bf03ca06f410f421d87fa64120d2c6031faa067e070933100360d5a068cbc501a22fac27540db96b261cc73940d1831e1f1c317957b057e067c43c83f910064d742268451200e036c06885c6833f01ac0c78619008a19b4317862d0ce248ec0d28ab7033e0874247d9252d550dc6bcd835701c108763019225003614347fb93c91de9067e8f4819e834b063cabd82bf0c32186c3e3866d0c5a01ac02283fd047265ac9748fd5070a0a8c40a82d7255e11d41c5935d03b212bc40284fb09fa022c2e380e500c20c9c10e81a5153a2d4c4aa92aa843b2a542a38b36834b3c4459d8b410e9639cc5a0419f9f2a50940f5800e831f188c10e806b008a063c250849d123e0dc450681a505d202043168bbd091e2ecc3c0803b01fe55ec9f8805f0b7e02940cf8eb100391e0601f87cf0f0255ea5d9c21d06e2421a247cdbf0f210696022806b031e12841b88a0d123e1274249821d1a0e123c3c9800f2af61b3c173823f03860694b2d81d930ae514c7eb448f831e247c1b88d07043a01ac249862d091e2834022803f001e55ec8de86cf05ce00ac11f81c317660c7419181a52cb6170c10a819e9a0f08740358493093a18b424784a100721f4400797d505ce341c3c84371923e0874338867306e20ba4040803f0fa235aa6dfc27504e6391a6b5d57b0c322fa48104371843a01ac0c7849306e2003a48fc62d008a063c23b806b0942247c506821d177a5cc248fc18f08ee01ac250821d0ce219cc01f8c270c5a011448f9730891f123c9834a0d9ad608721b8c6730ce21b3c01f87d11419063e10e806b008a063cabd862b0c5a35ac1b88b671b7e002c17480810b8e17a472c8be91d624c443e78780a623168427193689d630724cbb8e469cb3309c247950c9b7f0dc410e806b1b7e6624b9f4dbf80d60dc45b3821d031e35ac316862b2af60114758930709be16846df87931cb2141c2e093109cb312bc72c8b4d166a2d4c59f87550d564ee44194e59903628745118c8b13d23962988c9c30a164da400781c90d9e0b9c11f8321042a069272cd30536c22cbc59e87551cb14c1659b8cdf168136feabd862f34b6003c27186cf05ce070c11f8507176636fa758c62d043a309c75850338c0640ca1b8c21d2af6137c022862d06e22adc40d8a1d19166d2c55c4371843a063c9828370a60f00ec29394ba9d6308742478eb0a60b0874843c62d008a1f446edcddb10cd3f5e5578ab735ae2ac20c7c18f0ce218ac2d0866d043a01ac5e287d1141a1b1c9e48ff90a0e1f447eb9086831f08740358603178a1f4450686cf031d4a1e5a08a97250e2b2270fd809150d2176be48b59150e2a8c9df8ab8843b188c0228ab700d60874250862d10b918ee174831e843b087470f9c2d2af6073c3f386f30d8618ea97fcb49169e3fac5a052eb8396087a964c6bf0fcd0876022821d156d4b1e2b4846f298d087610e92fe9f8b0d347e24e75838e4d826f3c3fd35310b563e9803e843b087416a806b094255ec73a92c71bce4b2273ac21d05aa18b4abd92c900d617a430180091ce94b1e035821d05aa1284abd86a3258d0b5670f82d4a1570ffc080921e9c3f18b4cd1421d85aa01ac10e84a10c8655ec315862d25d62d9c0e790ab260a2facb8a881b143a322cc389ab51c3e2caa982c1cf33661bc2855c61b2af60b9485552eba5d64bfe31692f990364bc650e8c8b2df62ae270fce1f15cd4baeabd821d0ce619c401f83fd04723064abd92c980d61284963cbeb0fcd49f625086030b8e01ec5f5952ea13b2d3c54d8399159936666cc8ac8843b0b543398671007e18b410e885d88ee4b246a44243a6f6090a10ec85d043a1f5413c806b0c5a5abc3c9866d0c8616c45b3881b143a288c5128c8b140e27a44e78e5910664b2493e8b4f16562c7459b8a651a0a1a04260909c98070b94cb5485d843a1f5414d806b0c5a21743c9866d09ca16c4963849318064ba630d957b320a3ab2963cef30c5a5abc27285b11806186430d862b2af63064cb5991d320a0e1440a8b59001e)) (q (ReplayFast.packedGroup 6 0x1a425d45b39036286c68e8a1d13b209e432d81e90e161c4435484af22aa2b0c56c82d935360cb41c696490b6611f232dca27116e288c5038a1d127e409c32d8b13158e2b7453c8cfd1292423485d90130f32421232dca1d13b2286c35693cd1d0a53048fb9a9a8953206c51388b7144a273c50e89d904f22c045838ad7151e2c0c56087d9065a25243408f130cfd075650d8d1d143a276458881d50b4a07a42e784af0e21067e1fe87d5033d123e5ca93cc8917120498c41d5964a2c845498e8514ed06f6022866d0c8606f40ea810d3712206c50d8d1d36fe63840688e3b15e61accd8c41d5808a19b432187d503aa122c44c8861053a580a245c6bf0ce219b4339851f008a18c440b86bf1e66356484b41d583aa0f5640d9727143a286c51289d91a3a273c055867f21060dc4247865b09161ab41ea448f95ee3c24748448b8e86196a1eac81b143a27642368e3b07aa2a32236caf71b662cca1eac81b143a316c32d8e3b1c02492c5764371b26e2c220eacaf9168e2d345948b35161638ccca291e0837b19b40de87d530410716391848b1fc906f61fe819f90c22f8c44c418f88da12a20bdcaff16122bac7e78b0481a32c8c5808aef31be2c42055d533160101ee40d806b943634746d740458c46063c06887b90c5e55ec7d0804510f20712022d57b031e03443dc862f1f424394d2d81bd0c5601140bd800f2f9a0ba4040805f029e219a022d57b031e03443dc862f1f424394d2d80ab037a0114035862d116205ec0078ab710ce0514a5e807b08365aaa03dc60300f6067a0bdc0d100d6063c05587b92af618bc7d0803f0b22149c47440ab837a0114035818f01a218ac3dc862d0072309ca44862f2af63e840be817b34b65aec11d82bf34ca1aa440a86c10c3a2014007886707be123c0ea808100be02ac5b38c0d08ee2ae41938ab7103a28744ec8c8b2e6e1b7c0d38e191c8d07561ea8277034e0dc40ea448f8bd2177c2f184f5330d0dc61b8860300f63ebc193841b103a2a74567917116a5106e50e8c8b2fb62ae21b8ca0d01565aac02f8a1d00c224fc42e4237807200f47ad86c71d4107161658802837b2f14068818f2af61864b5d417b9f42609208dc7ff051e1ce2082c00b14c50346068818f020a21e4a44806b2af60b2c6b49355007d0416082957b0c5601ac08d84930b8a5e3c022862d094206f406881052af618ac035811b09261714bc78045031e18b42df817b2fc21f1c3e286212a9269f450c8327157243e495c417b81a20414abd862b00d6046c24985c52f1e6d1406881052af618ac035811b09261714bc7818f02f65ccc433417b892639eca6385c52af618bc0be8eb5007e4cc45f482bf0a06201208dd57b0c5e04140c7811b0f1208da08dc0450c5a046c035810516ce06f208dc06b020a2d9c315957b008a063c31682e526f642ac6f3803f0f8a0b949bd8de7007e164408d971d17d209ac402411b8b82144400e82c9100a1d04cd796ac820b041420d818e820b01ac08284a101a2063c3168045023617140e287bf2fc21f1c3e286212a9269f40bd848f00364cc20e2c11b00d60414250848f020a18bc08d85c500d6124c068804510ce5cccb738e7b06e1046e08280d1031e046cbf087c70f8a652a08dc06b020a127402280d10c5e55ec2e2854702360dc4022806b09421e0208dc18f0c5a01ac08d83fd007e54840a480ad05da3cec5f3411bb4763d140564105808a063c3168105038a046c43c8bbd0f8a55ec165803f07f62adc55c881b143a289464589cf106620dcd3087410716202c4af8450977b063c43c806b1c2655ec1658d69007d046e08280d100d6063c317957b02361e2476c87e70de61b0c135800f14c61f142c8880494c743f401f411b823607142474a0d96522a745678b5315ca298cbb892df22c1123e31680450379046eabd862f00d6063c08d87891db21f9c8199556823701ac30181c5020a0344022818f0c5a046c3df87c502f6006c28887f91286218a08dc06b038a041406880450c5a046c01d90d702f6123c00d8a0d1767052c5b8d2c70c4128360c7957b008a18b40e2817b059204147a284e3001a07cc1128ab7064e2ae410eccaf2f65046e0358603031e00fc08d903329750716068818f038a499410e491f87ee218a0e2c18f00d66cec3798ce92af618ac0e286c31b851e063168ab72d562874645905d30010876022862d0439151e1ff8866843b432c55b411b8b22046a082c045031e18b4068806b007a00e4a44862f2af60874082800b00b2531cb508371037a1e2437981a703965ce455c9877216e28ca1b8c17d0c060dc2082c21d0c5618bc01c803d01a252ec2958473050e0114035818f0f8e00f4315803901a20874a5d852b0c5e04149638fd3291218b40bd81bd091f180c8ae417ba44a05ea10ec18f01a21f1c0d2c3fd10cd05ee4aa848e81a3063c338867301a200fc3e3854705d20204abd817b057e2fa443c880282f7011403586710ce600fc0bd8547034a1284321862d321603442a3808105d201140c7862d00d605ec250849d0ce219cc01f87c70c8655ec0d282bf17d2303440283270439151e0c786710ce600fc3e3854710f24d3a2a3c04500d603443388673007e05ec004800b1d5a1284321862d321618bc91d818f0c5a034400486710ce600fc0058ead2af605ec2e285bf00d6) (ReplayFast.packedGroup 6 0x17e55780450cda2aa4c95805707fa4c2c33686711e66017c58d93ff191a6caa02fc0450cda0364338805707fa4c2c55486730a3e1f1c0be805f15f22d4c243950f1db505f6b6d818f1d95017e2d282e50c86206c50e8a1b191634748719155012612bc0be810300be32a4030838b1a9e121cae1417da3d2003c3898475052e187c1c440d980ae19b402280d91b22176c08b835902fa5f245518aaf09162b945708ad9204e1ab46fe448b891612f45a38a99209e29f225ec6ad0875122e58d8a91209e29d221dc5a512de484c55b43599b220b0c0f4843b09d60d6410f443b8f8e3d9c0eb82a304e6216c4014117808a0ff408182ed26164f1206cc0450cda015c33986711e66045c022817d087619b4be4835708ca467c06c8b35152a2b74b758a5a81b35ce435680d9091637f455b448b9c9a2a42232c0210cda011430786731a4d10ee5678acb158e2afcb7186ad1ab505f65858ad715822c0c547904f14e5045e1fe930b06ae01ac8cf9243155e1d2c90b812c80d70084307939302fa045c08f81212b6e11941c1405780d6015c21d8ab480af011404687d50ce619c433686bf20c212f4750870b2b2a07a40f58869212e5b6c27c84f7102e176c24f882d00b6015c1aa80df0246190221dcab300d60114046866d0ce219cc06b84bb0b66190c21d8e2f09fe2a945578aad14d629340b0848b2b2a21a455c902f2f65122e3a186ad07be3a84acd91e912ce25ac02089db139e122a27fc06b008a02343ea80d718b20d2470390fb03d238fc27f822310d20ba40d396af1c622abc36e8bcd146a2a8c55293d5157110ee7998aa5155e1d0c5538aad14d647842c1843a8b6716cc55186df0cb520e67428adc8cb71ee456c85a50cb51ee65578a8720de29aa36fc7d50c8607a471f870b095e1aa4be486df2b622b6236fd7c91b062ab454386df290a1e064348ab88dbf3db4aca8a4d07be46622d9cf330b662a4456c8b131586443472645b38b4a5f242d98a8d15e2479c53845b38b661ab4557465baf9271ac54545b3af922abc2d28743241112f6022808d0faa19cc338866d0d7e0f8c8308ea12db6565437587e710d2669a035cab70cda01ac55541bd9cf22c72035cab3156a06f4dd7866d037a12ec2d286431036286c68e85d1144a273c8aa84bd0da601ac1788279304213945568ab1154a23f40398aa307fa16ca04bce79157101ce25f87950b4a206c50e8a23140e25bc17082df113648b446e8973012e01cc6598d4e8b6719cc172881717d6040c60c89211132563a25ec66d037a01143218ef3103628745118a2513b2281c4f489cf097a2c5457f8b11162e2c64dcd8ad916265924ca488fd1c9e43848668743090215ec3f684c30562577225ecab3156a2abc0de80451036286c68e806b05e212f450e85a513b23bcc6e987431b9a12042d982e393e22a8c4b782e105be001c558899905c63faa2d9c3fd33e616ca25ec81b144627a45038a1d13b22c045838ad716122c145818743279a37343ca8ba11a0a38443f6942912f60ac448844b5903628944e78a1b1a3a288c4f48a07143a276405596f3363623b4c70817b22aa23f46e996610e861e545d08e110fda50a41588b92837b06f455b448b9ba61b7436d88fd091506f65598ab50cda2aac552806b037a12ec40d8a1b1a3a190c8aa84af0ce619c404c847d8d7e3b2a0d8c583096a378441c86848133206c50d8d1d21c6455425785a5143a28944e78a23140e27643ea8aad11fa026471f8aaf103628744ec86ad279a37346e9896f09020b8498c8a6a813309e45639b9d0e8637346e984811c7e29b498c8ed703620264809446580b63f521f1c6bf1d96132cb0e41bd8faa0ff41728861113224840818e4a80d72adc55a80450cda06f4272806b0cb61b7c1f18b1516222c5c5618a9115b21acc1969147097a2c721f1c65b00d6011433686df0b4a60c4321881b143634748aa8a870c863474871827908ca2b8459d8acb065a0e3426082d91aca0f8c23e80691dcd11963218d1d21c6169423286b335362a8a232c5a515be6b14564838d07c60b64d4d8d6508fa119435d806911c91b7e5808aff15ae2a3c89a8ac08cb72a1c5598aa51036287464583fd316a16ce5f18ab88977011455441d584f22ad40cfc81b144a273c50d8d1d144627a45038a1d13b23bcc0cf8a8f15322a4c9899c6715162a5c54a8a9122261bf4866845f239623f426090e305624494a1488c10132226a0cfc81b1436347450e8c5b13b2067c5838b1716622cec8ce85a522aa438cc4e84c1205a12fc4608ba90132161444d419f9036288c4f48a07143a27640cf8aaf103628944e78a2313d228744ec8dcd0fb2374c24081c5162a2c44dcd8ad91c9e438447e857b118225f426141c5a79a06b440d8a1d13b21d0c6e987d91b9a0d7c50d8d1d13e2316c8aa90e335ce46745ca88c10132249c4c890f504621e640e2419f96022bfc56b8b03160a0cb43a18e3d279a4cf43ca81ad122501ae55b819f0faa011433686730ce2190c0ea96030d7e07a476591cd095e01aa0eac81b14360754b408b4515362ccc56684a98d5a6a6a0eac643103628743ea84a903aa12ec54c8a9529de1ab469244bb9036289c45b8a1b1a3a287449f8c5b04f216cc58b8ae116622b2cdd685a5233a4554196838d05b206b40da902d11822e9c4a4847d16e6))) (q (q (ReplayFast.packedGroup 6 0x15c1fc864300be2c440358d770f8e21e41628b1d1f02200c4048741024215dc19380b1103d01ae022866d00be2bfc58b8b1100d62c5402b840b04f22c64dcd881b143a288c4ec8c8b13e2281c4f481bd17425d2c58996490e864f3487084810fda26ac0fb82570af66b8c49c405f80ae0fe4321805f1aee1f1c43c82c51f02200c40487410aee048419380d1103d048622684532b26303c13a812107b5034655c8aad016328745128c8b139e20d4342838b2131017e0358057081609e4321805f01a202c45938b45169e2cf435985a5103628745118a1b144a32d462d89e91a3a273c75e8e051866438c08b86808163102c04b8b251676206c50e8a1b144a316c68e89cf1c0a438c8aa8681016213040978134812f206c50e8c8b012d034602b806b0c8609e402f881b143634748718a25139e45542d28a1d00ae01ac068974b1de609e4321817d955a2a8c4b782e105be2ac4e04922c81a30fe45f1405f881601145808b0716122c14068974b00bd03463ca8b0310361d0c9e68a1d1446276450389e91b9a1fb45d08d0504b207dc4bc82b480d719b402b916926a601ac58d8075962e2c646a581bc80d72adc035881b00ae4d4c8b486730ce2190c50e8a1b191634748aa84af1d961afcb5799a080d7015c9a9804522d22c2c5838b0900bf367458640578ce2011402b87c700be023446c8871053a0a4c413871113de13ec6bf405f8cda2aac02f866d008a01d4086864300d62aa440d8a1d1436289465a818f191634744e7949d21c6130462d8c8b04f2034455c8e0d0d0220dc29980d91d7a381408bc12f0162431a06cc8fd1ee60db2068daed165501ae02f866d008a01d408680570ad62d6440f8ab3008a190c02b87c70cda017c03a810d10d615ac06885a500d613943f18a1d143628944e7817d0d66086c12180d9022d090e55e9a9b1515045e68e9155098216944ec8279150e23f43599a9b022e2b1a10dca9335362b120beca1b143a2a5c56482d9353653ac354881281a31f8c5808b072cfe2b5c5828ac1151e357416c8a1d144a25bc4e780d11606036689b909281a30b64196838d1aba287449f83051b7a289c45b89d9143627543ec89e3043624c4068407580d61394336805f00ae01143f182790c86036403a8b4716522c6c5728b3f16162d4c35985a504862a740be8b351db628cc51b89ad1a42273c81691550cfe3dcc2608f5284872cfc58d8da5146628dc6909bb9139e0d648aa407580ae0364035866d00ea2c5c56c8b1d1b762a440be99fd162501d6022805701b201ac272805f0fc6190c03a817d1036090c7798279143a286c51289d9191634744e791551572495426083e3164a2b8459888fd340248dcd2343e39916316ccf98add16424fb470688371ee614cc1b6c3a51751090e5838b0d33fa2c0a0bec17d0ce619c45f589b92262090c88f407598de011432180570fc6017c06c807500d6139413c8a1d1436289462d8d1d139e45548718aad1c1a19fc34085330aa2161c0978b8886b30b7416d8f732459045e6e987d900522e9c4d0868280eb2c04583967f15ae2c145478b0d07460cb46ae8e73143a286c5138cb50ea61d4449f8d1d116e3af445588c91182238449b8075120e173c16e82db097e226a03ac8110b5a375c1818305035201d4068c161286101ae02f80450cda015c08b856b00d6043406882139a966bca068c0450c8619b402f8057022e15ac035810d01a2169440d8a1d1436322c68e9af11b5a5272068cb0115fe2c1c56b8b0515822bac58683931e4612e440d8a1d143632d4645894f1a3a472c75e883d302e1c643a9881106da47f48e1406b80ae045c2b5805f0cda09e432184bb00d62ca458d8ae5167e2be45a998df136a348464589cb106e3dcc1d2935680d7015c08b856b0cda09e4321806b16222b645768b1d103628745128c8b139e20dc34083a502b64d5a035c4bb022e0b941fe835f008a015c2b582f10cda017c3f186730c86169410980d1103e0c9ccbd83fd052e0a3cb558c5300d503462d28a1d1436289465a8c5b191634744e798e101a24554be58e0d1d7a20dc419867f0a663c243a9893d2b0d084e40d8a1d1436322c68e98e12f963b6cd8d41178cda017c0228117021a452c02b87c70ce221ac4f782932615045e02f866d0c86011455480d9022e2c6c59f8af916a664fc6c698de822f0364336811715222b641f1932c822f31bc02b8213022e011406c805f1552287450d8d1d06b1045e08b8bea87c72a4456c933f16390d6633686430b4a3b3cbe5421381b219b402f82790c86084c58d847b15f1084e86580d987fa2f8a02fc0450cda015c33986710c86017c36986bf1b224fe47508ecb261612bc06c83e30bb6045cbe48aa9031e473458d8a9d0a2e10ea06cc66d00ae017c35f80450ce219cc750930b1d9612bc9fc86432db6036440b8d7905ca0c342328aa9031e5ab206cc6710cda19cc02b805f0d7e3b2cb6d8d9127f2425a02fc0450cda015c32180d90ad6017c6c885db02fa2abc55482f1324e2d1c5948b1b15ca2d4c56786ad17e5063e50e8a1b191634748aa9af282fb1f1c1fe8103183232a4147937b0b2e084a02fc05701b215ac02286710cda3ccc02f817d166a6c3c59b417d831e649c0be418f96162c1c56b8ac1160629cc586833707265b7a0becaf916a625542438b6f168d) (ReplayFast.packedGroup 6 0x2a9a28fca7d14fe457c53844eb87fa3d143c9803d00ae309c3518b9900723bcc37d84af2aa2419a25ac051155501ae02b8b991561014655b805100ae01ac27584b489ff006c6fb44b5808a014455484b509fe2ae428bc6c110363b3c50e44ff80a2670225ac05700d6014425a84eba91202c225ed87b154912d60288bbf157111ee9ee8ab480d7015c1fe806b0f8e219a21dc81b143a316c94888c104c2097c700406b80a201ac61384bb087611ec6138ab288f7206c50e8c8b06b2316c2d2835f012e2d3c8eb88371c0a20cc94882f70ea2561a21dc05100ae0ff420595ca86b32cf45a08e79167505f660381cb006101ae02880572a462e643ea83f9053a580c11b91d080a3015c08b805100d65d2c552406b80ae045c55a806b09760d6402b811700a205f4dca8aa482fb2acc77985a50b920114086881b1436347450e8a25139e288c4f48a0704f22ab45588c330f2a2e347278ba108be060c245817d0ba10d6602b811700a22a94171c3fd03ab21bc43141839036288c5038a1d18b627649e687431ba6060c3f681f704b20ad47b88933233a24340db41a59036287462d89d916762cbc54b83590389045e3e3811680a306940de8051156906f6360876f2fee35b2028c0450b9201ac25d8051021a069455686d304f22ac45518ab300e7169440d8a1b1a3a28944e78a2313d2281c3598795171a2db47278c3308be122c2e888fd00e5069655a8279008a172403584bb00a2015c08681a50fa22ab455885a51036287462d8a27116e288c6a0840b007206f4324864515462abc8169229154e219c1ef818f064e0cdcad18a6b00363e720dec279008a172403584bb021a2ab42d2881b1436347450e8c5b144a273c5118a0713b2173c47e84af09822abcc0d86ab205a3dcc5b99125174e1d6436d899b0fe611dc53585772a35063e0c78b72834b2ad455984bb008a17240358051021a2ac440d8a2313d2393c25f8ef3143a286c68e89d90b4a3b2455786db1ba60b8a028c051156d03be17283bf037901460ea83fd00ae069414d8c1917d63d343c984bb184e0d7c0358279103628745118a2718b6281c4f4843b08f6117c25a8b27168a2a6c32486450d665a2c8ce88c70df623e42e68dab01de014484f8a7e896b309c559881b1446281c4f4845f0b4a286c68e86d304f21acc6888c33155a122e32488ad12f632cc9f3447b84f22cec5918b3d152e19248ce8dab14f638448428749202510ee6138ab3156a206c51289cf07fa288c55688fd00ae07540d28793053630645f58a0704f236ac5358e11210a1d247b9901283ab12ec1fe8c27081601ac022827908760a6c7a681d508cb3bcc40d8a2313d228744ec8c5b0b4a286c68e835918662ab455a86490b4a206c50e8c5b13b22dcc55798d5150d0d6659d8b2f1ba60d6221dc3fd07c7015c433435996762c8c5978a970c9219143ec919d175107562e48279096a13940ea411790d6045c1498d751005086ea5395fc837b379c6b641178f8e21ac432406ba6a62a943ea80572a460a7401c8b9900f612ec7518aad00d6045c55b41b98b4a28745138c5b116e40b40c741178c8a19243ea829d2c0616941ef935304f2045c55a8aa3155e2dcc40d8a1d144e316c45b902d031e0c9c5ac95a305d201e45e0832128362aca0c7d293026b44945d3838f0839045e01e85c90faa0a74b0185a507be09e401c800f0a3e43ec40d8a1d144e316c45b8aa3155e67545b9902d252202661c78ba680f7002c364805f0e2501ae25d80572a460a7475187d51732580c55b8ab51036286c68e9155095e4c9404c8ab280bf11bca5d4057978a19b45558117008a190c33686710ce609e402b8c2700be0234363806b11b24c3443a8869097601ec5528ab5008a023406c8aad193628cc51b89ad1a42273c7068e330cfe11dc55385772352555203dcac5159a2af45618ecb095e45544da8d2118b6322c4e5926f00f5045e02b805f008a02340358781261903663638ed080d7011404686c70ce619c4750405f8cda2aac25d8057184e19b4022806b021a017cdca8643155a102c13c8ab91036034650e8a1b144a32d462d8d1d139e3af4702915521c619fc3408551022d01ae55b866d1556206c25d80570d8e017cdca87d10c86287450d8c8b1a3a45542579325052e1ce43a099a080bf01143368057184e017c086806b01632a94551881b143a322c83a407b958a2b3456888fd1c1a3dcc33f8533202603648df406b8976017c552806b0cda2aac02286430cda09e402b8c27021a206c50d8d1d1546289c45b8a1d127e2ab455884c100f626cca9a407ba1c65f245ac8a87071a07ec182894922d63b9a035c0450c8619b402b8c2700f6043202fc05f156e015c85e84af00d6309c33686430976063c40d406b8fa206e202fc0570d8e01143368c270c86017c44c930d053a5a9c9928741095e01ac40d8b1b15ca2c2c5678b530b4a173c1c98f7b107901ae50e818f19162b5c58693d51581017e55b881b09762ad450d8d1d00ae0114336864300be0a7499284af1b5d017e02b866d261a2aac02b8a1b1a3a1b1c3e88c270ce619c43219155095e4c94bf981d9052e554c39c873f00561dbc42085292802205cc0897a105d22a945118c99143a24fc02f8aaf150e2754535405f94da5b8c9314057808a015c02f808d10ea4d4202fcab70cda)) (q (ReplayFast.packedGroup 6 0x207c51388b7279a4b3450e89d91ba6286c68e8a23140e316c2d2929307ae2e9c3cd914f16e50d5e02280571ff60144be48b5915520d5c3c9803f02562a1c559881f14360ddc1d88ad886ef207c51388b71446281c50e893f13b2436c1bb92cf07810ec656e83b115790f0650d83c11446281c55783d78e86438497a87ec87832c445628b21076316942544377955a2abc559874321c21f643f6827f20250b8e1718aca86af014402b886721ae10020dec3c115c101ae02b8ea300a201140de83df07fe01acbbc86bf10b200fcafa854f012a4fcc55b8ab50c1e0d5c5548aa51566473451388b7143a316c5ac835f10620ec45488a93151a29a4949837724350ec65ac91cd144e22dc5118a07143a316c01083b100661e6c15587ed0fe2108c94b87470e92055c9c98ba711fe0f5c2c1816114a50f5e5888db702c90ec65ac91cd144e22dc0108aad14d60acc658908f08464a5c1cf815702b64e4c5b98a53174e1d1c90d406b837a0ffc02882d500ae3a8c0358ab486ef423c11bc7470e920ec2035cab7155e0f5c02b8ea3037a0ffc035823717c22acc26783bf05ca206c50e89d9279a37340d3847725aa0c741ae807906ed0f5e0228aa9155e2acc5ac881b143a316c9e6933d1556492c5434377ab5e55cc5bc423780a2015c022803f06ee133c1eb865b19fd01ae0de83ff00a20b5402280571d462aa40358b3315ee121cb93406b808a015c751806b1ef9045e1758237001d01ae02b8ea3008a01ac5548117169a2d14b408b3315ee1ab42438d5b1a9e069c187c06125a9045e02b806b05ca01440de83ff007e045c1878009020607b431092c70e210c3e1bb830e822f011402b8aa906ee0f5c007995f020618c42e98061022d0f5e36581e71b1d0f562438d4e822f0f5440d8b1b168e2cd408b85a50d5a1d0c44e43d5943a27641bfcab320722aba035c0571d462ad4022805100ae3a8c0de83df07fe2aa41bf8621258235b431899652e4e094c295800f00d6045c2a7804116b2206c1ea8a1d144e316c45b83d716262cc456e8af1252619243cd848317510f5e2438aed15ea2b545469293091d0dfe1ff810306f60a661878237808a12b478141bd80ae219c3e986a3037a08dcae386bf27e636ac007849517b108de0de805710ce1f4c3518ea3008a014416a810123d21884a6392c7102e196caa041bd80ae219c3e9879310c63a8c02881bd2b8e1afc01f8101108a18846b6846b107e210c3788265070906f602297271efa2c24e258b32822f2be42438b3480f72c2c583993721c22c0a035cb0116f62c82028c057008a0144046823700a2015c0358045011a46b401c87d501ae548c14e807b10be2e3c5f883f907be00f473d94c71882178c07496a1095e17e44128ea1003e205435f86cb1f3a27f4ac696872f6628cc5168989129a147cb4d8a8680d7015c0228051011a08dc01e804500a202343ea80572a460a7401c80d700f6580c5c78bf12d5e0a4c1fc83df298e03a4b50806b1d421c4440a86cb15462a9455a8aad022e2ae4bd991fb1472293454388b722fa1a4419389fc822f214c7ae8e2f064e0dfc8fd8a8680d700e43ea952307f247e202cc00b1d6d014655b881b143a322c02b806b022e0144a44805880a3015c02887d1022e376a028c81b00d6045c02b8051291203be50e80759916016683c8aa280a32ad4035811700ae41cc0de805100ea376c01e87931562206c50e8a23191627a4077804100b23104257997f0df6472435a9b7281df03bc08b8057007a01ac028807520e600e46ed8793103652ec5f58eed0532531c5099ba88533015ca5d85131d6e318cced40ef822e011402b805100d601d46ed879320e600f414c80391562206c51189e9155a3bcc07786fb00b212bc6204299961a367458341bd95a22b2c6ce8acc80eb01d4a448212822f015c08b8ab50cda015c01e806b022e13acdca87d10b9a06f425a8f4507be0a4c25d829910be011433885db0c3e20fcb8c94a70a460f5c339868380ae2ab4552868316b21b7c5ae46839036289447886830bee2934658919914d62a1c36fc3d1349635b2341c5e30a22024c050801121462932339c045279668dc30b80a1188119c63e88f45053206f4dca8039007a1b3cbea95530e82041c40b8fdd05ae2ac45ac8aa5103a287449f89d9150e2abc1c6928335bd19b60358aa28cb70f5ca53821b2a32141a30fc7d110ce217c41f96a68bb700e468d800e8b9b015c08b84eb0fa2548c36382990b6718ccaa945ad95aa3a3c56e4551951a3a3c54a451f95822b145638e8f157d13ae55a8ab3103601ac25a84eb144627a450e89f100ae00f401c851f1562393c2578d711882144c776805917d634f47f5451f944627a450e89f100ae00e455887951c9e12bc6b88513270e2aba275c4b500d600e401e8057008a548c3ea829d00f639ec62084af09a2580c55a8aa91036288c6a08f1f10362a9c50e89d923c22aba1e0cad523c22b72171cabf23c22b1a035c05107fa01ac3e38f45155501ae55a806b184e355a077c81b144627a477996af0df612bcaa899432c7101ae03584bb00ae03bc08b82e307fa309c01c803d16b22ab440f8a1d1446289462d8a0713d2273c25a8f450d461e4c14d829509d62facae3800f1d6e35b412983c10f0a09dc0e58bd908ee16f454380710a3e2ad4299caa525a2) (q (ReplayFast.packedGroup 6 0x1cdca800700ae6cbc09787c900a200cc25d881b1436347451189e90f262a945568ab1156a2a8c01f8aaf00e63a1ca03812b0d562a9c0ec86fb095e057c1f09ae903ba29ac0338327036e568a033ca27116e1d642d28a1d18b640b43558a2313d2117c50d8d1d00e606e494992d900ce38120afc057000e16940c78aad1036287462d8aaf205a04ac55a8a27116e2dcc46888cd122e10ec1f1833702bd0f8e0228a6b03c2196c0c0820797ca003a0afc2b326c610943ac815f174d063e88a89c2825f00cc003805100ae0f8cbb684bb025e138c0c786c11be9063e01980570b4a001cdca8051080248fc310812b07be6cbc022881b143a288c50d8a2718b632646a08d1d116e2a945568ab1156a2a8c5578073245240b4553865b04362d745358011031e0acc0ee8206825f00cc00380510d8e37d400386c70976169402b83e3372a014401984012eda0f7cd978aa5155a2ad45518aaf1036287450d8a2718b6347445b902d0e161c2425791550c8a04bc5ac8b5d03ce5d0a097c12b25264494d419741150d00ce019800700ae04bc3e785271dd25fec31088150206480a097cbe1025d0f06028803e854f2f24320412f80661be4003410d8f9e043442f40338066001a086c5271ada20fc120873a8067014402b80330f9e025e5f0803f1a520404c598c09001e210c76182a68067015c028854710ce217c01f85270c4220fc91c4007956e2aac0198097000e0434ce084bb15722acc097881a845b3f04939412f8b4a1f8c2058a1d1436316c64589f1155a34747068e05106620dc3a8875302262e9c014899f13322ac435991d700e604bc77e929f16e6561c11687ab0e4d025e02b810d07ee025c3de8ab4812f001c08689d107ee015c5a480970f7a2d3a019c057021a0f040198ab487af1ab45c543c18f7e21e442f410d821a2ada1d8c86710c61efc44c42138d9627f2086c045000e04341d88ab304262aa4c938ab115722a9435985a51546326c8328dbb1466287454389ad1212207cb558e0505ae0c9c5ae924500c20734b0d43b19556001c02b84bb36422ae45528dbb150e0b941d88ecf143a207cb55924516b90ec602293a686ef2acccfe8aae83072b9c57099fd15b904360228007021a084c5548ab910362874c9286bf1d9d04360038ab31036287464599ed1fe61afc9f940339aae001e019800700d735dc55a400795560114028806b00ae00ccba5886f0fc66f1c11b810d103600fc2a78a1b1a3a287420580071566206c51189e90fc61e545d08aa91d922abcd748182800f2c145918007159108de437891e825f286c68e8649025e637c2c341c5a52e53b20dbc01b2b89001e4f889d91676169459794eb1b9a478417082df0902227c00388a312fe2664262893922aa1e6c32488d0834b0994126403380662ada0cfc1cd068e0c72019cab3155600cc03584bb033e2ac455a86b30ad62d64be48dfc833f00ccd948ab4806700cc5594073898206da019c06b008a00cc5558aa90b4a206c50e8a23143627644f889e91a3a2ab455887950d66117c6198aa5154625bc17082df1146265449c8dc5045a01ca019c033155504d615887490fd900ce09a806b033e2a941df82e516c201144118a1d144627a450d8d1d15522ab42d28a27116e281c62d86d305e20d7c418884915621e543598d1108be30cc1d89293034a00cc6ea8237038906964118a1d18b6289c45b92931446281c51289cf09161a040ad8376833f04d40358aa50fc63bcc1df82e5033e2d6c764917e833f206c50e8a2313d2281c4ec87e31de60bc4558879517423b245578dff35d238443f694290562242a09acaa500d62d6402b881f144627a450d819f09762ab468e86d3140e0d7c0288849026a153c0d283b1150e207c50e8c5b144e22dc9498a23140e153c4f48ab10d66117c1e081c50e8e1d2488092d88783207c51289cf1ee50ec65588b8d08be2e84144848b21c604ec1f8437796e607143a3905a838b1fb43f59295224906960358f56833f01140358aa9154a01145ac8aad1062014402b81350a9e07140d28aaf16b2207c5118a07143a27643f1874323c21fb41558465033d0696146879503490716557881f144e22dc50e8c5b252627641af93cd1ba60ddc96680330c92071449a41358fc61f6c2a3803e80d7014402b806b10de218c66a9b4682634a5c09a412f944a273c50d8d1d0c92438c097868480d7015c7518ab5156e04c4035809516bd01ae0358aa486af1d2415787ec80d704c435f806b05ae205a035c3570976011440f8a27116e288c5038a1d18b6286c02b80511d4601ac7fd8131007e04ac35f83b115562ab455996852526241c04a8a6b33aa0acc1c783c11c221d049cd8e0c87831e6c38b943c8763207c51289cf1446281c09586d300ae0f7c55683e110ce2aac55987931bfa1ae404a8a6b25a2384484287490af6404c24588fc86af01ac551413180ae3a8c55a8131156d06de32291548263011403580571d462aa45598aa506ae011402881b7064e568c5ae96851d922abc35693cd1036069c50e89d912de36cc16b8aa7063a006c09841b780a2015c7fd803f02560d5c17883b10f262abc40f8a23140e28744f88743279a4cf48708aad0fda38442bd825905562344456890f133206dc94f81850e450ec602880571ff600fc4338aaf07be04ac5568aab06ef) (ReplayFast.packedGroup 6 0x15c0198bdd00ca011490a407b960e2c14584879500f501960038057006613646208093184221bc022803b00a23fec03291f52a8a025eb558a251ada18c447885d307fd019626c85df188200ec05085f7022e0a62019c057000e00cc028803f012e372c05880652c2e552c294800f385a03be20d881a814b11dc2de4065800e015c028803f0066025c6e580a5016203bc1fd819b1e8a1e4c0db81310976139436086d3095e1324b0e881b143a288c62d8c8b140e06e455a81c503ba3a0440686b50d6e16d42db8975208201948a08a4a83bb698459541c5968239ac54b41b9949e2b245448db5101a3a020dbcdcb008a028c1f18c4136f21372077c03301621b04052805700a2001c01f80971b9606e41ef976d029e310426e961d07c62f4a058c0070066011404b8057294a014401f8dcb014a02c41fd819b01de04c4cc48f450f2652ac40d8a1d144627646458a0713d255b40ee81c5095e585caa59369001e148c3208129024e6d5c0db8ab5142e2ae20e2c81b143a322cab68a2313d2316c37d93050762203435586b50d6e2ccc52d91c9379216da098c0450c2e68da077cdcb008a028c1f18c4109ba52e4e1a9a6681630294019805700a2001c01f80971b9606e4bb6814f188212bc26e83e315625aac51189e901621e4cdb040b1808a025c003805700a200fc01981b9029618842918641020e372cbb680a5029e310426e83e32b465aac55884e5095e46f43f180ef01620ec2077c00700ae014401f8033012e06e40a78dcb2eda029462084dd07c6568cb558a1d1916289c45b83df155a41d4a858ae68163289450e8c8b356a273c5628abd158e2b447249a191e2248dc2af828b354d0296019805700a200fc04b8dcb1eb61b1cbb683fb2e8203ba04bc03300ae0144003803f012e02c4052976d029e31042f18d6d09ba13dc26f800700a200fc05280b1029e310425781310f260f82098c00700ae014401f80a5029e00cc04b976d0162310426e83e307f60114b558a2313d26cbc6b68253095e0f7c09585c9109212ec0e297410d5204c437d82068263015c0199b2f156a001c02b8051007e02940a785e30066025cbb680b1188213741f183fb008a5aac0959b2f2b4635b43bb90e5001e12ec0a588490b920f7c2578253038a5d0455182070d52288c4f486ff155a0a2c3108735144e22dc27b84fb0c621e7c3418b73054a2a945578a4d343204c2103c0b115610716ad196ab144a289c45b89cf143a24fcbe496872d120f846d1879f0f422a8c45689c50cae19fc3f481c52026437454540a580ae01440038033012e00fc0228863372a20fc10386c1223a5f4cc4786eb102e0f8c24a8197001e1c8431980a517a1081e0198057008a001c7a29b9500a2025c01f83f12a9631fc29480930146081cb558a2511e20ffe32a8aa887e302c40038f450f2612bc1f04207ae823f74397820687c7028c94743e1956270f474043b1958e312456440b180ae01440038033012e6cbc01f80451eb61f24363987f07be5db41fd814f188235b43188843107e12bc26884a52e824d6c5ac881f143a288c513893f129e350445b8aa901620f841d883e32a2a2a6a1f1c81f144e22dc50e893f144635044a795150aa10f8656d85ad15c50ec6a8a8a928163147c5664033800e015c028803f025e3d1443183b10fb61fe43fa8879006602c402283e12a9631fc2ef97e10126028c73d86172b465aac239850b143a2894008801d191623c4d5a80bd07c6344cd7f43e383065ecc0b08b2a87c3015c0038051007e04bc05888631e8a0ec43ed887900661fd43c984af07c20f8c2648e7b298e178c07f85f7001e5aace169b0087c712bc27683e195623bcc74043b180ae001c028803f025e02c41d895d3338108deb578237169e2d145999be515ed08deb57881b143a288c4ec8c8b140e02accec87eb1cf26482097c14f02962dc462040b180a2001c7a2805725da1f6c431886f0f2600cc01f8045016239eca638c410bc669f407f80f509a21c0caf086171fb6023cc0e80951f0502c602880071e8a015c97687db10c621bc3c98033007e135caa58c7f0a265f8405196ab1ada4b2450e89f100cf2acc5579387156900ce003805100ae0114b588f4510c600cc03387db10f200fc0808689001a531a033c05700a25ac402283b1007e0404a63800d29723b8a019c05700a2001c7a292ed0fb600fc0808863107e1a8c8f486212fc235b4421838504ca1bc411492c718fe028c0498513008a24843c982372d5612ec50e8a2513e223c455698e537421c8c3a19ba338cd001e55b8aab00ae001c01980b109c21f3c028885f25ce10d42188527008a019c3609b690e7e4cac88c9537043e4de4811881f0dde287423b812e80cf001c01980670162015c27087cf25ce217c21888791572149c40d8a1d191612ec2d281b7106611ec7359493152a1aa45eb40b195560114003806701622ae428b8aa883bb2c045868ac1007e2c0c58491c50256501c86691c10eaa329ca14944f21ee57520dcc8672596218a058c067006602c4a89806700ae001c01980b103362efc0338ab8836f6d44568419b90f2607a077cb5901de207a0c7c19b03d9019e02b80070066019c3e79b953689057e5808ad7151e458452a40679556001c02280672e961b043b797d30dd62d6423b881f143a04be62d981880cf))))) (q (q (q (ReplayFast.packedGroup 6 0x3e641880650f8e219414988030e82206c50e8c8b154a4f5455140f59566367405840cb80ae001c32e83fd10c502c603d8ab8812f1f5442f407b8c4e001a033c6bf2c39015e55b800710da21ec43b805700cb6e4455c4057800e21b432e83fd347621ec43b9b2117d64fcc5ac881f143a322c5438ab915662a94c5a8ab480a305acd864007808a015c0288007011a035c04b80651eb61f2436383df2eda217c43a807b1f4a52f403391ad223658742f184a5034e17e43758741154a5f240588aa901964f546be9893150d032e7a18a8881632c3459596ff15a1019e0038045011a01943e486c70e16014403394491781019e0228007011a01943e4807b20c2035c02b8f5b2eda019c26d885f10ea1b1c38583df012e360c0f3800f1d1652e488891190e721d0455485a515726e5c4d68a33370501ee022800701ae015c04680650f92025c71586c70e1652e491191190e71019602b8007008a0234715806700a200fc0228007011a025c0328a3d0d7e015c31094b9334e03d4d3a803080cf011406b808d184221d47fd4065808a001c04680570162019406587bf012e5abc8d680f880cb001c0588f05012e011406b808d00ae019c431885f07be04243df96af154a44145568ab50f262aa40978ab92f6628d4503807b00c904be3df96af155220a41938aa5220a381cbe48179026104260228007011a015c033885f0f7e025c09740ef81523ee4091815480cf001c4388057008a025ca5280ef021202c4782803b01ae023403394c701fe003c5ef8aa505ce1e4cb57815b1b062ad4e3487b91565056e55c8479135a5a14dcb40678f2621c426586c908ea144cc9c8a3513ea019a098cac3158e2b4482294c2825f1e4cb578f62822f11bc26d4109808a001c43880972d5e03bc07cc7931ec503be00380b100ae032e01d804520960232058c0b1000e0114046805100ae335401f40b18162001c02280d700a23b52058c007008a0234028805705aa219a04bc045000e023402b8869171e218c3e480b1025e015c003886910c602c40a58f05012e01140468b8f0f92335475180d700a25ccc4a18621294e032c7039554819734cc308882681630114003808d00ae21a466a83c0812f0114003808d00ae2e3c3e4886910c62ecc600407b954a2ad47648a4d23322a1c7038a6b1c223a74acd40659c2229b2003c007156d01663be88048067322c4a797b30211001e02b8033000e0194aa68059008a01ec04b8c950d824c1c07c82a6812f015c003803300ca553442f809710f23d14215843100b200ec0588c410bbe032c2fb95451b2a0c7c97c40cb80b2015c003803300ca553442f809710f2045c058954b0a4a177c620807b1e8a10d4218813101960284062800f287e03bc0e08226822f001c02b80b100ca01ec019954d20c103be97890248163019402c807b00ae001c019954d10be025c43c8f45086a10dc218803b00a212bc266856909b204c4a5d86212a920024b5081f301ba008462a881b143a288c6459b8f13d265fc1ac407b80ae001c01980652a9a217c04b88791e8a0164022807b0a4e52e4e1a953880f7015c003803300ca553442f809710f20164b57807b2a96144c058881b143a27c4ca192fe816300cc003806500ae553442f809710f201ec2ef8c411e8a10ac2188059007602c42fb95451b2a0c7c077410d961a2c249ee8b028163177c62080450c2e02848f4870880f701640198007099a13646d8406580b200cc02b807b00ca1f3c10c8ee880cb01ec0588007006600ec02b805900ca0fdcd1d95511e8a1f148ff96f480cb001c02b807b00b200cc0328f4510c61f1444c406580ae27b4ae3852500c902c602c8033000e014402b8045099a15c42b484d30ac63d14774862107ee52e46c580fb00ca1e24379880503820b3a03dc0590066001c022807b0f9e149c64a92e7255a2ffc07d810306fa003c7d08b9e80f70164019803b000e015c022810d00f60fdc7a29a3b15521e4c3e29551046d01ee0038057021a02c402c803300760114d479551022e1e4c3e2823700f5045e0038057021a177c6208033007602c4d4780a7018a033402c8f451dd2217c08b82eb102e066419090ca822f011400785252f4a18842c688a4821b02c402280590066153c003805100ae12bc2b8856909a6158c7a28ee90c420f7c1fb94b901f60dec1ba80650c82153440282a5059e07d40c08ef3102e06645ad881f1446289c55889e9116e060c74086ff08460a2c556815b123102c6022800700b2015ca528033007601448ff84d90fa63c0c1fb95af00cb014402b8045001e52e4126995f119e4f0a02cc0652e9600cc0038057012e277402c4097aa9a6eea02cc0652e9600cc003805700760114ae3810d1882177c04980b100b217dcbeb91f5012d02c600380570066019408685df18820144ae380b12e962f740228117019603340508beb001e4fcc2928d6d16ee2d644f589ed04a611dc40f87930bae287462d8aad155216f455a8b59103e28944e78a2313d2281c0cd8a8700e22acc8af8aa683372b7c57992d114f504362b8856913da3d12058c4d90fa64182032c033000e015c0288065192a4b9c0869b95247d01960328033000e015c5ee803b00a202c4aa69bc5285a3d12058c065006600ec003805701626c8c08bc0450c2e51b2058c033000e02c42fb9b708163) (ReplayFast.packedGroup 6 0x3c14c84cb06f735b41b1c1c918390a6600d834d013e038c03c8087046e02b4007829900620bae0e482c724e50a6624885450a1108de1a68083018f05c47d740c1acde00c2056c1bf05ce0f24b25409f813e031c1a6801b015a00ec051816b31da50cc060800d29310306063834d015a05ac7d780830146027c00d803b272230740e48545006102b604f80c701260d3400d80c11f5e0bacc76817702e2316411b803f099a40642b88563015a144400482e91ac630740f981a70392089401882cd089210cc24e886506f508de06382eb013e0d3400d82c124e608940df8299014267a2060c09f018e0d3400d808700f2020c06083632fae08dc28684c901590d8e00681bf26f2354401f80ad099a525a11bd7d70922303c01882c706c5027e063834d0036588c1f1809f007e133c175850f0a1a021c03c97d70ace125499c8cd30159027e1a6801b2c46031c04f814f02d6003c7d784cb0106143c28685430293303cda68030818f0d3400d81492c46031c01d83c1046e303a063c01b069a05241f18007018a031c2fb86030c12183401f84cf07e2303c1fe832504161c3c40a973487fb303c1f1803f099e0aa4056800b05d2358c25584550a16164444843f18292006c2a483b087c707a41f0c2c1044908de04f800f23d208da1e0c0c502920d3400d9623018e0c9419d803f013e053c00791e90896132c105870e8763133c1bac58b0a150aa6ba9849f18bd0526003801b069a0314c7685f70c061824306809307620524192838b07924adcb63881b143a286c6458d1d106e51f20a4c34d0126183430480c50c0617dc1d883c106ea0aa40a443c1902a586c6b181a7039a0dea1d8c0c7018a0d3400d82cd290e49cc0c981cd06c6303c1e383750b2e389400786d105163e841bed58910090dd60df8375001e031400d82a92c490dd60e681a70bee180c06286090c1a024c1a6801b05d2358c1bd859705520dd21bdc2a71c164adcb6385a51036287450d89d91a3a1744a3e912b2cce4cd45a143758a92142a0a4c5f7029206fc0e481cd0c1a031406386030c120d3400d8c0f06760d8c166821b06ea142c23b84ab001602b401d814f0fbe113c4489727124220fc95243758bee18242d0803b015a0ba4b9a4363ab560cee01e803905820894666844a85d70d3400d8faf0a1e14340b8854305ab303cb05803085530d3400d82a90142133426480a3001e354c01f42a9869a006c154822524e6064c14cc1f3007a00e414c42a9895e024c16a844108926d5ca8282a905d20b947ea800f08de552216ac093069a006c70382a905d20b9c60e80ad0622053c0b5844e85530b341a68d63248a5b1c15384171c1648c421f9432854f3d6458f429989c6002c0564207869a006cb118207001e1b2426587090e1e0a7c14c834d00360b94b128c0f064a0724105803102e20374225814f08110a661a6801b2c461cac103c34d040e2ce400d82e90516358c18f973516ae0e2c14c81e9007e162c267850f0a16180c2fb8477198e596214ccb572c5208945a882a505821d5479a803f0f265602145c09f02d63d9211bc4cb2c49086619982dd28d1081e0e6961b378107761a2900e838b0b3c1478293070106e62949740833758242f141799546513c543415b8d8248cc37881cf038e673a098c6bf102d025e003809681eb08c439240978cd61344929404b800e2aea022cb0f38322ce2003c0f50096001c32e8873008a02346108097173903d600380450096035c32e808d30c64a244398097247e217c61094c716e20034364870f03da381c4a14065a7aa573c5198a7d14f229c402bc9db23c1012e55b8057000e1974032949f00ae019402580070cba6c2455a40ebaa4a032e3b68a21100502c6137827508a1012e02b8065009501ee0e786ec80970114003865d1d9a02c403d80cb0096482c0cd40cb800e197433180cb007e053c0a58cbb188218842f793a0816301ec95f406580ae0194003887b007a02c401d840125cd02c629387cf000e19745ff95250c42696c5d54065800e21dc02b8065156a001c43b887b10da4afc32e8045009602c4aa4852915722a94551839301ea00fc3e88f4507be33341499b4112ca2874cea80eb103903d605195bb2d5503ae1938b592b46087c05095788163056c003404b8e2a19ec4248ab915562a945518ab12d0a0e4c40d8a1d1446286c64589e91a3a4f548e091c9238e4fb43a0875513222abc360804b101e0b8416f8c331136146c25f86eb08ee119a025c9bd124e23cc4a7896f0d6a1adc44d982b0096459c0759b6280cb001c43b8ab500ae001c43b887b10da4afc32e8f5b07be1b1c3e48ab9154a2a8c1c9881b143a289c6459193116e4f54be499d50e821d546898aae80af2adc003865d01ea05e402b80652a9a217a032cab31556001c07a805700ca02c43e287d6816303d402b8c21016205e455884bb0b4a2a8c55a977b0f2a206c50e8c8b13e204c48eb406582f2001c32e80f500ae02c44189b1300c906de0e58c06830744c4a9240578306001c02b8aa503375a3c01f4183816261ec0bccab300ae02c407a8d9d117a00fca8b8ab482b71a6c65d413193560d8c7c2412f94de0cec52841098552233207cd3d11e2e1faa07ac0b11566001c43b8d9d1569015e02b8ab681975d443314057800e197402b80b1019603d407c94891569)) (q (ReplayFast.packedGroup 6 0x17c616800905ce1b2c384870f0f261efc3e08ba307b2120c32f827b095112d6c9d8aa2895312745528abb1572539c551449da0162ae2247cff116ad122e57d8487166d120eae48323079e0f442cc962687b31efc44488270bfa017c61686270d960b9c004922f310e09d42cf83d888cb1f04aeb405f80be071c35f8c0705ce5d5a02fc48308ca135c241846508d2317c24786bf0dd61fd4b0181ed10fa21c424e8889185a017c416832706963f7c13d846688cb1afc83084650915017e2478889090612a424e861110e2002c35f8c5f0dd6122c3bd87f51bbe580c0f680391fbe017a254c4950996317c245449d8d7e2fb2247c4830d7e381c414848b08d235e4186881689171afc6c2906089071afcba14479807a0b3a233caad154a2aec55c8a4d230a2a8a232ce070fea344a224c82711122ab221dd45730464aaa219d21f29460e0a20dd87707ff0ffc51c409d8bd602742e38549094e002c234901f014e05442ef409d8c5a2ae404e8941146617ac416834f082f6674543409d8bd620b41a78aa50c5a17ac4168327069e429c030841b15762a1c44a87e303ea172420b830506162abc16e81b5154e293455681611f9250c41f483e71262238c466809d03c6465c05c441b9e5a259220bc3a31571100652383ff916e0ff65568a87149a2a948c68aa287e35fc401843b18bd643ac605437b8076054467c95a680a7171c04580530016302cc2e85e486371d5c9fe42eb83661d5490842a981ae2b4a14cc4b3096e2dd212cc459098507de60987ed285209640fb95d485170e8c95a4271895e522a11bce430a55000e45689830b4a438c2e78ee7000613120ebc8f70fdd038e26584950a1502b601887831e5d014600d834d07c6027c166962924e6079c01f816b015a0144015827304ca09c48e7845536be221444786030c81014600d809f059a0d34b14927303ce02b40b5803103ae038cdf984cb092a142c11b805108aa053c09280dc846f1ff482c40e3869a01dc14540ad805a00bc2cb81d7093e1e24738850a813f0d3400d809f082e02b41f1962305d600c407182cd2c5249cc103803f02d6037403c829909966fca103c59707621f042a5880481c7038c301860d0636105c17580310bee027c056801b069a0f8c304823705d201e4145803f05523d941f8858b099e0ec410d81a708ee152c1bd822507fa0e2c1d98429088644641ff873b0aea595c32188612c9e081c8ed96cc87ff006c056841705d600c41a683e3046e01e4145803f076211dc1f881a70552038c304860d0636180c2fb87930fa61f2c10396af2cae3aacb278f75279a2ad21fec34d046e01e431d437b887e0c7a11bc41705d600c4056834d0036588c11b9341015a0d3400d9623001e038c00d80ad0c06182462f821b06eb1b247ca431b882e0bac01880ad069a006cb1183e30a8a0dd403c800f09961244285420b902a11d2056c20b082e038c301834d00360c6c16382c100620dd403c80ad001e15147128817062630721bac3c9013e0d3400d8d631eca6d5c174816b06e90c6e105834d003649cc0df837a84170d3418d806104160ba41ff82cd290e0ff418f43ff863601841a6809f01c6183430485f71eca055c1ff8b531656206c0038a252cd6441a1ffc01b069a0c6c03098ed01c61834304809f1eca055c2fb80072d8e0a9c95b881b143a286c5128c8b1896273c419956d1cda1a043aa96668417027c1a6831b00c23d940b5841705aa006c1f881bf041608941608375801e12441ba803e8417027c1a6831b00c23d940b5841705aa006c0078491041633341bac4c706e9082e071860d0c12027c1a6831b00c23d940b583f104160ff41ff841705aa11341168891053e165c2a6880487ff038c2fb8609045a00f414f829d0782219a1fec31b00c20fc4105809f069a3d940b5841705aa006cc7680e30bee18242148443045a00f414f83c11f0221940c643f1813e0d347b28325087e49ca18dc0e30bee180c304860d069a006c18d84af09f663b41fe82cd290e07641f888791e0208b21f8c3f116362c541ff8b1287e30fc458596551a3d0fc61f88b03160a0ffe40d8c4719b90c6e20b8401063600f407185f70c0618341a6801b31da0ffa20bc09f069a020c0b88f6488030d3400d98ed0072038c2fb86030c1a0ffe11682cd07fb001c70596c7054e0fc6710881a845b0d3400d822d04490c6e07186030c1218341a6801b063601e401f98ed05aa0b0401f822517460a5c1f88597100a152c28543f18436001cb6399c10a9a1cea18dc3f1007e027c00d834d01ba0b0419d831b24e50a661a6801b257a0a6401843f180360d341fe80e301a60b5400d800f0922151428542998036165c28582378922003a071c09f069a006c0718d67046e3f1403c816b07e20ffc1fe84010532105c1ff809f1f8a05ac00d834d07c600fa20bd3910a1a562c2a192bd00610a6604f801b069a038c03c83f11f8a05ac1ff83fd08020a6404382371ace003c26594a927211006cf485e087ff006c11b83ff058e00c42c585490a210ffe04f801b069a038c0438079046e08949398193001e07340e484c72672589401843f18036406404f8fc502d6006c1a680e300f2359c1e083fd33d2006c04f8fc502d6359c1f843fd837e57a401f43f18bca0f0600386788533006c1a6809f01c601e40438237015a) (ReplayFast.packedGroup 6 0x182400d92268ce7002c0454671a2321cfa336c3470036073492293791bee3a646bc428d909a0a344284663869a328232ed16512b513be64c8d411c2e3eb4277465b8d821dbc37586578a9248aa32ac5f11c4d19262d8808c8c8b178c2fa93ca8c77001c31680908c3f17ac2688ebf0c1f4064ac545dd85ca0efc4238c370f061e1408e9757038e5a4a2edc3cf108d175e578874315e917367b58b028b831d4c1d488348b5b1d4441943af860e0c0c0898261075d162e3b786c1234115d662d90f312dd15c61668f368adf1804763456b8692000a2b4c56f099a51b22a8c0a301421a5400745478e1258148f445438bba0544765452580da16da28fc4870b0632e48f0451b8b065054868898f131222dc502959b10964b42210c3e519d64a648f19125119a23041c7875924ba108228bc6bf20c21386a9f870e84cf4d7409486cd0a9211ac1338030898f126c9ae86f0897f191c02544a9a1022912245c79d07b2191c4068e8287b34edc68743c1a42220ea154d06109ae46ac35f911b0326083472d407584f601d4154800716590aa603a82a90c8638ac55d42a980ea017c61682a9000e2ba459c81610d0227246458c9b1db62b4c2458b4a8553000c1a58075000e299a077c00715d101d600183491062212403a805f01de4fcc36482e517be003c040936b32d903be001834b064e09ec6168aad055203bc55142a980be30b441997b30e8242f436387b7271e1382077ca39116e293442484b522fa2a92001cedf157637440018ab881330e4404c400389520aa42768c2d01de017c41685f515525ecc51989db00062b7456a8ae1090e3f9a001c4a91546017c13d882d01de000c556864b0c9a0aa4abf85f51552326c1f28393146628b44d68c4b129a0f0452d8a53090e16d42de8e89102216a41b4c36921820d9a1e0c05f01de326c51c88b7146e273c5168c4b146626b44ed839307ca3b7c13d882d155a55fc2fa801f1552058434384210aee0a9426e8aaf154e089c24381a70b6a3a244068793272a1b82154caab04f63b7c00188a91559000e02f8dd101de09ec616800305522c0456b8b0d15fe55fc52a81610d0227246458c9b098e122c56042a9800637440778edf04f630b41e082a915b62cb425494d515890aa6616827b1dbe3744077800307820f645748b1f2afe299c0b086811392322c64d82a887b330b413d8edf1ba203bc00183c105e20f644d48c5b135a312c4e48a331d7a19fc41988370a6a09842549af32afe39248c1929c89171b1c9f943d9985a09ec76f8dd101de000c1e083d901ae2b64a6a8ac287b330b402f827b105a3b7c6e880ef00060f04abf85f5091616f41ec8061147e322c41b838b063e0b9417382e92f66578485e448b81ae122c2438ad514a624ecd78448b95ba296c49d973687b3035c7fa43c196562b9c5ab8b1d2afe29940b0868107b2271a001c05f1ba203bc76f8c2d078238bc0018ae7161a2d5c2458e0d13520f6662591a701ae2b42001c3c11c5e172402f80ef1dbe30b400180d7097d000e616827b1dbe03bc1e083d9015e1bd428b8a33145a28dc4d68d211896273c8738ded19b20a34554915922aa383478480028a2f30b402f80ef1ba20f0471784a92f6642f4257851735e25cdca6a8ad722aa121ca3589b48a2f17245638abf158259ec5e544a981de035a1eccadb165a535406b8ac4878309ec5568c2d154a017c76f8dd101de1724b4283d9149903bea0989bb003e03bc95e957a81df20b46e88edf04f6017c61680ef07821e4c3db85170d92205c17284a88a2f2824c4243c1941262142f5800d0d923f4c38584d535f2145c1e0881705ca5d3a28bc03903d903be02f8a09105a17ac4dd80ef207a4794721903081df017c504882d0bd6504c76f827b185a1f043e185170806187430c80ef007d145e17285c1364913b685e84d709c113ae36484691b0d1376e2a8075985a09ec03a957f01ae1372270c6c72e8113765528d8908cd01d606b8074898f2c0c76d8b0687b32aac0b08681138e312c4e48c8b139626b45578aa915762ae4652902d246e4bbc66c4075b8aa30b4b4283d91c5e131c03a8a67149e294452b9c7f14c9131e13d8aac80eb12d42638abb19b201d451f44c7963a2c7c56c8ac31b124612224cb110b4a2c021ecc27b00be30b4224834b1ba20f6425f8b5687b3131c55684b50c8e33645208d2107b2173a263cb1315fe2bb4afc9af2889309ec02f8c2d0c224b4c224882d064e131c58e8a57163e2b648c28ac2898f131c1ecc4af217a0f62263caa9096a2ae425f84c58c8e33646179154897f01145748ad32cb2338c64d427b8c4e2224703827b001a1b246c3846f097e1edc38581ed23721cfa260c007221d12fe02f8889104e17f43038c2d01ae0f6618683d888cb1ab4559430d954a4e2c55c427b9112209c3038e0718ea30b4232827b061a1b2ca31430d80be22247038c2d18ea209c303846504f620a418c830d03a6705c139917488cb136cadf803d08c909ee44488270bfa035c13d44bb83da1c4213dc6271112381c13d8d87102a1aa485e88270bfa181c63a805f185a12ec1c5832300c212fc5528393157112fe5638abf15822b44565967b0e9637ca25dc05f1112209c30385fd217a0f62241ca3f30d10f665548aaf15662a9c55c849d090e37a213dd0bd1112209c2fe8e071a6a))) (q (q (ReplayFast.packedGroup 6 0x2c845928743164d215631688228fa7003400585f50992177c2f281511e9d195636296128bb310e431686bf0bb2631c32a800f2c2a1f160f38c288cab17643e2862d0d7e42b400c84d71fa615cc91088230ca91f1643487d28cab21543ee803b1d65176635f8f5f215a18b400c85d920c248845b48573003e623c43988550bce3bdc5ea800e8bb300643168655215a134435f84d7180a069c0e685d909b21c2c00f87c5064e2aa4be4887d149a38d4543487d800e24fc4b282ee8bb3134431686bf09ae3014b0a800f09b2083441685d91046205c02e94c690ab4074c8147e185d257842704699aa8a171a21cc62d0119100601d80390fc10ff65908cd916250f4e53e8a712cea29d2177c3fd1575068689e8a94803335d400c419d823a4cdc1c181a1049904168d18610803310e443e88470252209c1e9803107a231b41e1826d1016200c7db86990f261404306860109f6001c00c90bd0f861c3c0828817033a0bba082c007020a12d43218abb0802215221cc87d108e04a441383d300620f44636826d1016200c7db86990a0218049d984fb000e006485e8bfb0f8647a486f810487a721f44148129005e71e431e85450872589c06b8e0707a515ce2fa84d1235a15cc3d0452fabde2a1a118c231125e264c29748b382ee223c22a48b18a9a09cc7d087890f1d22a624d86f0914b2b141f2946489c31384384489d8dda1bcc3618d8a913341dc8c7485385ce214a43bc347339112a625491a6907b2a44323800715410b4e169945e8b17162c41e48738d7e0d240e68d13044e09bc0e692688c1f183c2ef486f8bea38e426891ab0ace562a033c4d700cd21b600686c534ad21ae37584990061210635f81cd1a261e0c42099c890cf1b140e8415b8bba1dbc61b8c170252056a03ec07d001d21963c2807a90c7364cb13481389ea58fa333c6671025218635f909710520d5488285171cb61354b6d485f82320c7a42ec34b10b7182c4164859866a0acc1c983e511663462429c2e505d25b94a9e42d1889e115414982d0907b1b043b78d39186d20ee9688a3b1d11208e06b988e8b1714fc2a4858a902719a401f46bd8c021b92176c6c1227e343484b82ed0d791fbe48e90968f3f363c38790632db62ec23bbc00d00126fcc37646df8f3e68943f5447f913e11fc5d3467585ca0e1a322c84f1a566c2a2b4ca2d1896215455d424985ca15a45e082488ad30b9498e91f50ad20c7c32285eb01ad191601e82e5102e17943668a488ad30b9498e80551fb23a6a124c2e504920c7418f895907020e1c0a586df007d09262b482e50eee25641248323102e1b3400797d700aa0e0c33a803f02a619143924675807619d4203477787020e1c3eb814b23ea00fc33ac675294220942f146df823217ac33595468ad30b947e683b3068a256418f83810eee0e1c1f9803f023247d42f585e50dbe15a218bd37b062e15242e347e989b20f74ad347df8222431a0fbd89d0eb207da3edcaf715f62bc42738af28faf0e1c1c0814b080d1f564ec8c5b32791f4e66b8be119ae218caca901a8fa318bc04647cfab260e0a3e4c64d1b911f1e1249aa087d71ecc1f5884e8f8b571401c8d368f7b1284ace45078996124c2834245807e07ac12287cd05451ee636581eb200a1c2a3d5c6c909ae177c33087a18bca150c2ef479b8dda1bac0e78c9e8f2b299c3cb8a5e8f031afc38bc3dd1d951bfe37f80d90d8e1c8c0408e8b0a9a572438b46ffa6ba01e61a086ff00f21e0400782e72b311e06391877524661e041399c348f031e04391877524660d043ca8707043e0b1ce1a47958d8e1c2c3c0846f001a07a4a2582e51ff91e0637f80790102027c39187752466339436387810e26079c92b47818dfe020404f87230eea48cc67287290d8e0d043c0831d04165d023c0c079037e0c4cd3b477787ea0e0237fc3410e461dd491986fe8eeb00b401583c7010658bc3c8472386820f24bb787950f021dd45c2877702e2020c209832536ae0b94174800f107e115422782c1042e49d439147958792221465b812318f91e0641f87808f17205436486cb35d6358a3c0d76f0f0209cc0e6959e8f030f241a083250106153401882c7044e033c22a476b8e16363c3ee472b828a5cbc75047278bce178c26886168e4b054c77c47238d8e00fc6e792408e431afcab447039102320a2a0c2cd043d0206040854d07e30d048078c0f07e102061a082e705d2003c04087030a82126c2a5922f05aa021c18987208a831534381808118be1e1c166922f05d20b9c40a800f0682303c16a8031010e4af400f84cb1f2a1c246e787f50a811c0e04082e905ce205400783411b2e1c0c62f8f250a9a1e2c16a8273010e1e2c1638227043e007c0f484cb1f2a1c2472180070fb91c0e1a0849b0a963c943c582d504e6021c390454188aa051409040818e060c4c1738089010e02043638341001e1c842a08031058e089c00f84cb1f2a1ca438447218a96124c018801f1aa915063638ed10a824d0c23a8f950e0e007c11147038d8e3b44381854d0e2f0d04ab097532e6a1e443db93428e070d04ab08f1a8dff5584e1a4045808a596229dc7b70d8e1dac402853b0e6d1be67b3822088a3564c1fa84508dc3221c636844e8dbf3254293811d0f961b1c7da89a7365a2e14e1a46d18d8e454a348ce3f007d1a2604480308d07) (ReplayFast.packedGroup 6 0x82c5209685121100ce0038d3f1de203a401942e386a6216a145c05d06a6216c003808d00ba090c04b809100ae02c42b58abb03e2190c8388ff484172aecbe484b52f8e0ff47fa86ad2cd65a14df54033957612d45568033147e336455541f1807606f48f48ef713fd041604b805d011a001c04880570f26082c0f8856b17f60414121c5f901463e5a082cabb30d228fc64597b30209082e02e835310b602c60038057016105062b98cd2812f01748d8805700ba30ac51780070161017602e8c2b000e024404b814100ba015c63a8f7f38720ffcbd94141812e001c048805702822a1c55c8aa92f922a94c49820b00de402c21d420b94be294c52d8a5725620a2c356874b090e1694757414180ae025c025805d000e02448529a6d38725ecc5198a2d18965f1c356874b0282082ca678ac08417082c56c95711521082e62589ad0b4a24241219a8125e6191cd3c414194aa293c5258eeb14ad017604b80070122015c02e8abb2d5e0b8c55c82e92f92082c0a0806f21da0cac21d42e394c20b8c53242e995ae2c3c5608f6f07ca1912171ca670f2a293ca738a5084172a2c89c94e9154101761a78097000e024402b8c8f111a017471b80b192325b4202ecabb00ba2ae40589a68837b002c01d90fc828312d43228aa281635f24058805c820b434c5868ad1207e2a7a058d6af1eea1ab4ba480b10732530c54840b1949e2a24b3d8372812f3164703869b000e2aec04683490ad6015c55c8ab515662ab455789190f2e38dc6678aaa80bb2aecbee8fef147e322c2be40578c5a35b402b805d02820f3c04b81c9069259b419282e92b91025e02e86310c5a00640468141000e024431380b1012e041440b93b117be015c25a8ab5155206f455d88a5095e55542d08567007a12ea0dec0071232242a082c007102a0b5c173934909c2132c082409780ba0504316808d012e057e40a814b85ce1f8204bc0190c5a205c354809700ba189c00380b100ae0244476405d80ae18c431386331ada0064316808d000e024435f87850dd63b6404a801d102e01741ee814b24a621bc2348d8a80bb001c02e8469284e494a02ec237001e0174310414b9fbe640c95341418c5a001c048804b2f9205040fa80b10c4e015c00380190c5a0244d368ab50c62052c0af8acb1582293c5628a890f2e0c4c5fb8d17037a2904a2f8ac282bf052c058862700ae001c00c862d012269b455a8631096a082c0de82e306260dc452a8b0102be41a475243138f2e246c5fb91e118ae368a171cb2514be2c1c8cc8a98841769b4a6791110b4a244451f8a47127e25bc45b8da30d5a06848b08a5e837b02343e991ad09a217d46c0866b1a05052e0588aa4828302c431388e28163015c31886271ada0064316800701225dacc8b888118da09bc64780c9068a5f2405886a90296050477f88f282835f24b3e814082972c245308a9b2c820dcc77f9680816302c440b414191ca08acc298ac714da479c54440b18c4e015c440863118da35b4c8b826f0c5a023431980070122638c0a080b12e5e3a8486c814b298d05068038f4126ce4c9a064c455089a051499340578c62189c6b6862d000e0244064883b00ae5dacc8b88812e5a319c636874104de58cc22a80d32ac223a202bc83b1ada18b404682e3079e015c40a980723d1015e6b682e3079e18b4046883b1fa2189c06488171d164d2443284ad00ae17e4af085df0c32082a02bc0190c5a35b41718865102e0b5c31380070192024402b810595762aa400381410b4a2acc0de891d1665015e3168d6d05c60f3c00380910c66006404688172692189c064883b020a0c9402b942705ae12d4b19884124a62aec2578913028216942628ab3123a2c820a0caed16262c444878b1680af018400c86431fbe640c0a0963310821c2455d84af12263fbc68f8a4115da2c4c58b8057163105067ef990328921c2a082c2e31ada3a2c40b883b0c4e032431981c90626008492d85f9247a20ec31380c90c620064316808d000e02442b694bb2a9218840a0810492272b5c57f837115822c0432384a8921f63ac58c42e38c4e032400c862d011a001c04882e3012a247a41dc6270192001c316809100320d441a9834b05c712d411589132dd906f617181bd15510b8e25a89d713b2312c5018aaf0e864aec5748b2d20be2a120dec4b505c648340de80ab121e1e5c8f0883a923f246455d491d896a2ad43569037122124665598aaf15522ad455698eb154d244e5658ac5159a2af45368abf0f2e4c5c95d40c9803218b40038091236238bc6c184b52f92025cc51974d04561b4c5628a8915865bb4c2a89110c8e410a04bc0190c5a02348d680c9012d244695d97c6914b2a944528aaf156613147df8a7491db2ad4476890b096a243c554891115ba2c845fa883b907629e2488ca59122229f4c758a769223121c4888ae10a362c92488c7971f7e3e3a487cad515e22bd47df8a7086ff0dfc55a490b961e2d2c5a88b2d14ce2bf459c851f150923ce11588ed95962b045278ac5159a2b1c536851f157d23a6be4822b19ed23965a58aa116a22ce48f38a8491c7006431680070122628a2b6c56d207a479411b48e189ae3f4a2b6c56d0fba6ea401c91e91b9d236657e8a011685233e1c3931d04990ca6434987e85d70ca45c083a305d628ca45ecc8115cd1a863508a6690fb)) (q (ReplayFast.packedGroup 6 0xa460fd80070ede1d9cdc28103067e0dc4148985086e3001c1b891050c8b46c444a4371800e5c22148c33f03f6001c3b381032e120cfc06d876f0ece6e1408187730d820dc42b98ea1007e46e41488bc3048a14a472d45738a4e1f2c3388d8e86e32ad400382432dda5c1cb82864704565d3455f8ecf21fd0cfe0fd876f0ece6e143a0857315721dbc0fa80af000e1d9cdc281032466041c3a086c1106628cc51b89ad1282273c1b88b5116aa2b4c5968b0f215a58cc6c18b1f2cb2225457e84770816160c3778efb034e240419f8c1a86e36e1455687410ede040c0039b850ece20cc51b89cf145a312c0579233020e19145858ac1161242b4b198d8315fe22541b8929923c6191c327840b236519163228ab68ce73b4428346458e821dbc0039b850ece20cc51b89cf146626b405786c10da642b455a96331b062254205881705ae19145769411263e40eca614645946e273c5168c4b020648cc08385831c664c7c343864d0c962b0c8f190c68ae72a6c54f8a9d152642b46c18833107a325c54641fb8ede66ca06dc0070ede1d9cdc281030ee648cc3b887410ae655ec06d8b4f213a4a1206dc1070e82036c32281fb15422a7c54985f9151107ee40d8a1b1896288c5038a1d191620cc5ab8b2b15a22c34e2191e325321fac53282d903f60e54809464594ba2a5c199928681b71d0406d8b411b324a1206dc7410c8a036c5698aa107324a1206dc645103222443a080db33860f7c33983271cad19ce3a081710242113c152838b24c1191640c88910e822d5ce2197071036288c50d8a0718961fb4c3e884f054a0d341ef81208bf3206c72a8a1d1436167e3258c8b1896478c3e445738ada023455b412381263f12081c773020655ec06b4103b70a2adc28e81030246001c3218741157634b442841238ece3a543b78007112214743a083df0ae60e2c0918e568afb091cb1d4123864e048c5ac45738a3a1d04942456d8ee655ea28ec76f1571040e91980fb020604a43e34103a46603ec63b8bb70ee61dbc081800f26ba049c6f541038a4e188408e81030062147400745698b4a32922b3c49520d9141e01f87cb28fd048e2a6844f089a048c137803089f3001cb3344f5839e02b2149c2932b81034650d80d118960a320f7c19303dd136e3238e0d1352316c4d68c4b139228cc428828d213620dc8ac895a89ab209cb1986bf220a1814699886120f61e7a050c0a123d1131667783028977167c3f4978b093b135c3d0448f801a135c28b4433878e112a1ffc1531d410ff6316821086e7188c046432b964644a45964313820a5dfa174c5eb18b107c67aa81f11bdd0b8eb578ef305c65ec43ed83d91cc22cf2171cb4b11b22d42145c0070319085602b8007020a0632108c5eb214e20b4105c34f112907c632184af2b4d04160198057000e017404886010bfa007c082856b1c0e0d2444a81f1208e089a0f8c2c72af506f640a8ebb23d1041601980910c02017400f8105069e30ac00381bd044e069c55d85eb000e015cb5785fd03e217f430085eb0422082c55a421195e22bd46788dc6841717ac2fe8ab30f2e082c5908e611625082e6cf93c083e35abc5a48b3721a62d3cb358df0837b00cc04885eb000e041402b8c2b2d5e17f41528abb037a2d245a7966b1ec106f60038abb000e015cb5785fd037a449c5938b25164267ccc4441bd8bd6015cb57860115662a9c5559651156905365fd8710820b0244019805d0bfa17ac02b8ab9093a29345568a87154a02c40b0902f16fd03fe5268a8706562a92058caad012f12fc55540918066015c003882d104e0d3c04880970162188c44a40b18f861f04058409781221e4c0198827105a0d3c62c805d00ae001c0748ab9112a1f045fd810501fe0534387809720c50536003814d0c8606f45168c4b306d06f64198837325e123ca6f96c0829b079c0a6808b837a1884b72808a829b04040f841058122209c02b8007105a0d3c07488950ff2041410a87070a1d04160198091104e015c003882d069e03a444a87f90a0e1fec5fd805d18b21c3c0828817037a003c04584f92b6504160198091104e015c003882d069e22543fc850717f62ae43c98c590c86054c0a6810531822112082c4b50ad261da074c62300650246019882d069e015c62c882700ba001c04880e9020a02c4385870903ce08442658623001e001c41380571572225410584f5100a1d049178d231f324f0c0bc8a39116e0bba105c00f27ea171a082c4cf0e220854287858f0b222252058c0b1007d03a60488033104e20b41a7832718b2017402b8007007a07a471f96010e1620548f48623157222547ef82c30d46100c07482a309f21be2048c03301fe024401e885681ff316402e80070c460272048c033104e20b41a7832700ae316402e80070c462ae444a8091102a1b24058840701d218ac25340e98b8e0184858843330ee5f245168c4b15762abcbe38a870e9610ea058d1e90d96205402b8007105a0d3c55c8c5901fe06f43218153114226c455d4091864e1c2c38481e70422024401d84db012f5b6c3394091800e00fcb1b83dd09aa003c78e9a3b0e824cccbe485c700c210ec543405d8c0a2e5a019c05d06a63d7402e808d020a00cc01e81e90e161c4436490ad09b500ce0038091011a017404b828b007e0b8c058856b2f92015c01986a9215a) (q (ReplayFast.packedGroup 6 0x12d47948a3f148e322c45b8ab5154a2ae41c98f85083a0acc53e4943811a0c5c68648fb9c5e228e55d80d72e1d121670684770cfe23ec8aa409b948a273c5208d21135a383499d892d2282026c821432f865e189c2bc432fafa6015a054d51101510c5e7f0934884930c5c12442af87160922031c75503660cbc4ef8a371416251497d86dd21920abc7c9880f0d621214462830700c6228a43fc6c1011a035c0fd887e898f021c263493d80fa5ea249dcc61224124e6416805f1d8e0d5249bc5eb1d8d21fe78c905882b721fc0ad4935911a08aa493c02f0a9a589a492c88d191d191661a86451241248e35f808c924330d44dd8895068a0d3c00e8558923f2444505491d8c0257c2488c9cf1d4d0766384870b095e0764488491b8d7e344a48cc0071509244e0038894922313c44918e16921f21a4413490b8c8e4c7c34087e51dc26f82157c2af0eba3782480c04b11db629c55945fd8bfa32fa475c4871fc9233e11588a98d8e052c40b48578f6e1ce2415c07d2e751e063cb93868b43082c18e44c78642073c8bc85c7063e126c9a443218642131c19240ef8c8e03ba2acc4a10c02144428685630b41131e40a84c726910f3e78d83cf0ab1173e36285ce8ab318fc78d8783039e156419185c5902a22a49a445599e36073c31f87830b8a1bc42ac85ce8a6714cc535465d8a7217dc05187810bbd162e0988997176d15e6115847d81ae2a8a22dc6ef0de61b1436187890efa0edc00788ce85d729ac1758a86884b1d549ea415b82b6162a102c06f14b905ee0bd8b0683d7713c54340f58f3e03d401e803903d63b14737847c81eb41f43cf40bf909208aa001c8f320162abc55980030c46222c5268aad01ea323c4148c351906429c5358327154e2a1c55580b1002606cccfa89d713be278462588f1139e24944a382050412283c13e8aa310ae2aec1e08cd921361972001cab311e6402c00180bf06aa1f4403a80f595622ab4749804b147e27940f8842f155502fe0018327154a23cc5268ab3155e1f8c80581f506922a1c05f80e9155902fe1d186ad02c257ec5bf8a33146a28e44ed8941242227d445b86db2aea06b47e49431084a24c4499827f124e226c23f845b1b8203d2001caaf15661ab40018901155a20b42f5860111da2aaa001d00b11e62abc0828aa5149a36245359437017e000c54340bf95622acc4dd8aa700262a94a1b8a8712162aac2f5882b10e2222455d8aad2abe058455182e5280a23ac4c389e5147e02f405f85791bba37bc472804332cd242e55986ad11da2ab4480c8890bfa20aa476caa715622acc476804a91e72abc805941306a20d4c1a58aa514d650dc54348ed8f4e0f62474c4cd0a1d23961f48f9091c70e9c6dc42e987d2310a04ec2e9215a0272181c9411a420c0c4088dac91b3508ca2a88d90c9a23344ce9a1691b33af4452d1570d0921e644782cd0cd121be3a98f5525fa48146f746698b36202a1fdc66907f5219e0808b8287f70fecae94865837e1502050c5e50bbe028c05087168aa3135c26c855090c319449f7485b859600c242bc8790f7e50ba422ccf30f624b1241ec487101a2f6c6d981b3036a06b485788bb118214d42de84f300de00520b3d2e502cd20ee40d8c8d1f251fee1669389100a223ca8147e182ee223c331460f8bea3bfc268888d0c1e00743edc34f10590aa6154870a8fa317f460f44ef8bfa321a19ac33500261afc64c84ef20fe34623e5c4d12fdd168625093e90b4233a4379802f10cd173e36196dc809f34844f385cf0baa3374027924c8f2b191c5198a411f264c04351828d1751106e2f590ad18b230ac63a841a8b0b62843764573835a15cc2c2455f8abe1e523e4c5831bc61fcc9e8879585022332349c5f518b2007477f8e3909a2183c34994e28f0b207c50e8c8b18e214dc4194759a7da16b446092ef0e97391442746798f6619e237fda0931591be63518ba88dbf1d641cf81b5241d1a8e1f48f208d371e9433cc3e7109d058e97281628ce31934cb741598c9a056232ac1130b7918e616e8069060d15ce4068811217111fe89686dd0db606b423f456d8d921b2cbeb451da4661e6a275c5e92a5d138e0408d12815302a4b9d44dda1ba30c20fbc02703ed135635586de852b0034275411b801a195207ec295023503de2b584dc81e754c402b400f81ee003a054c0f3001d023e07e800e80ef01dc007405b80b6003a02ac055001d0106020800e8017002c04740a7801602a2004c009014d10ce1a0843286f32edc6864293801a138a105c4550526113a0fdd23304161f4410580db370a040c003877324661d9c36081fb2af63a2c2b983790dfe0d144169379001e398cce5861100423f5433c8147024e03721bcc7730206036c105957b0d823a2c0fd80070ede1d9cdc28741112a13544138ab90c2212d455d8e63001e071c6bc84f706e318e4830433f9caa2d02148c4953311082e28e8e69156d07ee36081fb0a52672c26b963b322a2f0a0fdc6c1102e70b49a340db8ada07ec55b800702066e14ba287410ede040cdc280070ece036c14886c10ee615cc06c803f04160cfc30888170cde0b5cce58c05034e2ae44198a3312822a8c5438a4d15520e641bc433f8ece1dbc0039b8504161d041488aad0bea0cfc55c420b905a082c413433f816220cc51b89cf14662aa455594f11499) (ReplayFast.packedGroup 6 0x402c72b8ab6947b0fd4080862b141b55ec501c2413239267e80588328e5f04044cf862d0c462edcabd921f07ea001c51e889314060904506826d26ba188426f88170d8e1cbc401818c947b0404316957b000e2edc90f83f514060904506838b0c460f7c55d8405157220dc5168c4b147302c4428499f976e267a517cb4b16722a8454299f516ad280e5db803b1e1e267e0a9996a92572d545a391911256213226fd57b0202137c24d8bb706f25ccc90f44df8202137c90f88150fcd137e0a9803b0fce137c3618f0e920f1d4c3a888c091b3001cb2a4819b172280a3efd023156d1e2ed6785e28f0f08fc018428b93960a2a322c645065d1ca61d090be81df2b6c0778ad88dab34bc55546738d8e19ca2d0c6c90d96544227ad3812fad12361a089e088af05ac05180e481c36bacd6780e085230664d7586c303a50a2e1468ebd21e1033e30180ce84e30034a9e420ba522561a067ca39246101ae04f840b0516082c55680cf0c0617dc5548457155602c40038abb1036034455c827100d5033e36a820b0516027c1a1840b08ae48c4067881b143a288c50d8a25196a27a462589cf052235dc55680071576322c62d8aa9015e2ae4419883721ce1d0418f80610b6e16f4b4284770a6e12349bc8906891b09843f184e5155e402c4e28ab13426236497287de8523001c1a18819156a09c444885a084e30d0c6b1831d0106069ccc88aaf12b24f345598b85173e35b40e19aea819f0a4455c806b0516115c40d8a2313d228744ec834305222ae418e81a71ac6033c0b58171000e2aec2468ab133222abc67082711879123604f83430f1613d40d38aaf12b24f345598b852aa63ed4c20429182d6055c1058aad0516115c9188aa91036287451289cf0d0202c42468ab50516206c50e8c8b1cf22acc1a193dd155e4de4148448d8d021a1c2a985771916316c27287e3000e2aec3268833106e50341308587133a267c4668ba704f2044c01f85bd099a520a22bc3c932f10f161e2957a8417082c4478ab50516189c55c83430c4a303ca9293dd145e2aba18bc53f08e90a4618f829135d5082e3138ab9068605dc1058ab5283e687a105c7e3062e0d0c0bb809f36b628ec10582d1089e5e8ca6c4317851618240bb809f06861a9ccfc8595181e1682145c2b515524d2422b82e515460b5c2728a3d05162ab440d848d143a286c51296851916312c4e785f71e8e4714003864323062aea145c3430516166c44799f913266402145c09f147a0c5c418828b0e524d2440a8f4a8e534d74a928343013e05dc51d887b10624d24173881504de112caff8729092a0c5c0c6472990621ca43f3818c8e53132c9648f950e261ca43c34a3d856a2aa455c8a3d148b189c55642b5a692180c15a4a3d8daa2ae404f82e51546001c55d83171036286c6259299144627a49a4845705ae139455883eb28aa22b44c18a3d171616942d484c330c928f635586b3155e5f4c55946d5813e29aa246c81b1d1a287464586d5238a20cc41b853704c2123251dc45504de0b4251cd349056b021c15a4a2f839e0c72510c4d10bee028250cc1cd06820b349bc8227043e285cb1789e1388a007c06788d6942f0d040e682cd044e4de460783c70ef6301c37986c32c36127cd75801e942717a48b94a118942173c2e34a0fa2da072c78d48b98d8a1b0c45c4a0d80721f5a504c16b29fa3f12500c6c70e126d9408b8a1093ff089411381e72aed11f64fa8a3f228611f24fec0b11b5d27d606b986893db1bbc2348c0493d71d54590465d89a219724f1c5e9094228aa4eec2cd13b927860e6831d102a6dea4efc5cf0ddd27761a6948691f7153473f941690ab514c0e486349047404440d460da016395a27bc76710ad056e32d801902b621a4be984f70c1a23ec41144f78ede447436389a30e721f34a2286c70ede1bac38784f710a90ad624985c682134dbc15a40f98fda03e4084407b8d8201ea4ead34907e127468bd81db19ba157426149c58d8e49fa4ded2d70d0126ce1a188b2935309041c349a183f633a24cdc2c700610bd617a881e8f9717bc3e54997a6ba3eda1ffc2f120462ab455287e130110f761ee83fe90af1b1c42b4995910e41224c9c2c5111e05dc459845326ba576a4c7cde511712626abd996b243e47d4605497b892650642e34979872636e24bac47728e906deabd862f036d241e48386ea92e70f4418e8323064e0184698881e92bf0bdcd6649559d7e30e40a8800892936b3cb9d494799163e4a4a2c81b188a1fca483c6c335d51e6635882df120d15ee2bd879921c124f662d9ae51f1522e6d1485c690df1d44437460d800e18b4a8344858c1a1212212cab5011a0c5c55d8425178223b2212c32f1c5e24f455d8ab92d3e035c55184b530d228fc5238c8b116e2a9421283931171250ed0987b307ce4ea249ec697011a0d1471b893d062e2f0249ec32f0e0646c40588abb2d5e23b4c1b8a41147e290c5228d21140e273c49e8a83169e2d2458e9761165629949f0820306ae43da49ecc8b31f50cbe4a188fb068a4de471b832f127a2aec04686bf0d2e20b428b84af09ee318c55c8aab155a50445544943928623ea49ec8fb127a250e06b8943154524f6360834526f207ec37686eb039e127c24a8853181e24f40184943845624d498448fb914623ec1978abb2d3e250c47680d71546)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x482c8c632c7a28d45038aa7156a42a45594001829602c42d88105028221fc06b8aa308ee0004115975d215a28cc4d685bd2c322932000c14b016216c4082814110fe02344188001091e362a0a5c5b1020a050443f8901011a035c55186bf157620c413a8fef08e2290451f838b073226b4645975b106661c4000814b18c60d144ba831e84eb3fbc51f93db19165c0c4194141820a16c40468aaf028203dc1b44141828216c4557810504ea0da65538ed3156909d606b88b9154505060828aa7155e2ab455d8141146e273c516894d146626b42d880d7096a2a8c13a848721ce61a494c85b50b7a20442d48aa507260da213aca3f191605062d88837011a035cc3980f736b904162d8808d0b622aec08281411062109406b80be828304142d880f70af104162d880d704ea16c4551846f011a0414363814088df2ab42378e6b146626b42d89143139226d417880b12d0a6e5c2428aaa88df09d42d88aad1b06023408286c7028202c423780f7150d11be5558a4d156a11bc55742758b62360c13a8c2b0bea023402f8a868beb0bc4ade42759b0620c413a88951c0e56f213acd83155a2aec41885b1052e0d3c2fa80b1011a139435f87db156a09d454347db93c2317c24f8c0e84eb1b4c5268aab01363b3c13a8dec82ff42b4467411f823e05fa277c92509de03d2047c08f07051a3e6608f528c3f187c75f868f1c711916321946c852f1a5c76387db0c89063e14b818e921726dc22748e796be2072235c6c308d61baa173c2e727bd000600086bf12362ed462f8f312692126432047efb1821afc3f748b9985608aa05fc0bf1545046e25086010235021604280c68e2f134433787168f1b128445c8ce886630cc43c648738b2e1442063c34d018d1f9e04886728f2b239c46844cf899e1644287478d836631aa135c22304d608921d2c3a5281e39ca181c3a30c8e0c0c3ca4757acbe67d228dc6c71ea249b427044d38f462dca210c4870a3501b60b084870b063a9c66589c9138e01b47c58c4b0eae1082237c75522ee20ca13ac9c9121507ee23784d282371f9c37585110236364c3c6411b8dd6144428687712349035608d8349039a3164439801f01aa5144b0d83252692344c3778275093207ec3c64a4b9346536a524c6c30d8a1e24007935d070521ce0e6834910e63072523c3a302c2394a269c4d33149290e3a18fc682db0b9494d40df82da53f406f4a3da40e128c1f8454399a63afc61c87c10a8528be0a994dc941f128428685110ac64f24a97437b86f60ec2495c74315b918fe31f892a92f7278c495c783141d161636081fb0b0922861a3960a8e5f1cbc556486791020d52412d4fd2e7520665898ad914ea3efc58b476b807a205ca248d8e8e5f2abc5528ab5149a29ac0589415154d18561aa8c848b875e8cd4c4557810e0d1c0e6832088f3589c28084790b3913ee360873689bf00ac02c826b180d11ce0e68c590692317c2e18320888f02242e79bb500610ebe0e6916c862723348f6427d82a236520fcc1f90d661e74ce2884d148228fc4f389f10df6155c7f541f99a8a38246a1827d338604fc46889170f3a26ac4198a33146a279c65a8a071bba20743f6818903f2078213ec6b30f3a09f452192bb26de0a1440c985a84fb1e7450389e90fda09f46ee42158f3a288c50d8a0718964dbc3f640cd8d861b14d75409180720404397800d075e024417288a102a618842398816812318b41d7872f001a137c0808039042a024432181531142205406699ef147d03360038abb1566612c426831303da31ea048c03902020ebc10a8401000e2aec045862309be1cbc006803b0c422dc43178eed08e6033455c900b133e28b4048860502fe05541ef998b19461e4c7e94091933e28b462580b1000e2aecc25809109c103360538605019a20b2200d63b16e2569a10ac3af0116137c0808039042a58ec5b88c7f01462adccf896aa875f1cbc69485290d9a55ec120979d04ea49da10ac0070c46137c0458ab716c604ac10a860d2cd5085655c900b04290b8e6268d5c842b2adc5b18c3b042a2a84b5e8ae8842b2d8c4268ab3150e207c50e8c8b118504b640a84cb0e11022e397800d09be188c0808039000e0fd44338a3d11422054096957b0c422dc4316862b076a144cc8e822904d2098c7b383af02ae05ac0a1808b0bce111c226821508021f7c10f9ad30e121e4c70f88d912550856003888b0c020854171444782ae0c9c2238401069e180428082e389c20b8a200c401133e28cc51b8cb5139e207c59488d90d0110065a9966b1c362caa1d7c3f510ce137c080812d0c566474abd8263147a18b401d86211dda0ed4397800d02aa11442258327019a022c4128a46819b033406185c6825b001c337872f001a28f40a3864307ea040401c88a105ae205443384df0c4600ec1af862d2af618bc3158619076a6474134826308a2112c193812d0ed651241a78e29112225ec2ce88050f262ae44cf8a33145a32d4625881f320d04b62df882508ea22440968f9509f61004402412d864e102c30a834d025a207c50e8c8b127e267c5a48a9f21a62cdc8b797b90e9a0eba3b5c1470896001c3378643007229243b583270e1e1c2c23487930b8e50641a6812d103e287465e89d9145d1dae445876a94930c9c0038a4706a2222c4bd82e3a56e0b8c1534a479572) (ReplayFast.packedGroup 6 0x2a9c175934d157639843c9890126be2f24500410380022aa4418817f137630d41a789128117000455480db0d7e022c55386012a5d022e0008aa901b611cc54387e300ba05fc556806d155602c4272801f000e2aec176834f07c638cc4e489c72286312c5518ded0116240401f81031f690bb65438a4d013b291c552406d8096212406d806d156a00646158ab900022aa42f5841b013a1afc25d409d80322ae40008aa902fe036c04e89c5000501b6424817f0fc60ff45548001157201b47af8aa480db21240bf80db0fc60ff45548001157217645578aad00ba29341768a870c761a4c551806d154d0bb60bf8aad00ba293420587e307fa2aa406b8aa3096a4662121c0d705dd05fe8f8800121a9036e06d8373155903a60798ab881b719ec0468ab101b60d3c61589bb156a2a9c07480b119a2012a074c34f190a023206dc439157219ec046805d01d202c42f5800701b620b41a48a8681d301745268aa502c210e455c808d1ca60c341d18a87184a55ea05ac0011551017605a860500ba20b205ac0e92c662aa40008ab923e2015c05a9535150d03a604680e9155200047ae8aa715722204552886900322ad48f880d700ae2a8c0bf8abb155a160c05884a881d32aa4000835323e20d2c05a8a8680bb0d4430288270c5a2ae40038623112a03a4557830b00b903a61a88aa506962a1c1d18837145a312c645800715760d4c1158aa305da1fbc5598ab1309603a405840b5800e035c55d80b51545017600c8ab900022aa43028edd1576504c1939443154a0d2c54383a3104e2a9c02e8a6b03660f043af87610e821b4c0018889155a0de4558830304562aac5518243227e5624d9c8b9f131d0de6368818f10ad0bae55387550fc619ec5528831000e22541758a4d02c20da45358e07150e2e1c5bf43698b0624445058ed685d70004554805d1fc60baa185c001155246c45528601172e29ac557882d064e0d2c5438417074606cc51984c513b6250416b88f3061601841b48bc115610da60d98e4118790cbe4e58a3314823af433f8833106e460c29a95868553180c3c6412fb3ce04ba060c5930b32223cd378c0f18fa05140ba8ccd01810a760e68d132ad21bbc2a593492ea612549c1427b819a586a13ac2cb08a1084e25085fb0b3618d428881cb0039084604180cd180d08361a68fba83e328944e78a1b189619c20dbc44b0ffe113a0bcd3c7259a6b1a07aca7b1eaa29f206dc37310620bc404680f50296190c05885df00a611a42a484a701b608420a5c373022f045c55240f586e62a9407a80b1022f369451b89cf2a4d03d64188373104e225455d8aa507460bc420d80f5157620c4413889508361f4c5db898907be55eca84864325b61d0480580ff839645b207ac7d3176e209c44a86bd227e2624e229679080a00fcac482c3048e5e24abb935d0442201427e85032fb2171a074c9e5147e07c206dc49b00ba007c55d841b07622edc1bc81b72af647d44c486e70592100414e822081ab2a640378a5e80cb390c08b40338d961b24d758212800308345578001006617c406d80d50c9216c406b8aa30d8e08340748007157603fc476900b0d52052c03240338002036c06a86490b62035c55186c7041a03a40038abb01fe23b480586a9006632fc0bc80f500cb09d44ed86db090e2bdc0328ad484eb28cc9ea8ad515c653fc56c40f58d921b1c07a8cbb0cb239ea106c0d50b62248a06ac03300026fc406a414b81fe036c82685b10066000406d9271068a03fc51996cd07162acc55396850d5a50ea06ac0ff006620c42d8800101aa052c2f8808d01ae3164454820d14660c34b66420d81fe036c4ed837e82f3402c56e80651665052e06d814b01aa2abc55394ff1555052e07f8ab481ab03fc55a8001000e036c019864910ba16c441880ff01aa21b428b89ed034e2aec06b8aa3154e29345358859154903fe01985b1000209ec04640f7807e164c33096308017002cd6740f58cc23cfa019c0010066223464780f50b62001c45140f581b603d42d8800100663bbc446808d01ae307c4148aa30be20c9c07b9897201605e207bc6c70f6e1b4485e80cb2232534c5fc40338b62000401980f711120234075c6c70f6e03aa07bc5b101ae000407a8a8701ee182c0038b97313503de2d88ab501fe035cbe48aaf149a1d54037843a80672a1c2d88007157600cc476847c8067000478580f50b6200040038abb01ae00cc5518a8706aa16ac1cb40f58002036c2d8808d01ee035c5518007157603d463a983c81eb1afc07a41418d7e322427740f7800224942d880d71546023406d8007157603dc444882902821e4c0a58f2882831afcb019061041a27b207bc5b101ae000449298731546036c43f80071576240424188311916450c51840db906216c400080071576181c07b882d183e0cbc14b8141011a035c55180db13ea052e51f9143150d036e35f879311da580c06d820d0dd903de00090a5106216c400080070c0e050454388310b6200040038607028203dc0a598731546626c5cb8a4d156a0b640379c8d15ba1d5407f92aa82971a5c000414198b21092000c0070001041635f82a881ef16c406b40018b62035c551808d1576000407b822b185626c4c3b98731e4e02c45198a2d282e42b44a0894d01fe137454340018b6204140a08aad10fe023435f8abb1062)) (q (ReplayFast.packedGroup 6 0x13c8e181591199014e00c8001156201b4535805d149a015c0038abb00be2a9c0298aab097205fc55680b109162ad49278985226611dc28298dd1565014e000801900ba01b402b800700be17ac4138c8500a60ec41bd8d9500c60d5449a843113122a8a031c019000201740368057000e017c029837b076236549c184a3190a0c9c55d8ab114d629341a28aa500c6073c5f483232e3a01ec1c58aa3096a2acc9c2896d156a058463a8aac80c755ec00c4053990a17ac02985c70632277a02fc01d137618042508297141e14341aa84c91422587202bc62d00330234000c0011552040c02f8001155217ac03f807500c62a9c0368a6b00322ad402b8aa500ba293433d891106d2022c04e896b1d922ae4acd8249121e12d2000c019156a01745268063154e015c552800123e22ab404889cd1d4d02460318aa700322ad400091f1155a160c02e8a4d00ae2a940368a6b0566004c5038c991a820cd46f08d1909e61b64557407f80322ad40318aa700ae2a9402f806d14d601745268c85105220b455485f100022ab455c88690c762aec25a84212b362abc19a896880eb006455a806d14d601745268063154e004c02b969f154a017c5438355190a20b455485f100de01fc49d88ef066a2aba00cc05700be01b402e80191572000403a86151551018e02b805f00da017471b835500c6006403a8ab880c7017402b806d00be38dc349835480af017c02e80572b52183a02bc05700be3224556806d14d601745268aa70026018c440888b15722ad40008583155217ac06d8a87012213cc2788477095e171c5158c730bc902464c3914301d1018e02f806300322ae485380b480c7017c02b8039007601b40318aaf0d7e123c41490a7190630140828aa91cb600040cb8ab91a1a19dc3ee406380be024406d80628123015c553806d14d601745268a8712762aa40f58ab502362854074405f82fe001c02f87e300da01740488ab901ae045c04e8703017e046a06bc0b101e62ab406b8aa5157601b4535805d0282293208bc09115722aec02f80b1155a01b4535805d149a045c31d8703154a050625a96651fe9045e55c805f0fc601b402e80bf02361cba05fc9bb10ce30d2048cabb00be1f8c0588aad1556015c036800101162aa408b8aaf0eaa050455389bb068a024405f414180022aa40958e610f461e9464b88cd01224724551411780022aa402f87e3011620c455d8aad155601b402e86bf12422a9cbcc8ab3022e0d1428e937903ba145c17280650b09045e0368aab00be2ab455d87e310620004554805d12422a9cbcc8ab30d7e022c02b803904561e7c551909503da0fd425195931ea1017e02b806d156a006455c807500022aa402f822b01d30244551405f80ae01b402e88711dbe1efc709835480af015c02f806395520004074405f80ae017c55a805d00da007453580630d2e183c4dd8c35155a2aac1a2843d0862220443a8a870ab22ae455d989b155e146c3ab8ab280c7018c081c6231559018e02f8057154e045c08d806d14d601740f58a87156a05045578a1515462934009858300c6263486884f108ee12bc0ad8aab02061b1c4e1978a82b717ac34c85e48283017c02b8aa7022e046c5438ab500da29ac02e8a4d00261afc0a08aad0b06056c2f5848f0fd21e8425784f1130e450cbc58aa282b7017c55a8aa7022e015c0a08aad0b06017452686bf00da29ac00980b10f3e425423b8cfb09e5046e5438ab500da29ac5538ab923e222048248aad156624045218aaf0d7e209c853879f0b7e425208bc05701d2017c55a805701b617f40588aad0b060174526834500da29ac00981170d7e4de427084af19f613c208bc05f156a015c06d85fd016233b45564103956a2accbcc804a81b70d14642405782fe017c55a806d14d62a94159805d003a2934556808b1572015c55480db0c3e18044878aab157618ec55184b511323fa206dc0571552017c55a806d14d6036c5578aad154a01745268aa70e5e50542f5864306d2178c7648d951781015e06d8aaf00be022c55c8aad154a2ad40368a6b00ba293402b8aa70e5e147c2108ab306522aea02bc0570d8e141c3e691b90b65036e02f808b157201b40ad8056813b01b40458ab902b6240455a891d154a01745268aad00da0274553408b955a01b402e969f154a2ad400e8a6b149a20c40008aa901161afc08d8aa70026160c0ec8793013b247c299408b80022aa44188aad156a2abc1758007112a30d202fc06d00ba00645fd8ab900022aa43e8805f000601d404e8355190a02c4045409d8da2063c85e86c71d8e15bc2f5806517f1017e00c8ab900022aa4036805d00be24e435f891d20c2580c2f590950ed65b6a045c01900ba2a1c55c800115521f4408b406d80ba293406d817f155a01b4058808b156a00642b58c2b15720274543408b80ba29340bf8aad00da2aac06d808b15723d7c0818aa7048630d43998869150e0bb43f3805685db2aec5528aa3096a50aa121c17f155a0174526808b15723d7c552816100da2aac0588243150e381c31d886915462aec73e8fe884872aa40458ab91ebe2a940368aab00ba293406b8d651545040e0bf8aad00ba29340458ab91ebe2a940b0806d016213942c1868513a622dc081861118b2243c1214103a02a022e3f1806d155605fc55680db1062022c55787550206) (ReplayFast.packedGroup 6 0xe2cd4f443b8bd201b450984eb0d865f5c2f1864312f6173c02597b1109a28fc645972906fe10ec65e457987ce229a2b0c6c909ae11d223ec16f17f5056e447815a88d71894314885b111e3edc405999532610a1e29e828687131ae41c4426384c60afc3eb4435981e1664b1843898d762e6a14ac6bf052a1baa11bc6210a7e08da161cbb7007e1a548dc8388816b05c405a42398d7e1f0c0f482c30e22201423e86ea80b32124bbc83d900b258ec3198631108600c40e5823904ed01662e9805901f62eac36186eb0a9205f202cc6210c6618c4235852b375200c42b082c900b1053637688150af20e0a007c07f20563174ac990cf001e0fd41f98bfb288a0534adf8f1d086a2002007cc5d176e433c7c68c5d176e1afc5258383001e1e6a2e9c6c51e0d16ce114816c8b570a148a445318d7e3e9a1c0c52d070214c22c2c31f063a065608c819481bb10b406e851a87132eac1c4438184520f0c1c04355989632941aa457997561b0c40b456f909e1ebc08a456d823a070c5dd41958cea4c740ca411591ca32ac5b940f181e20452230cb7312e21ab45f78dc508c237ba1a7c2e52fc6205c31986310d9200c45d584a9069e6bac2b6856bac7610622acc8e50e951556e2c88468a6729840b08b268a5f2b8c4958ae085532c5c3a18b1283bf130c4bf8983113e077c456429b8d661ea461f425185360942109c2130c6e1e241544213842618d43be916c8a3f387c3f0842487f3109443d83f905821476193927b1c3d146e5ae83688117333404540338d7e00ca28bc7ed0a6a1fc2278c1e902990aee32384f08213042415d41f7804607da233c35308cd07ee26b81fa81a3191c068427d8bd209f2094c02b025107e63a281f88a0f00ac39e45038d92003426b84e089ff151447d44f18f3a22ba002c00513a113be2fb92c280070d0400141fb8d9a07ea22dc50508b5138e3cb852e856b681cd10408da692023213ec2b504f90de61cd9a22865b2054524419d865a1b7a094c12903390436086837889ab67541b443ff865a0ffa262c545124d12fe365877689770d1c420414986820522254c02f0ba502163018084894f2054429448f8f82358216ac34105a9122e1f38e7681d30d1c074407b8ee601ea242c6cb0f89120e65b88b088fb11a44094473a0461002237c49522b91166b1d85e688a3206c25c8a1b1a3a472c2aa87b10f661e5221ec2a90942180c515878888772a7c1bf832d15cd0cfe5a7833f06fd10e6d678bae80ef6b3c03b41d38d8e1c22046c03100fa3044b9a81d280030004046442d80022d8a212c0010fbd108600088d888370004c07441980021c9a20bc0012ca51016000888286bb00041ae440180022a021fec00115c90f6600088968783000430943b180022d1a1adc00106b50eb60008b4c874f000444843998002224a1bfc00116a50dee000861686f30004585437380022cd21b4c001156d0d56472828d11990196032870886a70004ad18ab6811f2edc047407780ee5cea1a8c33914cd0d3e1dd82390ce90d2eb0385490486514cb06937b2ac90d260008ae9222e313c57243458c06283a19ac90b08a50ca62eb8af684fb4d247a384c904fa308a0d2c5df04fa1792019c815006506560ca81a4850724bc1414319b59e58b2185ca6f10722b82182cbb70e625e2a181c54d0a7e1cea177d3710fad09de164827685db1d9c3608ce905d71cdca818800855f1b3ca1c429d8d560cb4ac28179036a0b744258bdb113e116466f42979bba07840c480051b890a2ea06883284ab0f949a2841911ea2e9c12a918084bb203436b8d4e8493133401f4243810e5b5a110ca1d1436322c62588c3109907b637e87010d6a130a0f5c4870d56206c6ad8a1d036a06b449e41e391821d1c87b41dd85123452088c58122b500961308957133a27dc1d68025022604443b185bd090e26f2021c043113d07663a88e5682ff1d4c1cd8e7282eb58442ef4163903a28744ec989d144627a450389f11d0a1d0c99e871d0fda1354d749ae3253d056e1668ce682b3166c400414bac561acc42292fd25ba3d520a2c88718da1b8422681751335050612e996882370d043ed4117a3c63722082c4771a9d040e35588450dfd03ce16688b281d3073413d866c81bb0d1c27f40db871a0b644b389651282253c182836721865bc206bca1b1a3a288c503914f27a23c5c90e40bf903e286c6528785175102d61a6807701b902760f381c100c610b4110409189a2179a046cb0d161636ec56b407f8d7e33a4d9d807e81172fecb01407f8d7e12849648ce929961afc4d0407586820a72036c6c50f79018e0e094e480bf1edc402405d944a273c0f890e71a29015e1f78d1512c2078c482816280a732d40f8828a809f1afc27185572b45006616687b70a760fc409689d480070b342268c7d271205145fd40018096000402b8ab8800305fc029801900022ac441898f900062abc0368a6b00ba2934556804f154e18042b7882d154a5a7c1aa9a2d128605848c28aa304922aac05886ab0d02394c4e589c9138e0e9c4f38c8b189668e4d0386f8809f2ab4029801900022ac441898f900062abc0368a6b00ba2934272804f155617ac49b8aa52d3e4614551864500ba2934552816100da0004029814b1ca60abc543404f80261aac25c84bf07b2493c75c87b313ae271c4c291871bb2))) (q (q (ReplayFast.packedGroup 6 0x281c36380ad8fe21e4caa9409b885a2abc1c58ab5079602161b4806d9572018e3aa928480a30da470f8425085a0c9c00d8063016a2ac40288085087e27fa028c3691c3e01b421280b5156228840588aab00c60e2c0288ab5155a001c55d84e5150e0ccc216840b0da623dc35f807f155202b455c8d4d08e2394c04d919d0f4a1e8c97290c6815b0f3405640b580c60da40288ab51c3e01b40038abb085a1e740828aaf1036286c62598451c3e109400d842d064e17dc22b80b5024a031a082c6f5155a13941b486d30d56063463683b92f920274064c63d155102763ce881b1d022e2c72a8a230b4e16942d4855b0c9a27a40ef406380a2001c1b48e1f013a288455a842d00c605ac0b88ab115761e7405a818d0c5a10b41b48e1f00c605c40368aad000e2aec04e8a211562014455a816b0f3a02d455785c902662aa205ace1f0bee109400d842d064e075c8ae9481095e00fc1608225232a206a04ec3691c3e01b4058806302ae2ab4664881a80c70da40288ab51c3e01b40038abb010a2ac404e8051000e021405a818d00c60da470f8425003610b419385f71f8a039c316800ba86a002a05ac08500c60da470f8425003610b419381d7067602d42fb8fc52902582205ac36900a22ad40038abb1562387c036809d81623952042c3691c3e01b42128a2101622aac216881b1436347404284af13fa17543018122810b0da470f842514420144036801b064e021430193930076562a042c00706d2387c036842514422ab455d881b14363474555801b064e2aa4b4280c9016a44aa031c3691c3e01b455680071576109400d842d064e021455480631036286c68e809d14422aacb4289fd019244ac25780b58a16024c23b98ab1ec9027600380510c660632031c3691c3e10b42128051156a001c55d801b064e0cec04e8063156208b43ce881b054a288c50387f10aee02d455585f71f8a143c0518248816b0da470f806d155a10b4212808515522a1c0038abb1b5218cc55c406386d2387c2168425010a2aa40288ab500da2ab40038abb00360c9c51086bf00c62aac06480e3016a024ca7e82d3007e2accaec8fbc813b0da470f806d155a10940288ab5000e2aec00d83270e82027415281451562018c08241458f3a3e22082c3691c3e01b4556842d084a021400d8a21155602c4b4280c901c602d404985d1136a18cccd6409d864e10942168e1f00360cec0428aa9156a2aec2258455045a02741d38a210ede2aac55980c905a6038c04980b480a30da470f806d084a006c543842d064e0b344ee8227032604140a287890dd205c40a881b7041a71143fe92a100a105461b48e1f00da1094082843d150e0c9c21681450ef21d04cd08a331a421e240b88aa9024a3ebc7b285f701265a0c55580b10ba1051647b814513ba006c166822703262ab49c48805110a15dc2c88597157201440189c4502e2112c09283b71f5e2a8c2fb80b112a50416216842506d2387c0a2832713ba006c166822703262a1c55793fb2aee3d9c8c48104828b2774166829f045a1f040284105820a277400d82cd044e064c0d392510b2201445589c4506d22ae4d63881b201628746809143154504164ee801b059a089c0c987e3081641446af8455271271140b58bfa80db109400d8369085a0c9c0bb860902a2039c1d68595028a01b455d887b0a3a113c16381252b260f6a036c84900da0da4212842d064e05442ca801b0c1205dc073826b32f901b6212842d064e0da417f83ad02a216540a2858f003618246b3817703ca00fc051806d08420a4c0f9406d884a006c21686091ace0da40a8858f064e05dc17f83ad0b2a05140f2803f0146039c030806d03ce1434504847709262aa4b428d4e80db109400d842d0c12359c1b481510b1e0c9c0bb82ff075a16540a281e5007e028c073806103e60634036915d15525a1408241e5803600e40f481e5272606341f09ace82a3387c17f83ad084a006c21686091ace05dc19383af15760fe40a88039058207a40f2939308a62ac4d67888731f20f86264846e82a3006c3048d6702ee0f840a891eb27250f86304801b02ee039c1f086a7024e221c21081f3031a01b4a1a44218c1205dc00d8a2103ce132c504939287f3006c1359524875f387c21683f90cce54721d6c609084a006c2168d67029e0ebc1f08425085a0c9c2c783ac87c3182400d850e875f109400d8609064e10b40bb8d67029e4e4c26683ad807e33341f042ff9c3e1094216851f33f61a0c51789dc82671aac70f8aab0bee109400d84e5150e206c50e8a23144a276462d89e9139e62748a083ad02661a1c2bb85530b020ebc03882ff0faa00a45ed87e5130612042618cde875f16f423b80070a1242cc55d4133903628944e78a1b1896288c4f48a1d18b6387c19381570266039c03085b70b4e001c55d90e703be33821d6ce5500950dfe44282cd26961dfc65b8c6d041903262bb8a1f000e4c7c55d40558c7e188c03f8055075e001c1a280c901fe55ea064cabb06fe0e9c3a099a726ba09bc21d881f085a0c9c064437f87620eb41bf84211eed10ee55d8a1d1436322c62588332cd6633a1d7c4a1075e2d9440a85cf17d2669a1a2c07f00360d1202ac97b09d6205450985cf00da1b0c02a85e92fb212bc26697d70bc6190c21d804b2f6221345208a3f13ce322ccc084712df6) (ReplayFast.packedGroup 6 0x2968f5819a81432134707867e80af02842a885e2801717dc00d805700c6039c01f800b024a0cea031c0a300af17dc7e240518036516a01ec04b084a00f40528ab5085a0b3402880b50cf6031c02b8793100a02b455886bf00c64242056c0b50cf601440638425007a029455a842d059a015c3c988052a061e9c27d8ab280c7031c212803d014a2ad421682cd00ae1e4c40285630b1a00ec05a8051154e0da40568ab91c3e2a1c19386bf02461c445559059219e05f423b820f02e2136c9c985bf1551015e1b480ad084a029455a842d064e015ccc2806280af0da462783691c3e10b40b5815700a22a9c05a80ad15722a1c199840b026600fc13c881b143a286c5128c8b2286312c4e78f9300ae19344264133818e02d433d8425007a029455a842d059a04cc55887c10246201455580b10aee3ec2099c0c700a22a9c1b480b5015a2ae40528ab5150e0ccc216840b103628745118a1b144a322c8a189e91896273c7c9884d027e015c1448ddd0dfa2acc354997080c70b34031844a82471afc69f40c786d202b4cd940b586d210940528ab5085a0b345438e1f064e2ab41ff888f11660f7c06340ad807a029455a842d081641443bc8d72814b01445538369016a2ab471d803d085a102c54383690666014455380ad016a2ab40038abb020a2ae440d8a1b18964aec5598a25139e287462d8583084a18b455486330c621a1c0918031021e0294dbb41238c9a33ac2c186871922431a082c3691036286c6258ceb144a273c50e8c8b0b0603247c9884f0c9a1e9481440b586d2387c2168177007a2a1c19380b51576258c55c881b10f62874645914315460fdc70c844e816b02b40288369007a387c21280b52576213c4288ab30f261e7432186c115620414032c065134e5492082c5f311c2580c0f3878a816b35141b440ad807a10b40568963015a01445538369084a07d42168aad1036160c5118a1b140e312c71d8aad07be102c321808503aa2aea056c051154e0da421281f5085a102c0568aad1036160c5118a1b140e312c0648085009502b61b4881b1572287464583691c3e10b40bb83df064e02b470c844a815b10b421282c72a4901b62f987aa807b01445538369150e387c2168327155e00f40368ab5000e2aec05a8177020a0f7c227844b110e0a9455c87550246206c0568a231096499a056cab90eaa0da440d8945143a286c512857f13b2322c62580ad051a0bf417d82f30756256c36e88c1026e04ec40688cb24d5041605a862706d2001c55d8d4706d23514321836900da2ad45578ab90eaa001c0c680b5157600f470f8a87085a4aec55981050256194409c8aab23f617ccc308aa30bbe178cd6784d9332a3d42082c36900da2ad40038abb150e01445538aaf1572048c21281f5085a102c7c3810482470da46a58ec0820b213c3d28cab119a24c45b9875502121fcc2bf8ba707564a1205ac36900da2ad40038abb00a22a9c5578a87084a07d42168aad103628745118a1b1916281c62580b5020a2ae44288755340e3b047c9864d0f922302082c36900a22a9c0368ab5150e2ab440d8a1b1896288c6a08583000e2aec5578333084a07d467580c90c9a18b4554848709e6213c00a87a519e9032671d8368816b206c50d8c4b1446281c2c1840b1c760216326864b10961fc4c16936f1e560422036c04b06d2387c193803d085a109416688b3155a206c51289cf1436312c50e8c8b00da055c0b586870aee02146af8ab91066267c3a0837c810b10b41b48e1f02e2109416683df086e021465b96cf0f26213a042cab9109e399c419406d955e0da470f8327007a10b421282cd11662ab440d8a25139e286c6258a2313d228746458a87089611541ef88851572336465581f1109e450cd038ec11f26267c555914d0f262a8c37f827907ea2ac4ae681d2807b0e2c1b48aaf007a021455a806d156201445538a8706d210b4636863d03d62aa2042c3691c3e10b4212806306fe1514636406395720e2ca0e8368807b2abc1b48e1f084a10b41938085007a05dc0b58171088610a421f8aad016a2fec9c48f81196e048201ec085155e0da470f8425085a00f45568063016a198c1ef8425085a0b341c5805106d2206c50e8a1b1916312c064850118da1d044a840c9884a10b41668f810f261efc4278aba816b0144553836900220e2c2168ab51036160c50e8a231916350405684f318da121c064406386d20e2c40d8a1d1916018c55a88430159018e216844107160da454388851572450c4118aa3156614ecac9403d955e0da4212842d064e018c16081e9043e55dc0cc803d016a147201ec039007a3a8205ac42d084a0b0401c803d07160da4443842b157209144118ab280c70e2c1b48aaf085a02d4443888f1572018c55a40b586d2109421680b50a3e0b344cb83df007e0fec55d80c78716189c9ae8ab90346200a05ac369156a0e2c557881b143a322c31380ad9e7a2ae204dc7970fd902161c58aaf084a10b419383e313fe0a9416682c7156a02141e683b92f92026c0c081e70d96088c0d38f67015a2ab40288aa706d22a1c216881b279a287455989d9127e265497d8309155201c403486e311360c6a056c369156a0144553881b0b064f345118ab3140e02b204dc42d155e0e2c1b48ab5010a0ee41e68051154e092c04d8aad1036160c4a28a231d92)) (q (ReplayFast.packedGroup 6 0x2ff49c39b9f042a1bf41af818904ae08c2038ca1b18962aec03497b11d122ad403882ab159501c63138abb00d25ec455a80710b922ab450d8c4b1d1202645598a1b1896288c4f48a1d109e3824472869b251a2dcc4568971130610542c180ab165e393c2e582591d1902ae4f889d9017a373204cc06915765ec43168b0716061734bac81ad04e501c63168627157601a455a8a25139e286c6258a23140e32d4bd883cd00e202ac427945f0132035c20887ec81572c5c5988b3b0c8e23f415d4099af62286c6258e89144627a45038a1d13e227647798cbd026a517cb26966901ae1bf4a1482f480e3286c6258e891446281c50e89f1164a2c84224887d026a061a034c81b156a01a455d8a1b18960aac03880690c4e0f6456586310c6600c43c185310bb608aa038cd450c5a189c0348071157602ac0c280f11a92189c55d862d01560614135928d11ca1a6c5b9892907b224fc4a782ab2f762b2c1008555153101c655d80ab030a2c9c5a28b3305a62b34038874d0e9e206c50e8a1b18b6253c6258e890ab215bc38c88c101320d9c1b5810b3599061656d90ed15c22b8c56e8abd0af6206c50e8a1b13e2312c5fe929923c6213c1b2822f16e6448c1eb40f19a8a18b431380690e8201c455d82ab156502f694f878080e32aec0388b27168a0b4c566881b1436312c4728851109e156432189310f5e2ccc3568b27143a289451389d911e222dc19d84d10bbe179c2fb809314c214cc19c915108460b6c05e8391071e07f482a40ab9ede0eb2038c0711a8a02aa038cd45157609acbe3807128be0912038c4f904922b32034c62707b25de4034835f0c4e0f6455d862d034209a42168273030a21f42978fcb103e286c65a8c4b22020aa45998b310e921d1c34d88e5251a231ca378ba911f20e8403880f0855314bc40f8a1b189628740ce8ab4834301a4313862d0e823c940c283bf05ca15340188be92fc6205c18486c935d506161af8abb055209cc216835f103e2abc50d8c4b1446281c50e89f1085a2aec0c281a115c22b8cdcf81b50445068650d8c4b143a0684556819d93b224fc0ce8c5b0d362394946857316e63c54891989e8447286c6258a23140e28744f88222834328944788a1d127e316c4ec81f5164e2d14356846d1b662884a6b41859576068454d8a9915162a4c89c8e010e3e4a3495d88e5026a06142d5427386fe2c22134c3bf108d01a631383d92ef2189c1ec86330c620f0c42383cd0c4e2aec316874100d200c41398269078618b417283231e9a4ddc189806107be0c9c6d38e2310325a020d8c6470e9e0d5446040ab957643b4be7406995760d7c543803d154a207c50e8a23143628944ec8c5b140e350462589cf155e2aac0558069156a517c55940ab8b4a02ac6e3837d205a4674747864703610f363138abb0c5a2c1c5808b0928f62bfa1e5c24105dd080616c838d040236f21b9c315085a0dca1dbc7d911810ec63c981590d490ebe94a91d486e730eccee41dd827e0772185c4d103a50b6e211940b083d0ac628b83ae8317062c0f042ab8f2e61a2154c41705520ff41d8837309c61002154d1cd204e0dfc50e8a231436276449f8a0718960aa45708b31153229f4c7b819d24f206cc8e98481101e1ac45cd8306855327c44ec879737661fb418582b12d6e088e2b982f4835b0efc17283df1e9a08a455889ab13e6276c65a8c13103a069c5ad40d785522c62034c35f06d22aec0348b1716322c4c88681ad152101a655a806915ae2b8456e8a8b0b4a0f5cdcf86ad05b606d411189f3140a290417a4069956a1394557806906fe169440d8a1d1446286c62d8a0718961fb43f5932105564a5421680d6830f4f341eb818705e90dfe1bf8b0680d33dbc89c881b143a276449f819d1436312c62d86a3024a3814038806908fd0c4e1df82e525aa0c741a3830881af035c18940439a3a169425890e307aa1e6402143afa3aa1fc205acb8501690eb66a299dc86ff17345818a8f0d5a06b6216881d1bfe28745118a1b036a06b44f88a0718960bd21becb09168a2ccc356837c861f073c18743298dba356c194437d9036286c6258a23140e28744f889d906fa2e2c1948d5b05f20f521bec6dd036a06b419d82f515ea36cc58342f59c124aec3cb93d1027e0bd219dc46d16110cce5538ab5156647845544309b526046490c42ff85b66a9217ec5df0bc6135c9719ace83830704080958885f71e4cce942f58b562ff2179d83b30bd0b4e5a883e515990b2e1ef8f4d09690a4e7b4854284d72b148938e888493469c876884c848b4f3c561422d909212d40588d46844b146c5af83fc8447276c65a890905ea1b7210fcadd0a5e1b6a106c4d10bde1f0c2cd88e11c7e400c28784390039079635f84d109c1077e3129525181e0b2c3b69a5d08a9075e0e685c5147907561d98fb5261e665401f81011951070607d95e320022eaa0dbc7fb1c59066e3fd873682d71b2c74b40c789b2031a005c8f7087a00c40b8800a80c705ac03140558dca01520ccc5233149064ed1a8fc303030904bce99951d3d055e2f980a482a307040f3821e828b17cc8f5806d0f1504e616383b504826f0a09bc1770f766654a9283b5369904ce01a8652811f4c3c36382af0e6e149c2948523332a00fcac9808e824b1e9426940c78aca151a05acbad0e6d02b639b84271759) (q (ReplayFast.packedGroup 6 0x610cbe4803d1036286c6258aad0c9a2a8c55a8aaf15522a1c55891e301b9061e29481fb08e9016e363881731c6016c20c963b0c32602a0c2caaf150e2934553806f24bd05e600b83b90c6618c45c2803104820b1cd2f8192822b02c47f7410b9ff25cea078d9bb08e5035e00b83c9289901a61998aae802f001c00b404d85ca0d742c24017802e013403497d30c4e2a8c1159997223902f627b823926550136026836880d318c400b80690ed207041e187c7017a035c6568247346a5a9a06bc3c3070a09045e340bd8ed207041e18d6d0c4209045dc404d9576005c38a8627009a035c05e84b5154a10b4556881f1436312c50e894f127e61a44728cab15621ecc5b98aa31252080454340bd817a2a9206ec6ab103e286c6258a1d28aa15cc9548b8a817b005c03480d70c5a189c026842d103e286c6258a1d127e316c55688e51552037455883e7150e51544688b73155e042c355857322463c544b781b5017a0bfa06ec769109e1e4c15786330c6200c405683c3048268d206bc627009a10b440f8a27116e286c6258a1d129e01a400b87690e2a1f8c37a87b70d8e1ce411480d7096a2a94be4986901ba23943da828115466a0c54340dd958a31e454940d7802e01a43b487b70d8e18cc056404d954a01a400b80d71036287450d8c4b1fea189c31680690fc6013400b80d7155212d45568ab1154661a4e1e87690c8e19e408a80dd0f26578c9a4864b0c9a22b44c188cd126225bc31883d10c6600c4557881b2246288c51389e9116e001453581c916b603c2002c0050356356a078c25303ea072416d8973091251ba06ec81105c20b7c5579a8b113d035e3b481c1077e690c33a404d80d2005c3b486270f6e1b1c7da92592bc61ce4291934907a218cc30c861d016a02b411f82650476100c191803f35d65f5c08f8154802f0da45598abb01e2037400b86b3009a01a406b842d103e286c6258ff50c862ac43bc90590262048c776818481af1acc35480690ef2344c06b8ab081e301348628017101a03c4216881f143a316c3598ab102f201a206ecabb002e1acc35490c500d201343bc86270c5a037482c84770cae061c40f96ab085a12ec1124187901a34ea06ec0dd15bd05e6406877920b211dc2da40f185ca0efc5b086330c62369c187803080b32b6c56c842f15bd005e55d8aa50c5a189c0788aad030e10b440f8a1b1896612c326864b144e22dc51189e91932287449f8c5b009a43140bc80690ef22a1c558810b0f4e19e4c3488d100b222fc5358def22f63c541cf908b035e0ab416e8209134a0a6400b4187954a03c440d8a1b1896612c40d862701e22ab4325804d00d21b4c3f18831143a27c455887a725fa61a41ef848b05960b941c089f9045218cc318871f0062094c3b24179954a0376058984b1482348465a881f2d5603745559685303503c68628069009a1de4313919b0d7e41640d38477148a03c4216881f143a286c6258d1d02f204c409181971dda0614321866f2c760f747fa8bfb105e186cca74185a336065c35f87790c4218cc31896f702fa0a520bccaa5127e316c21688e5016221341468aab150e1eb48958c9d0c723b9a078c0690ef2416423b891b01ae08946388aaa81af057c098404d809a0da204cc5a90b4e288c4f48a1d13b2230498c897d215e3054002404d95760264026984e817b12045ed404d954a2abc04c8a45218a206c5598627144a273c47e8a1b1896288c6a08a1d18b62764026862d0d5a3fd41a78a87017a29345108aa7107a356c1ea82f9171502f651289cf1c29013603487e30c5a206c5598a25139e23f450e8c5b1436347462589d90d5a213414688e515561eb4b42912b12de40b402681b11dce36cc0b0868f0d0902663168a450c96193404c8ef3017a2b5c5708add15be1e9c40d8e81143a288c50d89f113d2312cb4596e90512477c68a846106ca08bc891896e817b0264522864d0c9618b405e842d02f22abc40f8a27116e286c6258a2313d2287406b8ab101e22a1a06bc81f144e22dc50e9bd52efe035c59d4179885a2c1c5818b05062a0dcc547962106be207450e8a23189e27644f889e907ce1f6401b828308c102f604c8a450c9a192cbc08c4f15660f9c55882cb155e206c1148a1d144627c44f4846081332a9455780bd148a1934325809902f24314559842d103e286c625884f07ce2334216881f143a24fc62d89d9150e042c6e983b682f3189c316834f30d9026605e8a450c9a192c321884b156618b455487931c8a22ec04c8339066e0d4c00a8a210a8e206c55384af1446121c4c540998f5e39143168aa9103e289c45b8a25139e287462d89d90d5a01a43f1899d1ba605e4460809928de161c20f84870ca905e63a792cd0db902f631380b080d30da4034862707b2196c05e413583d6206c51189e919b6286c62586ab0c9a192c427809d05120b6468a410bb5c2627a078c6ab1d0224fc62d89d90ae6213c33c91df22460a74c4f902d2409035e3d987b10c9a212c2b9872902f23c5205ecaa51a8a2ad4862881b143a2abc55d8a45017a10b40ce8a86817b01a431383d92a690266a37868680e343bc5e7406986d2206c50d8c4b00e2189c55d80692f620f64bbc986880e3206c0348ef30c4e2aecbd8862d143a288c50d89d913e227a4625807115ae2b845718add0a5e2b7c10f8185319e) (ReplayFast.packedGroup 6 0x273c0498ab32576025411599471436312c5118a0720ae017204ac03714e1024e7048e3315e901a60088005002e01a452281f500b600f400280170816207c5118a1b140e312c04a8fef154e00dccd4405b800a024c31680110c4e016cba240938ede005c6b686310029016e00b805b00d323dc6b6405b82f2623a008cab5000a189c008900d0c5a207c50e8a231436316c50389e91896016c0558aad00d23fbc554928d0c9a045404997b1154666a48f18a6b231623345268ab1156645ec1ab91230a4a078a034c0170792177403482e508620e0c08c97671ad9024e09880672fc6024a055c05b013b5f4c002405b8c4e0044806881f1436312c02d8fed016229143168011201a207c50d8c4b00b63fb4325864d013a5ec45548a87201a207c51189e9143a316c8a09b9715622acc53585a7213e5a2a04ec62d0022189c115800502622a8c5db95c709ae024e0f2837b0349016e00886270456005c002876f1ada18c455180158d82060429385068023001400b80110792035cb179349079e049c9c04011950e0014ccb8011148a18b402d8015007a207c50d8c4b1446281c50e893f18b65ec40fa8005002e102c04997c9155266ac04285810b0602ac37686f30d5211dc04e82050b7902ae00b840b0e821e0c3f6810704fe3e7c7b84093802e0ee4bbc883f1ada174c16382bd03e60534038c43125d5016e01e91dc8087651c0424015812a0012008c005332e4474002cab5155e005c002804300d600440578a4500b618b440d8a1d1446286c4ec8c5b1a82312c9468aa315522a9c8f19299090e160c46684f3117600540ff910a80b7291400b8005008601ac008881d143a286c5128c5b1896273c316928d15462aa455391e32532121c2c188cd1f1616f4343810f0635010e3138011007a207450e8a1b189624fc556862d15462a1c55490dd23c64a6494685731e2a0e540da8ee480232ad40088aae806f160c04240118022001400b803700b601ac1a182e5240262c46b181a700c24f3457a8b070086356a02dd025143a276402d40378022001400b834d006e01ac17292013162206c6b181a71552287403093cd13b22bd41948043901a0f5201bc01106be00f440e862d15522acc05d8a8680232abc0bc80050c4e005c2058aad006e2a1c316863300222aa4558879d026a395201bc017077255749008b8512b205b433a99950ada68d47e14011970a005c3638fb50c6206040184005955e2ad401b800500224034313881d143a286c6258aad251a2acc55192bb336e02aa002cab5155e189c00880372e8a403440e8a1d143628944ec8c4b1a3a273c5518aad149a478c94c928d119a23445b989810c5a2aa400280b10daa2aacb4282031caa010c9ba831b00e10016806881d1436312c946929923c623444c08b73149a29ac51189e9140e287462d89d90b9222a4558879d0d56314466d8005219a07dc891852520a500de55a8093006e00448068017155e2acc40e8a1d1a8a27c495d879707be16cc5fe4093956a00448128a1d13b200dc557805b956662f454340378c5a00dc008862d1036287462d8aaf15522a1c5268a6b00de6b341984037802e0ee417295350c6618c401882412b4a19d4218885e80232ad404980370c4e18b440d8a1b18963fbc5568643155e2874008805b01aa02d405840d59fde192ccd48aa323162acc4b880aa816b005c24284190c6618c427a82d481272ad405a86270162189c02d8037016a18b440d8a1b1896288c4f4801109ca07d40498aad0c9619345548aa323c6234448b8aaf15621e7435594070316027205ac6270022206c50d80d518966114c2187930169035606e881a812702d404887cd2c7500de00b8011068218b40bc80688023016c313862d007a207c50e8a1b144a27c462588f1006e3fbc5568aaf150e190c5548ab50126004405840939fde00f400b840b2f623bcc0498163156102ee50e89d90e861f641114093802e102c59881351675004601e84d10832024c8fa86210a26086c00880bb0f0216ec52d40bb94be035405d40378c5a189c01e881f1436312c02d84e502f22ab401b8ab51546478cc229299251a1e744688981016200f440f8a1b1a3a312c50e8c5b15522a1c5268aab2d0a32744969374806f189c316803d02f2016c5568715103e286c6258a1d127e316c0c486430c9a192c554809103262ad48f18a87006e231c86e88f9228203b201bc627007a5f2455681930c96193440f8a1b1896287400b840b23c62a1c01b892f032a2abc09a8ab0832b253c49f884b0f3a13741b78b2f072a15cc1194193802e102c5638acd15122b243ce813481231214048867323ea31dca884189807a207c06eca1b1896016cc21884d0f260c2a034c01707920b944e081951ac5016e316881b143a276403486271036286c625805b01ba2ad4c2287930f3a02d4b349842816b005c1a083c90d8e1c8caf1863326925fc405a40dd802e016c1a0862d003e0374319863105aa00c4d49836282bb2b1c5608db3157d037600b86c70e4612b440b81872691016e313862d103628944e78a1b1896287462d89d902f2016c55a80dd154661148f18aad251a07c43f288cd263e1a1c5898a5702ba0c6a0c2d8453086212cb5440dd830a2aa202dc627002e18b40bc86330c622e140188c6d058e697c02d86270c5a05e440d8a1b1896))))) (q (q (q (ReplayFast.packedGroup 6 0x3264b348af3162a2cec53d828d2136170411088c1174e0454972813b1bae24cc34285d5035213a48ec421f9896087c0a58af5162e12e406b8647249e114210fca7d085e29d210dc7670c56005407541d184060164115840b01ea207c07f84a12b8e425c40a86c308b62eac4d181d1076a0e1a07fca1b189660ec5648ac3109a21441468cf333ca1b043b38ce9157e035c68a40f595760164115881d08162a8c07a8a23143627a46258ab100e32acc0a58a6a80b3080c038819d01fe01645508a9315223ea43c982ed2a3d016640f8a1d191601c402c994d0315016604880ff103e286c6258a1d00e2067410191430436087c6dd8058843f1d9c6868c5d176d086ebb982f30f260bb210cc19303623d540d2405980b22b8210bd877032d03fe1018071033a085cd9d80ff0946140416480ea842f6ceccc186f281ff12842f489e30f1203fc8b6803110e6085ce3c407180e22a1a10ac17f03b22e9a038c0910406081410a82190946126c5db8d0d367601c210cc219103e286c10a8203040a141455d8ca307be086c19686c30c5601c210cc2150406081416682190946126c10f801f0c5e1e242e9850109362edc25195930c5e2eac1c1803108623eaa038cbb72b260b342e9850117560e1c98e838335a601c4126421f8bda18bc3c4817d0ba60c6210cc203040a086410dc81f143a322c9cb8202842b080c10284a1042a086640a998308b50856d9d8ce8841317044604205a28a207a0eed2fd1eaa07746ee420380920da2002c005067d08060028a288003001400041ff800a1a820fec005117907ee002877483ef001418641f3800a0a9a0f5c00508cd04860028120821b001408641e3800a0d620f0c0052ac507060028e0a836b001495b41b3800a55b20d8c0052cd506be00296c2835b001491741a5800a2d220d0c005074d06760028398832f001454f4195800a2c320c9c005168106360028b2a831700145ab4189800a2c720c0c0050c8105d6002878e829b00143c8410f800a2b4207ac0f5018a6afa07ac62b018a2832075c62f006101265578007013a012405dc0050319012604e8ab10092043c55d8005103a286c6258a2313d2287464589d90d5602ec54f8a931516036c472814c8177024406a881d196a02ec9588ada8177207450e8c8b0d56276406d8a1b1896288c4f4810311ca2a92024c09101d62a1c55d881d143a450c35589d91916036c51289cf1436312c51189e9127e043c05d85b134122114a118aad1f26040c46288c91156230432692e511be245c4c0892f10a23d5411a813b0312172407a8049154616bc0ba81e120163c44a5784632212130a0bac5c9103a286c625885107be16c42d780c50c560784ac98f110706118c40a817511b5012640883310302012207ac10f103a027450e89d90d56322c06d9a091436312c51189e9108a508c5568f930206193497288c5122e28944e787e312de0bfc07a81f503163c4425988a481eb0b5c05d885107be5f2407a80c50c561f3a07ad00b24f203d20c4ca25139e1f8c34291571e462aaa0c0c1b311a630f410c845d113505e60628383263a6654b1d8c9282eb32f49238793008214a439f857d0c41058e0028b41108a234448b88ad13322d24b6c829682b3207450d8c4b144627a4a118a1d34121aac4ec8c8b01b6289c45b814d25ca0fa4d068ba505b50536471810281d7027455840db8ec220d412f86dc813b001c557809d1cca024204ec04b156a00140a680eb150e02ec048810f0732036c04e86c70f6e68ac175409da016027206dc127103e287450d91431896009c3069a2b0f6e1b1c31780ac804f60ec7fa4023800a2b9c56897bf05b20e341718e89234e32ac06d9a8305d2107c140855f12620adc0118027259e145412a414d800a03ac543814d169e64b4571414d800a03ac08783990122395c0a2c74120161b1c3db81358e72032c401828f059d03f636387b70e72166c0ac880501fa53d2075ca8701222ad440f8a1d228603aa093c5431d7e134461c85a109e258ea08acd1d18962184caa40eb903e287464588330e82402c0758aa2821f188c05d40ed938a267a073d1af03d900d601a936f0561037640f8a23140e287462d8a1b0b4a15a41d79057015502ee1b48aa9007a2abc543881f143a316c645893f01223b0406e80e70175037640f8a1d101e204406e40e7901a1ac407340eb8f6e023a073c6af205a2e6c12e830681bb276462d8c8b0ae625bc7608f9305ba4924d5d85b881af19446a3813b1e4503561d58db8818b03ec7d081c08177208450e8573103628746458ec113b220ecd0088c1215e2e2c16e9249350a2f6a05ac7b701b205ac0a240ab903e286c68e8c4b10c202fa04ece7307462a9204ac5290ac1024e44780ea8123001455c4069820241aa02ec2951b16416200bcd6f21b21062002c0171aee0da4003800480b70d0c0b8808301cd00160028aba80231b1c38b8090800b0014008805b0c4e005c035805d1036288c50d8a0718962ad47f78643079e2ab43238aab00d25ec45538de30e82664444e4069802e0d0c1e4813100ce05d42f380c533220c9202ec09d00b72ad401e8c3b0126291431380690456016c0088005002e102c01e8ab3103e4aec7048a2313d229ac058805d2c5619745584093802e102c3138069148a00f440f8a23140e286c625805b144a) (ReplayFast.packedGroup 6 0x273c326864b1f264a8c088914d005300a49b782891306039a021c0070122102c050835f00022aec01e804903ea010c89d8a93152e2a6c7d48cbd103a31445488a1d1446286c62d8c8b140e312c0888085006e15dc5468051106636e42fb805508ee561c08985bd151d010e556840b157600f440f80630086038e55480d11555010e0008abb0816018c01e804903ea0d140218ab480c700f40fa840b00c6029c021cab1103e286c6258a23140e31440218e5480c700f440f8a1d19163e4c51289cf1436312c057840b003617dc0318db903e20ea405391c7229a40d413c8687007e15dc47440a780022ad2050c091007a002a000c03d0001022e64591c52532040a000c007000101a63a08e5680b305bc447859b0cca17bc3534015903a395c6dc8a2314360e744f48c4b07d621ba000c3690406005435f800100b20284045865f020201a43108623014d01a6080865f0076080c034859b0c4a18a4a9287890c4203d400e80fd01c614aa07ac2c90396017c77686f2817b07a4af940a180d21afc311808b0cbe04040508621014f18a414340a18202197c01d859b0c12159c3148bb70f121894a92809700be37e2045cbfb011600fc31495250f120afc401869f1009022e35f85930115025e13682628117137ca9240698116028404b816f0cbe0fd4080806902aa029c5db40a1911e05dc04b862504ea549204bc88f17f618a43c488011006166442d408b8d7e196469f80970a06022c08082370c521edc3b380ac81171afc04582c2812f188c35f8d3f0cb21f2c9fc803f0202188431495250a7a1e246bd401586d22aec5438015333e024200acab10406000404b8015014201c61af840b00e100563b38625002a5492038c81f1436312c51189e900e102860ad95930c521e24235409780b20da2011c88f0ece008a047ccbd109e0face0f4039916a00e202cca87040a024201cc88f00476874334400180020da2007c0d115b100060488001150e36ec5524001955a0244101800100460164047800f0d7e207c50e8c8b0072025c5878aa1169613046d3883710661d4417b8261071225ba04bc81f0816025c0b18a8e812f102c40f80a103e2025a050cb0701a22c5a04bc097044100e669f8503332a0b0c01c866f0179023e3db8767011d003e0118203000201642c59b3b001d0166011881f228a53e2011c00100462aec101881f144a273c50d8c4b059a102c35f805900162aa472b80d10e8208e40508643155602f669f9995007e040431081290a7e060202cc7b70ece023c05e8d088047080c00086bf205618bc0be400bb36a207a000c36900460004cb0818a80032ab402c800b00460004115809101ea2a8a011c00b00b2080c36987e3081604545a18b0f03162cb45508a852dda207c41d8a1d1446289472b8db918b632644f489cf04c20e2c4af8023169607648eb962b120e2e9c85790b512661c6a08acaad01220164005822b1552207c50d8c4b144627a450e8c8b196a102c10186d30fc6395c41b838b031a045454b8a69065e052c321810f1531045650e8c8b106e0e2c1308a25139e1b4c7c98023081604520c6c81f143a322c41b8e5704c2286c6258a25139e439c0f88c5b144627a464c822b14da7184544814b1f2627ec29b940d0b6a16f4406806f0602440c863400b86d2002c55d40238fc61c544fd8535031219fa005caad0fc6016400580230002024407ac81f144a273c50d8c4b143a322c62d82030da61f8c72b81f1106e439c13080f5152e2a2c9f686790eb223344fd88dd0a6e50342da85bd02c26ab207aca1d191620dc1c582611436312c51289cf21ce07c462d89f106be36944a3895f15be034456c818d325e5ba435987a701e9063651289cf143a316c3f1871513f6031429a85370f8e19fc2de864300c201bc3108a510a522edc4a4400180022a3a011c1f5103e2874645821730ee008a0c4c643021d002e005805915522ab440f8091144a273c50d8c4b143a322c1af82cd081620cc3a0883701420e2c321810f150e045650e8c8b106e286c6258a25139e439c0f88c5b13e2257c5588ab30d661e9c97e80f5a3ae03d468a85a713220a146e2410f818a03fe31085290a4e2edcd4f400b8816016407f800b103e043c08a8a8f032e058e0688a90822b207c50d8d1d18960b648a38193031206c40ca9155109a1bdc6fe410f9582043c0688ac281ff2a4c0c691471589002e205800b01fe065c54b8a891532207c72b8a1d143632d4197817f0ea2322c625864b238a414c97e40ff881607d407f914703260694359881f143a288c50d89f113d2312c94c83eb02c503fe0878ac91596207c0f88a23143608844f48c4b0c960772005c059150e002c8a380908017080c3b386c11582207c28286ed0ba6287423b81cb18b616f4a9e806f0a7a149c2918a4f069a002a02cc05906d103d67c985ad0411016655d8059045603d45518203103a067450d8c4b01fe024450d8c4b30962acc5588a1d191616b450d8c4b144627a435987a725fa1bec543968b1f261704144920481ff0bb43c9884d109e190c1ef80c518ee0c1207acabb01ea207c50d8c4b08160164115820301fe045410d8218822b016411580f503a22ab4101840b103e03fc50d87e30436328c08a8a912a3e3ea208ac81f1436288c4f4821f143a322c7c98a25139e286c68e8c4b1446)) (q (ReplayFast.packedGroup 6 0x71cbaf40d580021b0401599be814f48cc06a80a681b728746458aad03c617e455a40d5800248cc0c0849f1cea028205cc00103420d0c0359647014a00ac1e3808302e258bc16840a5830202169198084814300bc360923333bd00765588001003a004c0128aa314321f8c40e8a25139e286c6258a231932102c1f58aa7014a293405086c101721d9c042802b01921bc40d38a6b155a40240f890e70282395a064c53d04e2129205cc789014f02140c040a580020074009802515460d0c05086c10ece02140c0802b0106104ca1f95d12691028640e8a1b18960fac50e8c8b155a47140504085800200bc36085232a7a00f60068d8b1ce90076558800100260094551881d00d6286400e8a1b1896288c4f483eb007a06040838085155a028694c945516e608545594085800200ac50c8a25139e286c6258a1d18b6288c36087670a0a1bb4c508477092a129c0d381c703de149c020807d21425ceca888a6b007e56245568aa921d20b1415181f121ce16d41148b73101a20442d39123213e064201ec49f0b2e1414cb1850a8027188c5588025007a012440e8aa308161b4c042809d149a2a9c00985f91559004e0098b26813b288c503964300020d040e68321011248cc0eb40858002012401e840b0da61f8c50c8a4d154e2ab4009c81d1436312c1f58a2319324a64a2a8b73119a24344988a6b002646d40ed8085073636e2042c01103764762024c001068617b426340298f3a00a201ec0010942284c3158069088d00960488aaf15762ac401286ab103a28745118a1b13b2322c4f48c4b01b621145518aab0086471437f4025812200945518979154900965578abb1562009401e84e715462aa455a867b103a2874d048e572016286c5118d4109ce012402c8a4d01361aac55384871ab629ac0d592f7010a319204dc001111e402c1a081de80b30004447834303bd012600086592016223c2f7859b00b21a9c045844503bd00962058aaf15762ac440f8a1b1896288c4f48a1d1916276401e86ab01b60124012408b8e82402cac48806810b587c4ce406f95a625e457440258022207451289cf1436312c51189e9143a322c62d820115922b045628ac70fc6508c41994551b723b6c01281f1119900f6311803d0121018e50e8a1b1896288c4f48aaf1562014664591b7009100f65518abb007a2aba024c08b155900f640e8a1d191646dc50d8c4b144627a4556808b156100d6d0a868080230bc4000c36900022a940488a87074600042168db880171a6c5524009876a3e6a000c369000e024401e8a871576012400880a700a2000440e8a1d19164a8c50d8d1d1896288c5038c5b072e002c0048aab154e2a8c53586232d0a2aa49f58861014220ec055812511824dbc42780f9006a0f7c3a098af2a4a04040178a0280a3029c004804900160274008867b09ca01fc40e8a1d19164a8c5558a6b155220ec06e4049950e01240088009103e287462d8aab149a188c6db8aa880932a1c55d80a70016027400481f5081600048a3881f143a288c50d8c8b140e312c55192a3014201244998109006b5dec04d8ab2802300f45438009006a188c05385c91576002433d881f143a322c2058aa90142207c50d8c4b143a322c7c988ff02ce26fc8a18a2511e2293403780b90022039c09e8cab0ca500d654380090016207450e8051228600d4569405180020024005809d0be65fbc26b8cbb359e13640528051072e571c5514051869a0b040a840358cb217cc17e401191fe207451288f11436312c0b38cbd1a8e02e409d812480130244003803d0012002c2058aad103e0274008807f014e28944e780b11e7100460718aba801300f4543881f00222aec50e8a23143628946458a071896273c00480a7155a29ac553858320ae01443268e32801300d4005809d0d7e004400081a1157601fc8d584d10f261c3c427884d053e0f7c321835b03ca0cd420c8143001100d60088abb103a02bc005809d081628745118a1b1916281c625865d014e2ab45358aa70b0603240829057027e0142008c03d150e2aec01a881f0016027400880a680a34a8c7c98037a51a2dcc8e38ba68023000450e8c8b254628944e78a1b1896288c503914300162ab45518f93251a0044553858303ea102c9fb8e330c9a00dc5b992bb174e0144559401180225df201acabb103a002c2058a231436281c62580a7144202bc0fa8aad154e160c06480850209002e048803d001500a63ae87ed04b620d2005ca871562001c55d80a7103a002c0148c5106be19ec20580d51436312c50e8c8b2546288c4f48a0701421e74426813f12ba018c1f78289304e00d2073c06301434a8c8e38f93174d018e09f895d137e04cc1f7405590de3a4a024c34d026d010e32883ed10a100a60488aad150e0124021840b000e029c55d822b00522ac2024c007150e2ab455d81f50086387c20580a106be207c50e8c8b1f26029c9518ab100923142028c52d2b2620cc3a08535027219fc018864301f603fa014c0f10f3a3ea4078881d0f3a314450e8a23143632f46458a0713d2312c326864b25463e4c08880291a29012640f8a1b18964a3451189e9140e1e7472a81111f52193401b8ba71a2a25fc14481ec80870244021800715762ab45438425014e2ac43ce8fa9084a20743ce8c51143a288c50d8a25197a322c50389e91896) (ReplayFast.packedGroup 6 0x32c9a485e70a5226ba055c5a50155032e00080670be65fba04ac001103a287462d80eb081600740068ac101aa032c0988477012a4d22071c007011e038a075c01d001a395c3a080010d7e18bc3cd408f903e28746458833002e023c006801d0e82017206ac0111582082c56140d387be5eb202ec0a900b9032e008881d143a316c6dc9b4f0b7902a600086bf123601d40e68a1710ee1e22047c00d003a023681580e701d5021680589d9191620d4786808507262b5456e88eb15ad021656386ad02b90076657801d133d01a60008fa10f6e1b1c9fc8d3f02d623849a1803f00fa02a202fd4b71065007600e80d4804f046416a401d80d2009c40e8a1d001a322c0429a05003a003401380170f6e1b1c39b873923e6063c389401d8002003400b805f0f6e1b1c00e8ce5012a587200ec001003a0032042c007033a0514419405f80d2009c0068007010a188c047402780d200340038017080602340139a050f6e1b1c39b873923e61c3488c82c901961a7c02f408d80021edc36381d311c24fe40b595cd269258eca8897f50bc60554b9d80d30d3a047a034c069000203b400b800d011202343db86c70e6e1ce4af1852312b24d24607832300c22aa47118aaa811b00040768017001a02241a082cd0a76303c077876d01e2007cb14962322322fe4294808c81e3000440f82cd0816001c4d9803c81df1edc0db40898f6e03bcd1580010d8e18ac39c95e312b24d2460880890f0e5b72077c0010f6e1b1c040819a81db0214006401d8d8e0072042c4ed000101fe0fb84d4802f001c006807f002e207c50d8a1d191603b43e58aa3010a2aea076c01701c7207c06fca25139e286c6258a1d19162aec5518aad156a07c4873811680ff003400b807f01ab2ad433e8e56812701ac00040178126037c00680170126035407e80e30c1a039e00086bf2261038ea92801681bf1d0406d40dd8002166c30480e9068e006c95e85110a9605d206ac0d50e82024c06dc1f71ce503560008093001a246c06a821c816700042cd8609068e006c3419623099e132c0599aeb01bd035600b859b001a397402f40b397f656d401f4093801a005c04980010d7e060a049c00d002e207c50e8c8b0126267a053c0010ae211f4d31403996fa08348f54017800e003400b8039014e207c50e8a1b18b6322c62588330e82009c82c84772cb202c47fa4027903e287464588330e82286c6258027144e22dc25a819d001a5ecc3db880300960a947fa901701dd029e00b800d144207aa01cc0170072207c50d8c4b096a28e4025408f903e286c6258027143a322c0ce800d014e023c57440a7903e286c6258a1d191600347fa80ef011f05149ea4027804e2b4a01cc001001a01fc00b8293144209f44aa81270835005e2058039002e01be40f803d9576038c5564017800200e4006806b09a2271430686bf2356046c09189b90e1e3b2c2708c0f097e1fd43fb801680730004006807f007201ac40f8a251436312c68e8aa3155629344e78a2319322874645840b0fc6139437a8abb155a2abc05891b7308a681c8e2828d1c062e9c3d68cc30aba24544998ab30baa0ae400c80b3211229aa01cc00100fe150c4e285e9052603b413e86a92016171c2a48a3308ee30444ed81a723dd0036003800c804b27ac5934015aad20002006c09115762ac400a800d096a0d2462889791599005655d8ab1002a003401282fb00720002011c8c72b220e9200ac81d1436312c51189e9143a27c46458c5b002a19ec047800d007a008cc2f93010f4e1acc6ee92fd0ca2677422f8289115a16b4d01899910de146438e403d801a20745118a1b13d2312cc2f9163004700f45654015801a01bc0068025033a008c40e8a1b189661a43c98a1d191620cc3a084b525fa0054a0e8f0d01431b0409a40158002003401180251a16207450e8c8b1066286c6258a2313d202844bc801515c1028655e8acb0cf24fb4437408f8c462aec0068023096a0674012881d1436312c97e884f0f260bb4cf2803d92f22b82011cac912f22b7a006c09115762a8c0068023007a188c40e8a1d1436322c042cc4b15562aa40218569022e2ad202ccab5156207e4559404180020734379403d8046003440f8a1b18960612011c001004a0034551881d143a286c6458c4b00822aac0118623155247142d2856900b21b0401e8767005a00ac0648e75337d00f60008789007a000436080a1102e00c416b81cf0ae901662d2878500862acc02c817f0f5e02fa011c00d1546207450d80411556223c6258a1d19160094272821300462aa48e287850ad2016403483b080b3213c829817f15650106000800d103a286c6258025308a1e4c55887a7156600e63608767003b578cb0e4013873623044fd83790e950036000881d1436312c51189e9140e28746458aa3004a0034009984315622ad41f5879d03f231448e091c7239247145598ba720a61b048dd854f108a4f443f886b50d6e1d04152889b314a14a42918041181e5afca9240138002207450d8aa30b92003433d80131896288c4f48d41004a286401c8ab114d62a9c1f5801d149a0214559862900b102163d3829b011d016600087890b920214018897708ee12945b591330f26562425b8cbd0256229a00ec059002a2aca006c013103a2a8c012801d01b6029c0068e570e820352006c001001a))) (q (q (ReplayFast.packedGroup 6 0xa400d867b03ea102c00180af013e05dc01d8011012100ee000809f0d7e246c62f81cd13da01e40fd854b20c24d940a440118006003440d8a1d1916017c008881b143a316c5118d411916276401d91c1238e4714464894b067900ee57b8b331612121cd3891b7238a162201cc001001a02440018ab50052013c2d1402983ea102c001809115762ac440d8a1d1446286c6458a071896610c55191c507d62ad43ce8029238e213c5d38f7123761fc2016c00306c1009e00085270c521894013862080370004001800d064e068400d802b0d7e046c027891b18be0734602801d00f207ec2a584690062303c83082c726ca1132015c003003f2efc048401b8002000c04880bb0036206c50e8c8b039a007cb238833014a1b043a0802d00560324378401f8006024405d801b013a206a00dc001091a303c24f854d0081004e05d800380020034193801300062d7c1a9801b01ce0734071401b801a000c00984b51576006c01c8b5f06a6024401d801f1036287404286c70f6e019201dc00110aa17fc04393490c6a171c45084690716068c7e94039800200345af8353003e024419385f300da02d404593490e42021451f8ff50c86015a00fc00102e602cc7d080dc8037000c55d84b5002606741168001003600345af809106a60c9c00f87211236317c0e6937926921d042348211064a03ac2f3838b0c864b6a00fc01f0f26313a00fc00111c205ac9a49aeb003e06bcb6b401f803e202440082c900d205d200fc0c70b39006e000800d16be02441a98327144203a400d80b1017a588c95e8ff5049628fc64588332f661d0442b400380020034001900d003e05dc4478abb01220c9c04d401f8002000c006900d00d6024400980390816007c40d803d0121007e046881b143a322c044899e80070004009800d064e0b34001888f007600fc00f80c11012202c2a680ca807f000405388790a9a303a01dc001111e0b340799c79181d000e00980a9000602446a5899f10661d0407740038002004c0548039001a0c9c272806b00060f0401f87b7007500fe0068aad01222aa455787e32016267c5198a37135a273c5518ab3149a1ab403394c3155500ee01d803f099642f201fc001059a14ec60786c701ca1c2436884fd041e2014192807d1f4100ee00082cd0a76303c36380a92c5202f495e84cf223200fc018816918fa00ec265873909561ff4288403b8a1e1ff442b401990560002001c00101ca020400c862b181e0fc44ea81bd0006132c09684930ff21c3c2858251041e09dc34483248073000400683270072403455d806b0042024401d888f02ee17cc05b403b8002003401c900d00d6004c01d80e70092057c209877b00b900ee000800d00722ab4048900d00260c9c01980af1576102c40d8a1d00a6322c321899f0f6e06e403f40398002004c006832701520b34031803b111e00e400f80c1044e202440587b7035a120a01dc00d00c6004c19380e5059a00ec00f9629017a089c06c837b01b600fc2b595110b42127206dc4d92c76177a06cc00101b603641888d95029e050c46b40d98002020416683f101b23de401f87050e0e544424b831681b7000406d881526920c4469f84d7007e179c392814711ad036e0008081059a0fc47bc870708b103663e0858d100900ee000806300260b342688127007620549a493f91a7e3b2c392963b0832050c2198149092214841ba403b80020034268832701ca0b3406d803b01b2053ca8881430b4210cc614814927025894107980c80770004166803b091e560caa2961b2e6a083c10340db88321344335866f01b32fec34840638026003419380630002003419380e501d6036c06c881526924fe426b8c7f007d03ae0518551359e2fec7e940d9801a0c9c06c80e58002079c43240d980020b3404f80db001a0c9c0728bfb007e23844f780d903d26bac2a0831f039210ac127928a81cb039426b8c7e81cb0004d7597f52e75036e3e084d90cd6151a009c01301b5038e10881e10649022e00085f310aa155c0439607269218d423485df0592228432186650d1a1a2c04592e081b712f40484095800200341a98b5f012a17b4b03934908d2177c3218d451fe903561a88ae8812b0d2c00040138122000404a8013111e0034193900d157605dc04dda1d013622ca065c001181e69bcd31972f054253ea05bc0e5014603dc16284550137114c1c58c0f07be13fa031c0010fc203cc03181530812303c2cc8992812b000450c80130136366a031c001086a03ca009c7e3012a018c369800d201a206c50e8c8b155a28944e78abb015e102c5518a1b18964a648e28ab107d65154863828b0025018e0318aa28027287450d8c4b1916471494c80530c9620cc009883680eb2abc03a884e812b00045518a1900c7206c0318aba80ff188408e8ffe80a7286c625805280eb192c15a406790220b8416f9acd205a16d405b8481172226f200ec0750001005e3d7884e801b02440038e570002007400687411236005c40e8a27116e019c25a807e802f019c06d8001003a005c00680e700ce1afc3a0891b011f54940ce886308f1019e003806680f3000491983c70d7e01e403a4067903a28746458833011e5dec047801d001a038c55a875b0eba36e404a839d00ce023c55a8abb01d6207450d8c4b23c62aa40558aaa80cf000432c813100ce) (ReplayFast.packedGroup 6 0x322c00d801530862aa45559a030ca2169400580be8067024c007802f0e8a2acc03a8634805f005455a402581261d0400680150006010c014807f005e021403c808700be1bc40308477093214f440d806d143a288c9bf8c5b13d205ecb8185b8801b00cc00d80250066000c01b8043001a022a019c0030036003c01b87410be6010c00386590c4a549402b80790066170c02e87d7018601f411e85e10de211a40364037801e17cc001865905fa024a007c0970036000c021800f006e20cc5198cb511ce00a40404037812e003c00d800715761d040348036801f003c6cd404f803600965af8e56801f00540038abb0006013c04b80430e823b24012809b0d8e0404007866f014614e42568621030e148c02b81810f8e01da007c04f002a043440d801b001e1034555404f809e000c032862b0c5e0174019803080cb006c00a808916be000c40e8a1d1916013c04b80650202026c419406580ca55ea044c0030086507c044409b8e8262bc764403796be00da04bc09500362d7c0038abb006f207450d8c4b143a322c00d8015154a2ab455a81f127c61a6c9f68036812b024c0018043283e022a049c015009b001c05d4001809a0002047c1d50001023668580008117067c000408984860002043c27b0001021607480008107624400040818e42000203fc557000101f6066800080f705b4000407991aa000203ac07b000101b6d75800080d719d4000406992360002033c3f100010196254800080c76934000405fa8a2000202ed71d0001016e202800080af4dec00040539e920002028cca90001013e043800080932e0c0004045863e0002021c2e5000101061dd8000807f0ecc0004033839e0002017c1cd000100b60df800080530d1c0004015800e024400a8aba804700040ce82e50d820314940813505de58eca804015800200b400182e50052005400d80230d7e44c404780010ece1e241de80fb01060b9c90c4023800200b400182e50052005400d80af006600bc33d86231036286c6258aa5007a2acc01192fd156100f674a800080772c5401d85a510c1008e40d8a1d144627a46458a1b07d200ec1e98337004500ee6258b15160a2cec2d28ca50eb21d4c91a402387d20f9c40d8a1d144e22dc51189e91916286c01d93ed00462bb4deb8b17197a0a6c453403b95d62bfcde7967f1a1d00ce0008003005a0b94014801500362d7c40e8a1b189600bc019884f0f265e0c3608dfa806719ec5af881d1436312c51189e90b92000c1ef8ab100662accc258aa5154e0a6c09f85788067000417280c520d500be000801b00060b94014801516be207451388b71436312c50e8c8b033a00bc655884f0f2600ccb74832b31a223949e98759156500ce3b380a0805f2d7c40e8a25139e286c6258a1d19162a941f383e927da2ab472b90e71b722334130840f0516230200ac001068e073413d8014805b2aec0008003005200b4017859b0cf603a400d8b5f24fa02bc172881d143a286c5138c8b189622dc554803927da00ec019884e80770f9c1f48aab004715a401180aa8073006c55240338f2618a43c48805054a025c20e838b038900be32c84ee805b00a400d80030002067407482e5005a1d9c360801f018a3d2c09a9aeb104a5622016c001033a03a401686c30d8a03345d584a92d2613149bd402d800226e4898937b006203ec04182e72d2500ae5af80210c19003e0078ada8053024400d8abb06ee0086001801d003f4eec000401d8002206c50d8c4b00060314172941f0cea4c7465483df195a101c4278621029e1e4c39a85290e5a0064056401b8002006c00183b305ca067c1a188d5063e00bc18e8291102d006e0488aaf08f602440008003000e62c4049881b143a322c62d899f0002000c1d980c500222e0c02283df0312351a008c00107660b940bc4003800e000a006c38b2509000e006801116be0044006800306a5004e06a81fd067207fa001c001002212d455d80910026000c01581cd01d21afc48d89ed0e820dc2001c0010022024455d8003156a155c043801b045a21542ff86352692171c4508aaf04ce11dc2328da08037004404a8aba8027004455d8003156a61ac5584011801a004480680010026006c0088003001a0c9c0578aa315760244035801f156a00a4554881b143a286c6458c4b00422aac2b4801c8043000401085f300b618940008c0f0062073c0af831c8053024455d840b155a206c50e8a1b0b3e014a00fc0010022000c0358021001a024455d8aa300260c9c016801f0052206c50e8a1b156a2a9c5558ab11916312c32780d7022d00a6000817700f64de436085f300b60384919886a803f000c0488013003602e440d401380220034806800315462aec048801310362ad45558a1d1436193c6458c4b003b010c08b4013800200440068327002600740bb85f302be01b407080010be65fbca9284d903861ee40ab401d8022003400e900c800b2aec0da81f30382191c0688004803b000405780031546068455d801108160034193881b143a288c50d8c8b13d2312c0488aad133e014c03a8793003a06cc019870b031e0c0c39c8c0f029a09bc51d872b0241007655d80513881006e008800d201a003419380110036008400e800102ee397a00ec0910006037c40d401b80020f140674011800600a4008801f0d7e0072008c0010072)) (q (ReplayFast.packedGroup 5 0x273c50d8c4b143a322c526867902c20e940064011801e2aec55880030002014c038400f800200f4001400987ce005a002d5250082010c06289a92a49000604880070016003c40d8a1d1916001400496cd0716005400180130001001640d8a1d191620cc00a8011001600241ae812f000a000c021874101364c3c0808db907161f5c7d18241008a694c3104011800a206c50e8c8b0021005640d8a1d1916267c40d8a1d191620cc0018005002a004c0058009001e0d4c021874101364c3c0808db907161f5c7d18383048218840a795250a4614a400c8180802b1b1c021802d03ce6ada009c00510362874645899f0023000cb1e808e801f004c00580110026000c0078014802700140018d9b0d8e010c3a0808f0c5618bc02b83cb006100260098009002b402c00a401380120084025400986ee206c50d8c4b004900160038009000a002c008d00d0c19002600480ba801b0a2c01a400980060314009801b000a002c097881d143a276451289cf1436347451189e91932322c62d800d001200445878a8516722d0c5338b2d15d22c7cb2c8e2327da1aac0398f73343237f424080472635006e001800b001a0024002840b007e006c0879901201a01ba004c003018a0024009d52500820904035400980120014005812f103a287451289cf1916172400687e300222c3c5428b391686299c5968ae9345a1aac70e816134324fb404c868727ca154c8ab4011800a00aa006c003000a0034021862b018a015c035895900b50036004800300863f6401f800b018a007c0878083021500260088002800b001c004900b000a0052004c0bb0006001400f801d157500161bb80030036002c00680130816010c40d8a1b1896009400299012a4a009ccca8008804b000c01f80c5021e012432180d28027004c1bb401b87e6091c03d40138006004405d400d8026003400ac00b06a6395a009c00f0005003600687e300990036003900b03ea002c001800d167a2ccc662800f00260564571400f808618ac033400d8006018cabd400b8122006c0148b5f1cae00bc0078015003600a44738a1d144e22dc6458b5f0006001c012867b015e1d043ad875d00162ba448c96f927da0acc31298af1156015c0958101120601440b28ea88017006c007862300522d7c473802f15521d7450e8c5b1436312c645800d3406002c0554029800e00a401780371576003440d85a5250a287450d8c5b1916312c68e85692522471c4308033007100360068aaa806f43540074029804a000c0218029010219f40174025812a009402740338d360db2012c033003600944738b5f000e00bc3ae8abb001a287462d8a1b1896) (q (ReplayFast.packedGroup 3 0xe001800b00a64032002c001000a000c0218130800b0014004805900120014b7c8e5680132aec002881d1436312c00080033086190c55a800d00120f7c6288ab0801b1b04291877118d20662004c05700866842002c011001a00140078abb103a28742d88a1b1a3a312c6458aa500762acc40e8a1b1896002450e8c8b27da288c4f486b325fa21141f48014800b0044000800500262aea00ac8cd120e395a009c81d1436312c50e8c8b154a4fb455980091562286c6258a2313d2015450e400580061d9c3609281011a031400280232c76188429f8056801b2aa4008862315762a945568ab1001620745128a27116e) (ReplayFast.packedGroup 0 0xda40038091000a0004001800b06a5))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438781 : (runProg 6 (evenMask 217) (s2438781,get4 s2438781 0) p2438781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h27 h44 h45 h52 h58 h59 h61 h64 h91 h105 h110 h116 h122 h123 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u109 := (R (R (R Z4068 u27 27) u45 45) u91 91)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2906 u116 116),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z972,Z3826,Z972,Z972⟩,(R Z1581 u91 91),Z2263⟩,⟨⟨Z457,Z3303,Z457,Z457⟩,⟨(R u7 Z1120 7),Z4045,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1701,(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨(R u109 Z622 109),Z3471,(R u109 Z622 109),(R u109 Z622 109)⟩,⟨Z1286,Z4115,Z1286,Z1286⟩,Z1836,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z792,Z3645,Z792,Z792⟩,(R Z1476 u125 125),Z2025,Z2794⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R Z1000 u116 116),Z3861,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R Z1611 u64 64),(R (R u109 (R Z2328 u105 105) 109) u125 125)⟩,⟨⟨Z504,Z3320,Z504,Z504⟩,⟨(R u71 Z1156 71),Z4062,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1733,(R u110 Z2476 110)⟩,⟨⟨(R u70 Z673 70),Z3512,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1319 u122 122),Z4140,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u109 Z1883 109),Z2723⟩,⟨⟨(R u65 Z835 65),Z3696,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1493,(R Z2061 u72 72),Z2813⟩⟩,⟨⟨⟨Z368,Z3199,Z368,Z368⟩,⟨Z1039,Z3883,Z1039,Z1039⟩,Z1628,(R u110 Z2381 110)⟩,⟨⟨Z554,Z3372,Z554,Z554⟩,⟨Z1194,Z4079,Z1194,Z1194⟩,Z1763,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z714 71),Z3566,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1412,Z4156,Z1412,Z1412⟩,(R u70 Z1941 70),Z2753⟩,⟨⟨Z875,Z3754,Z875,Z875⟩,Z1516,(R u110 Z2156 110),Z2838⟩⟩,⟨⟨⟨Z421,(R (R Z3259 u123 123) u125 125),Z421,Z421⟩,⟨(R u6 Z1077 6),Z4028,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1653 1),Z2413⟩,⟨⟨Z576,Z3417,Z576,Z576⟩,⟨(R u57 Z1235 57),Z4097,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1797 u67 67),(R Z2566 u58 58)⟩,⟨⟨Z758,Z3611,Z758,Z758⟩,Z1430,(R u71 Z1988 71),Z2771⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3783,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1536,(R Z2218 u105 105),Z2858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2910 u116 116),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z977 u52 52),Z3830,(R Z977 u52 52),(R Z977 u52 52)⟩,(R Z1586 u91 91),Z2267⟩,⟨⟨Z466,Z3307,Z466,Z466⟩,⟨(R u7 Z1127 7),Z4049,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1710,(R u110 Z2462 110)⟩,⟨⟨(R u6 Z635 6),Z3483,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1294 u58 58),Z4119,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1847,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R u1 Z804 1),Z3654,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1480 u125 125),(R Z2035 u8 8),Z2801⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R (R Z3100 u116 116) u122 122) u123 123),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1004,Z3866,Z1004,Z1004⟩,Z1616,(R u110 (R u109 Z2359 109) 110)⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3325,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨Z1170,(R (R Z4066 u27 27) u91 91),Z1170,Z1170⟩,(R Z1743 u66 66),Z2488⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3519,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,⟨Z1386,Z4144,Z1386,Z1386⟩,(R u109 Z1895 109),Z2729⟩,⟨⟨Z847,Z3707,Z847,Z847⟩,Z1499,(R u57 Z2074 57),Z2818⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3211,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1048,Z4015,Z1048,Z1048⟩,Z1633,Z2389⟩,⟨⟨Z561,Z3378,Z561,Z561⟩,⟨Z1202,Z4084,Z1202,Z1202⟩,Z1774,(R u121 Z2528 121)⟩,⟨⟨(R u71 Z723 71),Z3583,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1416,Z4160,Z1416,Z1416⟩,(R u110 (R u70 Z1949 70) 110),Z2757⟩,⟨⟨Z882,Z3759,Z882,Z882⟩,Z1520,Z2170,Z2843⟩⟩,⟨⟨⟨Z431,Z3291,Z431,Z431⟩,⟨(R u70 Z1093 70),Z4032,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1670 65),Z2418⟩,⟨⟨Z580,Z3427,Z580,Z580⟩,⟨(R u121 Z1252 121),Z4101,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1806,Z2586⟩,⟨⟨Z768,Z3617,Z768,Z768⟩,(R Z1451 u61 61),(R u71 Z1997 71),Z2781⟩,⟨⟨Z931,Z3789,Z931,Z931⟩,Z1544,Z2251,Z2869⟩⟩⟩,⟨⟨⟨⟨Z141,(R u57 Z2928 57),Z141,Z141⟩,⟨Z982,Z3837,Z982,Z982⟩,Z1592,Z2271⟩,⟨⟨(R Z473 u66 66),Z3311,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u71 Z1142 71),Z4053,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1720,Z2468⟩,⟨⟨(R u6 Z647 6),Z3496,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1300,Z4124,Z1300,Z1300⟩,(R Z1851 u116 116),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z814,Z3661,Z814,Z814⟩,Z1484,Z2043,Z2805⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3158,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R Z1025 u5 5),Z3875,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1620,(R u110 (R u109 Z2363 109) 110)⟩,⟨⟨Z528,Z3333,Z528,Z528⟩,⟨Z1178,(R (R Z4071 u27 27) u91 91),Z1178,Z1178⟩,Z1748,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z694 7),Z3545,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1390,Z4148,Z1390,Z1390⟩,(R u6 Z1915 6),Z2739⟩,⟨⟨Z858,Z3713,Z858,Z858⟩,Z1506,Z2117,Z2823⟩⟩,⟨⟨⟨Z391,(R (R (R Z3234 u59 59) u61 61) u64 64),Z391,Z391⟩,⟨(R Z1056 u69 69),Z4019,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1637,Z2401⟩,⟨⟨Z565,Z3385,Z565,Z565⟩,⟨(R Z1212 u72 72),Z4088,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1780,Z2537⟩,⟨⟨(R u71 Z730 71),Z3593,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1420,Z4164,Z1420,Z1420⟩,(R u7 Z1965 7),Z2761⟩,⟨⟨(R Z892 u66 66),Z3763,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1526,(R (R Z2193 u44 44) u59 59),Z2847⟩⟩,⟨⟨⟨Z440,Z3295,Z440,Z440⟩,⟨(R u70 Z1100 70),Z4036,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1682 65),(R u109 Z2422 109)⟩,⟨⟨(R (R Z606 u5 5) u45 45),Z3437,(R (R Z606 u5 5) u45 45),(R (R Z606 u5 5) u45 45)⟩,⟨Z1269,Z4106,Z1269,Z1269⟩,(R (R Z1824 u44 44) u52 52),(R Z2592 u122 122)⟩,⟨⟨Z777,Z3623,Z777,Z777⟩,Z1455,(R u71 Z2003 71),Z2785⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z3803,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,(R Z1560 u27 27),Z2255,(R (R Z2884 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3052,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z991,Z3854,Z991,Z991⟩,Z1601,(R u110 (R u109 Z2304 109) 110)⟩,⟨⟨Z487,Z3316,Z487,Z487⟩,⟨(R u71 Z1150 71),Z4058,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1725,(R u110 Z2472 110)⟩,⟨⟨(R u70 Z664 70),Z3505,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1309,Z4128,Z1309,Z1309⟩,(R (R Z1874 u5 5) u45 45),Z2704⟩,⟨⟨(R u65 Z828 65),Z3670,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1488,Z2051,Z2809⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R (R Z3182 u46 46) u61 61) u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1032,Z3879,Z1032,Z1032⟩,Z1624,(R u110 Z2369 110)⟩,⟨⟨(R Z550 u44 44),Z3341,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R Z1187 u8 8),(R (R Z4075 u27 27) u91 91),(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1754,(R u57 Z2505 57)⟩,⟨⟨(R u7 Z701 7),Z3557,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1394,Z4152,Z1394,Z1394⟩,(R Z1926 u46 46),(R Z2748 u125 125)⟩,⟨⟨(R Z868 u2 2),Z3721,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1511,(R (R Z2141 u44 44) u58 58),Z2834⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3246,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1069 6),Z4024,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1644 1),(R u109 Z2409 109)⟩,⟨⟨Z570,Z3408,Z570,Z570⟩,⟨(R u57 Z1223 57),Z4092,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1789,Z2560⟩,⟨⟨Z746,Z3602,Z746,Z746⟩,(R Z1424 u91 91),(R u7 Z1973 7),Z2766⟩,⟨⟨Z898,Z3776,Z898,Z898⟩,Z1531,Z2201,Z2854⟩⟩,⟨⟨⟨Z450,Z3299,Z450,Z450⟩,⟨Z1110,Z4041,Z1110,Z1110⟩,Z1695,Z2433⟩,⟨⟨(R u109 Z613 109),Z3446,(R u109 Z613 109),(R u109 Z613 109)⟩,⟨Z1277,Z4110,Z1277,Z1277⟩,Z1829,Z2613⟩,⟨⟨(R Z786 u72 72),Z3639,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1465,Z2016,Z2790⟩,⟨⟨Z956,Z3816,Z956,Z956⟩,Z1569,Z2259,Z2893⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z2907 u116 116),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z973 u52 52),Z3827,(R Z973 u52 52),(R Z973 u52 52)⟩,(R Z1582 u91 91),Z2264⟩,⟨⟨Z459,Z3304,Z459,Z459⟩,⟨(R u7 Z1122 7),Z4046,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1704,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨(R u109 Z625 109),Z3472,(R u109 Z625 109),(R u109 Z625 109)⟩,⟨(R Z1291 u58 58),Z4116,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1838,Z2632⟩,⟨⟨(R u1 Z795 1),Z3651,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1477 u125 125),Z2028,Z2796⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1001 u116 116),Z3862,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R Z1612 u64 64),(R u110 (R u109 Z2356 109) 110)⟩,⟨⟨Z507,Z3321,Z507,Z507⟩,⟨Z1158,(R (R Z4063 u27 27) u91 91),Z1158,Z1158⟩,Z1736,(R u110 Z2477 110)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3514,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,⟨(R Z1320 u122 122),Z4141,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u109 Z1886 109),(R Z2724 u61 61)⟩,⟨⟨(R u65 Z837 65),Z3697,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1494,(R Z2063 u72 72),Z2814⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u110 Z3200 110),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1041,Z3884,Z1041,Z1041⟩,Z1629,Z2382⟩,⟨⟨Z556,Z3373,Z556,Z556⟩,⟨Z1196,Z4080,Z1196,Z1196⟩,(R Z1768 u3 3),(R u121 Z2522 121)⟩,⟨⟨(R u71 Z717 71),Z3568,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1413,Z4157,Z1413,Z1413⟩,(R u70 Z1944 70),Z2754⟩,⟨⟨Z876,Z3756,Z876,Z876⟩,Z1517,Z2158,Z2839⟩⟩,⟨⟨⟨Z424,(R (R Z3260 u123 123) u125 125),Z424,Z424⟩,⟨(R u70 Z1086 70),Z4029,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1655 1),Z2414⟩,⟨⟨Z577,Z3422,Z577,Z577⟩,⟨(R Z1237 u27 27),Z4098,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R Z1798 u67 67),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z760 u8 8),Z3613,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1433,(R u71 Z1991 71),Z2776⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3784,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1537,(R (R Z2219 u105 105) u123 123),Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2911 u116 116),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z978,Z3831,Z978,Z978⟩,Z1587,Z2268⟩,⟨⟨(R Z468 u66 66),Z3308,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1129 7),Z4050,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1715 u2 2),(R u110 Z2463 110)⟩,⟨⟨(R u6 Z638 6),Z3488,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1295 u58 58),Z4120,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1848 u116 116),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R u1 Z806 1),Z3656,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1481,Z2038,Z2802⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3101 u122 122) u123 123),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1009,Z3868,Z1009,Z1009⟩,Z1617,(R u110 (R u109 Z2360 109) 110)⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3327,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨Z1172,(R (R Z4067 u27 27) u91 91),Z1172,Z1172⟩,(R Z1744 u66 66),(R u57 Z2490 57)⟩,⟨⟨Z686,Z3521,Z686,Z686⟩,⟨Z1387,Z4145,Z1387,Z1387⟩,(R Z1901 u69 69),Z2730⟩,⟨⟨Z849,Z3708,Z849,Z849⟩,Z1500,(R u57 Z2078 57),Z2819⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3231,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1051 u69 69),Z4016,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1634,Z2390⟩,⟨⟨Z562,Z3380,Z562,Z562⟩,⟨Z1204,Z4085,Z1204,Z1204⟩,Z1775,(R u121 Z2529 121)⟩,⟨⟨(R u71 Z726 71),Z3586,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1417,Z4161,Z1417,Z1417⟩,(R u70 Z1950 70),Z2758⟩,⟨⟨Z884,Z3760,Z884,Z884⟩,Z1522,Z2181,Z2844⟩⟩,⟨⟨⟨Z433,Z3292,Z433,Z433⟩,⟨(R u70 Z1095 70),(R (R Z4033 u27 27) u91 91),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1673 65),(R u109 Z2419 109)⟩,⟨⟨Z592,Z3433,Z592,Z592⟩,⟨(R u121 Z1260 121),Z4102,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1812,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z771,Z3618,Z771,Z771⟩,(R Z1452 u61 61),(R u71 Z1999 71),Z2782⟩,⟨⟨Z937,Z3791,Z937,Z937⟩,Z1549,Z2252,(R (R Z2880 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z161,Z161⟩,⟨Z983,Z3839,Z983,Z983⟩,Z1593,Z2272⟩,⟨⟨Z474,Z3313,Z474,Z474⟩,⟨(R u71 Z1144 71),Z4055,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1721,Z2469⟩,⟨⟨(R u6 Z650 6),Z3498,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1303,Z4125,Z1303,Z1303⟩,Z1852,(R Z2646 u123 123)⟩,⟨⟨(R u65 Z821 65),Z3663,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1485,Z2045,Z2806⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1027 u5 5),Z3876,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1621,(R u110 (R u109 Z2365 109) 110)⟩,⟨⟨Z532,Z3335,Z532,Z532⟩,⟨Z1181,(R (R Z4072 u27 27) u91 91),Z1181,Z1181⟩,Z1749,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z695 7),Z3546,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1391,Z4149,Z1391,Z1391⟩,(R u6 Z1918 6),Z2742⟩,⟨⟨Z860,Z3716,Z860,Z860⟩,Z1508,Z2126,Z2824⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z3236 u59 59) u64 64),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1057,Z4020,Z1057,Z1057⟩,Z1638,(R Z2404 u45 45)⟩,⟨⟨Z566,Z3386,Z566,Z566⟩,⟨(R Z1213 u72 72),Z4089,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1783,Z2541⟩,⟨⟨(R u71 Z732 71),Z3595,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1421,Z4165,Z1421,Z1421⟩,(R u7 Z1967 7),Z2762⟩,⟨⟨(R Z894 u66 66),Z3764,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1528,(R (R Z2194 u44 44) u59 59),Z2849⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3296,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u70 Z1102 70),Z4037,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1685 65),(R u109 Z2424 109)⟩,⟨⟨Z607,Z3441,Z607,Z607⟩,⟨Z1270,Z4107,Z1270,Z1270⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z778,Z3632,Z778,Z778⟩,Z1456,(R u71 Z2004 71),Z2786⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z3805,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1562,Z2256,(R (R Z2885 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z187,Z187⟩,⟨Z994,Z3858,Z994,Z994⟩,Z1604,(R u110 (R u109 Z2306 109) 110)⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3317,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨(R u71 Z1152 71),Z4059,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1727,(R u110 Z2473 110)⟩,⟨⟨(R u70 Z667 70),Z3508,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1312,Z4129,Z1312,Z1312⟩,(R (R Z1876 u5 5) u45 45),Z2713⟩,⟨⟨(R u65 Z830 65),Z3672,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1490,Z2054,Z2810⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R (R Z3183 u46 46) u58 58) u61 61),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1034,Z3880,Z1034,Z1034⟩,Z1625,(R u110 Z2371 110)⟩,⟨⟨(R Z551 u44 44),Z3351,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1189 u8 8),(R (R Z4076 u27 27) u91 91),(R Z1189 u8 8),(R Z1189 u8 8)⟩,Z1757,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z703 7),Z3560,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1395,Z4153,Z1395,Z1395⟩,(R u70 Z1935 70),(R Z2750 u125 125)⟩,⟨⟨(R Z870 u2 2),Z3722,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1512,(R (R Z2142 u46 46) u58 58),Z2835⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3247,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1071 6),Z4025,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1647 1),(R u109 Z2410 109)⟩,⟨⟨Z572,Z3410,Z572,Z572⟩,⟨(R u57 Z1225 57),Z4094,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1794 u67 67),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z749,Z3606,Z749,Z749⟩,(R Z1425 u91 91),(R u7 Z1976 7),Z2767⟩,⟨⟨Z902,Z3778,Z902,Z902⟩,Z1532,Z2203,Z2855⟩⟩,⟨⟨⟨Z451,Z3300,Z451,Z451⟩,⟨(R u7 Z1113 7),Z4042,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1696,Z2435⟩,⟨⟨(R u109 Z616 109),Z3454,(R u109 Z616 109),(R u109 Z616 109)⟩,⟨Z1280,Z4111,Z1280,Z1280⟩,Z1830,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R Z787 u72 72),Z3641,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1466,Z2019,Z2791⟩,⟨⟨Z962,Z3817,Z962,Z962⟩,Z1570,Z2260,Z2894⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z2908 u116 116),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z975 u52 52),Z3828,(R Z975 u52 52),(R Z975 u52 52)⟩,(R Z1583 u91 91),Z2265⟩,⟨⟨Z460,Z3305,Z460,Z460⟩,⟨(R u7 Z1124 7),Z4047,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1705,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z627 u69 69),Z3473,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1292 u58 58),Z4117,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1843,Z2633⟩,⟨⟨(R u1 Z798 1),Z3652,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1478 u125 125),(R Z2033 u8 8),Z2797⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3097,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1002 u116 116),Z3863,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R Z1613 u64 64),(R u110 (R u109 Z2357 109) 110)⟩,⟨⟨Z513,Z3323,Z513,Z513⟩,⟨Z1163,(R (R Z4064 u27 27) u91 91),Z1163,Z1163⟩,(R Z1741 u66 66),Z2479⟩,⟨⟨(R u70 Z676 70),Z3515,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1321 u122 122),Z4142,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u109 Z1889 109),(R Z2725 u61 61)⟩,⟨⟨Z840,Z3703,Z840,Z840⟩,Z1496,(R u57 Z2067 57),Z2815⟩⟩,⟨⟨⟨(R u1 Z373 1),(R u110 Z3204 110),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1043,Z3885,Z1043,Z1043⟩,Z1630,Z2387⟩,⟨⟨Z557,Z3375,Z557,Z557⟩,⟨Z1198,Z4082,Z1198,Z1198⟩,(R Z1769 u3 3),(R u121 Z2523 121)⟩,⟨⟨(R u71 Z720 71),Z3569,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1414,Z4158,Z1414,Z1414⟩,(R u110 (R u70 Z1946 70) 110),Z2755⟩,⟨⟨Z878,Z3757,Z878,Z878⟩,Z1518,(R u110 Z2161 110),Z2840⟩⟩,⟨⟨⟨Z425,(R Z3261 u125 125),Z425,Z425⟩,⟨(R u70 Z1089 70),Z4030,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1656 1),Z2415⟩,⟨⟨Z578,Z3424,Z578,Z578⟩,⟨(R u121 Z1249 121),Z4099,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1799,Z2573⟩,⟨⟨(R Z761 u8 8),Z3615,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1439,(R u71 Z1993 71),Z2779⟩,⟨⟨Z925,Z3786,Z925,Z925⟩,Z1538,(R (R Z2220 u105 105) u123 123),Z2862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z2926 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z979,Z3833,Z979,Z979⟩,Z1588,Z2269⟩,⟨⟨(R Z469 u66 66),Z3309,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1130 7),Z4051,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1716 u2 2),(R u110 Z2464 110)⟩,⟨⟨(R u6 Z641 6),Z3489,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1297,Z4121,Z1297,Z1297⟩,(R Z1849 u116 116),(R Z2643 u116 116)⟩,⟨⟨(R u1 Z809 1),Z3658,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1482,Z2040,Z2803⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R Z3102 u116 116) u122 122) u123 123),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1019,Z3873,Z1019,Z1019⟩,Z1618,(R u110 (R u109 Z2361 109) 110)⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3328,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨Z1174,(R (R Z4069 u27 27) u91 91),Z1174,Z1174⟩,(R Z1745 u66 66),(R u57 Z2493 57)⟩,⟨⟨(R u7 Z688 7),Z3522,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1388,Z4146,Z1388,Z1388⟩,Z1905,Z2736⟩,⟨⟨Z854,Z3710,Z854,Z854⟩,Z1502,(R u57 Z2080 57),Z2820⟩⟩,⟨⟨⟨(R u1 Z382 1),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1053 u69 69),(R (R Z4017 u27 27) u91 91),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1635,Z2392⟩,⟨⟨Z563,Z3382,Z563,Z563⟩,⟨Z1207,Z4086,Z1207,Z1207⟩,Z1777,(R u121 Z2531 121)⟩,⟨⟨(R u71 Z727 71),Z3589,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1418,Z4162,Z1418,Z1418⟩,(R u110 (R u70 Z1951 70) 110),Z2759⟩,⟨⟨Z886,Z3761,Z886,Z886⟩,Z1523,Z2188,Z2845⟩⟩,⟨⟨⟨Z434,Z3293,Z434,Z434⟩,⟨(R u70 Z1097 70),Z4034,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1676 65),(R u109 Z2420 109)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3434,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R u121 Z1261 121),Z4103,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R (R Z1820 u44 44) u52 52),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z772,Z3619,Z772,Z772⟩,(R Z1453 u61 61),(R u71 Z2000 71),Z2783⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z3792,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1550,Z2253,(R (R Z2881 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u121 Z2943 121),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z985,Z3840,Z985,Z985⟩,Z1595,Z2274⟩,⟨⟨Z478,Z3314,Z478,Z478⟩,⟨(R u71 Z1146 71),Z4056,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1722,Z2470⟩,⟨⟨(R Z656 u46 46),Z3500,(R Z656 u46 46),(R Z656 u46 46)⟩,⟨Z1306,Z4126,Z1306,Z1306⟩,Z1853,Z2700⟩,⟨⟨(R u65 Z824 65),Z3665,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1486,Z2048,Z2807⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1028 u5 5),Z3877,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1622,(R u110 Z2366 110)⟩,⟨⟨Z538,Z3337,Z538,Z538⟩,⟨(R Z1184 u8 8),(R (R Z4073 u27 27) u91 91),(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1751,(R u57 Z2502 57)⟩,⟨⟨(R u7 Z697 7),Z3548,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1392,Z4150,Z1392,Z1392⟩,(R u6 Z1921 6),Z2745⟩,⟨⟨Z863,Z3718,Z863,Z863⟩,Z1509,(R (R (R Z2138 u44 44) u46 46) u58 58),Z2829⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z3237 u59 59) u61 61),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1060 6),Z4021,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1639,(R Z2406 u45 45)⟩,⟨⟨Z568,Z3388,Z568,Z568⟩,⟨(R Z1214 u72 72),Z4090,(R Z1214 u72 72),(R Z1214 u72 72)⟩,Z1784,Z2547⟩,⟨⟨Z735,Z3596,Z735,Z735⟩,⟨(R Z1422 u91 91),Z4166,(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R u7 Z1968 7),Z2764⟩,⟨⟨(R Z895 u66 66),Z3767,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1529,(R (R Z2195 u44 44) u59 59),Z2850⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3297,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1103 70),Z4038,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1687 u105 105),Z2425⟩,⟨⟨(R u109 Z610 109),Z3443,(R u109 Z610 109),(R u109 Z610 109)⟩,⟨Z1271,Z4108,Z1271,Z1271⟩,Z1826,Z2594⟩,⟨⟨Z781,Z3633,Z781,Z781⟩,Z1457,Z2005,Z2787⟩,⟨⟨Z951,Z3806,Z951,Z951⟩,Z1563,Z2257,Z2887⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z998,Z3859,Z998,Z998⟩,(R Z1609 u64 64),(R u110 (R u109 Z2311 109) 110)⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3318,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨(R u71 Z1153 71),Z4060,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1730,(R u110 Z2474 110)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3509,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,⟨(R Z1317 u122 122),Z4130,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1879,(R Z2721 u61 61)⟩,⟨⟨(R u65 Z832 65),Z3689,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1491,(R Z2059 u72 72),Z2811⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R (R Z3184 u46 46) u58 58) u64 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1035,Z3881,Z1035,Z1035⟩,Z1626,(R u110 Z2372 110)⟩,⟨⟨(R Z552 u44 44),Z3352,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1191,Z4077,Z1191,Z1191⟩,Z1758,Z2511⟩,⟨⟨(R u7 Z704 7),Z3563,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1396 u27 27),Z4154,(R Z1396 u27 27),(R Z1396 u27 27)⟩,(R u70 Z1938 70),(R Z2751 u125 125)⟩,⟨⟨Z872,Z3750,Z872,Z872⟩,Z1513,(R (R (R Z2143 u44 44) u46 46) u58 58),Z2836⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3257,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1073 6),Z4026,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1649 1),(R u109 Z2411 109)⟩,⟨⟨Z574,Z3412,Z574,Z574⟩,⟨(R u57 Z1226 57),Z4095,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1795 u67 67),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z752,Z3608,Z752,Z752⟩,(R Z1426 u91 91),(R u7 Z1977 7),Z2768⟩,⟨⟨Z905,Z3780,Z905,Z905⟩,Z1533,Z2214,Z2856⟩⟩,⟨⟨⟨Z453,Z3301,Z453,Z453⟩,⟨(R u7 Z1116 7),Z4043,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1698,Z2444⟩,⟨⟨Z618,Z3469,Z618,Z618⟩,⟨Z1281,Z4112,Z1281,Z1281⟩,Z1832,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R Z789 u72 72),Z3642,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1468,Z2022,Z2792⟩,⟨⟨Z963,Z3823,Z963,Z963⟩,Z1575,Z2261,Z2899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2909,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z976 u52 52),Z3829,(R Z976 u52 52),(R Z976 u52 52)⟩,(R Z1585 u91 91),Z2266⟩,⟨⟨Z463,Z3306,Z463,Z463⟩,⟨(R u7 Z1126 7),(R (R Z4048 u27 27) u91 91),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1707,(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨Z633,Z3477,Z633,Z633⟩,⟨(R Z1293 u58 58),Z4118,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1846 u116 116),Z2639⟩,⟨⟨(R u1 Z800 1),Z3653,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1479 u125 125),(R Z2034 u8 8),Z2800⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R Z3099 u116 116) u122 122) u123 123),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1003 u116 116),Z3864,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1615,(R u110 (R u109 Z2358 109) 110)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3324,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨Z1168,(R (R Z4065 u27 27) u91 91),Z1168,Z1168⟩,(R Z1742 u66 66),Z2486⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3517,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,⟨Z1375,Z4143,Z1375,Z1375⟩,(R u109 Z1892 109),(R Z2726 u61 61)⟩,⟨⟨Z845,Z3706,Z845,Z845⟩,Z1497,(R u57 Z2072 57),Z2817⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R Z3206 u122 122) u125 125),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1045,Z3886,Z1045,Z1045⟩,Z1632,Z2388⟩,⟨⟨Z560,Z3376,Z560,Z560⟩,⟨Z1200,Z4083,Z1200,Z1200⟩,Z1773,(R u121 Z2525 121)⟩,⟨⟨(R u71 Z721 71),Z3570,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1415,Z4159,Z1415,Z1415⟩,(R u70 Z1947 70),Z2756⟩,⟨⟨Z880,Z3758,Z880,Z880⟩,Z1519,(R (R Z2167 u105 105) u122 122),Z2841⟩⟩,⟨⟨⟨Z428,(R (R Z3263 u123 123) u125 125),Z428,Z428⟩,⟨(R u70 Z1091 70),Z4031,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1661,Z2416⟩,⟨⟨Z579,Z3425,Z579,Z579⟩,⟨(R u121 Z1251 121),Z4100,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1800,Z2577⟩,⟨⟨(R Z763 u8 8),Z3616,(R Z763 u8 8),(R Z763 u8 8)⟩,(R Z1450 u61 61),(R u71 Z1994 71),Z2780⟩,⟨⟨Z928,Z3787,Z928,Z928⟩,Z1543,(R (R Z2222 u105 105) u123 123),Z2863⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u57 Z2927 57),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z980,Z3835,Z980,Z980⟩,Z1590,Z2270⟩,⟨⟨(R Z472 u66 66),Z3310,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u71 Z1139 71),Z4052,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1718 u2 2),Z2466⟩,⟨⟨(R u6 Z644 6),Z3491,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1298,Z4122,Z1298,Z1298⟩,(R Z1850 u116 116),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R u1 Z811 1),Z3660,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1483,Z2042,Z2804⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3104 u116 116) u122 122),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1022,Z3874,Z1022,Z1022⟩,Z1619,(R u110 (R u109 Z2362 109) 110)⟩,⟨⟨Z527,Z3331,Z527,Z527⟩,⟨Z1176,(R (R Z4070 u27 27) u91 91),Z1176,Z1176⟩,Z1746,(R u57 Z2496 57)⟩,⟨⟨(R u7 Z691 7),Z3524,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1389,Z4147,Z1389,Z1389⟩,(R u6 Z1912 6),Z2738⟩,⟨⟨Z856,Z3712,Z856,Z856⟩,Z1505,(R Z2086 u45 45),Z2821⟩⟩,⟨⟨⟨(R u1 Z383 1),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1055 u69 69),Z4018,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1636,Z2399⟩,⟨⟨Z564,Z3384,Z564,Z564⟩,⟨(R Z1210 u72 72),Z4087,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1778,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z729 71),Z3591,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1419,Z4163,Z1419,Z1419⟩,Z1958,Z2760⟩,⟨⟨Z889,Z3762,Z889,Z889⟩,Z1525,(R (R Z2191 u44 44) u59 59),Z2846⟩⟩,⟨⟨⟨Z437,Z3294,Z437,Z437⟩,⟨(R u70 Z1099 70),Z4035,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1679 65),(R u109 Z2421 109)⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3436,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,⟨(R Z1263 u91 91),Z4105,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R (R Z1823 u44 44) u52 52),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z775,Z3620,Z775,Z775⟩,(R Z1454 u61 61),(R u71 Z2002 71),Z2784⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z3801,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,(R Z1555 u27 27),Z2254,(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z989,Z3841,Z989,Z989⟩,Z1599,Z2275⟩,⟨⟨Z481,Z3315,Z481,Z481⟩,⟨(R u71 Z1148 71),Z4057,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1724,Z2471⟩,⟨⟨(R u70 Z661 70),Z3501,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1307,Z4127,Z1307,Z1307⟩,Z1858,Z2701⟩,⟨⟨(R u65 Z826 65),Z3668,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1487,Z2049,Z2808⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1031,Z3878,Z1031,Z1031⟩,Z1623,(R u110 Z2368 110)⟩,⟨⟨Z539,Z3339,Z539,Z539⟩,⟨(R Z1186 u8 8),(R (R Z4074 u27 27) u91 91),(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1752,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z700 7),Z3550,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1393,Z4151,Z1393,Z1393⟩,(R u6 Z1924 6),(R Z2747 u125 125)⟩,⟨⟨(R Z866 u2 2),Z3719,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1510,(R (R (R Z2140 u44 44) u46 46) u58 58),Z2833⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3245,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1063 6),Z4022,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1640,(R Z2408 u45 45)⟩,⟨⟨Z569,Z3390,Z569,Z569⟩,⟨Z1216,Z4091,Z1216,Z1216⟩,Z1786,Z2551⟩,⟨⟨Z739,Z3598,Z739,Z739⟩,⟨(R Z1423 u91 91),Z4167,(R Z1423 u91 91),(R Z1423 u91 91)⟩,(R u7 Z1971 7),Z2765⟩,⟨⟨(R Z896 u66 66),Z3775,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1530,(R Z2196 u59 59),Z2853⟩⟩,⟨⟨⟨Z448,Z3298,Z448,Z448⟩,⟨Z1105,Z4040,Z1105,Z1105⟩,Z1693,Z2427⟩,⟨⟨Z612,Z3445,Z612,Z612⟩,⟨Z1275,Z4109,Z1275,Z1275⟩,Z1827,Z2606⟩,⟨⟨Z784,Z3635,Z784,Z784⟩,Z1460,Z2011,Z2788⟩,⟨⟨Z952,Z3810,Z952,Z952⟩,Z1564,Z2258,Z2889⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R Z999 u116 116),Z3860,(R Z999 u116 116),(R Z999 u116 116)⟩,(R Z1610 u64 64),(R u109 Z2317 109)⟩,⟨⟨Z501,Z3319,Z501,Z501⟩,⟨(R u71 Z1155 71),Z4061,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1731,(R u110 Z2475 110)⟩,⟨⟨(R u70 Z670 70),Z3510,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1318 u122 122),Z4131,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u109 Z1880 109),(R Z2722 u61 61)⟩,⟨⟨(R u65 Z834 65),Z3690,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1492,(R Z2060 u72 72),Z2812⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u110 Z3198 110),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1037,Z3882,Z1037,Z1037⟩,Z1627,(R u110 Z2374 110)⟩,⟨⟨(R Z553 u44 44),Z3353,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1193,Z4078,Z1193,Z1193⟩,Z1760,(R u121 Z2516 121)⟩,⟨⟨(R u7 Z706 7),Z3564,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1400 u27 27),Z4155,(R Z1400 u27 27),(R Z1400 u27 27)⟩,(R u110 (R u70 Z1940 70) 110),(R Z2752 u125 125)⟩,⟨⟨Z873,Z3752,Z873,Z873⟩,Z1514,(R u110 Z2154 110),Z2837⟩⟩,⟨⟨⟨(R Z417 u105 105),(R (R Z3258 u123 123) u125 125),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u6 Z1074 6),Z4027,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1650 1),(R u109 Z2412 109)⟩,⟨⟨Z575,Z3415,Z575,Z575⟩,⟨(R u57 Z1234 57),Z4096,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1796 u67 67),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z755,Z3610,Z755,Z755⟩,Z1428,(R u7 Z1978 7),Z2770⟩,⟨⟨Z911,Z3782,Z911,Z911⟩,Z1534,(R (R Z2217 u105 105) u123 123),Z2857⟩⟩,⟨⟨⟨Z454,Z3302,Z454,Z454⟩,⟨(R u7 Z1118 7),Z4044,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1699,(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨(R u109 Z619 109),Z3470,(R u109 Z619 109),(R u109 Z619 109)⟩,⟨Z1283,Z4113,Z1283,Z1283⟩,Z1834,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R Z791 u72 72),Z3644,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1471,Z2023,Z2793⟩,⟨⟨Z965,Z3824,Z965,Z965⟩,Z1576,Z2262,Z2900⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
